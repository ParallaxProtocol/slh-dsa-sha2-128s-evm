#!/usr/bin/env python3
"""Generates VerifierProofs/Model.lean from src/SlhDsaSha2_128sVerifier.yul.

The Lean proofs are about the verifier's own code: each definition they
reason about is translated here, mechanically, from the Yul, as model.txt
names it, so no proof restates a line of Yul by hand. A change to a
modelled line changes the model; `make proofs` regenerates it and CI fails
if the committed one is stale, and the proofs then hold of the new code or
fail.

    python3 -I proofs/yul2lean.py           # writes proofs/VerifierProofs/Model.lean
    python3 -I proofs/yul2lean.py --check   # fails if it isn't what this writes

The Yul is parsed whole (the subset the verifier uses: objects, code
blocks, functions, let, assignments, if, switch, for, calls, number,
string and hex literals). What model.txt can name, and how it becomes Lean:

    NAME := function F
        F's body, straight-line code with lets, assignments and ifs, as a
        function of F's parameters returning its return variable.
    NAME(P, ...) := F let V [#N]          (also: assign V, mstore A, verbatim K)
        the expression bound to V at its Nth `let` in F (0 by default), the
        Nth assignment to V, the value stored by the Nth `mstore(A, ...)`
        (A a number, or * for any mstore),
        or argument K of the Nth `verbatim_*` call: its free variables must
        be the listed parameters, in any order, each bound at that point.
    NAME[N](P, ...) := F let V #A..B[/S]  (likewise for the others)
        the same for occurrences A..B (every Sth), as a function of an
        index i < N.
    NAME(P, ...) := F ops (start[@K] | let V [#N]) [<](.. | ..<) let W [#M]
        straight-line memory code as Layout.Op (OpsTranslator), from the
        first statement of the block holding the end (the Kth such block in
        source order) or the one named (<: just after it), to the one named
        or (..<) just before it.
    NAME := program F
        function F whole, as a Lean function of the state (ProgTranslator):
        each run of statements a section above covers becomes that section,
        run; word lets and assignments between them (mload reads the
        state); `for` loops of the form `for { let V := 0 } lt(V, N) {..}
        {..}`. Anything else, or a section entered mid-way, is refused.
        `program runtime` translates the runtime code whole, to its return
        data or a revert: also `if`, `switch`, `return`, `revert(0, 0)`,
        single memory statements, calls of translated functions (and of
        programs, their state passed on), and a statement model.txt names
        becomes that definition.
    NAME(P, ...) := F span let V [#N] .. assign W [#M]
        consecutive lets and assignments of one block, from the first named
        to the second, as one definition returning the last one's variable.

F is a function name, or `runtime` for the runtime object's top-level code
(its switch cases and ifs included). Expressions become BitVec 256 terms
with the EVM's semantics (VerifierProofs/Evm.lean): add, sub, mul wrap;
div and mod by 0 give 0; shl and shr by 256 or more give 0; byte past 31
gives 0; lt, gt, eq, iszero give 0 or 1; calldataload, mload and
calldatasize are the parameters cd, mem and cds; a call of a function the
model has translated is that definition; verbatim_0i_1o(hex"7f...") is the
32-byte constant a PUSH32 pushes. Anything else is refused.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src" / "SlhDsaSha2_128sVerifier.yul"
SPEC = ROOT / "proofs" / "model.txt"
OUT = ROOT / "proofs" / "VerifierProofs" / "Model.lean"


class YulError(Exception):
    pass


# ---- Parsing ----

TOKEN = re.compile(
    r"""
    (?P<ws>\s+|//[^\n]*|/\*.*?\*/)
  | (?P<hex>hex"[0-9a-fA-F]*")
  | (?P<str>"(?:[^"\\]|\\.)*")
  | (?P<num>0x[0-9a-fA-F]+|[0-9]+)
  | (?P<id>[A-Za-z_$][A-Za-z0-9_$.]*)
  | (?P<op>:=|->|[{}(),:])
""",
    re.S | re.X,
)


def tokenize(src):
    out, pos = [], 0
    while pos < len(src):
        m = TOKEN.match(src, pos)
        if not m:
            line = src.count("\n", 0, pos) + 1
            raise YulError(f"line {line}: can't read {src[pos:pos + 20]!r}")
        kind = m.lastgroup
        if kind != "ws":
            out.append((kind, m.group(), src.count("\n", 0, pos) + 1))
        pos = m.end()
    return out


class Parser:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else (None, None, None)

    def next(self):
        tok = self.peek()
        self.i += 1
        return tok

    def expect(self, text):
        kind, val, line = self.next()
        if val != text:
            raise YulError(f"line {line}: expected {text!r}, got {val!r}")
        return line

    def ident(self):
        kind, val, line = self.next()
        if kind != "id":
            raise YulError(f"line {line}: expected a name, got {val!r}")
        return val

    def object(self):
        self.expect("object")
        name = self.next()[1]
        self.expect("{")
        code, objects = None, []
        while self.peek()[1] != "}":
            if self.peek()[1] == "code":
                self.next()
                code = self.block()
            elif self.peek()[1] == "object":
                objects.append(self.object())
            elif self.peek()[1] == "data":
                self.next()
                self.next()
                self.next()
            else:
                raise YulError(f"line {self.peek()[2]}: unexpected {self.peek()[1]!r} in object")
        self.expect("}")
        return {"name": name, "code": code, "objects": objects}

    def block(self):
        line = self.expect("{")
        stmts = []
        while self.peek()[1] != "}":
            stmts.append(self.statement())
        self.expect("}")
        return ("block", line, stmts)

    def statement(self):
        kind, val, line = self.peek()
        if val == "{":
            return self.block()
        if val == "let":
            self.next()
            names = [self.ident()]
            while self.peek()[1] == ",":
                self.next()
                names.append(self.ident())
            value = None
            if self.peek()[1] == ":=":
                self.next()
                value = self.expr()
            return ("let", line, names, value)
        if val == "function":
            self.next()
            name = self.ident()
            self.expect("(")
            params = []
            while self.peek()[1] != ")":
                params.append(self.ident())
                if self.peek()[1] == ",":
                    self.next()
            self.expect(")")
            rets = []
            if self.peek()[1] == "->":
                self.next()
                rets.append(self.ident())
                while self.peek()[1] == ",":
                    self.next()
                    rets.append(self.ident())
            return ("function", line, name, params, rets, self.block())
        if val == "if":
            self.next()
            cond = self.expr()
            return ("if", line, cond, self.block())
        if val == "switch":
            self.next()
            subject = self.expr()
            cases = []
            while self.peek()[1] in ("case", "default"):
                if self.next()[1] == "case":
                    lit = self.expr()
                    cases.append((lit, self.block()))
                else:
                    cases.append((None, self.block()))
            return ("switch", line, subject, cases)
        if val == "for":
            self.next()
            init = self.block()
            cond = self.expr()
            post = self.block()
            return ("for", line, init, cond, post, self.block())
        if val in ("break", "continue", "leave"):
            self.next()
            return (val, line)
        # an assignment or an expression statement
        if kind == "id" and self.peek(1)[1] in (":=", ","):
            names = [self.ident()]
            while self.peek()[1] == ",":
                self.next()
                names.append(self.ident())
            self.expect(":=")
            return ("assign", line, names, self.expr())
        return ("expr", line, self.expr())

    def expr(self):
        kind, val, line = self.next()
        if kind == "num":
            return ("num", int(val, 0), val)
        if kind in ("hex", "str"):
            return ("lit", val)
        if kind == "id":
            if self.peek()[1] == "(":
                self.next()
                args = []
                while self.peek()[1] != ")":
                    args.append(self.expr())
                    if self.peek()[1] == ",":
                        self.next()
                self.expect(")")
                return ("call", val, args, line)
            return ("var", val)
        raise YulError(f"line {line}: expected an expression, got {val!r}")


def parse(src):
    p = Parser(tokenize(src))
    obj = p.object()
    if p.peek()[1] is not None:
        raise YulError(f"line {p.peek()[2]}: text after the object")
    return obj


# ---- Finding what model.txt names ----


def functions(block, out):
    """Every function definition in a block, nested ones included."""
    for s in block[2]:
        if s[0] == "function":
            out[s[2]] = s
            functions(s[5], out)
        for sub in substatements(s):
            functions(sub, out)
    return out


def substatements(s):
    """The blocks a statement holds, other than a function's body."""
    if s[0] == "block":
        return [s]
    if s[0] == "if":
        return [s[3]]
    if s[0] == "switch":
        return [b for _, b in s[3]]
    if s[0] == "for":
        return [s[2], s[4], s[5]]
    return []


def walk(block):
    """The statements of a block in source order, into nested blocks (not
    into functions defined in it)."""
    for s in block[2]:
        if s[0] == "function":
            continue
        yield s
        for sub in substatements(s):
            yield from walk(sub)


def calls(e):
    """Every call in an expression, outermost first."""
    if e[0] == "call":
        yield e
        for a in e[2]:
            yield from calls(a)


def top_exprs(s):
    """The expressions a statement evaluates itself (not those of the blocks
    it holds)."""
    if s[0] in ("let", "assign"):
        return [s[3]] if s[3] is not None else []
    if s[0] in ("expr", "if", "switch"):
        return [s[2]]
    if s[0] == "for":
        return [s[3]]
    return []


def occurrences(scope, kind, key):
    """The expressions model.txt can name in a scope, in source order, with
    their lines."""
    out = []
    for s in walk(scope):
        if kind in ("let", "assign") and s[0] == kind and key in s[2]:
            # one that binds several names (from a function's several
            # returns) counts, and is refused if chosen
            out.append((s[1], s[3] if len(s[2]) == 1 else None))
        for e in top_exprs(s):
            for c in calls(e):
                if kind == "mstore" and c[1] == "mstore" and (key == "*" or (c[2][0][0] == "num" and c[2][0][1] == int(key, 0))):
                    out.append((c[3], c[2][1]))
                if kind == "verbatim" and c[1].startswith("verbatim_") and c[1] != "verbatim_0i_1o":
                    out.append((c[3], c[2][int(key)]))
    return out


# ---- Translating ----

BIN = {"add": "+", "sub": "-", "mul": "*", "and": "&&&", "or": "|||", "xor": "^^^"}


def free_vars(e, out):
    if e[0] == "var":
        out.append(e[1])
    elif e[0] == "call":
        for a in e[2]:
            free_vars(a, out)
    return out


def lit(n, text=None):
    """A word constant, as the source writes it when it is a number there."""
    return f"({text if text else (f'0x{n:x}' if n >= 10 else n)} : BitVec 256)"


# what each translated function reads besides its parameters (cd, mem, cds)
KNOWN_USES = {}

# single statements (and spans' last ones) model.txt names: (kind, variable,
# line) -> (Lean name, parameters, what it reads); a program binds the
# variable to that definition there
VALUE_DEFS = {}


class Translator:
    def __init__(self, known):
        self.known = known  # Yul function name -> Lean name, for calls
        self.uses = set()  # cd, mem, cds

    def e(self, x):
        if x[0] == "num":
            return lit(x[1], x[2])
        if x[0] == "var":
            return x[1]
        if x[0] == "lit":
            raise YulError(f"a literal {x[1][:20]} outside verbatim")
        _, f, args, line = x
        a = args
        if f in BIN:
            return f"({self.e(a[0])} {BIN[f]} {self.e(a[1])})"
        if f == "not":
            return f"(~~~{self.e(a[0])})"
        if f in ("shl", "shr"):
            op = "<<<" if f == "shl" else ">>>"
            if a[0][0] == "num":
                return f"({self.e(a[1])} {op} {a[0][1]})" if a[0][1] < 256 else lit(0)
            return f"({self.e(a[1])} {op} {self.e(a[0])})"
        if f == "div":
            if a[1][0] == "num" and a[1][1] != 0:
                return f"({self.e(a[0])} / {self.e(a[1])})"
            return f"(Evm.div {self.e(a[0])} {self.e(a[1])})"
        if f == "mod":
            if a[1][0] == "num" and a[1][1] != 0:
                return f"({self.e(a[0])} % {self.e(a[1])})"
            return f"(Evm.mod {self.e(a[0])} {self.e(a[1])})"
        if f == "byte":
            if a[0][0] == "num" and a[0][1] < 32:
                k = 8 * (31 - a[0][1])
                return f"(({self.e(a[1])} >>> {k}) &&& 0xff)" if k else f"({self.e(a[1])} &&& 0xff)"
            return f"(Evm.byte {self.e(a[0])} {self.e(a[1])})"
        if f in ("lt", "gt", "eq"):
            return f"(Evm.{f} {self.e(a[0])} {self.e(a[1])})"
        if f == "iszero":
            return f"(Evm.iszero {self.e(a[0])})"
        if f == "calldataload":
            self.uses.add("cd")
            return f"(cd {self.e(a[0])})"
        if f == "mload":
            self.uses.add("mem")
            return f"(mem {self.e(a[0])})"
        if f == "calldatasize":
            self.uses.add("cds")
            return "cds"
        if f == "verbatim_0i_1o":
            h = a[0][1] if a[0][0] == "lit" else ""
            m = re.fullmatch(r'hex"7f([0-9a-fA-F]{64})"', h)
            if not m:
                raise YulError(f"line {line}: verbatim_0i_1o that isn't a PUSH32")
            return lit(int(m.group(1), 16), "0x" + m.group(1))
        if f in self.known:
            # a translated function: the calldata, memory and calldata size
            # it reads come first, as its definition takes them
            ln = self.known[f]
            pre = [self.use_arg(u) for u in ("cd", "mem", "cds") if u in KNOWN_USES.get(ln, ())]
            return f"({ln} {' '.join(pre + [self.e(y) for y in a])})"
        raise YulError(f"line {line}: {f} has no translation")

    def use_arg(self, u):
        self.uses.add(u)
        return u

    def body(self, block, rets, indent="  "):
        """A function body of lets, assignments and ifs, as nested Lean lets."""
        lines = []
        for s in block[2]:
            if s[0] == "let":
                for n in s[2]:
                    v = self.e(s[3]) if s[3] is not None and len(s[2]) == 1 else lit(0)
                    lines.append(f"{indent}let {n} := {v}")
            elif s[0] == "assign" and len(s[2]) == 1:
                lines.append(f"{indent}let {s[2][0]} := {self.e(s[3])}")
            elif s[0] == "if":
                inner = [t for t in s[3][2]]
                assigned = []
                for t in walk(s[3]):
                    if t[0] == "assign":
                        assigned += t[2]
                    elif t[0] not in ("let", "if"):
                        raise YulError(f"line {t[1]}: {t[0]} in an if the model can't translate")
                for n in dict.fromkeys(assigned):
                    sub = Translator(self.known)
                    val = sub.value_of(s[3], n)
                    self.uses |= sub.uses
                    lines.append(f"{indent}let {n} := if {self.e(s[2])} ≠ 0 then {val} else {n}")
            else:
                raise YulError(f"line {s[1]}: {s[0]} in a function the model can't translate")
        if len(rets) != 1:
            ret = "(" + ", ".join(rets) + ")"
        else:
            ret = rets[0]
        lines.append(f"{indent}{ret}")
        return lines

    def value_of(self, block, name):
        """The value `name` has at the end of a block of lets, assignments and
        nested ifs, as one Lean term (the block's own lets inlined)."""
        lines = self.body(block, [name], indent="")
        return "(" + "; ".join(lines) + ")" if len(lines) > 1 else lines[0]


def lean_params(params, uses):
    ps = []
    if "cd" in uses:
        ps.append("(cd : BitVec 256 → BitVec 256)")
    if "mem" in uses:
        ps.append("(mem : BitVec 256 → BitVec 256)")
    if "cds" in uses:
        ps.append("(cds : BitVec 256)")
    if params:
        ps.append("(" + " ".join(params) + " : BitVec 256)")
    return " ".join(ps)


SPAN = re.compile(
    r"""^(?P<name>[A-Za-z_][A-Za-z0-9_]*)\((?P<params>[^)]*)\)\s*:=\s*(?P<scope>\w+)\s+span\s+
        (?:(?P<start>start)(?:@(?P<startn>\d+))?|(?P<k1>let|assign)\s+(?P<v1>\w+)(?:\s+\#(?P<o1>\d+))?)\s*(?P<dots>\.\.<?)\s*
        (?P<k2>let|assign)\s+(?P<v2>\w+)(?:\s+\#(?P<o2>\d+))?\s*$""",
    re.X,
)


def statements_in_order(scope):
    return list(walk(scope))


def blocks(block):
    """A block and every block nested in it, not into functions."""
    yield block
    for s in block[2]:
        if s[0] != "function":
            for sub in substatements(s):
                yield from blocks(sub)


OPS = re.compile(
    r"""^(?P<name>[A-Za-z_][A-Za-z0-9_]*)\((?P<params>[^)]*)\)\s*:=\s*(?P<scope>\w+)\s+ops\s+
        (?:(?P<start>start)(?:@(?P<startn>\d+))?|(?P<k1>let|assign)\s+(?P<v1>\w+)(?:\s+\#(?P<o1>\d+))?)\s*(?P<after><)?(?P<dots>\.\.<?)\s*
        (?P<k2>let|assign)\s+(?P<v2>\w+)(?:\s+\#(?P<o2>\d+))?\s*$""",
    re.X,
)


class OpsTranslator:
    """Straight-line memory code (the FORS section) as a list of Layout.Op:
    the statements it may hold, and nothing else.

        mstore(A, X)                      storeX A
        mstore(A, mload(B))               copy A B      (A may be sub(N, h) or add(N, h))
        mstore(A, calldataload(add(s, N)))  cdcopy A N 32
        mstore(A, calldataload(C))        cdcopyAt A C 32
        mstore(A, E)                      store A E     (E a word expression of the parameters)
        calldatacopy(A, add(s, N), L)     cdcopy A N L
        calldatacopy(A, C, L)             cdcopyAt A C L

    Elsewhere than a copy's source in the signature, an address or a length
    may be a word expression of the parameters, taken as its Nat
    (`toNat` of the EVM's wrapping arithmetic).
        let X := E                        setX E
        X := shr(1, X)                    shr1
        let h := and(X, 16), h := ...     (h is and(X, 16) wherever it is read)
        X := shr(staticcall(gas(), 2, I, L, O, M), X)    hash I L O M, then shr1
        pop(staticcall(gas(), 2, I, L, O, M))            hash I L O M
        let f := staticcall(gas(), 2, I, L, O, M)        hash I L O M  (also f := ...)
        mstore8(A, E)                     store8 A E
        f := verbatim_2i_1o(hex"..", E, f)  code (NAMECode k) E, the kth block's
                                          bytes a definition of their own
        let V := E, V := E                a word the section computes (a Lean
                                          let before the list)
        { ... }                           its statements, in order

    In a hash, I is a number or callvalue() (0: a call with value reverts),
    M a number or returndatasize() (32, once a SHA-256 has returned). A
    hash call is taken to succeed (its flag 1): one that fails leaves too
    little gas for the next instruction (the verifier's header)."""

    def __init__(self, known, params, name):
        self.t = Translator(known)
        self.params = set(params)
        self.lets = []  # word values bound in the section: Lean lets before the list
        self.letNames = set()
        self.name = name
        self.codes = []  # the verbatim blocks' bytes, in source order

    def num(self, e, what):
        if e[0] != "num":
            raise YulError(f"{what}: {e} is not a number")
        return e[1]

    def addr(self, e):
        if e[0] == "num":
            return f"(.lit {e[1]:#x})"
        if e[0] == "call" and e[1] in ("sub", "add") and e[2][1] == ("var", "h"):
            n = self.num(e[2][0], "address")
            return f"(.{e[1]}H {n:#x})"
        raise YulError(f"line {e[3] if e[0] == 'call' else '?'}: address {e} not a number or N -/+ h")

    def value(self, e, line):
        fv = set(free_vars(e, []))
        if not fv <= self.params:
            raise YulError(f"line {line}: stores {sorted(fv - self.params)}, not parameters")
        return self.t.e(e)

    def nat(self, e, line):
        """A number, or a word expression of the parameters as its Nat
        (`toNat` of the EVM's wrapping word arithmetic)."""
        if e[0] == "num":
            return f"{e[1]:#x}"
        return f"(({self.value(e, line)}).toNat)"

    def hash(self, c):
        _, f, a, line = c
        if f != "staticcall" or len(a) != 6 or a[0] != ("call", "gas", [], a[0][3] if a[0][0] == "call" else None) or a[1][:2] != ("num", 2):
            raise YulError(f"line {line}: a call that isn't staticcall(gas(), 2, ...)")
        inp = 0 if a[2][0] == "call" and a[2][1] == "callvalue" else self.num(a[2], f"line {line} input")
        if a[3][0] == "call" and a[3][1] == "add" and a[3][2][0][0] == "num" and a[3][2][1][0] == "var" \
                and a[3][2][1][1] in self.params:
            # a length of N plus a parameter (H_msg's 48 + mLen)
            n = f"({a[3][2][0][1]} + {a[3][2][1][1]}.toNat)"
        else:
            n = self.num(a[3], f"line {line} length")
        out = self.addr(a[4])
        m = 32 if a[5][0] == "call" and a[5][1] == "returndatasize" else self.num(a[5], f"line {line} output length")
        return f".hash {inp:#x} {n} {out} {m}"

    def stmts(self, run, out):
        for s in run:
            line = s[1]
            if s[0] == "block":
                # a nested block: its operations apart, so the section is
                # the concatenation of its parts in source order
                out.append(("block", line, self.stmts(s[2], [])))
            elif s[0] == "let" and s[2] == ["X"] or s[0] == "assign" and s[2] == ["X"] and not (s[3][0] == "call" and s[3][1] == "shr"):
                out.append(f".setX {self.value(s[3], line)}")
            elif s[0] in ("let", "assign") and s[2] == ["X"]:
                sh, x = s[3][2]
                if x != ("var", "X"):
                    raise YulError(f"line {line}: X := shr(_, {x})")
                if sh[0] == "num" and sh[1] == 1:
                    out.append(".shr1")
                elif sh[0] == "call":
                    out.append(self.hash(sh))
                    out.append(".shr1")
                else:
                    raise YulError(f"line {line}: X shifted by {sh}")
            elif s[0] in ("let", "assign") and s[2] == ["h"]:
                if s[3] != ("call", "and", [("var", "X"), ("num", 16, "16")], s[3][3] if s[3][0] == "call" else None):
                    raise YulError(f"line {line}: h isn't and(X, 16)")
            elif s[0] in ("let", "assign") and s[2] == ["f"] and s[3][0] == "call" \
                    and s[3][1] == "verbatim_2i_1o":
                # raw bytecode, entered with its second argument on top and f
                code, entry, f = s[3][2]
                m = re.fullmatch(r'hex"((?:[0-9a-fA-F]{2})+)"', code[1]) if code[0] == "lit" else None
                if not m or f != ("var", "f"):
                    raise YulError(f"line {line}: a verbatim block that isn't f := verbatim_2i_1o(hex\"..\", E, f)")
                self.codes.append(bytes.fromhex(m.group(1)))
                out.append(f".code ({self.name}Code {len(self.codes) - 1}) {self.value(entry, line)}")
            elif s[0] in ("let", "assign") and s[2] == ["f"]:
                out.append(self.hash(s[3]))
            elif s[0] == "let" and len(s[2]) == 1 and s[2][0] not in ("X", "h", "f") \
                    or s[0] == "assign" and len(s[2]) == 1 and s[2][0] in self.letNames:
                # a word the section computes from its parameters (seedWord,
                # fb, e), or computes again
                v = s[2][0]
                self.lets.append(f"  let {v} := {self.value(s[3], line)}")
                self.params.add(v)
                self.letNames.add(v)
            elif s[0] == "expr" and s[2][0] == "call":
                c = s[2]
                if c[1] == "mstore":
                    a, v = c[2]
                    if v == ("var", "X"):
                        out.append(f".storeX {self.num(a, f'line {line}'):#x}")
                    elif v[0] == "call" and v[1] == "calldataload" and (v[2][0] == ("var", "s") or (
                            v[2][0][0] == "call" and v[2][0][1] == "add" and v[2][0][2][0] == ("var", "s"))):
                        # 32 bytes of calldata at s + N: the copy calldatacopy makes
                        off = 0 if v[2][0] == ("var", "s") else self.num(v[2][0][2][1], f"line {line}")
                        out.append(f".cdcopy {self.nat(a, line)} {off} 32")
                    elif v[0] == "call" and v[1] == "calldataload":
                        # 32 bytes of calldata at an absolute offset
                        out.append(f".cdcopyAt {self.nat(a, line)} {self.nat(v[2][0], line)} 32")
                    elif v[0] == "call" and v[1] == "mload":
                        out.append(f".copy {self.addr(a)} {self.num(v[2][0], f'line {line}'):#x}")
                    else:
                        out.append(f".store {self.nat(a, line)} {self.value(v, line)}")
                elif c[1] == "mstore8":
                    a, v = c[2]
                    out.append(f".store8 {self.nat(a, line)} {self.value(v, line)}")
                elif c[1] == "calldatacopy":
                    d, src, n = c[2]
                    if src[0] == "call" and src[1] == "add" and src[2][0] == ("var", "s") and src[2][1][0] == "num":
                        out.append(f".cdcopy {self.nat(d, line)} {self.num(src[2][1], 'src')} {self.nat(n, line)}")
                    else:
                        out.append(f".cdcopyAt {self.nat(d, line)} {self.nat(src, line)} {self.nat(n, line)}")
                elif c[1] == "pop" and c[2][0][0] == "call":
                    out.append(self.hash(c[2][0]))
                else:
                    raise YulError(f"line {line}: {c[1]} in a memory section")
            else:
                raise YulError(f"line {line}: {s[0]} {s[2] if len(s) > 2 else ''} in a memory section")
        return out


PROGRAM = re.compile(r"^(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s*:=\s*program\s+(?P<fn>\w+)\s*$")

# functions translated as programs: Yul name -> (Lean name, the extra
# words it takes before the state: cds, cv)
PROGRAMS = {}


class ProgExpr(Translator):
    """A word expression inside a program: mload reads the state's memory,
    calldataload the calldata (bytes, `cd`), calldatasize is `cds` and
    callvalue `cv`."""

    def e(self, x):
        if x[0] == "call" and x[1] == "mload":
            return f"(Layout.mword st.mem {self.e(x[2][0])})"
        if x[0] == "call" and x[1] == "calldataload":
            return f"(Layout.mword cd {self.e(x[2][0])})"
        if x[0] == "call" and x[1] == "calldatasize":
            self.uses.add("cds")
            return "cds"
        if x[0] == "call" and x[1] == "callvalue":
            self.uses.add("cv")
            return "cv"
        return super().e(x)

    def use_arg(self, u):
        if u == "cd":
            return "(Layout.mword cd)"
        if u == "mem":
            return "(Layout.mword st.mem)"
        self.uses.add(u)
        return u


def assigned_names(block, out):
    """The names a block assigns (not lets), nested blocks included."""
    for st in walk(block):
        if st[0] == "assign":
            out += st[2]
    return out


class ProgTranslator:
    """A whole function as a Lean function of the state, made of the memory
    sections model.txt names (each run of statements a section covers
    becomes `Layout.run` of it, its lets bound after it), word lets and
    assignments (mload reads the state's memory), and `for` loops of the
    form `for { let V := 0 } lt(V, N) { ... V := add(V, 1) ... } { ... }`
    (a recursive definition run N times, checking the condition each time,
    as the loop does). Every statement must be one of these, and every
    statement a section covers must be covered by exactly one: the program
    is the function, tiled by its sections. The flag f is the sections'
    own (each hash call taken to succeed) and may not appear elsewhere."""

    def __init__(self, known, sections, name):
        self.known = known
        self.sections = sections
        self.name = name
        self.defs = []
        self.nloops = 0

    def expr(self, e):
        fv = free_vars(e, [])
        if "f" in fv:
            raise YulError(f"the flag f in a program's value")
        return ProgExpr(self.known).e(e)

    def section_at(self, block, i):
        for sec in self.sections:
            if sec["block"] is block:
                if sec["i1"] == i:
                    return sec
                if sec["i1"] < i <= sec["i2"]:
                    raise YulError(f"line {block[2][i][1]}: a program enters a section mid-way")
        return None

    def stmts(self, block, ind, scope):
        """Lean lines for a block's statements; scope: the word names bound."""
        lines, i, st = [], 0, block[2]
        locals_ = []
        while i < len(st):
            sec = self.section_at(block, i)
            if sec:
                for v in sec["vals"]:
                    if v not in scope:
                        raise YulError(f"section {sec['name']}: {v} isn't bound where it runs")
                lines.append(f"{ind}let st := Layout.run H cd s.toNat st ({sec['name']} {' '.join(sec['vals'])})")
                for l in sec["lets"]:
                    lines.append(ind + l.strip())
                    v = l.split()[1]
                    scope.add(v)
                    locals_.append(v)
                i = sec["i2"] + 1
                continue
            x = st[i]
            if x[0] in ("let", "assign") and len(x[2]) == 1:
                v = x[2][0]
                if v == "f":
                    raise YulError(f"line {x[1]}: the flag f outside a section")
                if x[0] == "assign" and v not in scope:
                    raise YulError(f"line {x[1]}: {v} assigned but not bound")
                val = self.expr(x[3]) if x[3] is not None else lit(0)
                lines.append(f"{ind}let {v} := {val}")
                if x[0] == "let":
                    scope.add(v)
                    locals_.append(v)
            elif x[0] == "for":
                lines += self.loop(x, ind, scope)
            else:
                raise YulError(f"line {x[1]}: {x[0]} in a program, outside its sections")
            i += 1
        return lines, locals_

    def loop(self, x, ind, scope):
        _, line, init, cond, post, body = x
        if len(init[2]) != 1 or init[2][0][0] != "let" or len(init[2][0][2]) != 1 or init[2][0][3] != ("num", 0, "0"):
            raise YulError(f"line {line}: a loop whose init isn't `let V := 0`")
        v = init[2][0][2][0]
        if not (cond[0] == "call" and cond[1] == "lt" and cond[2][0] == ("var", v) and cond[2][1][0] == "num"):
            raise YulError(f"line {line}: a loop whose condition isn't lt({v}, N)")
        n = cond[2][1][1]
        incs = [t for t in post[2] if t[0] == "assign" and v in t[2]]
        if len(incs) != 1 or incs[0][3][:3] != ("call", "add", [("var", v), ("num", 1, "1")]) and \
                not (incs[0][3][0] == "call" and incs[0][3][1] == "add" and incs[0][3][2] == [("var", v), ("num", 1, "1")]):
            raise YulError(f"line {line}: a loop that doesn't step {v} by 1 once")
        if v in assigned_names(body, []):
            raise YulError(f"line {line}: the loop's body assigns {v}")
        carried = [v] + [w for w in dict.fromkeys(assigned_names(post, [])) if w != v]
        for w in carried[1:]:
            if w not in scope:
                raise YulError(f"line {line}: the loop carries {w}, not bound before it")
        k = self.nloops
        self.nloops += 1
        lname = f"{self.name}Loop{k}"
        sub = set(scope) | set(carried)
        body_lines, _ = self.stmts(body, "    ", set(sub))
        post_lines, _ = self.stmts(post, "    ", set(sub))
        # the outer words the loop reads, passed as parameters
        text = "\n".join(body_lines + post_lines + [self.expr(cond)])
        outer = sorted(w for w in scope if w not in carried and w != "s"
                       and re.search(r"(?<![\w.])" + re.escape(w) + r"(?![\w])", text))
        tup = ", ".join(carried)
        ty = " × ".join(["Layout.St"] + ["BitVec 256"] * len(carried))
        d = [f"/-- The loop at line {line} of {self.name}'s function: at most {n} turns, as `lt({v}, {n})`",
             f"with {v} from 0 stepped by 1 allows, each checking the condition. -/",
             f"def {lname} (H : List Mem.Byte → List Mem.Byte) (cd : Mem.Mem) (s{''.join(' ' + w for w in outer)} : BitVec 256) :",
             f"    Nat → Layout.St → {' → '.join(['BitVec 256'] * len(carried))} → {ty}",
             f"  | 0, st, {tup} => (st, {tup})",
             f"  | fuel + 1, st, {tup} =>",
             f"    if {self.expr(cond)} = 0 then (st, {tup}) else"]
        d += body_lines + post_lines
        d.append(f"    {lname} H cd s{''.join(' ' + w for w in outer)} fuel st {' '.join(carried)}")
        d.append("")
        self.defs += d
        return [f"{ind}let {v} := (0 : BitVec 256)",
                f"{ind}let (st, {tup}) := {lname} H cd s{''.join(' ' + w for w in outer)} {n} st {' '.join(carried)}"]


    # ---- Control flow, for the runtime's dispatch ----

    def terminates(self, block):
        """Whether a block always ends in return or revert."""
        if not block[2]:
            return False
        last = block[2][-1]
        if last[0] == "expr" and last[2][0] == "call" and last[2][1] in ("return", "revert"):
            return True
        if last[0] == "switch":
            cases = last[3]
            return any(c is None for c, _ in cases) and all(self.terminates(b) for _, b in cases)
        return False

    def call_program(self, x, ind, scope):
        """`v := f(...)` or `let v := f(...)` for a function translated as a
        program: its state and return value."""
        f = x[3]
        name, extra = PROGRAMS[f[1]]
        args = " ".join(self.expr(a) for a in f[2])
        v = x[2][0]
        if x[0] == "let":
            scope.add(v)
        return [f"{ind}let (st, {v}) := {name} H cd{''.join(' ' + w for w in extra)} st {args}"]

    def mem_op(self, x, scope):
        """A memory statement outside the sections, as one Layout.Op."""
        ot = OpsTranslator(self.known, list(scope), self.name)
        ot.t = ProgExpr(self.known)
        ops = ot.stmts([x], [])
        if len(ops) != 1 or isinstance(ops[0], tuple):
            raise YulError(f"line {x[1]}: a memory statement that isn't one operation")
        return ops[0]

    def tr(self, items, ind, scope, end):
        """Lean lines for the statements `items` ((block, index) pairs, those
        after them included), the last line an expression: `end` if they
        run off their end."""
        lines, k = [], 0
        scope = set(scope)
        while k < len(items):
            block, i = items[k]
            x = block[2][i]
            sec = self.section_at(block, i)
            if sec:
                for v in sec["vals"]:
                    if v not in scope:
                        raise YulError(f"section {sec['name']}: {v} isn't bound where it runs")
                lines.append(f"{ind}let st := Layout.run H cd 0 st ({sec['name']} {' '.join(sec['vals'])})")
                for l in sec["lets"]:
                    lines.append(ind + l.strip())
                    scope.add(l.split()[1])
                k += 1
                while k < len(items) and items[k][0] is block and items[k][1] <= sec["i2"]:
                    k += 1
                continue
            k += 1
            if x[0] == "function":
                continue
            if x[0] in ("let", "assign"):
                names, val = x[2], x[3]
                if "f" in names:
                    raise YulError(f"line {x[1]}: the flag f outside a section")
                if x[0] == "assign" and any(n not in scope for n in names):
                    raise YulError(f"line {x[1]}: {names} assigned but not bound")
                if val is not None and val[0] == "call" and val[1] in PROGRAMS:
                    if len(names) != 1:
                        raise YulError(f"line {x[1]}: a program's call binds one name")
                    lines += self.call_program(x, ind, scope)
                    continue
                vd = VALUE_DEFS.get((x[0], names[0], x[1])) if len(names) == 1 else None
                if vd and all(p in scope for p in vd[1]):
                    # the definition model.txt names for this statement
                    pe = ProgExpr(self.known)
                    pre = [pe.use_arg(u) for u in ("cd", "mem", "cds") if u in vd[2]]
                    self.expr(val)  # still checked as a value
                    lines.append(f"{ind}let {names[0]} := (Model.{vd[0]} {' '.join(pre + vd[1])})")
                elif len(names) == 1:
                    v = self.expr(val) if val is not None else lit(0)
                    lines.append(f"{ind}let {names[0]} := {v}")
                elif val is not None and val[0] == "call" and val[1] in self.known:
                    lines.append(f"{ind}let ({', '.join(names)}) := {self.expr(val)}")
                elif val is None:
                    for n in names:
                        lines.append(f"{ind}let {n} := {lit(0)}")
                else:
                    raise YulError(f"line {x[1]}: several names from {val}")
                if x[0] == "let":
                    scope |= set(names)
                continue
            if x[0] == "if":
                c = self.expr(x[2])
                body = [(x[3], j) for j in range(len(x[3][2]))]
                if self.terminates(x[3]):
                    lines.append(f"{ind}if {c} ≠ 0 then")
                    lines += self.tr(body, ind + "  ", scope, end)
                    lines.append(f"{ind}else")
                    lines += self.tr(items[k:], ind + "  ", scope, end)
                    return lines
                # an if that falls through: what it assigns (and the state)
                # comes out of it
                outs = [n for n in dict.fromkeys(assigned_names(x[3], [])) if n in scope and n != "f"]
                tup = "(" + ", ".join(["st"] + outs) + ")" if outs else "st"
                lines.append(f"{ind}let {tup} := if {c} ≠ 0 then (")
                lines += self.tr(body, ind + "    ", scope, tup)
                lines.append(f"{ind}  ) else {tup}")
                continue
            if x[0] == "switch":
                subj = self.expr(x[2])
                first = True
                default = None
                for c, b in x[3]:
                    if c is None:
                        default = b
                        continue
                    if c[0] != "num":
                        raise YulError(f"line {x[1]}: a case that isn't a number")
                    lines.append(f"{ind}{'if' if first else 'else if'} {subj} = {lit(c[1], c[2])} then")
                    first = False
                    lines += self.tr([(b, j) for j in range(len(b[2]))] + items[k:], ind + "  ", scope, end)
                lines.append(f"{ind}else")
                rest = ([(default, j) for j in range(len(default[2]))] if default else []) + items[k:]
                lines += self.tr(rest, ind + "  ", scope, end)
                return lines
            if x[0] == "expr" and x[2][0] == "call":
                c = x[2]
                if c[1] in ("return", "revert"):
                    a, n = c[2]
                    if c[1] == "revert":
                        if a != ("num", 0, "0") or n != ("num", 0, "0"):
                            raise YulError(f"line {x[1]}: a revert with data")
                        lines.append(f"{ind}Layout.Out.revert")
                    else:
                        lines.append(f"{ind}Layout.Out.ret (Mem.rd st.mem ({self.expr(a)}).toNat ({self.expr(n)}).toNat)")
                    return lines
                if c[1] in ("mstore", "mstore8", "calldatacopy"):
                    lines.append(f"{ind}let st := Layout.run H cd 0 st [{self.mem_op(x, scope)}]")
                    continue
            raise YulError(f"line {x[1]}: {x[0]} in a program, outside its sections")
        lines.append(ind + end)
        return lines

    def toplevel(self, block):
        """The runtime code whole: its return data or a revert."""
        body = self.tr([(block, j) for j in range(len(block[2]))], "  ", set(), "Layout.Out.ret []")
        text = "\n".join(body)
        extra = [w for w in ("cds", "cv") if re.search(r"(?<![\w.])" + w + r"(?![\w])", text)]
        head = [f"/-- The runtime code whole, as its sections, words, calls and control flow: its",
                f"return data, or a revert. -/",
                f"def {self.name} (H : List Mem.Byte → List Mem.Byte) (cd : Mem.Mem)"
                f"{''.join(' (' + w + ' : BitVec 256)' for w in extra)} (st : Layout.St) : Layout.Out :="]
        return self.defs + head + body + [""]

    def function(self, f):
        _, line, fname, params, rets, body = f
        if len(rets) != 1:
            raise YulError(f"program {self.name}: {fname} must return one value")
        if "s" not in params:
            raise YulError(f"program {self.name}: {fname} has no signature offset s")
        scope = set(params) | set(rets)
        lines = [f"  let {rets[0]} := (0 : BitVec 256)"]
        body_lines, _ = self.stmts(body, "  ", scope)
        lines += body_lines
        lines.append(f"  (st, {rets[0]})")
        PROGRAMS[fname] = (self.name, [])
        head = [f"/-- `function {fname}` (line {line}) whole, as its sections, words and loop: the",
                f"state it leaves and its return value. -/",
                f"def {self.name} (H : List Mem.Byte → List Mem.Byte) (cd : Mem.Mem) (st : Layout.St)"
                f" ({' '.join(params)} : BitVec 256) : Layout.St × BitVec 256 :="]
        return self.defs + head + lines + [""]


SPEC_LINE = re.compile(
    r"""^(?P<name>[A-Za-z_][A-Za-z0-9_]*)(?:\[(?P<n>\d+)\])?(?:\((?P<params>[^)]*)\))?\s*:=\s*
        (?:function\s+(?P<fn>\w+)
        |(?P<scope>\w+)\s+(?P<kind>let|assign|mstore|verbatim)\s+(?P<key>\S+)(?:\s+\#(?P<occ>\d+)(?:\.\.(?P<occ2>\d+)(?:/(?P<step>\d+))?)?)?)\s*$""",
    re.X,
)


def generate():
    src = SRC.read_text()
    obj = parse(src)
    runtime = obj["objects"][0]["code"]
    fns = functions(runtime, {})
    scopes = {"runtime": runtime, **{n: f[5] for n, f in fns.items()}}
    known = {}
    out = []
    sections = []
    for raw in SPEC.read_text().splitlines():
        line = raw.split("--", 1)[0].strip()
        if not line:
            continue
        pm = PROGRAM.match(line)
        if pm:
            if pm.group("fn") == "runtime":
                out += ProgTranslator(known, sections, pm.group("name")).toplevel(runtime)
                continue
            f = fns.get(pm.group("fn"))
            if f is None:
                raise YulError(f"model.txt: no function {pm.group('fn')}")
            out += ProgTranslator(known, sections, pm.group("name")).function(f)
            continue
        op = OPS.match(line)
        if op:
            name = op.group("name")
            scope = scopes.get(op.group("scope"))
            if scope is None:
                raise YulError(f"model.txt: no scope {op.group('scope')}")
            params = [p.strip() for p in op.group("params").split(",") if p.strip()]
            # the block, at any depth (not into functions), that holds both
            # ends, each once
            # the block, at any depth (not into functions), that holds both
            # ends: each the Nth of its kind there (#N, 0 by default), and
            # with no #, the only one
            def hits(b, k, v):
                return [i for i, x in enumerate(b[2]) if x[0] == k and x[2] == [v]]
            def ok(b, k, v, o):
                h = hits(b, k, v)
                return len(h) > int(o) if o is not None else len(h) == 1
            if op.group("start"):
                # from the first statement of the block holding the end (the
                # Nth such block in source order, with start@N)
                cands = [b for b in blocks(scope) if ok(b, op.group("k2"), op.group("v2"), op.group("o2"))]
                if op.group("startn") is not None:
                    cands = cands[int(op.group("startn")):int(op.group("startn")) + 1]
            else:
                cands = [b for b in blocks(scope) if ok(b, op.group("k1"), op.group("v1"), op.group("o1"))
                         and ok(b, op.group("k2"), op.group("v2"), op.group("o2"))]
            if len(cands) != 1:
                raise YulError(f"model.txt: {line}: {len(cands)} blocks hold both ends")
            top = cands[0][2]
            i1 = 0 if op.group("start") else hits(cands[0], op.group("k1"), op.group("v1"))[int(op.group("o1") or 0)]
            if op.group("after"):
                # from just after the start, not it
                i1 += 1
            i2 = hits(cands[0], op.group("k2"), op.group("v2"))[int(op.group("o2") or 0)]
            if op.group("dots") == "..<":
                # up to the end, not it
                i2 -= 1
            ot = OpsTranslator(known, params, name)
            items = ot.stmts(top[i1:i2 + 1], [])
            sections.append({"name": name, "block": cands[0], "i1": i1, "i2": i2,
                             "vals": [p for p in params if p != "s"], "lets": list(ot.lets)})
            vals = [p for p in params if p != "s"]
            ps = lean_params(vals, ot.t.uses)
            args = " ".join(vals)
            if ot.codes:
                # the verbatim blocks' bytes, by index
                out.append(f"/-- {op.group('scope')}: the {len(ot.codes)} raw bytecode blocks of {name}, by index. -/")
                out.append(f"def {name}Code : Nat → List Mem.Byte")
                for k, bs in enumerate(ot.codes):
                    out.append(f"  | {k} => [" + ", ".join(f"0x{b:02x}" for b in bs) + "]")
                out.append("  | _ => []")
                out.append("")
            # each nested block its own definition, numbered in source order;
            # a block may not use the section's own lets (only parameters)
            blks = [it for it in items if isinstance(it, tuple)]
            for k, (_, bl, bops) in enumerate(blks):
                if any(isinstance(x, tuple) for x in bops):
                    raise YulError(f"line {bl}: a block within a block in a memory section")
                out.append(f"/-- {op.group('scope')}: the block at line {bl}, as memory operations ({len(bops)}). -/")
                out.append(f"def {name}Block{k} {ps} : List Layout.Op :=")
                out.append("  [" + ",\n   ".join(bops) + "]")
                out.append("")
            # the operations between blocks, each run of them a definition too
            segs, parts, cur, k = [], [], [], 0
            for it in items + [None]:
                if it is None or isinstance(it, tuple):
                    if cur:
                        segs.append(cur)
                        parts.append(f"{name}Seg{len(segs) - 1} {args}")
                        cur = []
                    if it is not None:
                        parts.append(f"{name}Block{k} {args}")
                        k += 1
                else:
                    cur.append(it)
            for j, seg in enumerate(segs):
                out.append(f"/-- {op.group('scope')}: the operations between blocks, run {j} ({len(seg)}). -/")
                out.append(f"def {name}Seg{j} {ps} : List Layout.Op :=")
                out += ot.lets
                out.append("  [" + ",\n   ".join(seg) + "]")
                out.append("")
            nops = sum(len(b[2]) for b in blks) + sum(1 for it in items if not isinstance(it, tuple))
            out.append(f"/-- {op.group('scope')}: lines {top[i1][1]}..{top[i2][1]}, as memory operations ({nops}), its blocks apart. -/")
            out.append(f"def {name} {ps} : List Layout.Op :=")
            out.append("  " + " ++\n  ".join(parts))
            out.append("")
            continue
        sp = SPAN.match(line)
        if sp:
            name = sp.group("name")
            scope = scopes.get(sp.group("scope"))
            if scope is None:
                raise YulError(f"model.txt: no scope {sp.group('scope')}")
            params = [p.strip() for p in sp.group("params").split(",") if p.strip()]
            stmts = statements_in_order(scope)

            def find(kind, var, occ):
                hits = [i for i, st in enumerate(stmts) if st[0] == kind and st[2] == [var]]
                if int(occ or 0) >= len(hits):
                    raise YulError(f"model.txt: {line}: no {kind} {var} #{occ or 0}")
                return hits[int(occ or 0)]

            i1 = find(sp.group("k1"), sp.group("v1"), sp.group("o1"))
            i2 = find(sp.group("k2"), sp.group("v2"), sp.group("o2"))
            if i2 < i1:
                raise YulError(f"model.txt: {line}: the span ends before it starts")
            run = stmts[i1:i2 + 1]
            # consecutive statements of one block, each a let or an assignment
            blk = [b for b in blocks(scope) if any(st is run[0] for st in b[2])]
            if not blk or any(not any(st is x for x in blk[0][2]) for st in run) or any(st[0] not in ("let", "assign") for st in run):
                raise YulError(f"model.txt: {line}: not a run of lets and assignments in one block")
            idx = [next(j for j, x in enumerate(blk[0][2]) if x is st) for st in run]
            if idx != list(range(idx[0], idx[0] + len(idx))):
                raise YulError(f"model.txt: {line}: the statements aren't consecutive")
            bound = set(params)
            t = Translator(known)
            body = []
            for st in run:
                fv = set(free_vars(st[3], []))
                extra = sorted(fv - bound)
                if extra:
                    raise YulError(f"model.txt: {name}: line {st[1]} uses {extra}, neither a parameter nor bound before it")
                body.append(f"  let {st[2][0]} := {t.e(st[3])}")
                bound.add(st[2][0])
            body.append(f"  {run[-1][2][0]}")
            VALUE_DEFS[(run[-1][0], run[-1][2][0], run[-1][1])] = (name, params, set(t.uses))
            out.append(f"/-- {sp.group('scope')}: lines {run[0][1]}..{run[-1][1]}, as one. -/")
            out.append(f"def {name} {lean_params(params, t.uses)} : BitVec 256 :=")
            out += body
            out.append("")
            continue
        m = SPEC_LINE.match(line)
        if not m:
            raise YulError(f"model.txt: can't read {raw!r}")
        name = m.group("name")
        if m.group("fn"):
            f = fns.get(m.group("fn"))
            if f is None:
                raise YulError(f"model.txt: no function {m.group('fn')}")
            t = Translator(known)
            # the return variables start at 0
            init = [f"  let {r} := {lit(0)}" for r in f[4]]
            body = t.body(f[5], f[4])
            params = lean_params(f[3], t.uses)
            ty = " × ".join(["BitVec 256"] * len(f[4]))
            out.append(f"/-- `function {f[2]}` (line {f[1]}). -/")
            out.append(f"def {name} {params} : {ty} :=")
            out += init + body
            out.append("")
            known[f[2]] = name
            KNOWN_USES[name] = set(t.uses)
            continue
        scope = scopes.get(m.group("scope"))
        if scope is None:
            raise YulError(f"model.txt: no scope {m.group('scope')}")
        found = occurrences(scope, m.group("kind"), m.group("key"))
        a = int(m.group("occ") or 0)
        b = int(m.group("occ2") or a)
        step = int(m.group("step") or 1)
        if b >= len(found):
            raise YulError(f"model.txt: {line}: only {len(found)} occurrences")
        params = [p.strip() for p in (m.group("params") or "").split(",") if p.strip()]
        terms = []
        uses = set()
        for k in range(a, b + 1, step):
            at, e = found[k]
            if e is None:
                raise YulError(f"model.txt: {name}: line {at} binds several names at once")
            fv = list(dict.fromkeys(free_vars(e, [])))
            extra = [v for v in fv if v not in params]
            if extra:
                raise YulError(f"model.txt: {name}: line {at} uses {extra}, not among its parameters {params}")
            t = Translator(known)
            terms.append((at, t.e(e)))
            uses |= t.uses
        what = f"{m.group('scope')}: {m.group('kind')} {m.group('key')}"
        ps = lean_params(params, uses)
        if m.group("n"):
            n = int(m.group("n"))
            if n != len(terms):
                raise YulError(f"model.txt: {name}[{n}] names {len(terms)} occurrences")
            out.append(f"/-- {what}, occurrences {a}..{b}{f' by {step}' if step > 1 else ''} (lines {', '.join(str(x) for x, _ in terms)}), by index. -/")
            out.append(f"def {name} (i : Nat) {ps} : BitVec 256 :=")
            out.append("  match i with")
            for k, (at, term) in enumerate(terms):
                out.append(f"  | {k} => {term}")
            out.append("  | _ => 0")
        else:
            at, term = terms[0]
            if m.group("kind") in ("let", "assign"):
                VALUE_DEFS[(m.group("kind"), m.group("key"), at)] = (name, params, uses)
            out.append(f"/-- {what}{f' #{a}' if a else ''} (line {at}). -/")
            out.append(f"def {name} {ps} : BitVec 256 :=")
            out.append(f"  {term}")
        out.append("")
    head = [
        "-- Generated by proofs/yul2lean.py from src/SlhDsaSha2_128sVerifier.yul,",
        "-- as proofs/model.txt names it. Don't edit: run make proofs.",
        "import VerifierProofs.Evm",
        "import VerifierProofs.Ops",
        "",
        "set_option linter.unusedVariables false",
        "",
        "namespace Model",
        "",
    ]
    return "\n".join(head + out + ["end Model", ""])


def main(args):
    try:
        text = generate()
    except YulError as e:
        print(f"yul2lean: {e}", file=sys.stderr)
        return 1
    if args == ["--check"]:
        if not OUT.exists() or OUT.read_text() != text:
            print(f"yul2lean: {OUT.relative_to(ROOT)} is stale: run make proofs", file=sys.stderr)
            return 1
        print(f"{OUT.relative_to(ROOT)} is what the verifier's Yul and model.txt make")
        return 0
    OUT.write_text(text)
    print(f"wrote {OUT.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
