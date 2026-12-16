import VerifierProofs.Bytecode

/-!
# Memory operations

What yul2lean.py translates the verifier's straight-line memory code into
(the FORS section, H_msg, M′, a layer's chains and authentication path),
and what running it does: each operation writes memory
as its Yul statement does, and each hash call records its input. SHA-256 is
any function `H` from bytes to 32 bytes: the proofs show where every input
comes from, whatever the hash.

`X` is the register the FORS walk shifts; `h`, where an address takes it, is
`and(X, 16)`. A hash call is taken to succeed: its flag, 1, is what X is
shifted by (the verifier's header: a failed call leaves too little gas for
the next instruction).

The WOTS+ chains are raw bytecode, `f := verbatim_2i_1o(hex"...", entry,
f)`: `.code` runs the block's bytes (Bytecode.lean) with `entry` on the
stack and the flag 1 under it, the return data's size as the calls before
left it. A block that fails, or doesn't leave the flag 1, sets `ok` false.
-/
namespace Layout
open Mem

inductive Addr where
  | lit (n : Nat)
  | subH (n : Nat)
  | addH (n : Nat)

inductive Op where
  /-- `mstore(a, X)` -/
  | storeX (a : Nat)
  /-- `mstore(dst, mload(src))` -/
  | copy (dst : Addr) (src : Nat)
  /-- `mstore(a, v)` -/
  | store (a : Nat) (v : BitVec 256)
  /-- `calldatacopy(dst, add(s, off), len)` -/
  | cdcopy (dst off len : Nat)
  /-- `calldatacopy(dst, src, len)`, `src` an absolute calldata offset -/
  | cdcopyAt (dst src len : Nat)
  /-- `let X := v` -/
  | setX (v : BitVec 256)
  /-- `X := shr(1, X)`, also after a hash call -/
  | shr1
  /-- `staticcall(gas(), 2, inp, len, out, outLen)` -/
  | hash (inp len : Nat) (out : Addr) (outLen : Nat)
  /-- `mstore8(a, v)` -/
  | store8 (a : Nat) (v : BitVec 256)
  /-- `f := verbatim_2i_1o(hex"bs", entry, f)` -/
  | code (bs : List Byte) (entry : BitVec 256)

structure St where
  mem : Mem
  X : BitVec 256
  /-- every hash call's input, in order -/
  calls : List (List Byte)
  /-- the return data's size: 32 once a SHA-256 has returned -/
  rds : Nat
  /-- false once a bytecode block has failed -/
  ok : Bool

def hOf (X : BitVec 256) : Nat := (X &&& 16).toNat

def Addr.at (X : BitVec 256) : Addr → Nat
  | .lit n => n
  | .subH n => n - hOf X
  | .addH n => n + hOf X

/-- One operation, with SHA-256 as `H`, calldata `cd` and the signature at
calldata offset `s`. -/
def step (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) : Op → St
  | .storeX a => { st with mem := wr st.mem a (bytes st.X) }
  | .copy d src => { st with mem := wr st.mem (d.at st.X) (rd st.mem src 32) }
  | .store a v => { st with mem := wr st.mem a (bytes v) }
  | .cdcopy d off len => { st with mem := wr st.mem d (rd cd (s + off) len) }
  | .cdcopyAt d src len => { st with mem := wr st.mem d (rd cd src len) }
  | .setX v => { st with X := v }
  | .shr1 => { st with X := st.X >>> 1 }
  | .hash i n o k =>
    let input := rd st.mem i n
    { st with mem := wr st.mem (o.at st.X) ((H input).take k), calls := st.calls ++ [input], rds := 32 }
  | .store8 a v => { st with mem := wr st.mem a [v.setWidth 8] }
  | .code bs v =>
    match Bytecode.exec H bs ⟨0, [v, 1], st.mem, [], st.rds⟩ with
    | some e =>
      if e.stk = [1] then { st with mem := e.mem, calls := st.calls ++ e.calls, rds := e.rds }
      else { st with ok := false }
    | none => { st with ok := false }

/-- How a program ends: `return` with its data (`stop` returns none), or
`revert`. -/
inductive Out where
  | ret (data : List Byte)
  | revert

/-- `mload(a)`: the word at a. -/
def mword (m : Mem) (a : BitVec 256) : BitVec 256 := Bytecode.ofBytes (rd m a.toNat 32)

def run (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (ops : List Op) : St :=
  ops.foldl (step H cd s) st

end Layout
