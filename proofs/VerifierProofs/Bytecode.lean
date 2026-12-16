import VerifierProofs.Mem

/-!
# Raw EVM bytecode

The WOTS+ chains are raw bytecode (`verbatim`), not Yul. This is the EVM's
semantics for the opcodes they use, enough to run their bytes as the
verifier holds them (`Model.chainOpsCode`, taken from the Yul's hex by
yul2lean.py): ADD, CALLVALUE, RETURNDATASIZE, MLOAD, MSTORE, MSTORE8, JUMP,
JUMPI, PC, GAS, JUMPDEST, PUSH1..PUSH32, SWAP3, and STATICCALL to the
SHA-256 precompile (address 2), with SHA-256 any function `H`, as in
Ops.lean. Any other opcode, a stack too short for an opcode, a call to
another address, and a jump to anything but a JUMPDEST fail (`none`), as
INVALID does.

The model is stricter than the EVM in three ways, each a failure where the
EVM might go on, so a run that succeeds here runs the same there:
- a jump must go forward (the chains' jumps all do), which also makes every
  run end;
- the run starts with only the block's two inputs on the stack, so a block
  that reached below them fails;
- a block ends only by running off its end (`pc` = its length), as Yul's
  `verbatim` code goes on into what follows it.

And where it takes the EVM's behaviour as the verifier's header argues it:
- CALLVALUE is 0: a call with value reverts before the chains;
- a call to the precompile succeeds, leaving 1 and returndatasize 32 (one
  that fails leaves too little gas for another instruction);
- GAS pushes `gasWord`, a value the model leaves unknown: what it is
  doesn't change what a successful SHA-256 call returns.
-/
namespace Bytecode
open Mem

/-- A run's state: program counter, stack (top first), memory, every hash
call's input in order, and the return data's size. -/
structure E where
  pc : Nat
  stk : List (BitVec 256)
  mem : Mem
  calls : List (List Byte)
  rds : Nat

/-- What GAS pushes: unknown. -/
opaque gasWord : BitVec 256

/-- A word from 32 bytes, most significant first (MLOAD). -/
def ofBytes (l : List Byte) : BitVec 256 :=
  l.foldl (fun acc b => (acc <<< 8) ||| b.setWidth 256) 0

/-- PUSHn's immediate: the n bytes after the opcode, big endian. -/
def pushVal (code : List Byte) (pc n : Nat) : BitVec 256 :=
  BitVec.ofNat 256 ((List.range n).foldl (fun acc i => acc * 256 + (code.getD (pc + 1 + i) 0).toNat) 0)

/-- The valid jump destinations in `bs`, the code from position `i` on,
with `skip` bytes of PUSH data still to pass: the JUMPDEST bytes that are
opcodes. -/
def jumpdests : List Byte → Nat → Nat → List Nat
  | [], _, _ => []
  | b :: rest, i, skip =>
    if skip ≠ 0 then jumpdests rest (i + 1) (skip - 1)
    else if b.toNat = 0x5b then i :: jumpdests rest (i + 1) 0
    else if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then jumpdests rest (i + 1) (b.toNat - 0x5f)
    else jumpdests rest (i + 1) 0

/-- Whether `t` is a JUMPDEST opcode of `code`. -/
def validJump (code : List Byte) (t : Nat) : Bool := (jumpdests code 0 0).contains t

/-- One instruction. -/
def step1 (H : List Byte → List Byte) (code : List Byte) (e : E) : Option E :=
  let op := (code.getD e.pc 0).toNat
  let nx := e.pc + 1
  if op = 0x01 then
    match e.stk with
    | a :: b :: r => some { e with pc := nx, stk := (a + b) :: r }
    | _ => none
  else if op = 0x34 then some { e with pc := nx, stk := 0 :: e.stk }
  else if op = 0x3d then some { e with pc := nx, stk := BitVec.ofNat 256 e.rds :: e.stk }
  else if op = 0x51 then
    match e.stk with
    | a :: r => some { e with pc := nx, stk := ofBytes (rd e.mem a.toNat 32) :: r }
    | _ => none
  else if op = 0x52 then
    match e.stk with
    | a :: v :: r => some { e with pc := nx, stk := r, mem := wr e.mem a.toNat (bytes v) }
    | _ => none
  else if op = 0x53 then
    match e.stk with
    | a :: v :: r => some { e with pc := nx, stk := r, mem := wr e.mem a.toNat [v.setWidth 8] }
    | _ => none
  else if op = 0x56 then
    match e.stk with
    | t :: r => if validJump code t.toNat then some { e with pc := t.toNat, stk := r } else none
    | _ => none
  else if op = 0x57 then
    match e.stk with
    | t :: c :: r =>
      if c = 0 then some { e with pc := nx, stk := r }
      else if validJump code t.toNat then some { e with pc := t.toNat, stk := r } else none
    | _ => none
  else if op = 0x58 then some { e with pc := nx, stk := BitVec.ofNat 256 e.pc :: e.stk }
  else if op = 0x5a then some { e with pc := nx, stk := gasWord :: e.stk }
  else if op = 0x5b then some { e with pc := nx }
  else if 0x60 ≤ op ∧ op ≤ 0x7f then
    some { e with pc := e.pc + 1 + (op - 0x5f), stk := pushVal code e.pc (op - 0x5f) :: e.stk }
  else if op = 0x92 then
    match e.stk with
    | a :: b :: c :: d :: r => some { e with pc := nx, stk := d :: b :: c :: a :: r }
    | _ => none
  else if op = 0xfa then
    match e.stk with
    | _ :: addr :: io :: il :: oo :: ol :: r =>
      if addr = 2 then
        let input := rd e.mem io.toNat il.toNat
        some { pc := nx, stk := 1 :: r, mem := wr e.mem oo.toNat ((H input).take ol.toNat),
               calls := e.calls ++ [input], rds := 32 }
      else none
    | _ => none
  else none

/-- Runs `code` until it runs off its end. A step that fails, or a jump
that doesn't go forward, fails the run. -/
def exec (H : List Byte → List Byte) (code : List Byte) (e : E) : Option E :=
  if _h : e.pc < code.length then
    match step1 H code e with
    | some e' => if e.pc < e'.pc then exec H code e' else none
    | none => none
  else if e.pc = code.length then some e else none
termination_by code.length - e.pc

theorem exec_eq (H : List Byte → List Byte) (code : List Byte) (e e' : E) (hpc : e.pc < code.length)
    (hs : step1 H code e = some e') (hlt : e.pc < e'.pc) : exec H code e = exec H code e' := by
  rw [exec]; simp [hpc, hs, hlt]

theorem exec_end (H : List Byte → List Byte) (code : List Byte) (e : E) (h : e.pc = code.length) :
    exec H code e = some e := by
  rw [exec]; simp [h]

/-! ## Each opcode's step, given the byte at pc -/

section
variable (H : List Byte → List Byte) (code : List Byte) (e : E)

theorem s_add (a b : BitVec 256) (r : List (BitVec 256)) (hop : code.getD e.pc 0 = 0x01)
    (hs : e.stk = a :: b :: r) : step1 H code e = some { e with pc := e.pc + 1, stk := (a + b) :: r } := by
  simp only [step1, hop]
  simp [hs]

theorem s_callvalue (hop : code.getD e.pc 0 = 0x34) :
    step1 H code e = some { e with pc := e.pc + 1, stk := 0 :: e.stk } := by
  simp only [step1, hop]
  simp

theorem s_rds (hop : code.getD e.pc 0 = 0x3d) :
    step1 H code e = some { e with pc := e.pc + 1, stk := BitVec.ofNat 256 e.rds :: e.stk } := by
  simp only [step1, hop]
  simp

theorem s_mload (a : BitVec 256) (r : List (BitVec 256)) (hop : code.getD e.pc 0 = 0x51)
    (hs : e.stk = a :: r) :
    step1 H code e = some { e with pc := e.pc + 1, stk := ofBytes (rd e.mem a.toNat 32) :: r } := by
  simp only [step1, hop]
  simp [hs]

theorem s_mstore (a v : BitVec 256) (r : List (BitVec 256)) (hop : code.getD e.pc 0 = 0x52)
    (hs : e.stk = a :: v :: r) :
    step1 H code e = some { e with pc := e.pc + 1, stk := r, mem := wr e.mem a.toNat (bytes v) } := by
  simp only [step1, hop]
  simp [hs]

theorem s_mstore8 (a v : BitVec 256) (r : List (BitVec 256)) (hop : code.getD e.pc 0 = 0x53)
    (hs : e.stk = a :: v :: r) :
    step1 H code e = some { e with pc := e.pc + 1, stk := r, mem := wr e.mem a.toNat [v.setWidth 8] } := by
  simp only [step1, hop]
  simp [hs]

theorem s_jump (t : BitVec 256) (r : List (BitVec 256)) (hop : code.getD e.pc 0 = 0x56)
    (hs : e.stk = t :: r) (hv : validJump code t.toNat = true) :
    step1 H code e = some { e with pc := t.toNat, stk := r } := by
  simp only [step1, hop]
  simp [hs, hv]

theorem s_jumpi_taken (t c : BitVec 256) (r : List (BitVec 256)) (hop : code.getD e.pc 0 = 0x57)
    (hs : e.stk = t :: c :: r) (hc : c ≠ 0) (hv : validJump code t.toNat = true) :
    step1 H code e = some { e with pc := t.toNat, stk := r } := by
  simp only [step1, hop]
  simp [hs, hv]
  intro h; exact absurd h hc

theorem s_jumpi_not (t : BitVec 256) (r : List (BitVec 256)) (hop : code.getD e.pc 0 = 0x57)
    (hs : e.stk = t :: 0 :: r) : step1 H code e = some { e with pc := e.pc + 1, stk := r } := by
  simp only [step1, hop]
  simp [hs]

theorem s_pc (hop : code.getD e.pc 0 = 0x58) :
    step1 H code e = some { e with pc := e.pc + 1, stk := BitVec.ofNat 256 e.pc :: e.stk } := by
  simp only [step1, hop]
  simp

theorem s_gas (hop : code.getD e.pc 0 = 0x5a) :
    step1 H code e = some { e with pc := e.pc + 1, stk := gasWord :: e.stk } := by
  simp only [step1, hop]
  simp

theorem s_jumpdest (hop : code.getD e.pc 0 = 0x5b) : step1 H code e = some { e with pc := e.pc + 1 } := by
  simp only [step1, hop]
  simp

theorem s_push1 (v : Byte) (hop : code.getD e.pc 0 = 0x60) (hv : code.getD (e.pc + 1) 0 = v) :
    step1 H code e = some { e with pc := e.pc + 2, stk := BitVec.ofNat 256 v.toNat :: e.stk } := by
  subst hv
  simp only [step1, hop]
  simp [pushVal, List.range_succ]

theorem s_push2 (v w : Byte) (hop : code.getD e.pc 0 = 0x61) (hv : code.getD (e.pc + 1) 0 = v)
    (hw : code.getD (e.pc + 2) 0 = w) :
    step1 H code e = some { e with pc := e.pc + 3, stk := BitVec.ofNat 256 (v.toNat * 256 + w.toNat) :: e.stk } := by
  subst hv hw
  simp only [step1, hop]
  simp [pushVal, List.range_succ, Nat.add_assoc]

theorem s_swap3 (a b c d : BitVec 256) (r : List (BitVec 256)) (hop : code.getD e.pc 0 = 0x92)
    (hs : e.stk = a :: b :: c :: d :: r) :
    step1 H code e = some { e with pc := e.pc + 1, stk := d :: b :: c :: a :: r } := by
  simp only [step1, hop]
  simp [hs]

theorem s_staticcall (g io il oo ol : BitVec 256) (r : List (BitVec 256)) (hop : code.getD e.pc 0 = 0xfa)
    (hs : e.stk = g :: 2 :: io :: il :: oo :: ol :: r) :
    step1 H code e = some ⟨e.pc + 1, 1 :: r,
      wr e.mem oo.toNat ((H (rd e.mem io.toNat il.toNat)).take ol.toNat),
      e.calls ++ [rd e.mem io.toNat il.toNat], 32⟩ := by
  simp only [step1, hop]
  simp [hs]

end

/-! ## The same, as a run's next state -/

section
variable (H : List Byte → List Byte) (code : List Byte) {pc : Nat} {s : List (BitVec 256)} {m : Mem}
  {c : List (List Byte)} {r : Nat}

theorem x_jumpdest (hpc : pc < code.length) (hop : code.getD pc 0 = 0x5b) :
    exec H code ⟨pc, s, m, c, r⟩ = exec H code ⟨pc + 1, s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_jumpdest H code ⟨pc, s, m, c, r⟩ hop) (by simp)

theorem x_callvalue (hpc : pc < code.length) (hop : code.getD pc 0 = 0x34) :
    exec H code ⟨pc, s, m, c, r⟩ = exec H code ⟨pc + 1, 0 :: s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_callvalue H code ⟨pc, s, m, c, r⟩ hop) (by simp)

theorem x_rds (hpc : pc < code.length) (hop : code.getD pc 0 = 0x3d) :
    exec H code ⟨pc, s, m, c, r⟩ = exec H code ⟨pc + 1, BitVec.ofNat 256 r :: s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_rds H code ⟨pc, s, m, c, r⟩ hop) (by simp)

theorem x_pc (hpc : pc < code.length) (hop : code.getD pc 0 = 0x58) :
    exec H code ⟨pc, s, m, c, r⟩ = exec H code ⟨pc + 1, BitVec.ofNat 256 pc :: s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_pc H code ⟨pc, s, m, c, r⟩ hop) (by simp)

theorem x_gas (hpc : pc < code.length) (hop : code.getD pc 0 = 0x5a) :
    exec H code ⟨pc, s, m, c, r⟩ = exec H code ⟨pc + 1, gasWord :: s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_gas H code ⟨pc, s, m, c, r⟩ hop) (by simp)

theorem x_add (a b : BitVec 256) (hpc : pc < code.length) (hop : code.getD pc 0 = 0x01) :
    exec H code ⟨pc, a :: b :: s, m, c, r⟩ = exec H code ⟨pc + 1, (a + b) :: s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_add H code ⟨pc, a :: b :: s, m, c, r⟩ a b s hop rfl) (by simp)

theorem x_mload (a : BitVec 256) (hpc : pc < code.length) (hop : code.getD pc 0 = 0x51) :
    exec H code ⟨pc, a :: s, m, c, r⟩ = exec H code ⟨pc + 1, ofBytes (rd m a.toNat 32) :: s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_mload H code ⟨pc, a :: s, m, c, r⟩ a s hop rfl) (by simp)

theorem x_mstore (a v : BitVec 256) (hpc : pc < code.length) (hop : code.getD pc 0 = 0x52) :
    exec H code ⟨pc, a :: v :: s, m, c, r⟩ = exec H code ⟨pc + 1, s, wr m a.toNat (bytes v), c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_mstore H code ⟨pc, a :: v :: s, m, c, r⟩ a v s hop rfl) (by simp)

theorem x_mstore8 (a v : BitVec 256) (hpc : pc < code.length) (hop : code.getD pc 0 = 0x53) :
    exec H code ⟨pc, a :: v :: s, m, c, r⟩ = exec H code ⟨pc + 1, s, wr m a.toNat [v.setWidth 8], c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_mstore8 H code ⟨pc, a :: v :: s, m, c, r⟩ a v s hop rfl) (by simp)

theorem x_jump (t : BitVec 256) (hpc : pc < code.length) (hop : code.getD pc 0 = 0x56)
    (hv : validJump code t.toNat = true) (hlt : pc < t.toNat) :
    exec H code ⟨pc, t :: s, m, c, r⟩ = exec H code ⟨t.toNat, s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_jump H code ⟨pc, t :: s, m, c, r⟩ t s hop rfl hv) hlt

theorem x_jumpi_taken (t v : BitVec 256) (hpc : pc < code.length) (hop : code.getD pc 0 = 0x57)
    (hc : v ≠ 0) (hv : validJump code t.toNat = true) (hlt : pc < t.toNat) :
    exec H code ⟨pc, t :: v :: s, m, c, r⟩ = exec H code ⟨t.toNat, s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_jumpi_taken H code ⟨pc, t :: v :: s, m, c, r⟩ t v s hop rfl hc hv) hlt

theorem x_jumpi_not (t : BitVec 256) (hpc : pc < code.length) (hop : code.getD pc 0 = 0x57) :
    exec H code ⟨pc, t :: 0 :: s, m, c, r⟩ = exec H code ⟨pc + 1, s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_jumpi_not H code ⟨pc, t :: 0 :: s, m, c, r⟩ t s hop rfl) (by simp)

theorem x_push1 (v : Byte) (hpc : pc < code.length) (hop : code.getD pc 0 = 0x60)
    (hv : code.getD (pc + 1) 0 = v) :
    exec H code ⟨pc, s, m, c, r⟩ = exec H code ⟨pc + 2, BitVec.ofNat 256 v.toNat :: s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_push1 H code ⟨pc, s, m, c, r⟩ v hop hv) (by simp)

theorem x_push2 (v w : Byte) (hpc : pc < code.length) (hop : code.getD pc 0 = 0x61)
    (hv : code.getD (pc + 1) 0 = v) (hw : code.getD (pc + 2) 0 = w) :
    exec H code ⟨pc, s, m, c, r⟩ =
      exec H code ⟨pc + 3, BitVec.ofNat 256 (v.toNat * 256 + w.toNat) :: s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_push2 H code ⟨pc, s, m, c, r⟩ v w hop hv hw) (by simp)

theorem x_swap3 (a b c' d : BitVec 256) (hpc : pc < code.length) (hop : code.getD pc 0 = 0x92) :
    exec H code ⟨pc, a :: b :: c' :: d :: s, m, c, r⟩ = exec H code ⟨pc + 1, d :: b :: c' :: a :: s, m, c, r⟩ :=
  exec_eq _ _ _ _ hpc (s_swap3 H code ⟨pc, a :: b :: c' :: d :: s, m, c, r⟩ a b c' d s hop rfl) (by simp)

theorem x_staticcall (g io il oo ol : BitVec 256) (hpc : pc < code.length) (hop : code.getD pc 0 = 0xfa) :
    exec H code ⟨pc, g :: 2 :: io :: il :: oo :: ol :: s, m, c, r⟩ =
      exec H code ⟨pc + 1, 1 :: s, wr m oo.toNat ((H (rd m io.toNat il.toNat)).take ol.toNat),
        c ++ [rd m io.toNat il.toNat], 32⟩ :=
  exec_eq _ _ _ _ hpc (s_staticcall H code ⟨pc, g :: 2 :: io :: il :: oo :: ol :: s, m, c, r⟩ g io il oo ol s hop rfl)
    (by simp)

end

/-- A byte of the code, from a window of it. -/
theorem getD_window (code l : List Byte) (pc n k : Nat) (h : (code.drop pc).take n = l) (hk : k < n) :
    code.getD (pc + k) 0 = l.getD k 0 := by
  subst h
  simp [List.getD, List.getElem?_drop, hk]

end Bytecode
