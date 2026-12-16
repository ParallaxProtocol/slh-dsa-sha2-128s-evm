import VerifierProofs.Mem

/-!
# Memory operations

What yul2lean.py translates the verifier's straight-line memory code into
(the FORS section), and what running it does: each operation writes memory
as its Yul statement does, and each hash call records its input. SHA-256 is
any function `H` from bytes to 32 bytes: the proofs show where every input
comes from, whatever the hash.

`X` is the register the FORS walk shifts; `h`, where an address takes it, is
`and(X, 16)`. A hash call is taken to succeed: its flag, 1, is what X is
shifted by (the verifier's header: a failed call leaves too little gas for
the next instruction).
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

structure St where
  mem : Mem
  X : BitVec 256
  /-- every hash call's input, in order -/
  calls : List (List Byte)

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
    { st with mem := wr st.mem (o.at st.X) ((H input).take k), calls := st.calls ++ [input] }

def run (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (ops : List Op) : St :=
  ops.foldl (step H cd s) st

end Layout
