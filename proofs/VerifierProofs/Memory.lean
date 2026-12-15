import Std.Tactic.BVDecide
import VerifierProofs.Model

/-!
# Memory layouts, the root comparison and strict decoding

A window of the verifier's memory is a bit vector, byte 0 the most
significant, as EVM memory reads big endian. `mstore`, `calldatacopy` and
precompile outputs overwrite bytes of it; everything else is left as it
was. Each theorem states what the bytes a hash reads hold after the
verifier's writes, for every prior content of the window.
-/
namespace Verifier

/-- Writes the `k`-byte value `v` at byte `p` of an `n`-byte window, which
must hold it whole (p + k ≤ n): every theorem's window is chosen so. -/
def write (n : Nat) (mem : BitVec (8 * n)) (p k : Nat) (v : BitVec (8 * k)) : BitVec (8 * n) :=
  let pos := 8 * (n - p - k)
  let mask : BitVec (8 * n) := ((BitVec.allOnes (8 * k)).setWidth (8 * n)) <<< pos
  (mem &&& ~~~mask) ||| ((v.setWidth (8 * n)) <<< pos)

/-- Reads `k` bytes at byte `p` of an `n`-byte window. -/
def read (n : Nat) (mem : BitVec (8 * n)) (p k : Nat) : BitVec (8 * k) :=
  (mem >>> (8 * (n - p - k))).setWidth (8 * k)

/-!
## H_msg's input

    mstore(0x7fe, calldataload(s))                       -- R, then 16 more bytes
    mstore(0x80e, pk)                                    -- over those: PK.seed, PK.root
    staticcall(..., 0x7fe, add(48, mLen), 0x81e, 32)    -- reads R ‖ PK.seed ‖ PK.root ‖ M'
    mstore(0x83e, 0)
    staticcall(..., 0x7fe, 68, 0x7fe, 32)               -- reads R ‖ PK.seed ‖ inner ‖ 0^4

with M' already at 0x82e (the dispatch writes it first). The window is
0x7fe..0x87e, 128 bytes.
-/

theorem hmsg_inputs (mem : BitVec 1024) (sig0 pk inner : BitVec 256) :
    let r : BitVec 128 := sig0.extractLsb' 128 128
    let m1 := write 128 mem 0 32 sig0
    let m2 := write 128 m1 16 32 pk
    let m3 := write 128 m2 32 32 inner
    let m4 := write 128 m3 64 32 0
    -- the first hash reads R ‖ PK.seed ‖ PK.root, then M' as it was
    read 128 m2 0 48 = r ++ pk ∧ read 128 m2 48 80 = read 128 mem 48 80 ∧
    -- the second reads R ‖ PK.seed ‖ inner ‖ toByte(0, 4)
    read 128 m4 0 68 = r ++ pk.extractLsb' 128 128 ++ inner ++ (0 : BitVec 32) := by
  simp only [read, write, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
  bv_decide

/-!
## The root comparison

`ok := eq(shr(128, mload(0x56)), and(pk, 0xff..ff))` (Model.rootOk) is 1
exactly when the top layer's root, the first 16 bytes at 0x56, is PK.root,
the last 16 bytes of the key: all 128 bits are compared, and it is 0 or 1.
-/

theorem root_comparison (mem : BitVec 256 → BitVec 256) (pk : BitVec 256) :
    (Model.rootOk mem pk = 1 ↔ (mem 0x56).extractLsb' 128 128 = pk.extractLsb' 0 128) ∧
      (Model.rootOk mem pk = 0 ∨ Model.rootOk mem pk = 1) := by
  simp only [Model.rootOk, Evm.eq]
  generalize mem 0x56 = w
  split <;> bv_decide

/-!
## Strict decoding

`bytesArg` (verifyInternal's and validKey's decoding, Model.bytesArg)
either refuses an argument, with a length of 2^256 − 1 that no length check
accepts, or gives its data's offset and length: its offset word is under
2^32, its data starts 32 bytes after the length word, its length is under
2^32, and it ends within the calldata, the sum not wrapping.
-/

theorem bytes_arg (cd : BitVec 256 → BitVec 256) (cds head : BitVec 256) :
    let r := Model.bytesArg cd cds head
    r.2 = ~~~0 ∨
      (cd head < 0x100000000 ∧ r.1 = 4 + cd head + 32 ∧ r.2 = cd (4 + cd head) ∧
        r.2 < 0x100000000 ∧ r.1 + r.2 ≤ cds ∧ r.1 ≤ r.1 + r.2) := by
  simp only [Model.bytesArg, Evm.lt, Evm.gt, Evm.iszero]
  generalize cd head = rel
  have e : 4 + rel + 32 - 32 = 4 + rel := by bv_decide
  simp only [e]
  generalize cd (4 + rel) = l
  by_cases h1 : rel < 0x100000000 <;> by_cases h2 : l < 0x100000000 <;>
    by_cases h3 : cds < 4 + rel + 32 + l <;> simp only [h1, h2, h3, ↓reduceIte] <;> bv_decide

/-- `verify` decodes its arguments inline (lines 125-134 as one,
Model.verifyDecode): it goes on only if the key's and the signature's
offset words are under 2^32, the key is 32 to 287 bytes, the signature's
length word is 7,856, and both end within the calldata, the sums not
wrapping. M' is then `cLen + 34` bytes (Model.msgLen), at most 289, and its
last word, written at `0x830 + cLen`, ends by 0x94f. -/
theorem verify_decode (cd : BitVec 256 → BitVec 256) (cds : BitVec 256)
    (h : Model.verifyDecode cd cds ≠ 0) :
    let kRel := cd 4
    let sRel := cd 0x44
    let kLen := cd (kRel + 4)
    kRel < 0x100000000 ∧ sRel < 0x100000000 ∧ 32 ≤ kLen ∧ kLen ≤ 287 ∧
      cd (sRel + 4) = 7856 ∧
      (kRel + 0x24) + kLen ≤ cds ∧ kRel + 0x24 ≤ (kRel + 0x24) + kLen ∧
      (sRel + 0x24) + 7856 ≤ cds ∧ sRel + 0x24 ≤ (sRel + 0x24) + 7856 ∧
      Model.msgLen (Model.cLen kLen) ≤ 289 ∧ 0x830 + Model.cLen kLen + 32 ≤ 0x94f := by
  simp only [Model.verifyDecode, Model.msgLen, Model.cLen, Evm.lt, Evm.gt, Evm.eq, Evm.iszero] at h ⊢
  generalize cd 4 = kRel at h ⊢
  generalize cd 0x44 = sRel at h ⊢
  generalize cd (kRel + 4) = kLen at h ⊢
  generalize cd (sRel + 4) = sLen at h ⊢
  split at h <;> split at h <;> split at h <;> split at h <;> split at h <;> bv_decide

end Verifier
