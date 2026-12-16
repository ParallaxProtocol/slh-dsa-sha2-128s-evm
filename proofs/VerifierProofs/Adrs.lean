import Std.Tactic.BVDecide
import VerifierProofs.Fips205
import VerifierProofs.Memory
import VerifierProofs.Model

/-!
# Compressed addresses

src/SlhDsaSha2_128sVerifier.yul keeps ADRSc as a number and writes it with
`mstore(0x36, word)`: the word's top 10 bytes land on the last 10 bytes of
PK.seed's zero padding, its low 22 bytes are ADRSc. Each theorem shows a
word the verifier builds is FIPS 205's ADRSc (§11.2) of the ADRS that the
standard's algorithm sets at that point (§4.2, Algorithms 8, 11, 13, 17),
with nothing above bit 175, so the padding stays zero. The fields' ranges
are those the verifier's values have: layer < 8, tree < 2^54, leaf < 2^9,
FORS tree index < 14·2^12, chain < 64, hash address < 16, height < 16.
-/
namespace Verifier
open Fips205

set_option maxRecDepth 100000

/-- Unfolds adrs/adrsc into one formula. -/
macro "unfold_adrs" : tactic =>
  `(tactic| simp only [Model.fb, Model.lb, Model.tw, Model.forsRootsAdrs, Model.wotsHashAdrs,
      Model.wotsPkAdrs, Model.seedWord, Model.forsLeafAdrs, adrsc, adrs, toInt, byte, WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS,
      List.range, List.range.loop, List.foldl, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul])

/-- The layer and tree part every address of a hypertree layer shares:
`lb`, generated (Model.lb). -/
abbrev lb (layer tree : BitVec 256) : BitVec 256 := Model.lb layer tree

/-- The 12 height buffers' FORS addresses (`mstore(B + 0x36, or(fb, ...))`)
are fb with the height k = 1..12 in bits 32 up: `Model.heightAdrs (k - 1)`. -/
theorem heightAdrs_shape (fb : BitVec 256) :
    (List.range 12).map (fun i => Model.heightAdrs i fb) =
      (List.range 12).map (fun i : Nat => fb ||| (BitVec.ofNat 256 (i + 1) <<< 32)) := by
  simp only [List.range, List.range.loop, List.map, Model.heightAdrs, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (congr 1 <;> bv_decide)

/-- A FORS leaf's buffer A gets fb itself, height 0 (`mstore(0x36, fb)`). -/
theorem forsLeafAdrs_shape (fb : BitVec 256) : Model.forsLeafAdrs fb = fb := rfl

/-- FORS_TREE (Algorithm 17): `fb := or(or(shl(104, idxTree), shl(96, 3)),
shl(64, idxLeaf))`, then `or(fb, or(shl(32, height), index))`, layer 0. -/
theorem fors_tree_adrsc (tree : BitVec 54) (leaf : BitVec 9) (height : BitVec 4) (index : BitVec 16) :
    let fb := Model.fb (tree.setWidth 256) (leaf.setWidth 256)
    let w := fb ||| ((height.setWidth 256 <<< 32) ||| index.setWidth 256)
    w = adrsc (adrs 0 (tree.setWidth 256) FORS_TREE (leaf.setWidth 256) (height.setWidth 256)
                (index.setWidth 256)) ∧ w >>> 176 = 0 := by
  unfold_adrs
  bv_decide

/-- FORS_ROOTS (Algorithm 17, lines 18-20): type 4, key pair idx_leaf. -/
theorem fors_roots_adrsc (tree : BitVec 54) (leaf : BitVec 9) :
    let w := Model.forsRootsAdrs (tree.setWidth 256) (leaf.setWidth 256)
    w = adrsc (adrs 0 (tree.setWidth 256) FORS_ROOTS (leaf.setWidth 256) 0 0) ∧ w >>> 176 = 0 := by
  unfold_adrs
  bv_decide

/- WOTS_HASH (Algorithms 5, 8), in buffer W with its chain and hash-address
bytes, and W's seed and padding: ChainLayout.lean (`hash_bytes`, `wseed`,
`chains_fips`), on the generated chain section and the chains' bytecode. -/

/-- WOTS_PK (Algorithm 8, lines 13-15): type 1, key pair leaf. -/
theorem wots_pk_adrsc (layer : BitVec 3) (tree : BitVec 54) (leaf : BitVec 9) :
    let w := Model.wotsPkAdrs (lb (layer.setWidth 256) (tree.setWidth 256)) (leaf.setWidth 256)
    w = adrsc (adrs (layer.setWidth 256) (tree.setWidth 256) WOTS_PK (leaf.setWidth 256) 0 0) ∧
      w >>> 176 = 0 := by
  unfold_adrs
  bv_decide

/-- Algorithms 11 and 17 step a tree index up a level as i/2 if it is even
and (i − 1)/2 if it is odd; the verifier shifts it right by one,
`x := shr(1, x)`. The same, for every index. -/
theorem index_step (i : BitVec 256) :
    (if i % 2 = 0 then i / 2 else (i - 1) / 2) = i >>> 1 := by
  bv_decide

end Verifier
