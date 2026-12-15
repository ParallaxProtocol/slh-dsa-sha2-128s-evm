import VerifierProofs.FipsLayout

/-!
# A hypertree layer's authentication path, in FIPS 205's terms

After a layer's 35 WOTS+ chains have left their ends in T, its code
(Model.authOps, generated) sets each height buffer H_1..H_9's address to
TREE (`mstore(B + 0x2e, tw)`, over the FORS prefill, whose height it
keeps), WOTS_PK's in T (`mstore(0xb6, ...)`), and walks the path: T_len
over T into H_1, then H_1 .. H_9, then H_9's hash into 0x56, the layer's
node. `auth_fips` says what that hashes, as Algorithm 11 (xmss_pkFromSig,
lines 4-15, after wots_pkFromSig's T_len) defines it.
-/
namespace AuthLayout
open Mem Layout FipsLayout

/-- H_1..H_9, the authentication path's buffers. -/
def authHeights : List Nat := [0x348, 0x3ce, 0x454, 0x4da, 0x560, 0x5e6, 0x66c, 0x6f2, 0x778]

/-- The path's 9 levels: T_len over T (646 bytes) into H_1, then H_k into
H_k+1, the auth nodes from SIG past the 35 chain elements. -/
def authLevels : List Lv :=
  (List.range 9).map fun k =>
    { B := (0x80 :: authHeights).getD k 0, n := if k = 0 then 646 else 118, B' := authHeights.getD k 0,
      src := 0xa2e + 16 * k, sh := k != 8 }

/-- The generated path is its setup (the 9 `tw` stores, WOTS_PK's address,
X), the walk, and the last hash into 0x56. -/
theorem auth_shape (lb leaf : BitVec 256) :
    Model.authOps lb leaf = (Model.authOps lb leaf).take 11 ++ walkOps authLevels ++
      [.hash 0x778 118 (.lit 0x56) 32] := rfl

/-- The TREE address the verifier builds from `lb` (the layer and tree)
with height h and index idx is FIPS 205's ADRSc of ADRS(layer, tree, TREE,
key pair 0, h, idx). -/
theorem treeWord (layer tree h idx : BitVec 256) (hl : layer < 8) (ht : tree < 0x40000000000000)
    (hh : h < 16) (hi : idx < 0x200) :
    (Model.lb layer tree ||| ((2 : BitVec 256) <<< 96)) ||| ((h <<< 32) ||| idx) =
      Fips205.adrsc (Fips205.adrs layer tree Fips205.TREE 0 h idx) := by
  simp only [Model.lb, Fips205.adrsc, Fips205.adrs, Fips205.toInt, Fips205.byte, Fips205.TREE,
    List.range, List.range.loop, List.foldl, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  bv_decide

/-- WOTS_PK, the same (Adrs.lean). -/
theorem wotsPkWord (layer tree leaf : BitVec 256) (hl : layer < 8) (ht : tree < 0x40000000000000)
    (hf : leaf < 0x200) :
    Model.wotsPkAdrs (Model.lb layer tree) leaf =
      Fips205.adrsc (Fips205.adrs layer tree Fips205.WOTS_PK leaf 0 0) := by
  simp only [Model.wotsPkAdrs, Model.lb, Fips205.adrsc, Fips205.adrs, Fips205.toInt, Fips205.byte,
    Fips205.WOTS_PK, List.range, List.range.loop, List.foldl, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  bv_decide

/-- A path buffer's input bytes: its seed and padding as the FORS prefill
left them (30 bytes after the seed), `tw`, the height the prefill left,
then X's index: PK.seed, 48 zeros and ADRSc of TREE at that height and
index. -/
theorem authBufInput (pk lb X h idx : BitVec 256) (hlb : lb &&& 0xffffffffffffffffffffffffff = 0)
    (hlb2 : lb >>> 176 = 0) (hh : h < 16) (hidx : X >>> 224 = idx) :
    (bytes pk).take 16 ++ List.replicate 30 (0 : Byte) ++ bytes (Model.tw lb) ++ (bytes h).drop 28 ++
        (bytes X).take 4 =
      (bytes pk).take 16 ++ List.replicate 48 (0 : Byte) ++
        (bytes ((lb ||| ((2 : BitVec 256) <<< 96)) ||| ((h <<< 32) ||| idx))).drop 10 := by
  subst hidx
  simp only [Model.tw, bytes, List.range, List.range.loop, List.map, List.take, List.drop,
    List.replicate, List.cons_append, List.nil_append, List.cons.injEq, and_true, Nat.reduceSub,
    Nat.reduceMul]
  bv_decide

/-- X at height k: the leaf's multiple shifted k − 1, its top 32 bits the
leaf >>> k, its bit 4 bit k − 1 of the leaf (Trees.auth_level_X). -/
theorem authX (leaf9 : BitVec 9) (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 9) :
    ((leaf9.setWidth 256 * Verifier.KA) >>> (k - 1)) >>> 224 = leaf9.setWidth 256 >>> k ∧
      ((leaf9.setWidth 256 * Verifier.KA) >>> (k - 1)) &&& (16 : BitVec 256) =
        (bit (leaf9.setWidth 256) (k - 1)) <<< 4 := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [bit, Verifier.KA]; bv_decide

theorem xAt_auth (X : BitVec 256) : ∀ j < 9, xAt authLevels X j = X >>> j := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [xAt, authLevels, List.range, List.range.loop, List.map, bne_iff_ne, ne_eq,
      Nat.reduceEqDiff, not_false_eq_true, ↓reduceIte]
    try bv_decide

theorem authLevels_get (j : Nat) (hj : j < 9) :
    authLevels[j]'(by simp [authLevels]; exact hj) =
      { B := (0x80 :: authHeights).getD j 0, n := if j = 0 then 646 else 118, B' := authHeights.getD j 0,
        src := 0xa2e + 16 * j, sh := j != 8 } := by
  simp [authLevels]

theorem auth_good : good authLevels = true := by decide

/-- **An authentication path in FIPS 205's terms** (Algorithm 11, with
T_len from Algorithm 8, lines 13-15). Given the height buffers' seed and
padding and their heights as the FORS prefill left them, and T's seed and
padding, the generated path makes 10 calls: T_len over PK.seed, 48 zeros,
ADRSc(WOTS_PK, layer, tree, leaf) and the 35 chain ends in T; then at each
height k = 1..9, H over PK.seed, 48 zeros, ADRSc(TREE, layer, tree, k,
leaf >>> k) and the node below and the authentication node k − 1 (from
SIG) in the order bit k − 1 of the leaf index gives; and the layer's node,
the first 16 bytes of the last hash, is left at 0x56. -/
theorem auth_fips (H : List Byte → List Byte) (cd : Mem) (s : Nat) (hHL : ∀ x, (H x).length = 32)
    (st : St) (pk layer tree leaf : BitVec 256) (hl : layer < 8) (ht : tree < 0x40000000000000)
    (hf : leaf < 0x200)
    (hpre : ∀ k < 9, rd st.mem (authHeights.getD k 0) 0x2e = (bytes pk).take 16 ++ List.replicate 30 (0 : Byte) ∧
      rd st.mem (authHeights.getD k 0 + 0x4e) 4 = (bytes (BitVec.ofNat 256 (k + 1))).drop 28)
    (hT : rd st.mem 0x80 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte)) :
    let st' := run H cd s st (Model.authOps (Model.lb layer tree) leaf)
    ∃ c : List (List Byte), st'.calls = st.calls ++ c ∧ c.length = 10 ∧
      c[0]? = some (thIn pk (Fips205.adrsc (Fips205.adrs layer tree Fips205.WOTS_PK leaf 0 0))
        (rd st.mem 0xd6 560)) ∧
      (∀ k, 1 ≤ k → k ≤ 9 → c[k]? = some (thIn pk
        (Fips205.adrsc (Fips205.adrs layer tree Fips205.TREE 0 (BitVec.ofNat 256 k) (leaf >>> k)))
        (order (bit leaf (k - 1)) ((H c[k - 1]!).take 16) (rd st.mem (0xa2e + 16 * (k - 1)) 16)))) ∧
      rd st'.mem 0x56 16 = (H c[9]!).take 16 := by
  intro st'
  let lb := Model.lb layer tree
  have hlb : lb &&& 0xffffffffffffffffffffffffff = 0 := by simp only [lb, Model.lb]; bv_decide
  have hlb2 : lb >>> 176 = 0 := by simp only [lb, Model.lb]; bv_decide
  -- the setup: nine tw stores, WOTS_PK's address, X
  let st1 := run H cd s st ((Model.authOps lb leaf).take 11)
  have m1 : st1.mem = wr (wr (wr (wr (wr (wr (wr (wr (wr (wr st.mem 0x376 (bytes (Model.tw lb))) 0x3fc
      (bytes (Model.tw lb))) 0x482 (bytes (Model.tw lb))) 0x508 (bytes (Model.tw lb))) 0x58e
      (bytes (Model.tw lb))) 0x614 (bytes (Model.tw lb))) 0x69a (bytes (Model.tw lb))) 0x720
      (bytes (Model.tw lb))) 0x7a6 (bytes (Model.tw lb))) 0xb6 (bytes (Model.wotsPkAdrs lb leaf)) := rfl
  have x1 : st1.X = leaf * Verifier.KA := rfl
  have c1 : st1.calls = st.calls := rfl
  -- what the walk reads after the setup
  have pre1 : ∀ k < 9, rd st1.mem (authHeights.getD k 0) 0x52 =
      (bytes pk).take 16 ++ List.replicate 30 (0 : Byte) ++ bytes (Model.tw lb) ++
        (bytes (BitVec.ofNat 256 (k + 1))).drop 28 := by
    intro k hk
    rw [show (0x52 : Nat) = 0x2e + 32 + 4 from rfl, rd_add, rd_add, m1]
    rw [← (hpre k hk).1, ← (hpre k hk).2]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [authHeights, List.getD_cons_zero, List.getD_cons_succ]
      simp (disch := first | omega | (simp only [bytes_length]; omega)) only [rd_wr_out, rd_wr_in]
      simp [List.take_of_length_le]
  have src1 : ∀ j < 9, rd st1.mem (0xa2e + 16 * j) 32 = rd st.mem (0xa2e + 16 * j) 32 := by
    intro j hj
    rw [m1]
    simp (disch := first | omega | (simp only [bytes_length]; omega)) only [rd_wr_out]
  have t1 : rd st1.mem 0x80 646 = rd st.mem 0x80 0x36 ++ bytes (Model.wotsPkAdrs lb leaf) ++ rd st.mem 0xd6 560 := by
    rw [show (646 : Nat) = 0x36 + 32 + 560 from rfl, rd_add, rd_add, m1]
    simp (disch := first | omega | (simp only [bytes_length]; omega)) only [rd_wr_out, rd_wr_in]
    simp [List.take_of_length_le]
  -- the walk
  have hin : ∀ l, authLevels.head? = some l → rd st1.mem l.B l.n = rd st1.mem 0x80 646 := by
    intro l h
    simp only [authLevels, List.range, List.range.loop, List.map, List.head?_cons, Option.some.injEq] at h
    rw [← h]; rfl
  obtain ⟨cW, lastW, _⟩ := walk H cd s hHL authLevels st1 _ auth_good hin
  let r := walkSpec H (fun a => rd st1.mem a 0x52) (fun a => (rd st1.mem a 32).take 16) authLevels
    (rd st1.mem 0x80 646) st1.X
  obtain ⟨len, h0, hs⟩ := walkSpec_calls H (fun a => rd st1.mem a 0x52) (fun a => (rd st1.mem a 32).take 16)
    authLevels (rd st1.mem 0x80 646) st1.X
  let stW := run H cd s st1 (walkOps authLevels)
  have last : rd stW.mem 0x778 118 = r.2 :=
    lastW { B := 0x6f2, n := 118, B' := 0x778, src := 0xa2e + 16 * 8, sh := false } rfl
  have runEq : st' = step H cd s stW (.hash 0x778 118 (.lit 0x56) 32) := by
    show run H cd s st (Model.authOps lb leaf) = _
    rw [auth_shape, run_append, run_append]; rfl
  -- the leaf's 9 bits, for X's index and order bits
  have hleaf : (leaf.setWidth 9).setWidth 256 = leaf := by bv_decide
  refine ⟨r.1 ++ [r.2], ?_, ?_, ?_, ?_, ?_⟩
  · rw [runEq]; simp only [step, last, stW]; rw [cW, c1]; simp [r, List.append_assoc]
  · rw [len]; simp [authLevels]
  · rw [h0, t1, hT]
    have hw : Model.wotsPkAdrs lb leaf >>> 176 = 0 := by
      simp only [lb, Model.wotsPkAdrs, Model.lb]; bv_decide
    have h10 := bytes_high_zero _ hw
    rw [← wotsPkWord layer tree leaf hl ht hf]
    have hsplit : bytes (Model.wotsPkAdrs lb leaf) =
        (bytes (Model.wotsPkAdrs lb leaf)).take 10 ++ (bytes (Model.wotsPkAdrs lb leaf)).drop 10 :=
      (List.take_append_drop _ _).symm
    rw [hsplit, h10]
    simp [thIn, List.append_assoc, lb]
  · intro k hk1 hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : j < authLevels.length := by simp [authLevels]; omega
    rw [hs j hj, authLevels_get j (by omega)]
    simp only [xAt_auth _ j (by omega), x1, Nat.add_sub_cancel]
    obtain ⟨top, ord⟩ := authX (leaf.setWidth 9) (j + 1) (by omega) (by omega)
    rw [hleaf] at top ord
    simp only [Nat.add_sub_cancel] at top ord
    have hh : BitVec.ofNat 256 (j + 1) < 16 := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega
    have := authBufInput pk lb ((leaf * Verifier.KA) >>> j) (BitVec.ofNat 256 (j + 1)) (leaf >>> (j + 1))
      hlb hlb2 hh top
    have hb : bit leaf j &&& 1 = bit leaf j := by simp only [bit]; bv_decide
    have hord := hOf_zero _ _ hb ord
    simp only [payload, order, thIn] at this ⊢
    have src16 : rd st1.mem (0xa2e + 16 * j) 16 = rd st.mem (0xa2e + 16 * j) 16 := by
      rw [← rd_take _ _ 32 16 (by omega), src1 j (by omega), rd_take _ _ _ _ (by omega)]
    rw [pre1 j (by omega), ← List.append_assoc, this, rd_take _ _ _ _ (by omega), src16]
    have hidx : leaf >>> (j + 1) < 0x200 := by
      rw [BitVec.lt_def, BitVec.toNat_ushiftRight]; rw [BitVec.lt_def] at hf
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hf
    rw [show lb = Model.lb layer tree from rfl, treeWord layer tree _ _ hl ht hh hidx]
    simp only [hord]
    rfl
  · rw [runEq]
    simp only [step, Addr.at, last]
    rw [rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp [hHL])]
    have : (r.1 ++ [r.2])[9]! = r.2 := by
      have hl1 : r.1.length = 9 := by
        have := len; simp only [r, List.length_append, List.length_singleton] at this ⊢
        simpa [authLevels] using this
      simp [hl1]
    rw [this]
    simp [List.take_take]

end AuthLayout
