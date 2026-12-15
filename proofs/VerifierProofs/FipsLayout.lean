import VerifierProofs.Layout
import VerifierProofs.Adrs
import VerifierProofs.Trees

/-!
# The FORS section in FIPS 205's terms

`Layout.fors` says what the FORS code hashes in terms of its buffers. Here
that is restated as FIPS 205 defines it (§11.2.1, Algorithm 17): every
call's input is PK.seed, 48 zero bytes, the 22 bytes of ADRSc of the
address the standard sets, then the message; with fresh memory below SIG,
as the verifier finds it.
-/
namespace FipsLayout
open Mem Layout

/-- ADRSc's 22 bytes, from the word the verifier keeps it in. -/
def adrsBytes (w : BitVec 256) : List Byte := (bytes w).drop 10

theorem bytes_or_index (w idx : BitVec 256) (hw : w &&& 0xffffffff = 0) (hi : idx < 0x100000000) :
    (bytes (w ||| idx)).drop 10 = ((bytes w).drop 10).take 18 ++ (bytes idx).drop 28 := by
  simp only [bytes, List.range, List.range.loop, List.map, List.drop, List.take, List.cons_append,
    List.nil_append, List.cons.injEq, and_true, Nat.reduceSub, Nat.reduceMul]
  bv_decide

theorem bytes_top (X : BitVec 256) : (bytes X).take 4 = (bytes (X >>> 224)).drop 28 := by
  simp only [bytes, List.range, List.range.loop, List.map, List.drop, List.take, List.cons.injEq,
    and_true, Nat.reduceSub, Nat.reduceMul]
  bv_decide

theorem bytes_high_zero (w : BitVec 256) (h : w >>> 176 = 0) : (bytes w).take 10 = List.replicate 10 (0 : Byte) := by
  simp only [bytes, List.range, List.range.loop, List.map, List.take, List.replicate, List.cons.injEq,
    and_true, Nat.reduceSub, Nat.reduceMul]
  bv_decide

/-- Buffer k of a FORS tree: A for the leaves (k = 0), then H_k. -/
def pbuf (k : Nat) : Nat := (0 :: heights).getD k 0

/-- The memory the prefills leave, from memory that is zero below SIG
(fresh: nothing writes there before, the verifier's header): each buffer's
prefix is the seed word, 22 zero bytes, and the first 28 bytes of its
address word, `fb` with its height k. -/
theorem prefix_mem (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st0 : St)
    (hz : ∀ a < 0x7fe, st0.mem a = 0) (pk md idxTree idxLeaf : BitVec 256) (k : Nat) (hk : k ≤ 12) :
    rd (run H cd s st0 (Model.forsOpsSeg0 pk md idxTree idxLeaf)).mem (pbuf k) 0x52 =
      bytes (Model.seedWord pk) ++ List.replicate 22 (0 : Byte) ++
        (bytes (Model.fb idxTree idxLeaf ||| (BitVec.ofNat 256 k <<< 32))).take 28 := by
  have zero : ∀ a, a + 22 ≤ 0x7fe → rd st0.mem a 22 = List.replicate 22 (0 : Byte) := by
    intro a ha
    apply List.ext_getElem
    · simp
    · intro j h1 _
      simp only [rd, List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hz _ (by simp at h1; omega)
  have split : ∀ m : Mem, ∀ B, rd m B 0x52 = rd m B 32 ++ rd m (B + 32) 22 ++ rd m (B + 0x36) 28 := by
    intro m B
    rw [show (0x52 : Nat) = 32 + 22 + 28 from rfl, rd_add, rd_add]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [pbuf, heights, List.getD_cons_zero, List.getD_cons_succ]
    rw [split]
    simp only [Model.forsOpsSeg0, run_cons, run_nil, step]
    simp (disch := first | omega | (simp only [bytes_length, rd_length]; omega)) only
      [rd_wr_out, rd_wr_in]
    rw [zero _ (by omega)]
    simp [Model.seedWord, Model.fb, List.take_of_length_le]
    try (first | rfl | bv_decide)

/-- X at level j of a walk: shifted once per level before it that shifts. -/
def xAt : List Lv → BitVec 256 → Nat → BitVec 256
  | [], X, _ => X
  | _ :: _, X, 0 => X
  | l :: L, X, j + 1 => xAt L (if l.sh then X >>> 1 else X) j

/-- A walk's calls, one by one: the first is its input, and call j + 1 is
level j's next buffer's prefix, then its payload over call j's hash. -/
theorem walkSpec_calls (H : List Byte → List Byte) (pre auth : Nat → List Byte) :
    ∀ (L : List Lv) (inp : List Byte) (X : BitVec 256),
      let c := (walkSpec H pre auth L inp X).1 ++ [(walkSpec H pre auth L inp X).2]
      c.length = L.length + 1 ∧ c[0]? = some inp ∧
        ∀ j (hj : j < L.length), c[j + 1]? =
          some (pre L[j].B' ++ payload (xAt L X j) ((H c[j]!).take 16) (auth L[j].src))
  | [], inp, X => by simp [walkSpec]
  | l :: L, inp, X => by
    obtain ⟨len, h0, hs⟩ := walkSpec_calls H pre auth L
      (pre l.B' ++ payload X ((H inp).take 16) (auth l.src)) (if l.sh then X >>> 1 else X)
    simp only [walkSpec] at len h0 hs ⊢
    refine ⟨by simp [len], by simp, ?_⟩
    intro j hj
    cases j with
    | zero => simp [xAt]; simpa using h0
    | succ j =>
      have := hs j (by simpa using hj)
      simp only [List.cons_append, List.getElem?_cons_succ, xAt, List.getElem_cons_succ] at this ⊢
      rw [this]
      congr 4

/-- FIPS 205's tweakable-hash input (§11.2.1, category 1): PK.seed, 48 zero
bytes, ADRSc, then the message. -/
def thIn (pk : BitVec 256) (a : BitVec 256) (msg : List Byte) : List Byte :=
  (bytes pk).take 16 ++ List.replicate 48 (0 : Byte) ++ (bytes a).drop 10 ++ msg

/-- A buffer's prefix as the prefills leave it, then the index X's top 4
bytes hold, is PK.seed, 48 zeros and ADRSc of its address word with that
index. -/
theorem bufInput (pk fbk X idx : BitVec 256) (hf : fbk >>> 176 = 0) (hlow : fbk &&& 0xffffffff = 0)
    (hidx : X >>> 224 = idx) :
    bytes (Model.seedWord pk) ++ List.replicate 22 (0 : Byte) ++ (bytes fbk).take 28 ++ (bytes X).take 4 =
      (bytes pk).take 16 ++ List.replicate 48 (0 : Byte) ++ (bytes (fbk ||| idx)).drop 10 := by
  subst hidx
  simp only [Model.seedWord, bytes, List.range, List.range.loop, List.map, List.take, List.drop,
    List.replicate, List.cons_append, List.nil_append, List.cons.injEq, and_true, Nat.reduceSub,
    Nat.reduceMul]
  bv_decide

theorem xAt_tree (sig : Nat) (X : BitVec 256) : ∀ j < 12, xAt (treeLevels sig) X j = X >>> j := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [xAt, treeLevels, List.range, List.range.loop, List.map, bne_iff_ne, ne_eq,
      Nat.reduceEqDiff, not_false_eq_true, ↓reduceIte]
    try bv_decide

theorem treeLevels_get (sig j : Nat) (hj : j < 12) :
    (treeLevels sig)[j]'(by simp [treeLevels]; exact hj) =
      { B := (0 :: heights).getD j 0, n := if j = 0 then 102 else 118, B' := heights.getD j 0,
        src := sig + 16 * (j + 1), sh := j != 11 } := by
  simp [treeLevels]

/-- Bit j of x, FIPS 205's ⌊x / 2^j⌋ mod 2. -/
def bit (x : BitVec 256) (j : Nat) : BitVec 256 := (x >>> j) &&& 1

/-- Algorithm 17's node order: the node on the left when its bit is 0. -/
def order (b : BitVec 256) (node auth : List Byte) : List Byte :=
  if b = 0 then node ++ auth else auth ++ node

/-- The walk's X at height k is the leaf index x's multiple shifted k:
its top 32 bits are x >>> k, and its bit 4 is bit k − 1 of x. -/
theorem levelX (x16 : BitVec 16) (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 12) :
    ((x16.setWidth 256 * Verifier.K) >>> k) >>> 224 = x16.setWidth 256 >>> k ∧
      ((x16.setWidth 256 * Verifier.K) >>> k) &&& 16 = (bit (x16.setWidth 256) (k - 1)) <<< 4 := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11 ∨ k = 12 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [bit, Verifier.K]; bv_decide

theorem leafX (x16 : BitVec 16) : (x16.setWidth 256 * Verifier.K) >>> 224 = x16.setWidth 256 := by
  simp only [Verifier.K]; bv_decide

theorem hOf_zero (X b : BitVec 256) (hb : b &&& 1 = b) (h : X &&& (16 : BitVec 256) = b <<< 4) :
    (hOf X = 0) ↔ b = 0 := by
  unfold hOf
  rw [h]
  constructor
  · intro h0
    have : b <<< 4 = 0 := by
      apply BitVec.eq_of_toNat_eq; simpa using h0
    bv_decide
  · intro h0; subst h0; simp

/-- **A FORS tree in FIPS 205's terms** (Algorithm 17, lines 2-14). With
memory zero below SIG, tree i's 13 calls are: F over PK.seed, 48 zeros,
ADRSc of FORS_TREE at height 0 and tree index x, and its secret value;
then at each height k, H over PK.seed, 48 zeros, ADRSc of FORS_TREE at
height k and tree index x >>> k, and the node below and the authentication
node in the order bit k − 1 of x gives; x is i shifted up 12 over the
index md gives tree i, and fb its key pair's address (Adrs.lean: these
words are FIPS 205's ADRSc). -/
theorem fors_tree_fips (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st0 : St)
    (hz : ∀ a < 0x7fe, st0.mem a = 0) (pk md idxTree idxLeaf : BitVec 256)
    (ht : idxTree < 0x40000000000000) (hl : idxLeaf < 0x200) (i : Nat) (hi : i < 14) :
    let memP := (run H cd s st0 (Model.forsOpsSeg0 pk md idxTree idxLeaf)).mem
    let x := (BitVec.ofNat 256 i <<< 12) ||| Verifier.forsIndexCode md i
    let fb := Model.fb idxTree idxLeaf
    let c := treeCalls H cd memP s md i
    c.length = 13 ∧
      c[0]? = some (thIn pk (fb ||| x) (rd cd (s + 16 + 208 * i) 16)) ∧
      ∀ k, 1 ≤ k → k ≤ 12 → c[k]? = some (thIn pk (fb ||| ((BitVec.ofNat 256 k <<< 32) ||| (x >>> k)))
        (order (bit x (k - 1)) ((H c[k - 1]!).take 16) (rd cd (s + 16 + 208 * i + 16 * k) 16))) := by
  intro memP x fb c
  obtain ⟨len, h0, hs⟩ := walkSpec_calls H (fun a => rd memP a 0x52)
    (fun a => rd cd (s + 16 + 208 * i + (a - sigAt i)) 16) (treeLevels (sigAt i))
    (rd memP 0 0x52 ++ (bytes (Model.forsX i md)).take 4 ++ rd cd (s + 16 + 208 * i) 16)
    (Model.forsX i md >>> 1)
  have hc : c = (walkSpec H (fun a => rd memP a 0x52)
      (fun a => rd cd (s + 16 + 208 * i + (a - sigAt i)) 16) (treeLevels (sigAt i))
      (rd memP 0 0x52 ++ (bytes (Model.forsX i md)).take 4 ++ rd cd (s + 16 + 208 * i) 16)
      (Model.forsX i md >>> 1)).1 ++ [(walkSpec H (fun a => rd memP a 0x52)
      (fun a => rd cd (s + 16 + 208 * i + (a - sigAt i)) 16) (treeLevels (sigAt i))
      (rd memP 0 0x52 ++ (bytes (Model.forsX i md)).take 4 ++ rd cd (s + 16 + 208 * i) 16)
      (Model.forsX i md >>> 1)).2] := rfl
  rw [hc]
  -- the multiplier is x times K, x under 2^16
  have hX : Model.forsX i md = x * Verifier.K := by
    have := congrArg (fun L => L[i]?) (Verifier.forsX_shape md)
    simpa [List.getElem?_map, List.getElem?_range, hi] using this
  have hx16 : (x.setWidth 16).setWidth 256 = x := by
    have hi' : BitVec.ofNat 256 i < 14 := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega
    simp only [x, Verifier.forsIndexCode]
    bv_decide
  have hfb : ∀ k : Nat, k ≤ 12 → (fb ||| (BitVec.ofNat 256 k <<< 32)) >>> 176 = 0 ∧
      (fb ||| (BitVec.ofNat 256 k <<< 32)) &&& 0xffffffff = 0 := by
    intro k hk
    have hk' : BitVec.ofNat 256 k < 16 := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega
    simp only [fb, Model.fb]
    bv_decide
  refine ⟨by rw [len]; simp [treeLevels], ?_, ?_⟩
  · -- the leaf
    have hp : rd memP 0 0x52 = _ := prefix_mem H cd s st0 hz pk md idxTree idxLeaf 0 (by omega)
    rw [h0, hp]
    obtain ⟨hf, hlow⟩ := hfb 0 (by omega)
    have hidx : Model.forsX i md >>> 224 = x := by rw [hX, ← hx16, leafX]
    have := bufInput pk _ (Model.forsX i md) x hf hlow hidx
    simp only [thIn, fb] at this ⊢
    rw [this]
    simp [List.append_assoc]
  · intro k hk1 hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : j < (treeLevels (sigAt i)).length := by simp [treeLevels]; omega
    rw [hs j hj, treeLevels_get _ j (by omega)]
    simp only [xAt_tree _ _ j (by omega)]
    have hXk : Model.forsX i md >>> 1 >>> j = (x * Verifier.K) >>> (j + 1) := by
      rw [hX, ← BitVec.shiftRight_add, Nat.add_comm]
    obtain ⟨top, ord⟩ := levelX (x.setWidth 16) (j + 1) (by omega) (by omega)
    rw [hx16] at top ord
    rw [← hXk] at top ord
    have hpre : rd memP (heights.getD j 0) 0x52 = _ := prefix_mem H cd s st0 hz pk md idxTree idxLeaf (j + 1) (by omega)
    obtain ⟨hf, hlow⟩ := hfb (j + 1) (by omega)
    have := bufInput pk _ (Model.forsX i md >>> 1 >>> j) (x >>> (j + 1)) hf hlow top
    have hb : bit x j &&& 1 = bit x j := by simp only [bit]; bv_decide
    have hord := hOf_zero _ _ hb ord
    simp only [payload, order, thIn, Nat.add_sub_cancel] at this ⊢
    simp only [fb] at this
    rw [hpre, ← List.append_assoc, this]
    have ha : s + 16 + 208 * i + (sigAt i + 16 * (j + 1) - sigAt i) = s + 16 + 208 * i + 16 * (j + 1) := by
      omega
    simp only [hord, fb, BitVec.or_assoc, ha]

/-- The address words are FIPS 205's ADRSc (Adrs.lean), for the ranges
the verifier's values have: FORS_TREE at height h with tree index idx. -/
theorem forsTreeWord (idxTree idxLeaf h idx : BitVec 256) (ht : idxTree < 0x40000000000000)
    (hl : idxLeaf < 0x200) (hh : h < 16) (hi : idx < 0x10000) :
    Model.fb idxTree idxLeaf ||| ((h <<< 32) ||| idx) =
      Fips205.adrsc (Fips205.adrs 0 idxTree Fips205.FORS_TREE idxLeaf h idx) := by
  have := (Verifier.fors_tree_adrsc (idxTree.setWidth 54) (idxLeaf.setWidth 9) (h.setWidth 4)
    (idx.setWidth 16)).1
  have e1 : (idxTree.setWidth 54).setWidth 256 = idxTree := by bv_decide
  have e2 : (idxLeaf.setWidth 9).setWidth 256 = idxLeaf := by bv_decide
  have e3 : (h.setWidth 4).setWidth 256 = h := by bv_decide
  have e4 : (idx.setWidth 16).setWidth 256 = idx := by bv_decide
  simpa only [e1, e2, e3, e4] using this

/-- FORS_ROOTS, likewise. -/
theorem forsRootsWord (idxTree idxLeaf : BitVec 256) (ht : idxTree < 0x40000000000000)
    (hl : idxLeaf < 0x200) :
    Model.forsRootsAdrs idxTree idxLeaf =
      Fips205.adrsc (Fips205.adrs 0 idxTree Fips205.FORS_ROOTS idxLeaf 0 0) := by
  have := (Verifier.fors_roots_adrsc (idxTree.setWidth 54) (idxLeaf.setWidth 9)).1
  have e1 : (idxTree.setWidth 54).setWidth 256 = idxTree := by bv_decide
  have e2 : (idxLeaf.setWidth 9).setWidth 256 = idxLeaf := by bv_decide
  simpa only [e1, e2] using this

/-- Tree i's leaf index: i · 2^12 plus the index md gives it. -/
theorem leafIndex (md : BitVec 256) (i : Nat) (hi : i < 14) :
    (BitVec.ofNat 256 i <<< 12) ||| Verifier.forsIndexCode md i =
      BitVec.ofNat 256 i * 4096 + Verifier.forsIndexCode md i := by
  have hi' : BitVec.ofNat 256 i < 14 := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega
  simp only [Verifier.forsIndexCode]
  bv_decide

/-- T_k's input in FIPS 205's terms: PK.seed, 48 zeros, ADRSc of
FORS_ROOTS, and the 14 roots (Algorithm 17, lines 18-21). -/
theorem tk_input (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st0 : St)
    (hz : ∀ a < 0x7fe, st0.mem a = 0) (pk md idxTree idxLeaf : BitVec 256)
    (ht : idxTree < 0x40000000000000) (hl : idxLeaf < 0x200) (roots : List Byte) :
    let memP := (run H cd s st0 (Model.forsOpsSeg0 pk md idxTree idxLeaf)).mem
    rd memP 0x80 0x36 ++ bytes (Model.forsRootsAdrs idxTree idxLeaf) ++ roots =
      thIn pk (Model.forsRootsAdrs idxTree idxLeaf) roots := by
  intro memP
  have zero : rd st0.mem 0xa0 22 = List.replicate 22 (0 : Byte) := by
    apply List.ext_getElem
    · simp
    · intro j h1 _
      simp only [rd, List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hz _ (by simp at h1; omega)
  have hp : rd memP 0x80 0x36 = bytes (Model.seedWord pk) ++ List.replicate 22 (0 : Byte) := by
    rw [show (0x36 : Nat) = 32 + 22 from rfl, rd_add]
    simp only [memP, Model.forsOpsSeg0, run_cons, run_nil, step]
    simp (disch := first | omega | (simp only [bytes_length, rd_length]; omega)) only
      [rd_wr_out, rd_wr_in]
    rw [zero]
    simp [Model.seedWord, List.take_of_length_le]
  have hf : Model.forsRootsAdrs idxTree idxLeaf >>> 176 = 0 := by
    simp only [Model.forsRootsAdrs]; bv_decide
  have h10 := bytes_high_zero _ hf
  rw [hp]
  have hsplit : bytes (Model.forsRootsAdrs idxTree idxLeaf) =
      (bytes (Model.forsRootsAdrs idxTree idxLeaf)).take 10 ++ (bytes (Model.forsRootsAdrs idxTree idxLeaf)).drop 10 :=
    (List.take_append_drop _ _).symm
  have hseed : bytes (Model.seedWord pk) = (bytes pk).take 16 ++ List.replicate 16 (0 : Byte) := by
    simp only [Model.seedWord, bytes, List.range, List.range.loop, List.map, List.take, List.replicate,
      List.cons_append, List.nil_append, List.cons.injEq, and_true, Nat.reduceSub, Nat.reduceMul]
    bv_decide
  rw [hsplit, h10, hseed]
  simp [thIn, List.append_assoc]

/-- **The FORS section, in FIPS 205's terms** (Algorithm 17, with the SHA2
tweakable hashes of §11.2.1). Run from memory zero below SIG, with any hash
function H, the verifier's generated FORS code makes 14 · 13 calls and then
T_k's: for tree i, with x = i · 2^12 + its index from md, F over PK.seed,
48 zeros, ADRSc(FORS_TREE, idx_tree, idx_leaf, 0, x) and its secret value;
then at each height k = 1..12, H over PK.seed, 48 zeros, ADRSc(FORS_TREE,
idx_tree, idx_leaf, k, x >>> k) and the node below and its authentication
node, in the order bit k − 1 of x gives; the node below being the first 16
bytes of the call before's hash, the secret value and authentication nodes
the signature's bytes; and last, H over PK.seed, 48 zeros,
ADRSc(FORS_ROOTS, idx_tree, idx_leaf) and the 14 roots, each the first 16
bytes of its tree's last hash. -/
theorem fors_fips (H : List Byte → List Byte) (cd : Mem) (s : Nat) (hHL : ∀ x, (H x).length = 32)
    (st0 : St) (hz : ∀ a < 0x7fe, st0.mem a = 0) (pk md idxTree idxLeaf : BitVec 256)
    (ht : idxTree < 0x40000000000000) (hl : idxLeaf < 0x200) :
    let memP := (run H cd s st0 (Model.forsOpsSeg0 pk md idxTree idxLeaf)).mem
    (run H cd s st0 (Model.forsOps pk md idxTree idxLeaf)).calls =
        st0.calls ++ (List.range 14).flatMap (treeCalls H cd memP s md) ++
          [thIn pk (Fips205.adrsc (Fips205.adrs 0 idxTree Fips205.FORS_ROOTS idxLeaf 0 0))
            ((List.range 14).flatMap (rootOf H cd memP s md))] ∧
      ∀ i < 14,
        let x := BitVec.ofNat 256 i * 4096 + Verifier.forsIndexCode md i
        let c := treeCalls H cd memP s md i
        c.length = 13 ∧
          c[0]? = some (thIn pk (Fips205.adrsc (Fips205.adrs 0 idxTree Fips205.FORS_TREE idxLeaf 0 x))
            (rd cd (s + 16 + 208 * i) 16)) ∧
          (∀ k, 1 ≤ k → k ≤ 12 → c[k]? = some (thIn pk
            (Fips205.adrsc (Fips205.adrs 0 idxTree Fips205.FORS_TREE idxLeaf (BitVec.ofNat 256 k) (x >>> k)))
            (order (bit x (k - 1)) ((H c[k - 1]!).take 16) (rd cd (s + 16 + 208 * i + 16 * k) 16)))) ∧
          rootOf H cd memP s md i = (H c[12]!).take 16 := by
  intro memP
  refine ⟨?_, ?_⟩
  · rw [fors H cd s hHL st0 pk md idxTree idxLeaf, tk_input H cd s st0 hz pk md idxTree idxLeaf ht hl,
      forsRootsWord idxTree idxLeaf ht hl]
  · intro i hi x c
    obtain ⟨len, c0, ck⟩ := fors_tree_fips H cd s st0 hz pk md idxTree idxLeaf ht hl i hi
    have hx : (BitVec.ofNat 256 i <<< 12) ||| Verifier.forsIndexCode md i = x := leafIndex md i hi
    have hx16 : x < 0x10000 := by
      have hi' : BitVec.ofNat 256 i < 14 := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega
      simp only [x, Verifier.forsIndexCode]; bv_decide
    rw [hx] at c0 ck
    refine ⟨len, ?_, ?_, ?_⟩
    · rw [c0, ← forsTreeWord idxTree idxLeaf 0 x ht hl (by decide) hx16]
      simp
    · intro k hk1 hk
      rw [ck k hk1 hk, ← forsTreeWord idxTree idxLeaf (BitVec.ofNat 256 k) (x >>> k) ht hl
        (by rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega) ?_]
      rw [BitVec.lt_def, BitVec.toNat_ushiftRight]
      rw [BitVec.lt_def] at hx16
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx16
    · -- the last call is the walk's last level's input, whose hash's first 16 bytes are the root
      simp only [c, treeCalls, rootOf]
      have : (treeSpec H cd memP s md i).1.length = 12 := by
        simp only [treeCalls] at len; simp at len; exact len
      simp [this]

end FipsLayout
