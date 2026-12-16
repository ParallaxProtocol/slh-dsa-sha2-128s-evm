import VerifierProofs.ChainLayout
import VerifierProofs.HmsgLayout
import VerifierProofs.Digest
import VerifierProofs.Spec

/-!
# The whole of slhVerify, in FIPS 205's terms

`slhVerify_fips`: the verifier's slhVerify, generated whole from the Yul
(`Model.slhVerifyProg`: yul2lean.py tiles the function with the memory
sections model.txt names, the words between them and the hypertree loop),
returns 1 exactly when FIPS 205's slh_verify_internal (Spec.lean, written
from the standard) accepts, for any hash function.

It composes the section theorems: each section's call list is turned into
the standard's recursion (`climb_eq`, `chain_eq`; `fors_spec`,
`layer_spec`), and each section is shown to leave the next what it
assumes, with a frame check evaluated on the generated operations
(`missAll`: which windows no operation writes): W's padding, the height
buffers' prefixes and T's prefix from the FORS prefill (`fors_after`), the
same kept by every layer (`layer_keep`), memory below SIG untouched by
H_msg. The loop is ht_verify's, layer by layer (`loop_spec`).
-/
namespace Compose

set_option maxRecDepth 100000
open Mem Layout FipsLayout

/-! ## Frames: where a run of operations doesn't write -/

/-- Operation o writes nothing in the n bytes at a (for any X: an address
N − h or N + h is taken as anywhere from N − 16 to N + 16). A bytecode
block may write anywhere. -/
def Op.misses (o : Op) (a n : Nat) : Bool :=
  match o with
  | .storeX b => a + n ≤ b || b + 32 ≤ a
  | .copy (.lit b) _ => a + n ≤ b || b + 32 ≤ a
  | .copy (.subH b) _ => a + n ≤ b - 16 || b + 32 ≤ a
  | .copy (.addH b) _ => a + n ≤ b || b + 48 ≤ a
  | .store b _ => a + n ≤ b || b + 32 ≤ a
  | .cdcopy d _ len => a + n ≤ d || d + len ≤ a
  | .cdcopyAt d _ len => a + n ≤ d || d + len ≤ a
  | .setX _ => true
  | .shr1 => true
  | .hash _ _ (.lit b) k => a + n ≤ b || b + k ≤ a
  | .hash _ _ (.subH b) k => a + n ≤ b - 16 || b + k ≤ a
  | .hash _ _ (.addH b) k => a + n ≤ b || b + 16 + k ≤ a
  | .store8 b _ => a + n ≤ b || b + 1 ≤ a
  | .code _ _ => false

/-- Every operation misses every window of R. -/
def missAll (ops : List Op) (R : List (Nat × Nat)) : Bool := R.all fun r => ops.all fun o => Op.misses o r.1 r.2

theorem step_frame (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (o : Op) (a n : Nat)
    (h : Op.misses o a n = true) : rd (step H cd s st o).mem a n = rd st.mem a n := by
  have hh := hOf_cases st.X
  cases o with
  | storeX b => simp only [Op.misses, Bool.or_eq_true, decide_eq_true_eq] at h; simp only [step]
                rw [rd_wr_out _ _ _ _ _ (by simp; omega)]
  | copy d src =>
    cases d <;> simp only [Op.misses, Bool.or_eq_true, decide_eq_true_eq] at h <;> simp only [step, Addr.at] <;>
      rw [rd_wr_out _ _ _ _ _ (by simp; rcases hh with e | e <;> (try rw [e]) <;> omega)]
  | store b v => simp only [Op.misses, Bool.or_eq_true, decide_eq_true_eq] at h; simp only [step]
                 rw [rd_wr_out _ _ _ _ _ (by simp; omega)]
  | cdcopy d off len => simp only [Op.misses, Bool.or_eq_true, decide_eq_true_eq] at h; simp only [step]
                        rw [rd_wr_out _ _ _ _ _ (by simp; omega)]
  | cdcopyAt d src len => simp only [Op.misses, Bool.or_eq_true, decide_eq_true_eq] at h; simp only [step]
                          rw [rd_wr_out _ _ _ _ _ (by simp; omega)]
  | setX v => rfl
  | shr1 => rfl
  | hash i m o k =>
    cases o <;> simp only [Op.misses, Bool.or_eq_true, decide_eq_true_eq] at h <;> simp only [step, Addr.at] <;>
      rw [rd_wr_out _ _ _ _ _ (by
        have : ((H (rd st.mem i m)).take k).length ≤ k := List.length_take_le _ _
        rcases hh with e | e <;> (try rw [e]) <;> omega)]
  | store8 b v => simp only [Op.misses, Bool.or_eq_true, decide_eq_true_eq] at h; simp only [step]
                  rw [rd_wr_out _ _ _ _ _ (by simp; omega)]
  | code bs v => simp [Op.misses] at h

theorem run_frame (H : List Byte → List Byte) (cd : Mem) (s : Nat) :
    ∀ (ops : List Op) (st : St) (a n : Nat), ops.all (fun o => Op.misses o a n) = true →
      rd (run H cd s st ops).mem a n = rd st.mem a n := by
  intro ops
  induction ops with
  | nil => intro st a n _; rfl
  | cons o ops ih =>
    intro st a n h
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [run_cons, ih _ a n h.2, step_frame H cd s st o a n h.1]

theorem missAll_frame (H : List Byte → List Byte) (cd : Mem) (s : Nat) (ops : List Op) (st : St)
    (R : List (Nat × Nat)) (h : missAll ops R = true) :
    ∀ r ∈ R, rd (run H cd s st ops).mem r.1 r.2 = rd st.mem r.1 r.2 := by
  intro r hr
  simp only [missAll, List.all_eq_true] at h
  exact run_frame H cd s ops st r.1 r.2 (by simpa using h r hr)

-- speed test

theorem missAll_append (a b : List Op) (R : List (Nat × Nat)) :
    missAll (a ++ b) R = true ↔ missAll a R = true ∧ missAll b R = true := by
  simp only [missAll, List.all_eq_true, List.mem_append]
  constructor
  · intro h; exact ⟨fun r hr o ho => h r hr o (Or.inl ho), fun r hr o ho => h r hr o (Or.inr ho)⟩
  · intro h r hr o ho; rcases ho with ho | ho
    · exact h.1 r hr o ho
    · exact h.2 r hr o ho


/-! ## The section theorems' calls, as FIPS 205's recursions -/

theorem th_eq (H : List Byte → List Byte) (pk A : BitVec 256) (M : List Byte) :
    Spec.th H ((bytes pk).take 16) A M = (H (thIn pk (Fips205.adrsc A) M)).take 16 := rfl

theorem half_even (t : BitVec 256) (_h : t % (2 : BitVec 256) = 0) : t / (2 : BitVec 256) = t >>> 1 := by bv_decide
theorem half_odd (t : BitVec 256) (h : ¬ t % (2 : BitVec 256) = 0) : (t - (1 : BitVec 256)) / (2 : BitVec 256) = t >>> 1 := by bv_decide
theorem bit_zero (x : BitVec 256) (k : Nat) : bit x k = 0 ↔ (x >>> k) % (2 : BitVec 256) = 0 := by
  simp only [bit]; generalize x >>> k = y; bv_decide

/-- A climb whose levels' inputs are a list of calls, as the FORS and
authentication-path theorems give them, is FIPS 205's climb: its node is
the last call's hash. `x` is the tree index the code shifts, whose bits
agree with idx's for the K levels. -/
theorem climb_eq (H : List Byte → List Byte) (pk : BitVec 256) (mk : Nat → BitVec 256 → BitVec 256)
    (idx x : BitVec 256) (auth : Nat → List Byte) (K : Nat) (c : List (List Byte))
    (hbits : ∀ k < K, ((x >>> k) % (2 : BitVec 256) = 0 ↔ (idx >>> k) % (2 : BitVec 256) = 0))
    (hc : ∀ k, 1 ≤ k → k ≤ K → c[k]? = some (thIn pk (Fips205.adrsc (mk k (x >>> k)))
      (order (bit x (k - 1)) ((H c[k - 1]!).take 16) (auth (k - 1))))) :
    Spec.climb H ((bytes pk).take 16) mk idx auth K 0 ((H c[0]!).take 16) x = (H c[K]!).take 16 := by
  have key : ∀ j, j ≤ K → Spec.climb H ((bytes pk).take 16) mk idx auth K 0 ((H c[0]!).take 16) x =
      Spec.climb H ((bytes pk).take 16) mk idx auth (K - j) j ((H c[j]!).take 16) (x >>> j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [ih (by omega), show K - j = (K - (j + 1)) + 1 by omega]
      have hcj := hc (j + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hcj
      have hget : c[j + 1]! = thIn pk (Fips205.adrsc (mk (j + 1) (x >>> (j + 1))))
          (order (bit x j) ((H c[j]!).take 16) (auth j)) := by
        rw [List.getElem!_eq_getElem?_getD, hcj]; rfl
      have hb := hbits j (by omega)
      have hsh : x >>> (j + 1) = (x >>> j) >>> 1 := by
        rw [BitVec.shiftRight_add]
      simp only [Spec.climb]
      by_cases he : (idx >>> j) % (2 : BitVec 256) = 0
      · have hx : (x >>> j) % (2 : BitVec 256) = 0 := hb.mpr he
        rw [if_pos he]
        simp only [half_even _ hx, ← hsh]
        rw [hget, th_eq]
        simp only [order, (bit_zero x j).mpr hx, ↓reduceIte]
      · have hx : ¬ (x >>> j) % (2 : BitVec 256) = 0 := fun h => he (hb.mp h)
        rw [if_neg he]
        simp only [half_odd _ hx, ← hsh]
        rw [hget, th_eq]
        have : ¬ bit x j = 0 := fun h => hx ((bit_zero x j).mp h)
        simp only [order, this, ↓reduceIte]
  rw [key K (Nat.le_refl _), Nat.sub_self]
  rfl

/-- `chainFips` is FIPS 205's chain. -/
theorem chain_eq (H : List Byte → List Byte) (pk : BitVec 256) (adrsAt : Nat → BitVec 256) :
    ∀ s X i, (ChainLayout.chainFips H pk (fun j => Fips205.adrsc (adrsAt j)) X i s).2 =
      Spec.chain H ((bytes pk).take 16) adrsAt X i s := by
  intro s
  induction s with
  | zero => intro X i; rfl
  | succ s ih => intro X i; simp only [ChainLayout.chainFips, Spec.chain]; rw [ih]; rfl

theorem flatMap_congr {α β : Type} (l : List α) (f g : α → List β) (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem slice_rd (m : Mem) (a n o k : Nat) (h : o + k ≤ n) : Spec.slice (rd m a n) o k = rd m (a + o) k :=
  (ChainLayout.rd_window m a n o k h).symm

/-- **A hypertree layer is FIPS 205's xmss_pkFromSig**: the generated chain
section and authentication path leave at 0x56 Algorithm 11's node for the
layer's XMSS signature (704 bytes at sp in calldata) and message M, the 16
bytes the digits are taken from. -/
theorem layer_spec (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem) (s : Nat)
    (st : St) (pk layer tree leaf : BitVec 256) (hl : layer < 8) (ht : tree < 0x40000000000000)
    (hf : leaf < 0x200) (sp : BitVec 256) (x : BitVec 128) (hr : st.rds = 32)
    (hseed : rd st.mem 1 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte))
    (hpre : ∀ k < 9, rd st.mem (AuthLayout.authHeights.getD k 0) 0x2e =
        (bytes pk).take 16 ++ List.replicate 30 (0 : Byte) ∧
      rd st.mem (AuthLayout.authHeights.getD k 0 + 0x4e) 4 = (bytes (BitVec.ofNat 256 (k + 1))).drop 28)
    (hT : rd st.mem 0x80 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte))
    (M : List Byte) (hM : x.setWidth 256 = Bytecode.ofBytes (List.replicate 16 (0 : Byte) ++ M)) :
    let st' := run H cd s st (Model.chainOps sp (Model.lb layer tree) leaf (Model.wotsDigits (x.setWidth 256)) ++
      Model.authOps (Model.lb layer tree) leaf)
    rd st'.mem 0x56 16 = Spec.xmssPk H leaf (rd cd sp.toNat 704) M ((bytes pk).take 16) layer tree ∧
      st'.ok = st.ok ∧ st'.rds = 32 := by
  intro st'
  obtain ⟨c, _, _, h0, hk, hnode, hok, hrds⟩ :=
    ChainLayout.layer_fips H hHL cd s st pk layer tree leaf hl ht hf sp x hr hseed hpre hT
  refine ⟨?_, hok, hrds⟩
  rw [hnode]
  -- the WOTS+ public key
  have hw : (H c[0]!).take 16 =
      Spec.wotsPk H (Spec.slice (rd cd sp.toNat 704) 0 560) M ((bytes pk).take 16) layer tree leaf := by
    rw [List.getElem!_eq_getElem?_getD, h0]
    simp only [Option.getD_some, Spec.wotsPk]
    rw [← hM, th_eq]
    congr 3
    apply flatMap_congr
    intro i hi
    rw [List.mem_range] at hi
    simp only [ChainLayout.wchain]
    rw [slice_rd _ _ _ _ _ (by omega), slice_rd _ _ _ _ _ (by omega), Nat.add_zero]
    exact chain_eq H pk (fun j => Fips205.adrs layer tree Fips205.WOTS_HASH leaf (BitVec.ofNat 256 i)
      (BitVec.ofNat 256 j)) _ _ _
  simp only [Spec.xmssPk]
  rw [← hw]
  symm
  refine (climb_eq H pk (fun h ti => Fips205.adrs layer tree Fips205.TREE 0 (BitVec.ofNat 256 h) ti) leaf leaf
    (fun k => Spec.slice (rd cd sp.toNat 704) (560 + 16 * k) 16) 9 c (fun _ _ => Iff.rfl) ?_)
  intro k h1 h9
  rw [hk k h1 h9, slice_rd _ _ _ _ _ (by omega), Nat.add_assoc]

/-- A run that ends with a hash into `o`: what it leaves at `o` is the
hash of its last call's input. -/
theorem last_hash (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem) (s : Nat) (st : St)
    (P : List Op) (i n o : Nat) (x : List Byte) (A : List (List Byte))
    (hc : (run H cd s st (P ++ [.hash i n (.lit o) 32])).calls = A ++ [x]) :
    rd (run H cd s st (P ++ [.hash i n (.lit o) 32])).mem o 16 = (H x).take 16 ∧
      (run H cd s st (P ++ [.hash i n (.lit o) 32])).rds = 32 := by
  rw [run_append] at hc ⊢
  simp only [run_cons, run_nil, step, Addr.at] at hc ⊢
  have hx : rd (run H cd s st P).mem i n = x := by
    have := congrArg List.getLast? hc
    simpa using this
  rw [hx, rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp [hHL])]
  simp [List.take_take]

theorem forsOps_last (pk md idxTree idxLeaf : BitVec 256) :
    ∃ P, Model.forsOps pk md idxTree idxLeaf = P ++ [.hash 0x80 310 (.lit 0x56) 32] := by
  refine ⟨Model.forsOpsSeg0 pk md idxTree idxLeaf ++ Model.forsOpsBlock0 pk md idxTree idxLeaf ++
    Model.forsOpsBlock1 pk md idxTree idxLeaf ++ Model.forsOpsBlock2 pk md idxTree idxLeaf ++
    Model.forsOpsBlock3 pk md idxTree idxLeaf ++ Model.forsOpsSeg1 pk md idxTree idxLeaf ++
    Model.forsOpsBlock4 pk md idxTree idxLeaf ++ Model.forsOpsBlock5 pk md idxTree idxLeaf ++
    Model.forsOpsBlock6 pk md idxTree idxLeaf ++ Model.forsOpsBlock7 pk md idxTree idxLeaf ++
    Model.forsOpsSeg2 pk md idxTree idxLeaf ++ Model.forsOpsBlock8 pk md idxTree idxLeaf ++
    Model.forsOpsBlock9 pk md idxTree idxLeaf ++ Model.forsOpsBlock10 pk md idxTree idxLeaf ++
    Model.forsOpsSeg3 pk md idxTree idxLeaf ++ Model.forsOpsBlock11 pk md idxTree idxLeaf ++
    Model.forsOpsBlock12 pk md idxTree idxLeaf ++ Model.forsOpsBlock13 pk md idxTree idxLeaf ++
    [.store 0xb6 (((idxTree <<< 104) ||| ((4 : BitVec 256) <<< 96)) ||| (idxLeaf <<< 64))], ?_⟩
  simp only [Model.forsOps, List.append_assoc]
  rfl

/-- Tree i's index from md is base_2b(md, 12, 14)[i]. -/
theorem index_eq (dg : BitVec 256) (i : Nat) (hi : i < 14) :
    Verifier.forsIndexCode (Model.md dg) i = (Fips205.base2b (Fips205.byte dg) 12 14).getD i 0 := by
  rw [← Verifier.fors_indices_correct, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi]
  rfl

theorem fors_bits (iv ind : BitVec 256) (hi : iv < 14) (hind : ind < 4096) (k : Nat) (hk : k < 12) :
    ((iv * 4096 + ind) >>> k) % (2 : BitVec 256) = 0 ↔ (ind >>> k) % (2 : BitVec 256) = 0 := by
  have e : iv * (4096 : BitVec 256) + ind = (iv <<< 12) ||| ind := by bv_decide
  rw [e, ← bit_zero, ← bit_zero]
  simp only [bit]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    bv_decide

/-- **The FORS section is FIPS 205's fors_pkFromSig**: run from memory zero
below SIG, the generated FORS code leaves at 0x56 Algorithm 17's public key
for SIG_FORS (2,912 bytes at s + 16 in calldata) and the digest dg's md. -/
theorem fors_spec (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem) (s : Nat)
    (st0 : St) (hz : ∀ a < 0x7fe, st0.mem a = 0) (pk dg idxTree idxLeaf : BitVec 256)
    (ht : idxTree < 0x40000000000000) (hl : idxLeaf < 0x200) :
    let st' := run H cd s st0 (Model.forsOps pk (Model.md dg) idxTree idxLeaf)
    rd st'.mem 0x56 16 = Spec.forsPk H (rd cd (s + 16) 2912) (Fips205.byte dg) ((bytes pk).take 16) idxTree idxLeaf ∧
      st'.rds = 32 := by
  intro st'
  obtain ⟨hcalls, htree⟩ := fors_fips H cd s hHL st0 hz pk (Model.md dg) idxTree idxLeaf ht hl
  obtain ⟨P, hP⟩ := forsOps_last pk (Model.md dg) idxTree idxLeaf
  have hst : st' = run H cd s st0 (P ++ [.hash 0x80 310 (.lit 0x56) 32]) := by
    show run H cd s st0 _ = _; rw [hP]
  rw [hP] at hcalls
  obtain ⟨hm, hr⟩ := last_hash H hHL cd s st0 P 0x80 310 0x56 _ _ hcalls
  rw [hst]
  refine ⟨?_, hr⟩
  rw [hm, ← th_eq]
  simp only [Spec.forsPk]
  apply congrArg
  apply flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  obtain ⟨_, h0, hk, hroot⟩ := htree i hi
  rw [hroot]
  have hind := index_eq dg i hi
  have hx : BitVec.ofNat 256 i * 4096 + Verifier.forsIndexCode (Model.md dg) i =
      BitVec.ofNat 256 i * 4096 + (Fips205.base2b (Fips205.byte dg) 12 14).getD i 0 := by rw [hind]
  have hsk : (H (treeCalls H cd (run H cd s st0 (Model.forsOpsSeg0 pk (Model.md dg) idxTree idxLeaf)).mem s
      (Model.md dg) i)[0]!).take 16 =
      Spec.th H ((bytes pk).take 16) (Fips205.adrs 0 idxTree Fips205.FORS_TREE idxLeaf 0
        (BitVec.ofNat 256 i * 4096 + (Fips205.base2b (Fips205.byte dg) 12 14).getD i 0))
        (Spec.slice (rd cd (s + 16) 2912) (208 * i) 16) := by
    rw [List.getElem!_eq_getElem?_getD, h0, slice_rd _ _ _ _ _ (by omega), ← hx]
    rfl
  rw [← hsk]
  symm
  refine climb_eq H pk _ _ _ _ 12 _ ?_ ?_
  · intro k hk
    rw [← hind]
    apply fors_bits _ _ (by rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega)
      (by simp only [Verifier.forsIndexCode]; bv_decide) k hk
  · intro k h1 h12
    rw [hk k h1 h12, ← hx, slice_rd _ _ _ _ _ (by omega),
      show s + 16 + (208 * i + 16 + 16 * (k - 1)) = s + 16 + 208 * i + 16 * k by omega]

/-! ## What FORS leaves for the layers -/

theorem noCode_append (a b : List Op) : ChainLayout.noCode (a ++ b) = true ↔
    ChainLayout.noCode a = true ∧ ChainLayout.noCode b = true := by
  induction a with
  | nil => simp [ChainLayout.noCode]
  | cons o a ih => cases o <;> simp [ChainLayout.noCode, ih]

/-- The windows the layers need of what FORS leaves: W's padding, the
height buffers' prefixes and heights, T's prefix. -/
def forsKeep : List (Nat × Nat) := [(0x21, 0x15), (0x36, 0x1), (0x80, 0x36), (0x348, 0x2e), (0x396, 0x4), (0x3ce, 0x2e), (0x41c, 0x4), (0x454, 0x2e), (0x4a2, 0x4), (0x4da, 0x2e), (0x528, 0x4), (0x560, 0x2e), (0x5ae, 0x4), (0x5e6, 0x2e), (0x634, 0x4), (0x66c, 0x2e), (0x6ba, 0x4), (0x6f2, 0x2e), (0x740, 0x4), (0x778, 0x2e), (0x7c6, 0x4)]

theorem forsOps_split (pk md t l : BitVec 256) :
    ∃ R, Model.forsOps pk md t l = Model.forsOpsSeg0 pk md t l ++ R ∧ missAll R forsKeep = true ∧
      ChainLayout.noCode R = true := by
  refine ⟨_, by simp only [Model.forsOps, List.append_assoc]; rfl, ?_, ?_⟩
  · simp only [missAll_append]
    and_intros <;> rfl
  · simp only [noCode_append]
    and_intros <;> rfl

theorem seedWord_bytes (pk : BitVec 256) :
    bytes (Model.seedWord pk) = (bytes pk).take 16 ++ List.replicate 16 (0 : Byte) := by
  simp only [Model.seedWord, bytes, List.range, List.range.loop, List.map, List.take, List.replicate,
    List.cons_append, List.nil_append, List.cons.injEq, and_true, Nat.reduceSub, Nat.reduceMul]
  bv_decide

theorem height_bytes (t l : BitVec 256) (ht : t < 0x40000000000000) (hl : l < 0x200) (k : Nat) (hk : k < 16) :
    (((bytes (Model.fb t l ||| (BitVec.ofNat 256 k <<< 32))).take 28).drop 24) =
      (bytes (BitVec.ofNat 256 k)).drop 28 ∧
    ((bytes (Model.fb t l ||| (BitVec.ofNat 256 k <<< 32))).take 1) = [0] := by
  have hk' : BitVec.ofNat 256 k < 16 := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega
  generalize BitVec.ofNat 256 k = h at hk' ⊢
  simp only [Model.fb, bytes, List.range, List.range.loop, List.map, List.take, List.drop, List.cons.injEq,
    and_true, Nat.reduceSub, Nat.reduceMul]
  bv_decide

/-- Run from memory zero below SIG, the FORS code leaves W's padding zero,
each authentication-path buffer's seed, padding and height, and T's seed
and padding, as the layers take them; it runs no bytecode. -/
theorem fors_after (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st0 : St)
    (hz : ∀ a < 0x7fe, st0.mem a = 0) (pk md t l : BitVec 256) (ht : t < 0x40000000000000)
    (hl : l < 0x200) :
    let st' := run H cd s st0 (Model.forsOps pk md t l)
    rd st'.mem 0x21 22 = List.replicate 22 (0 : Byte) ∧
      (∀ k < 9, rd st'.mem (AuthLayout.authHeights.getD k 0) 0x2e =
          (bytes pk).take 16 ++ List.replicate 30 (0 : Byte) ∧
        rd st'.mem (AuthLayout.authHeights.getD k 0 + 0x4e) 4 = (bytes (BitVec.ofNat 256 (k + 1))).drop 28) ∧
      rd st'.mem 0x80 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte) ∧
      st'.ok = st0.ok := by
  intro st'
  obtain ⟨R, hR, hmiss, hnc⟩ := forsOps_split pk md t l
  let memP := (run H cd s st0 (Model.forsOpsSeg0 pk md t l)).mem
  have hst : st' = run H cd s (run H cd s st0 (Model.forsOpsSeg0 pk md t l)) R := by
    show run H cd s st0 _ = _; rw [hR, run_append]
  have keep := missAll_frame H cd s R (run H cd s st0 (Model.forsOpsSeg0 pk md t l)) forsKeep hmiss
  have zero : ∀ a n, a + n ≤ 0x7fe → rd st0.mem a n = List.replicate n (0 : Byte) := by
    intro a n ha
    apply List.ext_getElem
    · simp
    · intro j h1 _
      simp only [rd, List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hz _ (by simp at h1; omega)
  -- a buffer's window, from prefix_mem
  have win : ∀ k, k ≤ 12 → ∀ o n, o + n ≤ 0x52 → rd memP (pbuf k + o) n =
      ((bytes (Model.seedWord pk) ++ List.replicate 22 (0 : Byte) ++
        (bytes (Model.fb t l ||| (BitVec.ofNat 256 k <<< 32))).take 28).drop o).take n := by
    intro k hk o n h
    rw [ChainLayout.rd_window _ _ 0x52 _ _ h, prefix_mem H cd s st0 hz pk md t l k hk]
  have hb : ∀ k < 9, AuthLayout.authHeights.getD k 0 = pbuf (k + 1) := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hst, show (22 : Nat) = 21 + 1 from rfl, rd_add, keep (0x21, 21) (by decide),
      keep (0x36, 1) (by decide)]
    have h1 : rd memP 0x21 21 = List.replicate 21 (0 : Byte) := by
      rw [show (0x21 : Nat) = pbuf 0 + 0x21 from rfl, win 0 (by omega) 0x21 21 (by omega), seedWord_bytes]
      simp [List.drop_append, List.take_append]
    have h2 : rd memP 0x36 1 = [0] := by
      rw [show (0x36 : Nat) = pbuf 0 + 0x36 from rfl, win 0 (by omega) 0x36 1 (by omega), seedWord_bytes]
      have := (height_bytes t l ht hl 0 (by omega)).2
      simp [List.drop_append, List.take_append] at this ⊢
      exact this
    simp only [memP] at h1 h2
    rw [h1, h2]; rfl
  · intro k hk
    have hk1 : (AuthLayout.authHeights.getD k 0, 0x2e) ∈ forsKeep ∧
        (AuthLayout.authHeights.getD k 0 + 0x4e, 4) ∈ forsKeep := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hst, keep _ hk1.1, keep _ hk1.2, hb k hk]
    constructor
    · rw [show pbuf (k + 1) = pbuf (k + 1) + 0 from rfl, win (k + 1) (by omega) 0 0x2e (by omega),
        seedWord_bytes]
      simp [List.take_append]
      exact List.take_of_length_le (by simp)
    · rw [win (k + 1) (by omega) 0x4e 4 (by omega), seedWord_bytes, ← (height_bytes t l ht hl (k + 1) (by omega)).1]
      simp [List.drop_append, List.take_take, List.drop_take]
  · rw [hst, keep (0x80, 0x36) (by decide)]
    simp only
    rw [show (0x36 : Nat) = 32 + 22 from rfl, rd_add]
    simp only [Model.forsOpsSeg0, run_cons, run_nil, step]
    simp (disch := first | omega | (simp only [bytes_length, rd_length]; omega)) only
      [rd_wr_out, rd_wr_in]
    rw [zero 0xa0 22 (by omega), Nat.sub_self, List.drop_zero,
      List.take_of_length_le (by simp), ← Model.seedWord, seedWord_bytes, List.append_assoc,
      List.replicate_append_replicate]
  · rw [hst, ChainLayout.run_ok H cd s _ _ hnc, ChainLayout.run_ok H cd s _ _ rfl]

/-! ## H_msg and the digest's fields -/

theorem mem_eq_of_rd (m m' : Mem) (N : Nat) (h : rd m 0 N = rd m' 0 N) : ∀ a < N, m a = m' a := by
  intro a ha
  have := congrArg (fun l => l[a]?) h
  simpa [rd, ha] using this

/-- The digest word and the word of its 30 bytes agree but for the last
two bytes, which no field reads. -/
theorem digest_word (m : Mem) (a : Nat) :
    Bytecode.ofBytes (rd m a 32) >>> 16 = Bytecode.ofBytes ((rd m a 32).take 30 ++ [0, 0]) >>> 16 := by
  simp only [rd, Bytecode.ofBytes, List.range, List.range.loop, List.map, List.take, List.foldl,
    List.cons_append, List.nil_append, Nat.add_zero]
  bv_decide

theorem fields_eq (x y : BitVec 256) (h : x >>> 16 = y >>> 16) :
    Model.md x = Model.md y ∧ Model.idxTree x = Model.idxTree y ∧ Model.idxLeaf x = Model.idxLeaf y := by
  simp only [Model.md, Model.idxTree, Model.idxLeaf]
  bv_decide

/-! ## The layers' loop -/

/-- The windows a layer keeps for the next: W's seed and padding, T's
prefix, the node, the authentication-path buffers' prefixes and heights. -/
def layerKeep : List (Nat × Nat) := [(0x1, 0x36), (0x80, 0x36), (0x56, 0x10), (0x348, 0x2e), (0x396, 0x4), (0x3ce, 0x2e), (0x41c, 0x4), (0x454, 0x2e), (0x4a2, 0x4), (0x4da, 0x2e), (0x528, 0x4), (0x560, 0x2e), (0x5ae, 0x4), (0x5e6, 0x2e), (0x634, 0x4), (0x66c, 0x2e), (0x6ba, 0x4), (0x6f2, 0x2e), (0x740, 0x4), (0x778, 0x2e), (0x7c6, 0x4)]

theorem authOps_keep (lb leaf : BitVec 256) : missAll (Model.authOps lb leaf) (layerKeep.drop 3) = true ∧
    missAll (Model.authOps lb leaf) [(1, 0x36), (0x80, 0x36)] = true := by
  constructor <;> rfl

theorem wSeedOps_keep (w : BitVec 256) : missAll (Model.wSeedOps w) (layerKeep.drop 1) = true := by rfl

/-- What a layer needs and keeps. -/
structure LInv (pk : BitVec 256) (ok0 : Bool) (st : St) : Prop where
  ok : st.ok = ok0
  rds : st.rds = 32
  seed : rd st.mem 1 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte)
  pre : ∀ k < 9, rd st.mem (AuthLayout.authHeights.getD k 0) 0x2e =
      (bytes pk).take 16 ++ List.replicate 30 (0 : Byte) ∧
    rd st.mem (AuthLayout.authHeights.getD k 0 + 0x4e) 4 = (bytes (BitVec.ofNat 256 (k + 1))).drop 28
  T : rd st.mem 0x80 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte)

theorem layerKeep_mem (k : Nat) (hk : k < 9) :
    (AuthLayout.authHeights.getD k 0, 0x2e) ∈ layerKeep.drop 3 ∧
      (AuthLayout.authHeights.getD k 0 + 0x4e, 4) ∈ layerKeep.drop 3 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem layerKeep_mem1 (k : Nat) (hk : k < 9) :
    (AuthLayout.authHeights.getD k 0, 0x2e) ∈ layerKeep.drop 1 ∧
      (AuthLayout.authHeights.getD k 0 + 0x4e, 4) ∈ layerKeep.drop 1 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem authHeights_range (k : Nat) (hk : k < 9) :
    0x348 ≤ AuthLayout.authHeights.getD k 0 ∧ AuthLayout.authHeights.getD k 0 ≤ 0x778 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A layer keeps what the next needs. -/
theorem layer_keep (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem) (s : Nat)
    (st : St) (pk layer tree leaf : BitVec 256) (hl : layer < 8) (ht : tree < 0x40000000000000)
    (hf : leaf < 0x200) (sp : BitVec 256) (x : BitVec 128) (ok0 : Bool) (I : LInv pk ok0 st) :
    let st1 := run H cd s st (Model.chainOps sp (Model.lb layer tree) leaf (Model.wotsDigits (x.setWidth 256)))
    let st' := run H cd s st1 (Model.authOps (Model.lb layer tree) leaf)
    LInv pk ok0 st' := by
  intro st1 st'
  obtain ⟨ok1, rds1, _, _, _, frame⟩ :=
    ChainLayout.chains_fips H hHL cd s st pk layer tree leaf hl ht hf sp x I.rds I.seed
  have ka := missAll_frame H cd s _ st1 _ (authOps_keep (Model.lb layer tree) leaf).1
  have kb := missAll_frame H cd s _ st1 _ (authOps_keep (Model.lb layer tree) leaf).2
  have hrun : st' = run H cd s st (Model.chainOps sp (Model.lb layer tree) leaf (Model.wotsDigits (x.setWidth 256)) ++
      Model.authOps (Model.lb layer tree) leaf) := by
    show run H cd s st1 _ = _; rw [run_append]
  obtain ⟨_, _, _, _, _, _, hok, hrds⟩ :=
    ChainLayout.layer_fips H hHL cd s st pk layer tree leaf hl ht hf sp x I.rds I.seed I.pre I.T
  rw [← hrun] at hok hrds
  constructor
  · rw [hok, I.ok]
  · exact hrds
  · rw [kb (1, 0x36) (by decide)]; simp only
    rw [frame 1 0x36 (by omega)]; exact I.seed
  · intro k hk
    have hb := authHeights_range k hk
    have hm := layerKeep_mem k hk
    rw [ka _ hm.1, ka _ hm.2]; simp only
    rw [frame _ _ (by omega), frame _ _ (by omega)]
    exact I.pre k hk
  · rw [kb (0x80, 0x36) (by decide)]; simp only
    rw [frame 0x80 0x36 (by omega)]; exact I.T

/-- ht_verify's node from layer j on, given layer j's message N and its
leaf and tree: Algorithm 12's remaining turns. -/
def G (H : List Byte → List Byte) (sigHT seed : List Byte) (j : Nat) (N : List Byte) (leaf tree : BitVec 256) :
    List Byte :=
  if j < 7 then
    Spec.htGo H sigHT seed (6 - j) (j + 1)
      (Spec.xmssPk H leaf (Spec.slice sigHT (704 * j) 704) N seed (BitVec.ofNat 256 j) tree) tree
  else N

theorem G_step (H : List Byte → List Byte) (sigHT seed : List Byte) (j : Nat) (hj : j < 7) (N : List Byte)
    (leaf tree : BitVec 256) :
    G H sigHT seed j N leaf tree =
      G H sigHT seed (j + 1) (Spec.xmssPk H leaf (Spec.slice sigHT (704 * j) 704) N seed (BitVec.ofNat 256 j) tree)
        (tree % 512) (tree >>> 9) := by
  by_cases h6 : j = 6
  · subst h6; simp [G, Spec.htGo]
  · simp only [G, hj, ↓reduceIte, show j + 1 < 7 by omega, show 6 - j = (6 - (j + 1)) + 1 by omega, Spec.htGo]

theorem loop_succ (H : List Byte → List Byte) (cd : Mem) (s : BitVec 256) (n : Nat) (st : St)
    (layer sp leaf tree : BitVec 256) (h : Evm.lt layer 7 ≠ 0) :
    Model.slhVerifyProgLoop0 H cd s (n + 1) st layer sp leaf tree =
      Model.slhVerifyProgLoop0 H cd s n
        (run H cd s.toNat (run H cd s.toNat st (Model.chainOps sp (Model.lb layer tree) leaf
          (Model.wotsDigits (Layout.mword st.mem 0x56 >>> 128)))) (Model.authOps (Model.lb layer tree) leaf))
        (layer + 1) (sp + 704) (tree &&& 0x1ff) (tree >>> 9) := by
  rw [Model.slhVerifyProgLoop0]
  simp only [h, ↓reduceIte]
  rfl

theorem node_word (m : Mem) :
    Layout.mword m 0x56 >>> 128 = Bytecode.ofBytes (List.replicate 16 (0 : Byte) ++ rd m 0x56 16) := by
  simp only [Layout.mword, rd, Bytecode.ofBytes, List.range, List.range.loop, List.map, List.foldl,
    List.replicate, List.cons_append, List.nil_append, Nat.add_zero]
  bv_decide

theorem node_x (m : Mem) :
    ((Layout.mword m 0x56 >>> 128).setWidth 128).setWidth 256 = Layout.mword m 0x56 >>> 128 := by
  generalize Layout.mword m 0x56 = w
  bv_decide

/-- **The layers' loop is ht_verify's**: run from a state the layers can
start from, with layer j's message N at 0x56, the generated loop leaves
at 0x56 the node Algorithm 12 reaches, and a state the layers could go on
from. -/
theorem loop_spec (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem) (s : BitVec 256)
    (hs : s.toNat + 7856 < 2 ^ 256) (pk : BitVec 256) (ok0 : Bool) :
    ∀ n, n ≤ 7 → ∀ (st : St) (sp leaf tree : BitVec 256) (N : List Byte), LInv pk ok0 st →
      rd st.mem 0x56 16 = N → sp.toNat = s.toNat + 2928 + 704 * (7 - n) → leaf < 0x200 →
      tree < 0x40000000000000 →
      let r := Model.slhVerifyProgLoop0 H cd s n st (BitVec.ofNat 256 (7 - n)) sp leaf tree
      LInv pk ok0 r.1 ∧
        rd r.1.mem 0x56 16 = G H (rd cd (s.toNat + 2928) 4928) ((bytes pk).take 16) (7 - n) N leaf tree := by
  intro n
  induction n with
  | zero =>
    intro _ st sp leaf tree N I hN _ _ _
    simp only [Model.slhVerifyProgLoop0]
    exact ⟨I, by rw [hN]; simp [G]⟩
  | succ n ih =>
    intro hn st sp leaf tree N I hN hsp hleaf htree
    have hj : 7 - (n + 1) < 7 := by omega
    have hlt : Evm.lt (BitVec.ofNat 256 (7 - (n + 1))) 7 ≠ 0 := by
      simp only [Evm.lt]
      rw [if_pos (by rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega)]
      decide
    rw [loop_succ H cd s n st _ sp leaf tree hlt]
    let x : BitVec 128 := (Layout.mword st.mem 0x56 >>> 128).setWidth 128
    have hx : Layout.mword st.mem 0x56 >>> 128 = x.setWidth 256 := (node_x st.mem).symm
    have hM : x.setWidth 256 = Bytecode.ofBytes (List.replicate 16 (0 : Byte) ++ N) := by
      rw [← hx, node_word, hN]
    have hl8 : BitVec.ofNat 256 (7 - (n + 1)) < 8 := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega
    rw [hx]
    have L := layer_spec H hHL cd s.toNat st pk _ tree leaf hl8 htree hleaf sp x I.rds I.seed I.pre I.T N hM
    have K := layer_keep H hHL cd s.toNat st pk _ tree leaf hl8 htree hleaf sp x ok0 I
    simp only [← run_append] at K
    rw [← run_append]
    have hlayer : BitVec.ofNat 256 (7 - (n + 1)) + 1 = BitVec.ofNat 256 (7 - n) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hlayer]
    have hsp' : (sp + 704).toNat = s.toNat + 2928 + 704 * (7 - n) := by
      rw [BitVec.toNat_add, hsp]; simp; omega
    obtain ⟨I', hN'⟩ := ih (by omega) _ (sp + 704) (tree &&& 0x1ff) (tree >>> 9) _ K L.1 hsp'
      (by bv_decide) (by bv_decide)
    refine ⟨I', ?_⟩
    rw [hN', G_step H _ _ (7 - (n + 1)) hj, show 7 - (n + 1) + 1 = 7 - n by omega,
      show tree % 512 = tree &&& 0x1ff by bv_decide, slice_rd _ _ _ _ _ (by omega),
      show s.toNat + 2928 + 704 * (7 - (n + 1)) = sp.toNat by omega]

/-! ## slhVerify -/

theorem wSeed_ok (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (w : BitVec 256) :
    (run H cd s st (Model.wSeedOps w)).ok = st.ok := by
  simp only [Model.wSeedOps, Model.wSeedOpsSeg0, run_cons, run_nil, step]

theorem wSeed_rds (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (w : BitVec 256) :
    (run H cd s st (Model.wSeedOps w)).rds = st.rds := by
  simp only [Model.wSeedOps, Model.wSeedOpsSeg0, run_cons, run_nil, step]

/-- The generated program, its lets named. -/
@[irreducible] def loopI := @Model.slhVerifyProgLoop0

theorem loopI_eq : loopI = @Model.slhVerifyProgLoop0 := by unfold loopI; rfl

theorem prog_eq (H : List Byte → List Byte) (cd : Mem) (st : St) (pk mLen s : BitVec 256) :
    let st1 := run H cd s.toNat st (Model.hmsgOps pk mLen)
    let dg := Layout.mword st1.mem 0x7fe
    let st2 := run H cd s.toNat st1 (Model.forsOps pk (Model.md dg) (Model.idxTree dg) (Model.idxLeaf dg))
    let st3 := run H cd s.toNat st2 (Model.wSeedOps (Model.seedWord pk))
    let r := Model.slhVerifyProgLoop0 H cd s 7 st3 0 (s + 2928) (Model.idxLeaf dg) (Model.idxTree dg)
    Model.slhVerifyProg H cd st pk mLen s =
      (r.1, Evm.eq (Layout.mword r.1.mem 0x56 >>> 128) (pk &&& 0xffffffffffffffffffffffffffffffff)) := by
  intro st1 dg st2 st3 r
  simp only [r]
  rw [← loopI_eq]
  unfold Model.slhVerifyProg
  rw [← loopI_eq]
  rfl

theorem root_iff (m : Mem) (pk : BitVec 256) :
    Bytecode.ofBytes (List.replicate 16 (0 : Byte) ++ rd m 0x56 16) = pk &&& 0xffffffffffffffffffffffffffffffff ↔
      rd m 0x56 16 = (bytes pk).drop 16 := by
  simp only [rd, bytes, Bytecode.ofBytes, List.range, List.range.loop, List.map, List.foldl, List.replicate,
    List.drop, List.cons_append, List.nil_append, List.cons.injEq, and_true, Nat.add_zero, Nat.reduceSub,
    Nat.reduceMul]
  bv_decide

theorem spec_unfold (H : List Byte → List Byte) (M SIG : List Byte) (pk : BitVec 256) (h : SIG.length = 7856) :
    Spec.slhVerifyInternal H M SIG pk =
      let seed := (bytes pk).take 16
      let root := (bytes pk).drop 16
      let dg := Bytecode.ofBytes (Spec.hmsg H (Spec.slice SIG 0 16) seed root M ++ [0, 0])
      let idxTree := Model.idxTree dg
      let idxLeaf := Model.idxLeaf dg
      let pkF := Spec.forsPk H (Spec.slice SIG 16 2912) (Fips205.byte dg) seed idxTree idxLeaf
      G H (Spec.slice SIG 2928 4928) seed 0 pkF idxLeaf idxTree == root := by
  simp only [Spec.slhVerifyInternal, h, ne_eq, not_true_eq_false, ↓reduceIte, Spec.htVerify, G]
  rw [← Verifier.idxTree_correct, ← Verifier.idxLeaf_correct]
  rfl

/-- **The verifier's slhVerify is FIPS 205's slh_verify_internal**, for any
hash function. Run as `verify` and `verifyInternal` run it, on memory zero
below 0x7fe with M′ at 0x82e and the 7,856-byte signature at s in
calldata, the generated slhVerify (Model.slhVerifyProg: H_msg, the
digest's fields, FORS, W's seed, the 7 layers' chains, as raw bytecode, and
authentication paths, the root comparison) returns 1 exactly when
Algorithm 20 accepts (M′, SIG, PK) and 0 otherwise, and no bytecode block
fails. -/
theorem slhVerify_fips (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem) (st : St)
    (hz : ∀ a < 0x7fe, st.mem a = 0) (pk mLen s : BitVec 256) (hs : s.toNat + 7856 < 2 ^ 256) :
    let r := Model.slhVerifyProg H cd st pk mLen s
    r.1.ok = st.ok ∧
      (r.2 = 1 ↔ Spec.slhVerifyInternal H (rd st.mem 0x82e mLen.toNat) (rd cd s.toNat 7856) pk = true) ∧
      (r.2 = 0 ∨ r.2 = 1) := by
  intro r
  rw [show r = _ from prog_eq H cd st pk mLen s]
  simp only
  -- H_msg
  obtain ⟨_, hdg, hdg30⟩ := HmsgLayout.hmsg H cd s.toNat hHL st pk mLen
  have hfr1 := missAll_frame H cd s.toNat (Model.hmsgOps pk mLen) st [(0, 0x7fe)] rfl (0, 0x7fe) (by simp)
  have hok1 : (run H cd s.toNat st (Model.hmsgOps pk mLen)).ok = st.ok := ChainLayout.run_ok H cd s.toNat _ _ rfl
  generalize run H cd s.toNat st (Model.hmsgOps pk mLen) = st1 at hdg hdg30 hfr1 hok1 ⊢
  have hz1 : ∀ a < 0x7fe, st1.mem a = 0 := by
    intro a ha
    rw [mem_eq_of_rd _ _ 0x7fe hfr1 a ha, hz a ha]
  let dgW := Bytecode.ofBytes (Spec.hmsg H (rd cd s.toNat 16) ((bytes pk).take 16) ((bytes pk).drop 16)
    (rd st.mem 0x82e mLen.toNat) ++ [0, 0])
  have hdgW : dgW = Bytecode.ofBytes ((rd st1.mem 0x7fe 32).take 30 ++ [0, 0]) := by
    simp only [dgW]; rw [hdg30]; rfl
  obtain ⟨emd, etree, eleaf⟩ := fields_eq (Layout.mword st1.mem 0x7fe) dgW (by
    rw [hdgW]; exact digest_word st1.mem 0x7fe)
  have ht : Model.idxTree dgW < 0x40000000000000 := by simp only [Model.idxTree]; bv_decide
  have hl : Model.idxLeaf dgW < 0x200 := by simp only [Model.idxLeaf]; bv_decide
  rw [emd, etree, eleaf]
  -- FORS
  obtain ⟨hpkF, hrds2⟩ := fors_spec H hHL cd s.toNat st1 hz1 pk dgW _ _ ht hl
  obtain ⟨hw2, hpre2, hT2, hok2⟩ := fors_after H cd s.toNat st1 hz1 pk (Model.md dgW) _ _ ht hl
  generalize run H cd s.toNat st1 (Model.forsOps pk (Model.md dgW) (Model.idxTree dgW) (Model.idxLeaf dgW)) = st2
    at hpkF hrds2 hw2 hpre2 hT2 hok2 ⊢
  -- W's seed
  have k3 := missAll_frame H cd s.toNat _ st2 _ (wSeedOps_keep (Model.seedWord pk))
  have hw3 := ChainLayout.wseed H cd s.toNat st2 pk hw2
  have hok3 := wSeed_ok H cd s.toNat st2 (Model.seedWord pk)
  have hrds3 := wSeed_rds H cd s.toNat st2 (Model.seedWord pk)
  generalize run H cd s.toNat st2 (Model.wSeedOps (Model.seedWord pk)) = st3 at k3 hw3 hok3 hrds3 ⊢
  have I3 : LInv pk st.ok st3 := by
    constructor
    · rw [hok3, hok2, hok1]
    · rw [hrds3, hrds2]
    · exact hw3
    · intro k hk
      have hm := layerKeep_mem1 k hk
      rw [k3 _ hm.1, k3 _ hm.2]
      exact hpre2 k hk
    · rw [k3 (0x80, 0x36) (by decide)]; exact hT2
  have hN3 : rd st3.mem 0x56 16 = rd st2.mem 0x56 16 := k3 (0x56, 16) (by decide)
  -- the layers
  have hsp : (s + 2928).toNat = s.toNat + 2928 + 704 * (7 - 7) := by
    rw [BitVec.toNat_add]; simp; omega
  obtain ⟨I7, hnode⟩ := loop_spec H hHL cd s hs pk st.ok 7 (Nat.le_refl _) st3 (s + 2928) _ _ _ I3 hN3 hsp hl ht
  simp only [Nat.sub_self] at hnode
  generalize Model.slhVerifyProgLoop0 H cd s 7 st3 (BitVec.ofNat 256 0) (s + 2928) (Model.idxLeaf dgW)
    (Model.idxTree dgW) = q at I7 hnode ⊢
  refine ⟨I7.ok, ?_, ?_⟩
  · rw [spec_unfold H _ _ pk (by simp), node_word]
    simp only [slice_rd _ _ _ _ _ (show 0 + 16 ≤ 7856 by omega), slice_rd _ _ _ _ _ (show 16 + 2912 ≤ 7856 by omega),
      slice_rd _ _ _ _ _ (show 2928 + 4928 ≤ 7856 by omega), Nat.add_zero]
    have heq : ∀ a b : BitVec 256, Evm.eq a b = 1 ↔ a = b := by
      intro a b; simp only [Evm.eq]; split <;> simp_all
    rw [heq, root_iff, hnode, hpkF, beq_iff_eq]
  · simp only [Evm.eq]; split <;> simp

end Compose
