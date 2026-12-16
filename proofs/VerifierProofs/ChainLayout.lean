import VerifierProofs.Chains
import VerifierProofs.AuthLayout
import VerifierProofs.Wots

/-!
# A layer's WOTS+ chains, in FIPS 205's terms

The chain section of a hypertree layer (`Model.chainOps`, generated from
the Yul: the entry word e, the layer's signature into SIG, W's address,
then per chain its number at 0x52, its signature element at 0x57 and its
raw bytecode block) computes wots_pkFromSig's chain ends (FIPS 205
Algorithm 8, lines 8-11, with Algorithm 5's chain) into T, for any hash
function. `chains_fips` says so; `layer_fips` adds the authentication
path (AuthLayout.auth_fips), so T_len reads FIPS 205's WOTS+ public-key
input.

The blocks' bytes are the verifier's own (`Model.chainOpsCode`, from the
Yul's hex), shown to be Chains' template by evaluation (`chainCode_eq`),
and run with Bytecode.lean's semantics (Chains.chain_run).
-/
namespace ChainLayout
open Mem Layout FipsLayout Chains Bytecode

set_option maxRecDepth 100000

/-! ## FIPS 205's chain -/

/-- Algorithm 5, chain(X, i, s), with F as SHA-256 of PK.seed ‖ 0^48 ‖
ADRSc ‖ tmp truncated to 16 bytes (§11.2.1), `A j` the address with hash
address j: the inputs of its s F calls, and its result. -/
def chainFips (H : List Byte → List Byte) (pk : BitVec 256) (A : Nat → BitVec 256) :
    List Byte → Nat → Nat → List (List Byte) × List Byte
  | X, _, 0 => ([], X)
  | X, i, s + 1 =>
    let inp := thIn pk (A i) X
    let r := chainFips H pk A ((H inp).take 16) (i + 1) s
    (inp :: r.1, r.2)

/-- A byte of a node's digits: FIPS 205's digit c of the 16-byte node x
(Algorithm 8's msg ‖ csum digits), as a number. -/
def digit (x : BitVec 128) (c : Nat) : Nat := ((Fips205.digits (x.setWidth 256)).getD c 0).toNat

/-- WOTS_HASH's address for chain c and hash address j (Algorithm 8, lines
9-10, and Algorithm 5's setHashAddress). -/
def hashAdrs (layer tree leaf : BitVec 256) (c j : Nat) : BitVec 256 :=
  Fips205.adrsc (Fips205.adrs layer tree Fips205.WOTS_HASH leaf (BitVec.ofNat 256 c) (BitVec.ofNat 256 j))

/-- Chain c of wots_pkFromSig (Algorithm 8, line 10): from signature
element c (`sig`, its 16 bytes at sp + 16 c in calldata), digit d of the
node, 15 − d steps from hash address d. -/
def wchain (H : List Byte → List Byte) (cd : Mem) (pk layer tree leaf : BitVec 256) (sp : Nat) (x : BitVec 128)
    (c : Nat) : List (List Byte) × List Byte :=
  chainFips H pk (hashAdrs layer tree leaf c) (rd cd (sp + 16 * c) 16) (digit x c) (15 - digit x c)

/-! ## Reads -/

theorem rd_window (m : Mem) (a n o k : Nat) (h : o + k ≤ n) : rd m (a + o) k = ((rd m a n).drop o).take k := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp [rd, Nat.add_assoc]

theorem rd_sub (m m' : Mem) (a b n : Nat) (h : rd m a n = rd m' b n) (o k : Nat) (hk : o + k ≤ n) :
    rd m (a + o) k = rd m' (b + o) k := by
  rw [rd_window m a n o k hk, rd_window m' b n o k hk, h]

/-- An MLOAD then MSTORE copies the 32 bytes. -/
theorem bytes_ofBytes (m : Mem) (a : Nat) : bytes (ofBytes (rd m a 32)) = rd m a 32 := by
  simp only [rd, bytes, ofBytes, List.range, List.range.loop, List.map, List.foldl, List.cons.injEq,
    and_true, Nat.reduceSub, Nat.reduceMul, Nat.add_zero]
  bv_decide

/-- W's input with hash address b at 0x56: its 85 bytes up to 0x55, b, the
payload. -/
theorem w_input (m : Mem) (b : Byte) :
    rd (wr m 0x56 [b]) 1 102 = rd m 1 85 ++ [b] ++ rd m 0x57 16 := by
  rw [show (102 : Nat) = 85 + 1 + 16 from rfl, rd_add, rd_add, rd_wr_out _ _ _ 1 85 (by simp),
    rd_wr_in _ _ _ (1 + 85) 1 (by omega) (by simp), rd_wr_out _ _ _ (1 + 85 + 1) 16 (by simp)]
  rfl

/-! ## The steps, in FIPS 205's terms -/

/-- `wRun`, the last n steps of a chain in W, makes chain(X, 15 − n, n)'s
calls and leaves its result at tp, given W's 85 bytes before the hash
address are those FIPS 205's input has for every hash address of the
chain. Nothing else is written but W's hash address and payload (0x56 ..
0x77) and tp's 32 bytes. -/
theorem wRun_fips (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (pk : BitVec 256)
    (A : Nat → BitVec 256) (P : List Byte) (hA : ∀ j < 15, ∀ X, thIn pk (A j) X = P ++ [BitVec.ofNat 8 j] ++ X)
    (tp : Nat) (htp : 0x77 ≤ tp) :
    ∀ n, 1 ≤ n → n ≤ 15 → ∀ (m : Mem) (X : List Byte), rd m 1 85 = P → rd m 0x57 16 = X →
      (wRun H tp n m).2 = (chainFips H pk A X (15 - n) n).1 ∧
      rd (wRun H tp n m).1 tp 16 = (chainFips H pk A X (15 - n) n).2 ∧
      ∀ a k, (a + k ≤ 0x56 ∨ 0x77 ≤ a) → (a + k ≤ tp ∨ tp + 32 ≤ a) →
        rd (wRun H tp n m).1 a k = rd m a k := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hn m X hP hX
    have hin : rd (wr m 0x56 [BitVec.ofNat 8 (14 - n)]) 1 102 = thIn pk (A (14 - n)) X := by
      rw [w_input, hP, hX, hA _ (by omega)]
    have hlen : ((H (thIn pk (A (14 - n)) X)).take 32).length = 32 := by simp [hHL]
    by_cases h0 : n = 0
    · subst h0
      simp only [wRun, wStep, outOf, Nat.sub_zero, ↓reduceIte, hin]
      refine ⟨rfl, ?_, ?_⟩
      · rw [rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by rw [hlen]; omega)]
        simp [chainFips, List.take_take]
      · intro a k h1 h2
        rw [rd_wr_out _ _ _ _ _ (by rw [hlen]; omega), rd_wr_out _ _ _ _ _ (by simp; omega)]
    · have h14 : ¬(14 - n = 14) := by omega
      simp only [wRun, wStep, outOf, h14, ↓reduceIte, hin]
      let m' := wr (wr m 0x56 [BitVec.ofNat 8 (14 - n)]) 0x57 ((H (thIn pk (A (14 - n)) X)).take 32)
      have hP' : rd m' 1 85 = P := by
        simp only [m']
        rw [rd_wr_out _ _ _ _ _ (by omega), rd_wr_out _ _ _ _ _ (by simp), hP]
      have hX' : rd m' 0x57 16 = (H (thIn pk (A (14 - n)) X)).take 16 := by
        simp only [m']
        rw [rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by rw [hlen]; omega)]
        simp [List.take_take]
      obtain ⟨c1, c2, c3⟩ := ih (by omega) (by omega) m' _ hP' hX'
      rw [show 15 - (n + 1) = 14 - n by omega]
      rw [show 15 - n = 14 - n + 1 by omega] at c1 c2
      refine ⟨?_, ?_, ?_⟩
      · simp only [chainFips]; rw [c1]
      · simp only [chainFips]; rw [c2]
      · intro a k h1 h2
        rw [c3 a k h1 h2]
        simp only [m']
        rw [rd_wr_out _ _ _ _ _ (by rw [hlen]; omega), rd_wr_out _ _ _ _ _ (by simp; omega)]

/-- A chain's whole run (`chainSpec`: steps, or for digit 15 the copy), in
FIPS 205's terms: chain(X, d, 15 − d). -/
theorem spec_fips (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (pk : BitVec 256)
    (A : Nat → BitVec 256) (P : List Byte) (hA : ∀ j < 15, ∀ X, thIn pk (A j) X = P ++ [BitVec.ofNat 8 j] ++ X)
    (tp : Nat) (htp : 0x77 ≤ tp) (d : Nat) (hd : d < 16) (m : Mem) (X : List Byte)
    (hP : rd m 1 85 = P) (hX : rd m 0x57 16 = X) :
    (chainSpec H tp m d).2 = (chainFips H pk A X d (15 - d)).1 ∧
      rd (chainSpec H tp m d).1 tp 16 = (chainFips H pk A X d (15 - d)).2 ∧
      ∀ a k, (a + k ≤ 0x56 ∨ 0x77 ≤ a) → (a + k ≤ tp ∨ tp + 32 ≤ a) →
        rd (chainSpec H tp m d).1 a k = rd m a k := by
  by_cases h15 : d = 15
  · subst h15
    simp only [chainSpec, ↓reduceIte, bytes_ofBytes, Nat.sub_self, chainFips]
    refine ⟨trivial, ?_, ?_⟩
    · rw [rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp), Nat.sub_self, List.drop_zero, rd_take _ _ _ _ (by omega), hX]
    · intro a k h1 h2
      rw [rd_wr_out _ _ _ _ _ (by simp; omega)]
  · have e := wRun_fips H hHL pk A P hA tp htp (15 - d) (by omega) (by omega) m X hP hX
    rw [show 15 - (15 - d) = d by omega] at e
    simp only [chainSpec, h15, ↓reduceIte]
    exact e

/-! ## The verifier's blocks are the template's -/

/-- Each of the 35 blocks the Yul holds is the template's for its T slot
0xd6 + 16 c: checked by evaluation. -/
theorem chainCode_eq (c : Nat) (hc : c < 35) :
    Model.chainOpsCode c = if c = 32 then chain32B (0xd6 + 16 * c) else chainB (0xd6 + 16 * c) := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
      c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17 ∨ c = 18 ∨ c = 19 ∨ c = 20 ∨ c = 21 ∨
      c = 22 ∨ c = 23 ∨ c = 24 ∨ c = 25 ∨ c = 26 ∨ c = 27 ∨ c = 28 ∨ c = 29 ∨ c = 30 ∨ c = 31 ∨ c = 32 ∨
      c = 33 ∨ c = 34 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> decide

/-- Block c, entered as the verifier enters it, for digit d. -/
theorem code_run (H : List Byte → List Byte) (k : Nat) (hk : k < 35) (d : Nat) (hd : d < 16)
    (hd32 : k = 32 → d ≤ 1) (v : BitVec 256) (hv : k ≠ 32 → v = BitVec.ofNat 256 ((16 * d + 19) % 256))
    (hv32 : k = 32 → (v ≠ 0 ↔ d = 1)) (m : Mem) :
    ∃ pc, exec H (Model.chainOpsCode k) ⟨0, [v, 1], m, [], 32⟩ =
      some ⟨pc, [1], (chainSpec H (0xd6 + 16 * k) m d).1, (chainSpec H (0xd6 + 16 * k) m d).2, 32⟩ := by
  rw [chainCode_eq k hk]
  by_cases h32 : k = 32
  · subst h32
    have hd1 := hd32 rfl
    refine ⟨232, ?_⟩
    simp only [↓reduceIte]
    rw [chain32_run H _ (by omega) d hd1 v (hv32 rfl) m]
    simp only [chainSpec, show d ≠ 15 by omega, ↓reduceIte]
  · refine ⟨261, ?_⟩
    simp only [h32, ↓reduceIte]
    rw [hv h32, chain_run H _ (by omega) d hd m]

/-- The `.code` operation of block k. -/
theorem step_code (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (hr : st.rds = 32)
    (k : Nat) (hk : k < 35) (d : Nat) (hd : d < 16) (hd32 : k = 32 → d ≤ 1) (v : BitVec 256)
    (hv : k ≠ 32 → v = BitVec.ofNat 256 ((16 * d + 19) % 256)) (hv32 : k = 32 → (v ≠ 0 ↔ d = 1)) :
    step H cd s st (.code (Model.chainOpsCode k) v) =
      ⟨(chainSpec H (0xd6 + 16 * k) st.mem d).1, st.X, st.calls ++ (chainSpec H (0xd6 + 16 * k) st.mem d).2,
        32, st.ok⟩ := by
  obtain ⟨pc, e⟩ := code_run H k hk d hd hd32 v hv hv32 st.mem
  simp only [step, hr, e]
  simp

/-! ## Addresses, digits and entry offsets -/

/-- The WOTS_HASH word each layer writes at 0x37 (`Model.wotsHashAdrs`). -/
abbrev wWord (layer tree leaf : BitVec 256) : BitVec 256 := Model.wotsHashAdrs (Model.lb layer tree) leaf

/-- ADRSc of WOTS_HASH for chain c, hash address j is the layer's word with
c in its byte 27 (0x52) and j in its last (0x56); its top 10 bytes are
zero. -/
theorem hash_bytes (layer tree leaf c j : BitVec 256) (hl : layer < 8) (ht : tree < 0x40000000000000)
    (hf : leaf < 0x200) (hc : c < 256) (hj : j < 256) :
    (bytes (wWord layer tree leaf)).take 10 = List.replicate 10 (0 : Byte) ∧
    (bytes (Fips205.adrsc (Fips205.adrs layer tree Fips205.WOTS_HASH leaf c j))).drop 10 =
      ((bytes (wWord layer tree leaf)).take 27).drop 10 ++ [c.setWidth 8] ++
        ((bytes (wWord layer tree leaf)).drop 28).take 3 ++ [j.setWidth 8] := by
  simp only [wWord, Model.wotsHashAdrs, Model.lb, Fips205.adrsc, Fips205.adrs, Fips205.toInt, Fips205.byte,
    Fips205.WOTS_HASH, bytes, List.range, List.range.loop, List.foldl, List.map, List.take, List.drop,
    List.replicate, List.cons_append, List.nil_append, List.cons.injEq, and_true, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceMul]
  bv_decide

theorem setWidth_ofNat (n : Nat) : (BitVec.ofNat 256 n).setWidth 8 = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

/-- W's 85 bytes before the hash address, for chain c: PK.seed, 48 zeros,
then the layer's ADRSc with c as its chain. -/
def wPre (pk w : BitVec 256) (c : Nat) : List Byte :=
  (bytes pk).take 16 ++ List.replicate 48 (0 : Byte) ++ ((bytes w).take 27).drop 10 ++
    [BitVec.ofNat 8 c] ++ ((bytes w).drop 28).take 3

theorem hash_thIn (pk layer tree leaf : BitVec 256) (hl : layer < 8) (ht : tree < 0x40000000000000)
    (hf : leaf < 0x200) (c : Nat) (hc : c < 256) :
    ∀ j < 15, ∀ X, thIn pk (hashAdrs layer tree leaf c j) X =
      wPre pk (wWord layer tree leaf) c ++ [BitVec.ofNat 8 j] ++ X := by
  intro j hj X
  have := (hash_bytes layer tree leaf (BitVec.ofNat 256 c) (BitVec.ofNat 256 j) hl ht hf
    (by rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega)
    (by rw [BitVec.lt_def, BitVec.toNat_ofNat]; simp; omega)).2
  simp only [thIn, hashAdrs, this, wPre, setWidth_ofNat, List.append_assoc, List.cons_append,
    List.nil_append]

theorem base2bGo_lt (X : Nat → BitVec 256) :
    ∀ n i bits (total : BitVec 256), ∀ v ∈ Fips205.base2bGo X 4 n i bits total, v < 16 := by
  intro n
  induction n with
  | zero => intro i bits total v hv; simp [Fips205.base2bGo] at hv
  | succ n ih =>
    intro i bits total v hv
    have hm : ∀ t : BitVec 256, (t &&& BitVec.ofNat 256 (2 ^ 4 - 1)) < 16 := by
      intro t; rw [BitVec.lt_def, BitVec.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by simp)
    simp only [Fips205.base2bGo] at hv
    split at hv
    · split at hv
      · rcases List.mem_cons.mp hv with h | h
        · rw [h]; exact hm _
        · exact ih _ _ _ _ h
      · rcases List.mem_cons.mp hv with h | h
        · rw [h]; exact hm _
        · exact ih _ _ _ _ h
    · rcases List.mem_cons.mp hv with h | h
      · rw [h]; exact hm _
      · exact ih _ _ _ _ h

/-- Every digit is under 16 (w = 16). -/
theorem digit_lt (x : BitVec 128) (c : Nat) : digit x c < 16 := by
  have hb : (Fips205.digits (x.setWidth 256)).getD c 0 < 16 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (Fips205.digits (x.setWidth 256))[c]? with
    | none => simp
    | some v =>
      have hm := List.mem_of_getElem? h
      simp only [Fips205.digits, Fips205.base2b, List.mem_append] at hm
      simp only [Option.getD_some]
      rcases hm with hm | hm
      · exact base2bGo_lt _ _ _ _ _ _ hm
      · exact base2bGo_lt _ _ _ _ _ _ hm
  simpa [digit, BitVec.lt_def] using hb

/-- The verifier's entry word for chain c ≠ 32 is (16 · d + 19) mod 256. -/
theorem entry_eq (x : BitVec 128) (c : Nat) (hc : c < 35) (h32 : c ≠ 32) :
    Verifier.entryCode (Model.wotsDigits (x.setWidth 256)) c =
      BitVec.ofNat 256 ((16 * digit x c + 19) % 256) := by
  have e := Verifier.entries_correct x
  rw [List.map_inj_left] at e
  have hmem : c ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
      25, 26, 27, 28, 29, 30, 31, 33, 34] := by simp; omega
  rw [e c hmem, Verifier.entryFor]
  have hd := digit_lt x c
  have hdv : (Fips205.digits (x.setWidth 256)).getD c 0 = BitVec.ofNat 256 (digit x c) := by
    simp [digit]
  rw [hdv]
  generalize digit x c = d at hd ⊢
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
      d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Chain 32's: its digit is at most 1, and its JUMPI condition is nonzero
exactly when the digit is 1. -/
theorem entry32 (x : BitVec 128) :
    digit x 32 ≤ 1 ∧ (Verifier.entryCode (Model.wotsDigits (x.setWidth 256)) 32 ≠ 0 ↔ digit x 32 = 1) := by
  obtain ⟨h1, h2⟩ := Verifier.chain32_correct x
  have hdv : (Fips205.digits (x.setWidth 256)).getD 32 0 = BitVec.ofNat 256 (digit x 32) := by
    simp [digit]
  rw [hdv] at h1 h2
  have hd := digit_lt x 32
  refine ⟨?_, ?_⟩
  · rw [BitVec.le_def, BitVec.toNat_ofNat] at h1; simp at h1; omega
  · rw [Verifier.entryCode, h2]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]; rfl

/-- Byte 27 of the layer's word, the chain number, is 0 (chain 0's). -/
theorem wWord_chain0 (layer tree leaf : BitVec 256) : ((bytes (wWord layer tree leaf)).drop 27).take 1 = [0] := by
  simp only [wWord, Model.wotsHashAdrs, Model.lb, bytes, List.range, List.range.loop, List.map, List.take,
    List.drop, List.cons.injEq, and_true, Nat.reduceSub, Nat.reduceMul]
  bv_decide

/-! ## The section, chain by chain -/

/-- Chain k's operations: its number at 0x52 (chain 0's is already
there), its element at 0x57, its block. -/
def perOps (dd : BitVec 256) (k : Nat) : List Op :=
  (if k = 0 then [] else [.store8 0x52 (BitVec.ofNat 256 k)]) ++
    [.copy (.lit 0x57) (0x7fe + 16 * k), .code (Model.chainOpsCode k) (Verifier.entryCode dd k)]

/-- The generated section is the signature's copy into SIG, W's address,
then the 35 chains. -/
theorem chainOps_shape (sp lb leaf dd : BitVec 256) :
    Model.chainOps sp lb leaf dd =
      [.cdcopyAt 0x7fe sp.toNat 0x2c0, .store 0x37 (Model.wotsHashAdrs lb leaf)] ++
        (List.range 35).flatMap (perOps dd) := rfl

/-- What holds after k chains: their calls made and their ends in T's
first k slots; W's seed, padding and address (all but the chain number)
in place; SIG the layer's signature; the rest of memory as it was outside
W, T's slots and SIG. -/
structure Inv (cd : Mem) (st0 : St) (pk w : BitVec 256) (sp : Nat) (E : Nat → List (List Byte) × List Byte)
    (k : Nat) (st : St) : Prop where
  ok : st.ok = st0.ok
  rds : st.rds = 32
  calls : st.calls = st0.calls ++ (List.range k).flatMap (fun c => (E c).1)
  slots : rd st.mem 0xd6 (16 * k) = (List.range k).flatMap (fun c => (E c).2)
  pre : rd st.mem 1 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte)
  adr : rd st.mem 0x37 27 = (bytes w).take 27
  adr2 : rd st.mem 0x53 3 = ((bytes w).drop 28).take 3
  c0 : k = 0 → rd st.mem 0x52 1 = [0]
  sig : rd st.mem 0x7fe 704 = rd cd sp 704
  frame : ∀ a n, (a + n ≤ 0x37 ∨ (0x77 ≤ a ∧ a + n ≤ 0xd6) ∨ (0x316 ≤ a ∧ a + n ≤ 0x7fe) ∨ 0xabe ≤ a) →
    rd st.mem a n = rd st0.mem a n

theorem flatMap_range_succ {α : Type} (f : Nat → List α) (k : Nat) :
    (List.range (k + 1)).flatMap f = (List.range k).flatMap f ++ f k := by
  simp [List.range_succ, List.flatMap_append]

/-- One chain: Inv k to Inv (k + 1). -/
theorem chain_step (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem) (s : Nat)
    (st0 : St) (pk layer tree leaf : BitVec 256) (hl : layer < 8) (ht : tree < 0x40000000000000)
    (hf : leaf < 0x200) (sp : Nat) (x : BitVec 128) (k : Nat) (hk : k < 35) (st : St)
    (hI : Inv cd st0 pk (wWord layer tree leaf) sp (wchain H cd pk layer tree leaf sp x) k st) :
    Inv cd st0 pk (wWord layer tree leaf) sp (wchain H cd pk layer tree leaf sp x) (k + 1)
      (run H cd s st (perOps (Model.wotsDigits (x.setWidth 256)) k)) := by
  let w := wWord layer tree leaf
  let tp := 0xd6 + 16 * k
  let d := digit x k
  let mA : Mem := if k = 0 then st.mem else wr st.mem 0x52 [BitVec.ofNat 8 k]
  let m1 : Mem := wr mA 0x57 (rd mA (0x7fe + 16 * k) 32)
  have hA : ∀ a n, (a + n ≤ 0x52 ∨ 0x53 ≤ a) → rd mA a n = rd st.mem a n := by
    intro a n h
    by_cases h0 : k = 0
    · simp only [mA, h0, ↓reduceIte]
    · simp only [mA, h0, ↓reduceIte]
      rw [rd_wr_out _ _ _ _ _ (by simp; omega)]
  have hA52 : rd mA 0x52 1 = [BitVec.ofNat 8 k] := by
    by_cases h0 : k = 0
    · simp only [mA, h0, ↓reduceIte]; rw [hI.c0 h0]; rfl
    · simp only [mA, h0, ↓reduceIte]
      rw [rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp)]; rfl
  have hm1 : ∀ a n, (a + n ≤ 0x52 ∨ 0x53 ≤ a) → (a + n ≤ 0x57 ∨ 0x77 ≤ a) → rd m1 a n = rd st.mem a n := by
    intro a n h1 h2
    simp only [m1]
    rw [rd_wr_out _ _ _ _ _ (by simp; omega), hA a n h1]
  -- the run is the store and copy, then the block
  have hrun : run H cd s st (perOps (Model.wotsDigits (x.setWidth 256)) k) =
      step H cd s ⟨m1, st.X, st.calls, st.rds, st.ok⟩
        (.code (Model.chainOpsCode k) (Verifier.entryCode (Model.wotsDigits (x.setWidth 256)) k)) := by
    by_cases h0 : k = 0
    · subst h0; rfl
    · simp only [perOps, h0, ↓reduceIte, List.cons_append, List.nil_append, run_cons, run_nil]
      simp only [step, Addr.at, m1, mA, h0, ↓reduceIte, setWidth_ofNat]
  -- W's input before the hash address, and the element
  have hP : rd m1 1 85 = wPre pk w k := by
    rw [show (85 : Nat) = 0x36 + 27 + 1 + 3 from rfl, rd_add, rd_add, rd_add]
    rw [hm1 _ _ (by omega) (by omega), hm1 (1 + 0x36) 27 (by omega) (by omega),
      show 1 + 0x36 + 27 = 0x52 from rfl, show 0x52 + 1 = 0x53 from rfl, hm1 0x53 3 (by omega) (by omega)]
    have h52 : rd m1 0x52 1 = [BitVec.ofNat 8 k] := by
      simp only [m1]; rw [rd_wr_out _ _ _ _ _ (by simp), hA52]
    rw [h52, hI.pre, show 1 + 0x36 = 0x37 from rfl, hI.adr, hI.adr2]
    have hz := (hash_bytes layer tree leaf 0 0 hl ht hf (by decide) (by decide)).1
    have hsplit : (bytes w).take 27 = (bytes w).take 10 ++ ((bytes w).take 27).drop 10 := by
      have e := List.take_append_drop 10 ((bytes w).take 27)
      rw [List.take_take, show min 10 27 = 10 from rfl] at e
      exact e.symm
    rw [hsplit]
    simp only [wPre, w] at hz ⊢
    rw [hz]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate 38 (0 : Byte)), List.replicate_append_replicate]
  have hX : rd m1 0x57 16 = rd cd (sp + 16 * k) 16 := by
    simp only [m1]
    rw [rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp), Nat.sub_self, List.drop_zero,
      rd_take _ _ _ _ (by omega), hA _ _ (by omega)]
    exact rd_sub _ _ _ _ _ hI.sig (16 * k) 16 (by omega)
  -- the block
  have hd := digit_lt x k
  rw [hrun, step_code H cd s _ (by simp only; exact hI.rds) k hk d hd
    (fun h => by subst h; exact (entry32 x).1) _
    (fun h => entry_eq x k hk h)
    (fun h => by subst h; exact (entry32 x).2)]
  obtain ⟨sc, sslot, sframe⟩ := spec_fips H hHL pk (hashAdrs layer tree leaf k) (wPre pk w k)
    (hash_thIn pk layer tree leaf hl ht hf k (by omega)) tp (by omega) d hd m1 _ hP hX
  have hM : ∀ a n, (a + n ≤ 0x52 ∨ (0x77 ≤ a ∧ a + n ≤ tp) ∨ tp + 32 ≤ a) →
      rd (chainSpec H tp m1 d).1 a n = rd st.mem a n := by
    intro a n h
    rw [sframe a n (by omega) (by omega), hm1 a n (by omega) (by omega)]
  constructor
  · exact hI.ok
  · rfl
  · simp only
    rw [hI.calls, sc, flatMap_range_succ, List.append_assoc]
    rfl
  · simp only
    rw [show 16 * (k + 1) = 16 * k + 16 by omega, rd_add, flatMap_range_succ,
      hM 0xd6 (16 * k) (by omega), hI.slots]
    exact congrArg _ sslot
  · simp only; rw [hM 1 0x36 (by omega)]; exact hI.pre
  · simp only; rw [hM 0x37 27 (by omega)]; exact hI.adr
  · simp only
    rw [sframe 0x53 3 (by omega) (by omega), hm1 0x53 3 (by omega) (by omega)]; exact hI.adr2
  · intro h; omega
  · simp only; rw [hM 0x7fe 704 (by omega)]; exact hI.sig
  · intro a n h
    simp only
    rw [hM a n (by omega)]
    exact hI.frame a n h

/-- **A layer's WOTS+ chains in FIPS 205's terms** (Algorithm 8, lines
8-11, with Algorithm 5). Run on W's seed and padding as they are before
(`mstore(1, seedWord)` and the zeros after it), with returndatasize 32,
the generated chain section, with any hash function and its bytecode
blocks run as raw EVM code, makes exactly the 35 chains' F calls, chain c
from signature element c (calldata sp + 16 c) and digit d of the node x,
F over PK.seed ‖ 0^48 ‖ ADRSc(WOTS_HASH, layer, tree, leaf, c, j) ‖ tmp
for j = d..14; leaves the chain ends, wots_pkFromSig's tmp, in T
(0xd6 .. 0x316) and the layer's signature in SIG; fails no block; and
writes nothing outside W (0x37 .. 0x77), T's slots and SIG. -/
theorem chains_fips (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem) (s : Nat)
    (st : St) (pk layer tree leaf : BitVec 256) (hl : layer < 8) (ht : tree < 0x40000000000000)
    (hf : leaf < 0x200) (sp : BitVec 256) (x : BitVec 128) (hr : st.rds = 32)
    (hseed : rd st.mem 1 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte)) :
    let st' := run H cd s st (Model.chainOps sp (Model.lb layer tree) leaf (Model.wotsDigits (x.setWidth 256)))
    let E := wchain H cd pk layer tree leaf sp.toNat x
    st'.ok = st.ok ∧ st'.rds = 32 ∧
      st'.calls = st.calls ++ (List.range 35).flatMap (fun c => (E c).1) ∧
      rd st'.mem 0xd6 560 = (List.range 35).flatMap (fun c => (E c).2) ∧
      rd st'.mem 0x7fe 704 = rd cd sp.toNat 704 ∧
      ∀ a n, (a + n ≤ 0x37 ∨ (0x77 ≤ a ∧ a + n ≤ 0xd6) ∨ (0x316 ≤ a ∧ a + n ≤ 0x7fe) ∨ 0xabe ≤ a) →
        rd st'.mem a n = rd st.mem a n := by
  intro st' E
  let w := wWord layer tree leaf
  let dd := Model.wotsDigits (x.setWidth 256)
  let pre : List Op := [.cdcopyAt 0x7fe sp.toNat 0x2c0, .store 0x37 w]
  let st1 := run H cd s st pre
  have m1 : st1.mem = wr (wr st.mem 0x7fe (rd cd sp.toNat 0x2c0)) 0x37 (bytes w) := rfl
  have I0 : Inv cd st pk w sp.toNat E 0 st1 := by
    have hfr : ∀ a n, (a + n ≤ 0x37 ∨ 0x57 ≤ a) → (a + n ≤ 0x7fe ∨ 0xabe ≤ a) → rd st1.mem a n = rd st.mem a n := by
      intro a n h1 h2
      rw [m1, rd_wr_out _ _ _ _ _ (by simp; omega), rd_wr_out _ _ _ _ _ (by simp; omega)]
    have hw : ∀ o n, o + n ≤ 32 → rd st1.mem (0x37 + o) n = ((bytes w).drop o).take n := by
      intro o n h
      rw [m1, rd_wr_in _ _ _ _ _ (by omega) (by simp; omega)]
      simp
    constructor
    · rfl
    · exact hr
    · simp only [List.range_zero, List.flatMap_nil, List.append_nil]; rfl
    · simp [rd_zero]
    · rw [hfr 1 0x36 (by omega) (by omega)]; exact hseed
    · have := hw 0 27 (by omega); simpa using this
    · exact hw 28 3 (by omega)
    · intro _
      rw [show (0x52 : Nat) = 0x37 + 27 from rfl, hw 27 1 (by omega)]
      exact wWord_chain0 layer tree leaf
    · rw [m1, rd_wr_out _ _ _ _ _ (by simp), rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp)]
      simp [List.take_of_length_le]
    · intro a n h
      exact hfr a n (by omega) (by omega)
  have step_k : ∀ k, k ≤ 35 →
      Inv cd st pk w sp.toNat E k (run H cd s st1 ((List.range k).flatMap (perOps dd))) := by
    intro k
    induction k with
    | zero => intro _; exact I0
    | succ k ih =>
      intro hk
      rw [flatMap_range_succ, run_append]
      exact chain_step H hHL cd s st pk layer tree leaf hl ht hf sp.toNat x k (by omega) _ (ih (by omega))
  have I35 := step_k 35 (Nat.le_refl _)
  have hst' : st' = run H cd s st1 ((List.range 35).flatMap (perOps dd)) := by
    show run H cd s st (Model.chainOps sp (Model.lb layer tree) leaf dd) = _
    rw [chainOps_shape, run_append]
  rw [hst']
  exact ⟨I35.ok, I35.rds, I35.calls, I35.slots, I35.sig, I35.frame⟩

/-! ## W's seed, and a whole layer -/

/-- W's PK.seed (`mstore(1, seedWord)`, Model.wSeedOps, generated): on
memory zero from 0x21 to 0x36, it leaves W's seed and the 38 zeros after
it that `chains_fips` takes. -/
theorem wseed (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (pk : BitVec 256)
    (hz : rd st.mem 0x21 22 = List.replicate 22 (0 : Byte)) :
    rd (run H cd s st (Model.wSeedOps (Model.seedWord pk))).mem 1 0x36 =
      (bytes pk).take 16 ++ List.replicate 38 (0 : Byte) := by
  simp only [Model.wSeedOps, Model.wSeedOpsSeg0, run_cons, run_nil, step]
  rw [show (0x36 : Nat) = 32 + 22 from rfl, rd_add, rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp),
    rd_wr_out _ _ _ _ _ (by simp), hz]
  have : bytes (Model.seedWord pk) = (bytes pk).take 16 ++ List.replicate 16 (0 : Byte) := by
    simp only [Model.seedWord, bytes, List.range, List.range.loop, List.map, List.take, List.replicate,
      List.cons_append, List.nil_append, List.cons.injEq, and_true, Nat.reduceSub, Nat.reduceMul]
    bv_decide
  simp [this, List.take_of_length_le, List.append_assoc]

/-- No bytecode block among the operations. -/
def noCode : List Op → Bool
  | [] => true
  | .code _ _ :: _ => false
  | _ :: ops => noCode ops

theorem run_ok (H : List Byte → List Byte) (cd : Mem) (s : Nat) :
    ∀ (ops : List Op) (st : St), noCode ops = true → (run H cd s st ops).ok = st.ok := by
  intro ops
  induction ops with
  | nil => intro st _; rfl
  | cons o ops ih =>
    intro st h
    cases o <;> simp only [noCode, Bool.false_eq_true] at h <;> rw [run_cons, ih _ h] <;> rfl

/-- **A hypertree layer in FIPS 205's terms** (Algorithm 8's
wots_pkFromSig, then Algorithm 11's xmss_pkFromSig): the generated chain
section, then the generated authentication path, make the 35 chains'
calls (`chains_fips`), then T_len over PK.seed ‖ 0^48 ‖ ADRSc(WOTS_PK,
layer, tree, leaf) ‖ the 35 chain ends, then the 9 tree hashes with the
authentication nodes from the layer's signature (sp + 560 on), and leave
the layer's node at 0x56. Its assumptions on memory are those the two
sections take: W's seed and padding, the height buffers' and T's
prefixes as the FORS prefill left them. -/
theorem layer_fips (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem) (s : Nat)
    (st : St) (pk layer tree leaf : BitVec 256) (hl : layer < 8) (ht : tree < 0x40000000000000)
    (hf : leaf < 0x200) (sp : BitVec 256) (x : BitVec 128) (hr : st.rds = 32)
    (hseed : rd st.mem 1 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte))
    (hpre : ∀ k < 9, rd st.mem (AuthLayout.authHeights.getD k 0) 0x2e =
        (bytes pk).take 16 ++ List.replicate 30 (0 : Byte) ∧
      rd st.mem (AuthLayout.authHeights.getD k 0 + 0x4e) 4 = (bytes (BitVec.ofNat 256 (k + 1))).drop 28)
    (hT : rd st.mem 0x80 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte)) :
    let st' := run H cd s st (Model.chainOps sp (Model.lb layer tree) leaf (Model.wotsDigits (x.setWidth 256)) ++
      Model.authOps (Model.lb layer tree) leaf)
    let E := wchain H cd pk layer tree leaf sp.toNat x
    ∃ c : List (List Byte),
      st'.calls = st.calls ++ (List.range 35).flatMap (fun c => (E c).1) ++ c ∧ c.length = 10 ∧
      c[0]? = some (thIn pk (Fips205.adrsc (Fips205.adrs layer tree Fips205.WOTS_PK leaf 0 0))
        ((List.range 35).flatMap (fun c => (E c).2))) ∧
      (∀ k, 1 ≤ k → k ≤ 9 → c[k]? = some (thIn pk
        (Fips205.adrsc (Fips205.adrs layer tree Fips205.TREE 0 (BitVec.ofNat 256 k) (leaf >>> k)))
        (order (bit leaf (k - 1)) ((H c[k - 1]!).take 16) (rd cd (sp.toNat + 560 + 16 * (k - 1)) 16)))) ∧
      rd st'.mem 0x56 16 = (H c[9]!).take 16 ∧ st'.ok = st.ok ∧ st'.rds = 32 := by
  intro st' E
  obtain ⟨ok1, _, calls1, slots1, sig1, frame1⟩ :=
    chains_fips H hHL cd s st pk layer tree leaf hl ht hf sp x hr hseed
  let st1 := run H cd s st (Model.chainOps sp (Model.lb layer tree) leaf (Model.wotsDigits (x.setWidth 256)))
  have hpre1 : ∀ k < 9, rd st1.mem (AuthLayout.authHeights.getD k 0) 0x2e =
        (bytes pk).take 16 ++ List.replicate 30 (0 : Byte) ∧
      rd st1.mem (AuthLayout.authHeights.getD k 0 + 0x4e) 4 = (bytes (BitVec.ofNat 256 (k + 1))).drop 28 := by
    intro k hk
    have hb : 0x348 ≤ AuthLayout.authHeights.getD k 0 ∧ AuthLayout.authHeights.getD k 0 ≤ 0x778 := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [frame1 _ _ (by omega), frame1 _ _ (by omega)]
    exact hpre k hk
  have hT1 : rd st1.mem 0x80 0x36 = (bytes pk).take 16 ++ List.replicate 38 (0 : Byte) := by
    rw [frame1 _ _ (by omega)]; exact hT
  obtain ⟨c, hc, hlen, h0, hk, hnode⟩ :=
    AuthLayout.auth_fips H cd s hHL st1 pk layer tree leaf hl ht hf hpre1 hT1
  have hst' : st' = run H cd s st1 (Model.authOps (Model.lb layer tree) leaf) := by
    show run H cd s st _ = _
    rw [run_append]
  refine ⟨c, ?_, hlen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst', hc, calls1]
  · rw [h0, slots1]
  · intro k h1 h9
    have hauth : rd st1.mem (0xa2e + 16 * (k - 1)) 16 = rd cd (sp.toNat + 560 + 16 * (k - 1)) 16 := by
      rw [show 0xa2e + 16 * (k - 1) = 0x7fe + (560 + 16 * (k - 1)) by omega,
        rd_sub _ _ _ _ _ sig1 (560 + 16 * (k - 1)) 16 (by omega), Nat.add_assoc]
    rw [hk k h1 h9, hauth]
  · rw [hst']; exact hnode
  · rw [hst', run_ok H cd s _ _ rfl]; exact ok1
  · rw [hst', AuthLayout.auth_shape, run_append, run_append]
    rfl

end ChainLayout
