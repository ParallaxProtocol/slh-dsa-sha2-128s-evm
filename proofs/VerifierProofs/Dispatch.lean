import VerifierProofs.Compose

/-!
# The runtime code whole

The verifier's runtime code, generated whole from the Yul
(`Model.runtimeProg`: the selector's switch, verify's and verifyInternal's
decoding, M′, slhVerify, the answer), returns for each entry point what
its ABI promises, in FIPS 205's terms, for any hash function, on the fresh
memory a call starts with: `verify` 0x024ad318 exactly when its arguments
decode and slh_verify (Algorithm 24) accepts the hash under the key's
context, else 0xffffffff; `verifyInternal` 1 exactly when they decode and
slh_verify_internal (Algorithm 20) accepts M′, else 0; `validKey` whether
the key is 32 to 287 bytes; `VERIFY_GAS_BOUND` 950,000; anything else, or a
call with value, reverts.
-/
namespace Dispatch
open Mem Layout FipsLayout Compose

set_option maxRecDepth 100000

theorem ret_word (m : Mem) (w : BitVec 256) :
    rd (wr m 0 (bytes w)) (0 : BitVec 256).toNat (32 : BitVec 256).toNat = bytes w := by
  rw [show (0 : BitVec 256).toNat = 0 from rfl, show (32 : BitVec 256).toNat = (bytes w).length by simp,
    rd_wr_self]

/-- A call with value reverts. -/
theorem callvalue_reverts (H : List Byte → List Byte) (cd : Mem) (cds cv : BitVec 256) (st : St) (h : cv ≠ 0) :
    Model.runtimeProg H cd cds cv st = .revert := by
  unfold Model.runtimeProg
  rw [if_pos h]

/-- An unknown selector reverts. -/
theorem unknown_reverts (H : List Byte → List Byte) (cd : Mem) (cds : BitVec 256) (st : St)
    (h1 : Layout.mword cd 0 >>> 224 ≠ 0x024ad318) (h2 : Layout.mword cd 0 >>> 224 ≠ 0xcc085617)
    (h3 : Layout.mword cd 0 >>> 224 ≠ 0xd8e8010e) (h4 : Layout.mword cd 0 >>> 224 ≠ 0x9b0b11a2) :
    Model.runtimeProg H cd cds 0 st = .revert := by
  unfold Model.runtimeProg
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, h1, h2, h3, h4]

/-- `VERIFY_GAS_BOUND()` returns 950,000. -/
theorem gas_bound (H : List Byte → List Byte) (cd : Mem) (cds : BitVec 256) (st : St)
    (h : Layout.mword cd 0 >>> 224 = 0x9b0b11a2) :
    Model.runtimeProg H cd cds 0 st = .ret (bytes 950000) := by
  unfold Model.runtimeProg
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, h, show (0x9b0b11a2 : BitVec 256) ≠ 0x024ad318 by decide,
    show (0x9b0b11a2 : BitVec 256) ≠ 0xcc085617 by decide, show (0x9b0b11a2 : BitVec 256) ≠ 0xd8e8010e by decide,
    run_cons, run_nil, step]
  rw [ret_word]

/-- A sum that the EVM's `a ≤ a + b` says doesn't wrap. -/
theorem nowrap (a b : BitVec 256) (h : a ≤ a + b) : a.toNat + b.toNat < 2 ^ 256 := by
  rw [BitVec.le_def, BitVec.toNat_add] at h
  have := a.isLt; have := b.isLt
  by_cases hc : a.toNat + b.toNat < 2 ^ 256
  · exact hc
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- verify's M′ code writes nothing below 0x7fe. -/
theorem mprime_frame (H : List Byte → List Byte) (cd : Mem) (st : St) (cLen kOff : BitVec 256) (hc : cLen < 256) :
    rd (run H cd 0 st (Model.mprimeOps cLen kOff)).mem 0 0x7fe = rd st.mem 0 0x7fe := by
  have hL : cLen.toNat < 256 := by rwa [BitVec.lt_def] at hc
  have ha : ((0x830 : BitVec 256) + cLen).toNat = 0x830 + cLen.toNat := by
    rw [BitVec.toNat_add]; simp; omega
  simp only [Model.mprimeOps, Model.mprimeOpsSeg0, run_cons, run_nil, step, ha]
  rw [rd_wr_out _ _ _ _ _ (by omega), rd_wr_out _ _ _ _ _ (by omega), rd_wr_out _ _ _ _ _ (by omega)]

theorem verify_fips (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem) (cds : BitVec 256)
    (st : St) (hz : ∀ a < 0x7fe, st.mem a = 0) (h : Layout.mword cd 0 >>> 224 = 0x024ad318) :
    let kOff := Layout.mword cd 4 + 0x24
    let sOff := Layout.mword cd 0x44 + 0x24
    let kLen := Layout.mword cd (Layout.mword cd 4 + 4)
    Model.runtimeProg H cd cds 0 st = .ret (bytes (
      if Model.verifyDecode (Layout.mword cd) cds ≠ 0 ∧
        Spec.slhVerify H (rd cd 0x24 32) (rd cd sOff.toNat 7856) (rd cd (kOff + 32).toNat (kLen - 32).toNat)
          (Layout.mword cd kOff) = true
      then (0x024ad318 : BitVec 256) <<< 224 else (0xffffffff : BitVec 256) <<< 224)) := by
  intro kOff sOff kLen
  unfold Model.runtimeProg
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, h]
  by_cases hg : Model.verifyDecode (Layout.mword cd) cds = 0
  · simp only [hg, ↓reduceIte, not_true_eq_false, false_and]
    simp only [run_cons, run_nil, step]
    rw [ret_word]
    congr 2
  · simp only [hg, ↓reduceIte, not_false_eq_true, true_and]
    obtain ⟨_, _, hk1, hk2, _, _, _, hs1, hs2, _, _⟩ := Verifier.verify_decode (Layout.mword cd) cds hg
    have hc : Model.cLen kLen < 256 := by simp only [Model.cLen]; bv_decide
    have hcN : (Model.cLen kLen).toNat < 256 := by rwa [BitVec.lt_def] at hc
    have hmsg : (Model.msgLen (Model.cLen kLen)).toNat = (Model.cLen kLen).toNat + 34 := by
      simp only [Model.msgLen, BitVec.toNat_add]; simp; omega
    have hs : sOff.toNat + 7856 < 2 ^ 256 := nowrap sOff 7856 hs2
    -- M′
    have hM := HmsgLayout.mprime H cd 0 st (Model.cLen kLen) kOff hc
    have hfr := mprime_frame H cd st (Model.cLen kLen) kOff hc
    generalize run H cd 0 st (Model.mprimeOps (Model.cLen kLen) kOff) = st1 at hM hfr ⊢
    have hz1 : ∀ a < 0x7fe, st1.mem a = 0 := by
      intro a ha; rw [mem_eq_of_rd _ _ 0x7fe hfr a ha, hz a ha]
    -- slhVerify
    obtain ⟨_, hiff, h01⟩ := slhVerify_fips H hHL cd st1 hz1 (Layout.mword cd kOff)
      (Model.msgLen (Model.cLen kLen)) sOff hs
    generalize Model.slhVerifyProg H cd st1 (Layout.mword cd kOff) (Model.msgLen (Model.cLen kLen)) sOff = r
      at hiff h01 ⊢
    simp only [run_cons, run_nil, step]
    rw [ret_word]
    have hspec : Spec.slhVerify H (rd cd 36 32) (rd cd sOff.toNat 7856) (rd cd (kOff + 32).toNat (kLen - 32).toNat)
        (Layout.mword cd kOff) =
        Spec.slhVerifyInternal H (rd st1.mem 0x82e (Model.msgLen (Model.cLen kLen)).toNat)
          (rd cd sOff.toNat 7856) (Layout.mword cd kOff) := by
      rw [hmsg, hM]
      simp only [Spec.slhVerify, rd_length]
      rw [if_neg (by simp only [Model.cLen] at hcN ⊢; omega)]
      have e8 : BitVec.ofNat 8 (Model.cLen kLen).toNat = (Model.cLen kLen).setWidth 8 := by
        apply BitVec.eq_of_toNat_eq; simp
      simp only [Model.cLen] at e8 ⊢
      rw [e8, List.append_assoc]
    rw [hspec]
    rcases h01 with h0 | h1
    · have : ¬ Spec.slhVerifyInternal H (rd st1.mem 0x82e (Model.msgLen (Model.cLen kLen)).toNat)
          (rd cd sOff.toNat 7856) (Layout.mword cd kOff) = true := by
        rw [← hiff, h0]; decide
      rw [if_neg this, h0]
      congr 2
    · rw [if_pos (hiff.mp h1), h1]
      congr 2

/-- **`verifyInternal(bytes32 pk, bytes mPrime, bytes signature)`** returns
1 exactly when the signature's length is 7,856, M′ is under 2^16 bytes,
both decode within the calldata (`bytesArg`), and slh_verify_internal
accepts (M′, SIG, pk); else 0. -/
theorem verifyInternal_fips (H : List Byte → List Byte) (hHL : ∀ x, (H x).length = 32) (cd : Mem)
    (cds : BitVec 256) (st : St) (hz : ∀ a < 0x7fe, st.mem a = 0) (h : Layout.mword cd 0 >>> 224 = 0xcc085617) :
    Model.runtimeProg H cd cds 0 st = .ret (bytes (
      if (Model.bytesArg (Layout.mword cd) cds 0x44).2 = 7856 ∧ (Model.bytesArg (Layout.mword cd) cds 0x24).2 < 0x10000 ∧
        Spec.slhVerifyInternal H (rd cd (Model.bytesArg (Layout.mword cd) cds 0x24).1.toNat
          (Model.bytesArg (Layout.mword cd) cds 0x24).2.toNat)
          (rd cd (Model.bytesArg (Layout.mword cd) cds 0x44).1.toNat 7856) (Layout.mword cd 4) = true
      then 1 else 0)) := by
  have hsg := Verifier.bytes_arg (Layout.mword cd) cds 0x44
  unfold Model.runtimeProg
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, h,
    show (0xcc085617 : BitVec 256) ≠ 0x024ad318 by decide]
  generalize Model.bytesArg (Layout.mword cd) cds 0x24 = m at *
  generalize Model.bytesArg (Layout.mword cd) cds 0x44 = sg at *
  rcases m with ⟨mOff, mLen⟩
  rcases sg with ⟨sOff, sLen⟩
  simp only at hsg ⊢
  have hgo : (Evm.eq sLen 7856 &&& Evm.lt mLen 0x10000 ≠ 0) ↔ (sLen = 7856 ∧ mLen < 0x10000) := by
    simp only [Evm.eq, Evm.lt]; split <;> split <;> simp_all
  by_cases hg : Evm.eq sLen 7856 &&& Evm.lt mLen 0x10000 = 0
  · have : ¬ (sLen = 7856 ∧ mLen < 0x10000) := fun hh => (hgo.mpr hh) hg
    simp only [hg, not_true_eq_false, ↓reduceIte, run_cons, run_nil, step]
    rw [ret_word, if_neg (fun hh => this ⟨hh.1, hh.2.1⟩)]
    rfl
  · obtain ⟨h7856, hm⟩ := hgo.mp hg
    simp only [hg, not_false_eq_true, ↓reduceIte]
    have hs : sOff.toNat + 7856 < 2 ^ 256 := by
      rcases hsg with hn | ⟨_, _, _, _, _, hle⟩
      · rw [h7856] at hn; exact absurd hn (by decide)
      · rw [h7856] at hle; exact nowrap _ _ hle
    simp only [run_cons, run_nil, step]
    generalize hst1 : (⟨wr st.mem 0x82e (rd cd mOff.toNat mLen.toNat), st.X, st.calls, st.rds, st.ok⟩ : St) = st1
    have hz1 : ∀ a < 0x7fe, st1.mem a = 0 := by
      intro a ha
      rw [← hst1]; simp only [wr]
      rw [if_neg (by omega)]; exact hz a ha
    have hM : rd st1.mem 0x82e mLen.toNat = rd cd mOff.toNat mLen.toNat := by
      rw [← hst1]; simp only
      rw [rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp)]; simp [List.take_of_length_le]
    obtain ⟨_, hiff, h01⟩ := slhVerify_fips H hHL cd st1 hz1 (Layout.mword cd 4) mLen sOff hs
    rw [hM] at hiff
    generalize Model.slhVerifyProg H cd st1 (Layout.mword cd 4) mLen sOff = r at hiff h01 ⊢
    rw [ret_word]
    rcases h01 with h0 | h1
    · have : ¬ Spec.slhVerifyInternal H (rd cd mOff.toNat mLen.toNat) (rd cd sOff.toNat 7856)
          (Layout.mword cd 4) = true := by rw [← hiff, h0]; decide
      rw [if_neg (fun hh => this hh.2.2), h0]
      rfl
    · rw [if_pos ⟨h7856, hm, hiff.mp h1⟩, h1]
      rfl

/-- `validKey(bytes key)` returns whether the key decodes and is 32 to 287
bytes long (its length less 32 under 256). -/
theorem validKey_ret (H : List Byte → List Byte) (cd : Mem) (cds : BitVec 256) (st : St)
    (h : Layout.mword cd 0 >>> 224 = 0xd8e8010e) :
    Model.runtimeProg H cd cds 0 st =
      .ret (bytes (Evm.lt ((Model.bytesArg (Layout.mword cd) cds 4).2 - 32) 256)) := by
  unfold Model.runtimeProg
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, h,
    show (0xd8e8010e : BitVec 256) ≠ 0x024ad318 by decide, show (0xd8e8010e : BitVec 256) ≠ 0xcc085617 by decide]
  generalize Model.bytesArg (Layout.mword cd) cds 4 = k
  rcases k with ⟨kOff, kLen⟩
  simp only [run_cons, run_nil, step]
  rw [ret_word]

end Dispatch
