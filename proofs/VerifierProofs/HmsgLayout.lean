import VerifierProofs.Layout

/-!
# H_msg

slhVerify's first lines (Model.hmsgOps, generated) compute FIPS 205's
H_msg(R, PK.seed, PK.root, M') for SHA2 at category 1 (§11.2.1):
MGF1-SHA-256(R ‖ PK.seed ‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M'), 30), whose
30 bytes are within MGF1's first block, SHA-256(seed ‖ toByte(0, 4)).
`hmsg` shows the two SHA-256 calls read exactly those inputs, R being the
signature's first 16 bytes and M' what the dispatch left at 0x82e, and that
the digest the verifier reads back, `dg := mload(0x7fe)`, is the second
hash, for any hash function.
-/
namespace HmsgLayout
open Mem Layout

/-- FIPS 205's H_msg for SHA2 at category 1, m = 30 bytes, with SHA-256
any function H. -/
def hmsgFips (H : List Byte → List Byte) (R pkSeed pkRoot M : List Byte) : List Byte :=
  (H (R ++ pkSeed ++ H (R ++ pkSeed ++ pkRoot ++ M) ++ List.replicate 4 (0 : Byte))).take 30

theorem hmsg (H : List Byte → List Byte) (cd : Mem) (s : Nat) (hHL : ∀ x, (H x).length = 32)
    (st : St) (pk mLen : BitVec 256) :
    let st' := run H cd s st (Model.hmsgOps pk mLen)
    let R := rd cd s 16
    let M := rd st.mem 0x82e mLen.toNat
    let in1 := R ++ bytes pk ++ M
    let in2 := R ++ (bytes pk).take 16 ++ H in1 ++ List.replicate 4 (0 : Byte)
    st'.calls = st.calls ++ [in1, in2] ∧ rd st'.mem 0x7fe 32 = H in2 ∧
      (rd st'.mem 0x7fe 32).take 30 = hmsgFips H R ((bytes pk).take 16) ((bytes pk).drop 16) M := by
  intro st' R M in1 in2
  -- the input of the first call: R, then the key, then M' as the dispatch left it
  have e1 : rd (wr (wr st.mem 0x7fe (rd cd (s + 0) 32)) 0x80e (bytes pk)) 0x7fe (48 + mLen.toNat) = in1 := by
    rw [show 48 + mLen.toNat = 16 + 32 + mLen.toNat by omega, rd_add, rd_add,
      rd_wr_out _ _ _ 0x7fe 16 (by simp), rd_wr_in _ _ _ 0x7fe 16 (by omega) (by simp),
      rd_wr_in _ _ _ (0x7fe + 16) 32 (by omega) (by simp),
      rd_wr_out _ _ _ (0x7fe + 16 + 32) mLen.toNat (by simp), rd_wr_out _ _ _ (0x7fe + 16 + 32) mLen.toNat (by simp)]
    have hp : (bytes pk).take 32 = bytes pk := List.take_of_length_le (by simp)
    simp [in1, R, M, rd_take, hp]
  have hl1 : ((H in1).take 32).length = 32 := by simp [hHL]
  -- the second: R, PK.seed, the first hash, four zeros
  have e2 : rd (wr (wr (wr (wr st.mem 0x7fe (rd cd (s + 0) 32)) 0x80e (bytes pk)) 0x81e ((H in1).take 32))
      0x83e (bytes 0)) 0x7fe 68 = in2 := by
    rw [show (68 : Nat) = 16 + 16 + 32 + 4 from rfl, rd_add, rd_add, rd_add]
    simp (disch := first | omega | (simp only [bytes_length, rd_length, hl1]; omega)) only
      [rd_wr_out, rd_wr_in]
    simp [in2, R, rd_take, List.take_of_length_le, hHL]
    decide
  have hl2 : ((H in2).take 32).length = 32 := by simp [hHL]
  simp only [st', Model.hmsgOps, Model.hmsgOpsSeg0, run_cons, run_nil, step, Addr.at]
  rw [e1]
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; simp
  · rw [e2, rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp [hHL])]
    simp [List.take_of_length_le, hHL]
  · rw [e2, rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp [hHL])]
    simp only [hmsgFips, in2, in1]
    simp [List.take_take, List.append_assoc]

/-- **M′, as verify lays it out** (FIPS 205 Algorithm 24, line 6: M′ =
toByte(0, 1) ‖ toByte(|ctx|, 1) ‖ ctx ‖ M). With the context's length cLen
under 256 (Memory.verify_decode), verify's generated dispatch code
(Model.mprimeOps) leaves at 0x82e, in its cLen + 34 bytes, a zero byte, the
context's length, the context (the key's bytes after its 32, in calldata)
and the hash (the calldata word at 0x24): what `hmsg` then hashes as M′. -/
theorem mprime (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (cLen kOff : BitVec 256)
    (hc : cLen < 256) :
    let st' := run H cd s st (Model.mprimeOps cLen kOff)
    rd st'.mem 0x82e (cLen.toNat + 34) =
      [0, cLen.setWidth 8] ++ rd cd (kOff + 32).toNat cLen.toNat ++ rd cd 0x24 32 := by
  intro st'
  have hL : cLen.toNat < 256 := by rwa [BitVec.lt_def] at hc
  have ha : ((0x830 : BitVec 256) + cLen).toNat = 0x830 + cLen.toNat := by
    rw [BitVec.toNat_add]; simp; omega
  simp only [st', Model.mprimeOps, Model.mprimeOpsSeg0, run_cons, run_nil, step, ha]
  rw [show cLen.toNat + 34 = 2 + cLen.toNat + 32 by omega, rd_add, rd_add]
  simp (disch := first | omega | (simp only [bytes_length, rd_length]; omega)) only [rd_wr_out, rd_wr_in]
  have h2 : (bytes (cLen <<< 240)).take 2 = [0, cLen.setWidth 8] := by
    have : cLen >>> 8 = 0 := by bv_decide
    simp only [bytes, List.range, List.range.loop, List.map, List.take,
      List.cons.injEq, and_true, Nat.reduceSub, Nat.reduceMul]
    constructor <;> bv_decide
  have hd : 2094 + (2 + cLen.toNat) - (2096 + cLen.toNat) = 0 := by omega
  simp [h2, hd, List.take_of_length_le]

end HmsgLayout
