import VerifierProofs.Ops

/-!
# Where the FORS walk's writes land

One level of a FORS tree (or an authentication path) prepares the next
level's buffer B′ and hashes its own, B:

    mstore(B′ + 0x52, X)                       -- the next index
    mstore(sub(B′ + 0x66, h), mload(src))      -- the auth node (32 bytes: 16 spill)
    staticcall(gas(), 2, B, 118, add(B′ + 0x56, h), 16)
    X := shr(1, X)                             -- by the call's flag, 1

`level` shows what that does to any memory: the call reads B as it was;
B′'s bytes up to 0x52 are left as they were, then come X's top 4 bytes
(the tree index field), then the hash's 16 bytes and the auth node's first
16, in FIPS 205's order for h (the node on the left when h = 0); nothing
outside B′ + 0x52 .. B′ + 0x86 changes.
-/
namespace Layout
open Mem

theorem hOf_cases (X : BitVec 256) : hOf X = 0 ∨ hOf X = 16 := by
  unfold hOf
  have : X &&& 16 = 0 ∨ X &&& 16 = 16 := by bv_decide
  rcases this with h | h
  · left; rw [h]; rfl
  · right; rw [h]; rfl

theorem run_cons (H cd s st o ops) : run H cd s st (o :: ops) = run H cd s (step H cd s st o) ops := rfl
theorem run_nil (H cd s st) : run H cd s st [] = st := rfl
theorem run_append (H cd s st a b) : run H cd s st (a ++ b) = run H cd s (run H cd s st a) b := by
  simp [run, List.foldl_append]

/-- The 32 bytes a level's buffer hashes after its seed, padding and the
first 18 bytes of ADRSc: the index, then node and auth in FIPS order. -/
def payload (X : BitVec 256) (node auth : List Byte) : List Byte :=
  (bytes X).take 4 ++ (if hOf X = 0 then node ++ auth else auth ++ node)

def levelOps (B B' src : Nat) : List Op :=
  [.storeX (B' + 0x52), .copy (.subH (B' + 0x66)) src, .hash B 118 (.addH (B' + 0x56)) 16, .shr1]

theorem level (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (B B' src : Nat)
    (hB : B + 118 ≤ B' + 0x52 ∨ B' + 0x86 ≤ B)
    (hS : src + 32 ≤ B' + 0x52 ∨ B' + 0x86 ≤ src)
    (hHL : (H (rd st.mem B 118)).length = 32) :
    let st' := run H cd s st (levelOps B B' src)
    st'.calls = st.calls ++ [rd st.mem B 118] ∧
      st'.X = st.X >>> 1 ∧
      rd st'.mem B' 0x76 =
        rd st.mem B' 0x52 ++ payload st.X ((H (rd st.mem B 118)).take 16) ((rd st.mem src 32).take 16) ∧
      ∀ a n, a + n ≤ B' + 0x52 ∨ B' + 0x86 ≤ a → rd st'.mem a n = rd st.mem a n := by
  intro st'
  have hh := hOf_cases st.X
  -- the hash's input and the auth node, read past the two writes before
  have rB : ∀ m : Mem, ∀ v w : List Byte, v.length = 32 → w.length = 32 →
      rd (wr (wr m (B' + 0x52) v) (B' + 0x66 - hOf st.X) w) B 118 = rd m B 118 := by
    intro m v w hv hw
    rw [rd_wr_out _ _ _ _ _ (by rw [hw]; rcases hh with h | h <;> rw [h] <;> omega),
      rd_wr_out _ _ _ _ _ (by rw [hv]; omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [st', levelOps, run_cons, run_nil, step, Addr.at]
    rw [rB _ _ _ (by simp) (by simp)]
  · simp only [st', levelOps, run_cons, run_nil, step]
  · simp only [st', levelOps, run_cons, run_nil, step, Addr.at]
    rw [rB _ _ _ (by simp) (by simp)]
    rw [rd_wr_out st.mem (B' + 0x52) (bytes st.X) src 32 (by simp; omega)]
    -- B′ in four parts: up to 0x52, the index, and the two halves of the payload
    have split : ∀ m : Mem, rd m B' 0x76 = rd m B' 0x52 ++ rd m (B' + 0x52) 4 ++ rd m (B' + 0x56) 16 ++
        rd m (B' + 0x66) 16 := by
      intro m
      rw [show (0x76 : Nat) = 0x52 + 4 + 16 + 16 from rfl, rd_add, rd_add, rd_add]
    rw [split]
    unfold payload
    have hn : ((H (rd st.mem B 118)).take 16).length = 16 := by simp [hHL]
    have ha : (rd st.mem src 32).length = 32 := rd_length _ _ _
    rcases hh with h | h <;> simp only [h, ↓reduceIte] <;>
      simp (disch := first | omega | (simp only [hn, ha, bytes_length]; omega)) only
        [rd_wr_out, rd_wr_in] <;>
      simp [List.take_take, List.append_assoc]
  · intro a n hn
    simp only [st', levelOps, run_cons, run_nil, step, Addr.at]
    have hn' : ((H (rd (wr (wr st.mem (B' + 0x52) (bytes st.X)) (B' + 0x66 - hOf st.X)
        (rd (wr st.mem (B' + 0x52) (bytes st.X)) src 32)) B 118)).take 16).length = 16 := by
      rw [rB _ _ _ (by simp) (by simp)]; simp [hHL]
    rcases hh with h | h <;>
      rw [rd_wr_out _ _ _ _ _ (by rw [hn']; rw [h]; omega), rd_wr_out _ _ _ _ _ (by simp; rw [h]; omega),
        rd_wr_out _ _ _ _ _ (by simp; omega)]

end Layout
