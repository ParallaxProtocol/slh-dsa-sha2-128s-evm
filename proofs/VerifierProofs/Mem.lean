import Std.Tactic.BVDecide

/-!
# Byte memory

The verifier's memory and calldata as functions from addresses to bytes,
for the proofs of where its writes land (Layout.lean). `wr m a bs` writes
the bytes `bs` from address `a`; `rd m a n` reads `n` bytes from `a`. A word
is its 32 bytes, most significant first, as the EVM stores it.

The lemmas are what every layout proof needs: a read misses a write that
lies wholly outside it, sees a write that covers it, and splits where a
write starts or ends.
-/
namespace Mem

abbrev Byte := BitVec 8
abbrev Mem := Nat → Byte

def wr (m : Mem) (a : Nat) (bs : List Byte) : Mem :=
  fun x => if a ≤ x ∧ x < a + bs.length then bs.getD (x - a) 0 else m x

def rd (m : Mem) (a n : Nat) : List Byte := (List.range n).map (fun k => m (a + k))

/-- A word's 32 bytes, most significant first. -/
def bytes (w : BitVec 256) : List Byte := (List.range 32).map (fun k => w.extractLsb' (8 * (31 - k)) 8)

@[simp] theorem rd_length (m : Mem) (a n : Nat) : (rd m a n).length = n := by simp [rd]

@[simp] theorem bytes_length (w : BitVec 256) : (bytes w).length = 32 := by simp [bytes]

theorem rd_zero (m : Mem) (a : Nat) : rd m a 0 = [] := rfl

theorem rd_succ (m : Mem) (a n : Nat) : rd m a (n + 1) = m a :: rd m (a + 1) n := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    cases k with
    | zero => simp [rd]
    | succ k => simp [rd]; congr 1; omega

/-- A read splits anywhere. -/
theorem rd_add (m : Mem) (a n k : Nat) : rd m a (n + k) = rd m a n ++ rd m (a + n) k := by
  induction n generalizing a with
  | zero => simp [rd_zero]
  | succ n ih =>
    rw [Nat.add_right_comm, rd_succ, rd_succ, ih]
    simp [Nat.add_assoc, Nat.add_comm 1 n]

/-- A read wholly before or after a write doesn't see it. -/
theorem rd_wr_out (m : Mem) (a : Nat) (bs : List Byte) (b n : Nat)
    (h : b + n ≤ a ∨ a + bs.length ≤ b) : rd (wr m a bs) b n = rd m b n := by
  simp only [rd, wr]
  apply List.map_congr_left
  intro k hk
  have : k < n := by simpa using hk
  split
  · omega
  · rfl

/-- A read wholly within a write sees the written bytes. -/
theorem rd_wr_in (m : Mem) (a : Nat) (bs : List Byte) (b n : Nat)
    (h1 : a ≤ b) (h2 : b + n ≤ a + bs.length) :
    rd (wr m a bs) b n = (bs.drop (b - a)).take n := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk _
    simp only [rd, wr, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    have : k < n := by simpa using hk
    rw [if_pos (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : b + k - a < bs.length),
      Option.getD_some]
    congr 1
    omega

/-- Reading back exactly what was written. -/
theorem rd_wr_self (m : Mem) (a : Nat) (bs : List Byte) : rd (wr m a bs) a bs.length = bs := by
  rw [rd_wr_in m a bs a bs.length (Nat.le_refl a) (Nat.le_refl _)]
  simp

end Mem
