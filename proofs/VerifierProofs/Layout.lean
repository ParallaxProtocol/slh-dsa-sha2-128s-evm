import VerifierProofs.Ops
import VerifierProofs.Model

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

theorem rd_take (m : Mem) (a n k : Nat) (h : k ≤ n) : (rd m a n).take k = rd m a k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rd_add]; simp

/-- The 32 bytes a level's buffer hashes after its seed, padding and the
first 18 bytes of ADRSc: the index, then node and auth in FIPS order. -/
def payload (X : BitVec 256) (node auth : List Byte) : List Byte :=
  (bytes X).take 4 ++ (if hOf X = 0 then node ++ auth else auth ++ node)

/-- A level, hashing `n` bytes of B (118, or 102 for a FORS leaf's F),
without the shift of X after it. -/
def levelOps (B n B' src : Nat) : List Op :=
  [.storeX (B' + 0x52), .copy (.subH (B' + 0x66)) src, .hash B n (.addH (B' + 0x56)) 16]

theorem level (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (B n B' src : Nat)
    (hB : B + n ≤ B' + 0x52 ∨ B' + 0x86 ≤ B)
    (hS : src + 32 ≤ B' + 0x52 ∨ B' + 0x86 ≤ src)
    (hHL : (H (rd st.mem B n)).length = 32) :
    let st' := run H cd s st (levelOps B n B' src)
    st'.calls = st.calls ++ [rd st.mem B n] ∧
      st'.X = st.X ∧
      rd st'.mem B' 0x76 =
        rd st.mem B' 0x52 ++ payload st.X ((H (rd st.mem B n)).take 16) ((rd st.mem src 32).take 16) ∧
      ∀ a k, a + k ≤ B' + 0x52 ∨ B' + 0x86 ≤ a → rd st'.mem a k = rd st.mem a k := by
  intro st'
  have hh := hOf_cases st.X
  -- the hash's input and the auth node, read past the two writes before
  have rB : ∀ m : Mem, ∀ v w : List Byte, v.length = 32 → w.length = 32 →
      rd (wr (wr m (B' + 0x52) v) (B' + 0x66 - hOf st.X) w) B n = rd m B n := by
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
    have hn : ((H (rd st.mem B n)).take 16).length = 16 := by simp [hHL]
    have ha : (rd st.mem src 32).length = 32 := rd_length _ _ _
    rcases hh with h | h <;> simp only [h, ↓reduceIte] <;>
      simp (disch := first | omega | (simp only [hn, ha, bytes_length]; omega)) only
        [rd_wr_out, rd_wr_in] <;>
      simp [List.take_take, List.append_assoc]
  · intro a k hk
    simp only [st', levelOps, run_cons, run_nil, step, Addr.at]
    have hn' : ((H (rd (wr (wr st.mem (B' + 0x52) (bytes st.X)) (B' + 0x66 - hOf st.X)
        (rd (wr st.mem (B' + 0x52) (bytes st.X)) src 32)) B n)).take 16).length = 16 := by
      rw [rB _ _ _ (by simp) (by simp)]; simp [hHL]
    rcases hh with h | h <;>
      rw [rd_wr_out _ _ _ _ _ (by rw [hn']; rw [h]; omega), rd_wr_out _ _ _ _ _ (by simp; rw [h]; omega),
        rd_wr_out _ _ _ _ _ (by simp; omega)]

/-!
## A walk: levels one after another

A FORS tree's 12 levels, or an authentication path's 9, each hashing the
buffer the one before it prepared. `walkSpec` is what they hash: the first
input, then each next one made from the previous hash, the next buffer's
prefix as it was, X's index and the auth node in FIPS 205's order; and the
input the last level leaves ready. `good` is what the addresses must
satisfy, checked by evaluation for a concrete walk.
-/

structure Lv where
  /-- the buffer hashed, and how many bytes -/
  B : Nat
  n : Nat
  /-- the next buffer, prepared before the hash, which writes into it -/
  B' : Nat
  /-- where the auth node is read from -/
  src : Nat
  /-- whether X shifts after -/
  sh : Bool

def Lv.ops (l : Lv) : List Op := levelOps l.B l.n l.B' l.src ++ (if l.sh then [.shr1] else [])

def walkOps (L : List Lv) : List Op := L.flatMap Lv.ops

def walkSpec (H : List Byte → List Byte) (pre auth : Nat → List Byte) :
    List Lv → List Byte → BitVec 256 → List (List Byte) × List Byte
  | [], inp, _ => ([], inp)
  | l :: L, inp, X =>
    let r := walkSpec H pre auth L (pre l.B' ++ payload X ((H inp).take 16) (auth l.src))
      (if l.sh then X >>> 1 else X)
    (inp :: r.1, r.2)

/-- Level l's writes miss `k` bytes at `a`. -/
def Lv.misses (l : Lv) (a k : Nat) : Bool := a + k ≤ l.B' + 0x52 || l.B' + 0x86 ≤ a

def good : List Lv → Bool
  | [] => true
  | l :: L =>
    l.misses l.B l.n && l.misses l.src 32 &&
      L.all (fun l2 => l.misses l2.B' 0x52 && l.misses l2.src 32) &&
      (match L with
        | [] => true
        | l2 :: _ => l2.B == l.B' && l2.n == 0x76) &&
      good L

theorem walkSpec_congr (H : List Byte → List Byte) (pre pre' auth auth' : Nat → List Byte) :
    ∀ (L : List Lv) (inp : List Byte) (X : BitVec 256),
      (∀ l ∈ L, pre l.B' = pre' l.B' ∧ auth l.src = auth' l.src) →
      walkSpec H pre auth L inp X = walkSpec H pre' auth' L inp X
  | [], _, _, _ => rfl
  | l :: L, inp, X, h => by
    have hl := h l (by simp)
    simp only [walkSpec, hl.1, hl.2]
    rw [walkSpec_congr H pre pre' auth auth' L _ _ (fun l2 hl2 => h l2 (by simp [hl2]))]

theorem walk (H : List Byte → List Byte) (cd : Mem) (s : Nat) (hHL : ∀ x, (H x).length = 32) :
    ∀ (L : List Lv) (st : St) (inp : List Byte), good L = true →
      (∀ l, L.head? = some l → rd st.mem l.B l.n = inp) →
      let st' := run H cd s st (walkOps L)
      let r := walkSpec H (fun a => rd st.mem a 0x52) (fun a => (rd st.mem a 32).take 16) L inp st.X
      st'.calls = st.calls ++ r.1 ∧
        (∀ l, L.getLast? = some l → rd st'.mem l.B' 0x76 = r.2) ∧
        (∀ a k, L.all (fun l => l.misses a k) = true → rd st'.mem a k = rd st.mem a k)
  | [], st, inp, _, _ => by simp [walkOps, run_nil, walkSpec]
  | l :: L, st, inp, hg, hin => by
    simp only [good, Bool.and_eq_true, List.all_eq_true] at hg
    obtain ⟨⟨⟨⟨hB, hS⟩, hAll⟩, hNext⟩, hgL⟩ := hg
    have hin' := hin l rfl
    simp only [Lv.misses, Bool.or_eq_true, decide_eq_true_eq] at hB hS
    obtain ⟨c1, x1, b1, f1⟩ := level H cd s st l.B l.n l.B' l.src hB hS (hHL _)
    -- the state after this level, its shift included
    let st1 := run H cd s st l.ops
    have e1 : st1 = (if l.sh then step H cd s (run H cd s st (levelOps l.B l.n l.B' l.src)) .shr1
        else run H cd s st (levelOps l.B l.n l.B' l.src)) := by
      simp only [st1, Lv.ops, run_append]; split <;> rfl
    have m1 : st1.mem = (run H cd s st (levelOps l.B l.n l.B' l.src)).mem := by
      rw [e1]; split <;> rfl
    have X1 : st1.X = if l.sh then st.X >>> 1 else st.X := by
      rw [e1]; split <;> simp [step, x1]
    have calls1 : st1.calls = st.calls ++ [inp] := by
      rw [e1]; split <;> simp [step, c1, hin']
    -- the next level's input is what this one prepared
    have nxt : rd st1.mem l.B' 0x76 =
        rd st.mem l.B' 0x52 ++ payload st.X ((H inp).take 16) ((rd st.mem l.src 32).take 16) := by
      rw [m1, b1, hin']
    have hin1 : ∀ l2, L.head? = some l2 → rd st1.mem l2.B l2.n = rd st1.mem l.B' 0x76 := by
      intro l2 h2
      cases L with
      | nil => simp at h2
      | cons l3 L' =>
        simp only [List.head?_cons, Option.some.injEq] at h2
        subst h2
        simp only [beq_iff_eq, Bool.and_eq_true] at hNext
        rw [hNext.1, hNext.2]
    obtain ⟨cL, lastL, fL⟩ := walk H cd s hHL L st1 _ hgL hin1
    -- what the rest of the walk reads of the prefixes and auth nodes, this
    -- level didn't write
    have keep : ∀ a k, l.misses a k = true → rd st1.mem a k = rd st.mem a k := by
      intro a k h
      simp only [Lv.misses, Bool.or_eq_true, decide_eq_true_eq] at h
      rw [m1]; exact f1 a k h
    have spec : walkSpec H (fun a => rd st1.mem a 0x52) (fun a => (rd st1.mem a 32).take 16) L
          (rd st1.mem l.B' 0x76) st1.X =
        walkSpec H (fun a => rd st.mem a 0x52) (fun a => (rd st.mem a 32).take 16) L
          (rd st.mem l.B' 0x52 ++ payload st.X ((H inp).take 16) ((rd st.mem l.src 32).take 16))
          (if l.sh then st.X >>> 1 else st.X) := by
      rw [nxt, X1]
      apply walkSpec_congr
      intro l2 hl2
      have := hAll l2 hl2
      exact ⟨keep _ _ this.1, by rw [keep _ _ this.2]⟩
    have runEq : run H cd s st (walkOps (l :: L)) = run H cd s st1 (walkOps L) := by
      simp only [walkOps, List.flatMap_cons, run_append, st1]
    refine ⟨?_, ?_, ?_⟩
    · rw [runEq, cL, spec, calls1]; simp [walkSpec]
    · intro l2 h2
      rw [runEq]
      cases L with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h2
        subst h2
        simp only [walkSpec]
        simp only [walkOps, List.flatMap_nil, run_nil]
        exact nxt
      | cons l3 L' =>
        rw [lastL l2 (by simpa [List.getLast?_cons_cons] using h2), spec]
        simp [walkSpec]
    · intro a k h
      simp only [List.all_cons, Bool.and_eq_true] at h
      rw [runEq, fL a k h.2, keep a k h.1]

/-!
## A FORS tree

    let X := mul(x, K)                        -- setX
    mstore(0x52, X)                           -- A's index
    mstore(0x56, mload(sig))                  -- the secret value
    X := shr(1, X)
    12 levels: A → H_1 → … → H_12, the last without the shift
    pop(staticcall(gas(), 2, H_12, 118, tslot, returndatasize()))   -- the root

`tree` shows its calls are the leaf's F over A, as the leaf leaves it, then
the walk's, then H_12's, and the root, the first 16 bytes of that, is at
tslot; nothing else changes but the buffers' writable parts, A's and the
slot's 32 bytes.
-/

/-- The tree heights' buffers: H_1..H_9, then H_10..H_12 in T past the roots. -/
def heights : List Nat := [0x348, 0x3ce, 0x454, 0x4da, 0x560, 0x5e6, 0x66c, 0x6f2, 0x778, 0x2c2, 0x1b6, 0x23c]

/-- The 12 levels of a FORS tree whose signature part is at `sig`. -/
def treeLevels (sig : Nat) : List Lv :=
  (List.range 12).map fun k =>
    { B := (0 :: heights).getD k 0, n := if k = 0 then 102 else 118, B' := heights.getD k 0,
      src := sig + 16 * (k + 1), sh := k != 11 }

def leafOps (X0 : BitVec 256) (sig : Nat) : List Op := [.setX X0, .storeX 0x52, .copy (.lit 0x56) sig, .shr1]

def treeOps (X0 : BitVec 256) (sig tslot : Nat) : List Op :=
  leafOps X0 sig ++ walkOps (treeLevels sig) ++ [.hash 0x23c 118 (.lit tslot) 32]

theorem leaf (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st : St) (X0 : BitVec 256) (sig : Nat)
    (hs : sig + 32 ≤ 0x52 ∨ 0x76 ≤ sig) :
    let st' := run H cd s st (leafOps X0 sig)
    st'.calls = st.calls ∧ st'.X = X0 >>> 1 ∧
      rd st'.mem 0 102 = rd st.mem 0 0x52 ++ (bytes X0).take 4 ++ rd st.mem sig 16 ∧
      ∀ a k, a + k ≤ 0x52 ∨ 0x76 ≤ a → rd st'.mem a k = rd st.mem a k := by
  intro st'
  have hsk : rd (wr st.mem 0x52 (bytes X0)) sig 32 = rd st.mem sig 32 :=
    rd_wr_out _ _ _ _ _ (by simp; omega)
  have hm : st'.mem = wr (wr st.mem 0x52 (bytes X0)) 0x56 (rd st.mem sig 32) := by
    simp only [st', leafOps, run_cons, run_nil, step, Addr.at, hsk]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [hm, show (102 : Nat) = 0x52 + 4 + 16 from rfl, rd_add, rd_add]
    rw [rd_wr_out _ _ _ 0 0x52 (by simp), rd_wr_out _ _ _ 0 0x52 (by simp),
      rd_wr_out _ _ _ (0 + 0x52) 4 (by simp), rd_wr_in _ _ _ (0 + 0x52) 4 (by omega) (by simp),
      rd_wr_in _ _ _ (0 + 0x52 + 4) 16 (by omega) (by simp)]
    simp [rd_take]
  · intro a k h
    rw [hm, rd_wr_out _ _ _ _ _ (by simp; omega), rd_wr_out _ _ _ _ _ (by simp; omega)]

/-- The leaf's writes, A's index and payload (0x52 .. 0x76), miss `k` bytes at `a`. -/
def leafMisses (a k : Nat) : Bool := a + k ≤ 0x52 || 0x76 ≤ a

theorem tree (H : List Byte → List Byte) (cd : Mem) (s : Nat) (hHL : ∀ x, (H x).length = 32)
    (st : St) (X0 : BitVec 256) (sig tslot : Nat)
    (hs : sig + 32 ≤ 0x52 ∨ 0x76 ≤ sig)
    (hg : good (treeLevels sig) = true)
    (hl : (treeLevels sig).all (fun l => leafMisses l.B' 0x52 && leafMisses l.src 32) = true) :
    let st' := run H cd s st (treeOps X0 sig tslot)
    let in0 := rd st.mem 0 0x52 ++ (bytes X0).take 4 ++ rd st.mem sig 16
    let r := walkSpec H (fun a => rd st.mem a 0x52) (fun a => (rd st.mem a 32).take 16)
      (treeLevels sig) in0 (X0 >>> 1)
    st'.calls = st.calls ++ r.1 ++ [r.2] ∧ rd st'.mem tslot 16 = (H r.2).take 16 ∧
      ∀ a k, leafMisses a k = true → (treeLevels sig).all (fun l => l.misses a k) = true →
        (a + k ≤ tslot ∨ tslot + 32 ≤ a) → rd st'.mem a k = rd st.mem a k := by
  intro st' in0 r
  obtain ⟨c0, x0, m0, f0⟩ := leaf H cd s st X0 sig hs
  let stL := run H cd s st (leafOps X0 sig)
  have hin : ∀ l, (treeLevels sig).head? = some l → rd stL.mem l.B l.n = in0 := by
    intro l h
    have : l = { B := 0, n := 102, B' := 0x348, src := sig + 16, sh := true } := by
      simp only [treeLevels, List.range, List.range.loop, List.map, List.head?_cons,
        Option.some.injEq] at h
      rw [← h]; rfl
    subst this
    exact m0
  obtain ⟨cW, lastW, fW⟩ := walk H cd s hHL (treeLevels sig) stL in0 hg hin
  let stW := run H cd s stL (walkOps (treeLevels sig))
  -- the walk read the prefixes and auth nodes the leaf didn't write
  have spec : walkSpec H (fun a => rd stL.mem a 0x52) (fun a => (rd stL.mem a 32).take 16)
      (treeLevels sig) in0 stL.X = r := by
    rw [x0]
    apply walkSpec_congr
    intro l hl2
    have := List.all_eq_true.mp hl l hl2
    simp only [Bool.and_eq_true, leafMisses, Bool.or_eq_true, decide_eq_true_eq] at this
    exact ⟨f0 _ _ this.1, by rw [f0 _ _ this.2]⟩
  have last : rd stW.mem 0x23c 118 = r.2 := by
    rw [← spec]
    exact lastW { B := 0x1b6, n := 118, B' := 0x23c, src := sig + 16 * 12, sh := false } rfl
  have runEq : st' = step H cd s stW (.hash 0x23c 118 (.lit tslot) 32) := by
    simp only [st', treeOps, run_append, run_cons, run_nil, stW, stL]
  refine ⟨?_, ?_, ?_⟩
  · rw [runEq]; simp only [step, last, stW]; rw [cW, spec, c0]
  · rw [runEq]; simp only [step, Addr.at, last]
    rw [rd_wr_in _ _ _ _ _ (Nat.le_refl _) (by simp [hHL])]
    simp [List.take_take]
  · intro a k h1 h2 h3
    rw [runEq]; simp only [step, Addr.at]
    rw [rd_wr_out _ _ _ _ _ (by simp [hHL]; omega), fW a k h2]
    simp only [leafMisses, Bool.or_eq_true, decide_eq_true_eq] at h1
    exact f0 a k h1

/-- The address conditions of `tree` hold for every tree's signature part,
at 0x7fe + 208 · j for its place j < 4 in its chunk of SIG. -/
theorem tree_addresses : ∀ j < 4,
    let sig := 0x7fe + 208 * j
    (sig + 32 ≤ 0x52 ∨ 0x76 ≤ sig) ∧ good (treeLevels sig) = true ∧
      (treeLevels sig).all (fun l => leafMisses l.B' 0x52 && leafMisses l.src 32) = true := by
  decide

/-- Tree i's place in its chunk of SIG: the chunks hold trees 0-3, 4-7,
8-10 and 11-13. -/
def sigSlot (i : Nat) : Nat := if i < 8 then i % 4 else if i < 11 then i - 8 else i - 11

/-- Tree i: its multiplier, its signature part in SIG, its root's slot in T. -/
def forsTree (md : BitVec 256) (i : Nat) : List Op :=
  treeOps (Model.forsX i md) (0x7fe + 208 * sigSlot i) (0xd6 + 16 * i)

/-- Each of the 14 blocks of the generated FORS section (Model.forsOps is
them, in source order, with the prefills, the chunks of the signature
copied into SIG between them, and T_k after) is tree i: its multiplier,
its signature part at 0x7fe + 208 · sigSlot i, its root's slot 0xd6 + 16 i. -/
theorem forsBlock0 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock0 pk md idxTree idxLeaf = forsTree md 0 := rfl
theorem forsBlock1 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock1 pk md idxTree idxLeaf = forsTree md 1 := rfl
theorem forsBlock2 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock2 pk md idxTree idxLeaf = forsTree md 2 := rfl
theorem forsBlock3 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock3 pk md idxTree idxLeaf = forsTree md 3 := rfl
theorem forsBlock4 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock4 pk md idxTree idxLeaf = forsTree md 4 := rfl
theorem forsBlock5 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock5 pk md idxTree idxLeaf = forsTree md 5 := rfl
theorem forsBlock6 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock6 pk md idxTree idxLeaf = forsTree md 6 := rfl
theorem forsBlock7 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock7 pk md idxTree idxLeaf = forsTree md 7 := rfl
theorem forsBlock8 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock8 pk md idxTree idxLeaf = forsTree md 8 := rfl
theorem forsBlock9 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock9 pk md idxTree idxLeaf = forsTree md 9 := rfl
theorem forsBlock10 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock10 pk md idxTree idxLeaf = forsTree md 10 := rfl
theorem forsBlock11 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock11 pk md idxTree idxLeaf = forsTree md 11 := rfl
theorem forsBlock12 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock12 pk md idxTree idxLeaf = forsTree md 12 := rfl
theorem forsBlock13 (pk md idxTree idxLeaf : BitVec 256) :
    Model.forsOpsBlock13 pk md idxTree idxLeaf = forsTree md 13 := rfl

/-!
## The 14 trees

What each tree hashes, in terms of the memory the prefills leave (`memP`:
the buffers' seed, padding and ADRSc prefixes) and the calldata (`cd`, the
signature at `s`): tree i's secret value and authentication nodes are the
signature's bytes at s + 16 + 208 · i, as FIPS 205 lays SIG_FORS out.
-/

/-- Where tree i's part of the signature is in SIG. -/
def sigAt (i : Nat) : Nat := 0x7fe + 208 * sigSlot i

/-- What tree i hashes: the walk's inputs, then the last level's, whose
hash's first 16 bytes are its root. -/
def treeSpec (H : List Byte → List Byte) (cd memP : Mem) (s : Nat) (md : BitVec 256) (i : Nat) :
    List (List Byte) × List Byte :=
  let X0 := Model.forsX i md
  let in0 := rd memP 0 0x52 ++ (bytes X0).take 4 ++ rd cd (s + 16 + 208 * i) 16
  walkSpec H (fun a => rd memP a 0x52) (fun a => rd cd (s + 16 + 208 * i + (a - sigAt i)) 16)
    (treeLevels (sigAt i)) in0 (X0 >>> 1)

def treeCalls (H : List Byte → List Byte) (cd memP : Mem) (s : Nat) (md : BitVec 256) (i : Nat) :
    List (List Byte) :=
  (treeSpec H cd memP s md i).1 ++ [(treeSpec H cd memP s md i).2]

def rootOf (H : List Byte → List Byte) (cd memP : Mem) (s : Nat) (md : BitVec 256) (i : Nat) :
    List Byte := (H (treeSpec H cd memP s md i).2).take 16

/-- A sub-window of two equal windows is equal. -/
theorem rd_sub (m : Mem) (a n j k : Nat) (hjk : j + k ≤ n) :
    rd m (a + j) k = ((rd m a n).drop j).take k := by
  apply List.ext_getElem
  · simp; omega
  · intro x h1 h2
    simp only [rd, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    congr 1; omega

theorem rd_win (m m' : Mem) (a b n j k : Nat) (h : rd m a n = rd m' b n) (hjk : j + k ≤ n) :
    rd m (a + j) k = rd m' (b + j) k := by
  rw [rd_sub m a n j k hjk, rd_sub m' b n j k hjk, h]

theorem treeLevels_mem (sig : Nat) (l : Lv) (h : l ∈ treeLevels sig) :
    ∃ k < 12, l.B' = heights.getD k 0 ∧ l.src = sig + 16 * (k + 1) := by
  simp only [treeLevels, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, rfl, rfl⟩

/-- The buffers whose prefixes the trees read. -/
def prefixes : List Nat := 0 :: heights

theorem heights_mem : ∀ k < 12, heights.getD k 0 ∈ prefixes := by decide

theorem treeStep (H : List Byte → List Byte) (cd : Mem) (s : Nat) (hHL : ∀ x, (H x).length = 32)
    (memP : Mem) (md : BitVec 256) (i : Nat) (hi : i < 14) (st : St)
    (hPre : ∀ B ∈ prefixes, rd st.mem B 0x52 = rd memP B 0x52)
    (hSig : rd st.mem (sigAt i) 208 = rd cd (s + 16 + 208 * i) 208) :
    let st' := run H cd s st (forsTree md i)
    st'.calls = st.calls ++ treeCalls H cd memP s md i ∧
      rd st'.mem (0xd6 + 16 * i) 16 = rootOf H cd memP s md i ∧
      ∀ a k, leafMisses a k = true → (treeLevels (sigAt i)).all (fun l => l.misses a k) = true →
        (a + k ≤ 0xd6 + 16 * i ∨ 0xd6 + 16 * i + 32 ≤ a) → rd st'.mem a k = rd st.mem a k := by
  intro st'
  have hslot : sigSlot i < 4 := by unfold sigSlot; split <;> (try split) <;> omega
  obtain ⟨hs, hg, hl⟩ := tree_addresses (sigSlot i) hslot
  obtain ⟨c, root, fr⟩ := tree H cd s hHL st (Model.forsX i md) (sigAt i) (0xd6 + 16 * i) hs hg hl
  -- the tree's reads, in terms of memP and the calldata
  have spec : walkSpec H (fun a => rd st.mem a 0x52) (fun a => (rd st.mem a 32).take 16)
      (treeLevels (sigAt i))
      (rd st.mem 0 0x52 ++ (bytes (Model.forsX i md)).take 4 ++ rd st.mem (sigAt i) 16)
      (Model.forsX i md >>> 1) = treeSpec H cd memP s md i := by
    have h0 : rd st.mem 0 0x52 = rd memP 0 0x52 := hPre 0 (by simp [prefixes])
    have hsk : rd st.mem (sigAt i) 16 = rd cd (s + 16 + 208 * i) 16 := by
      simpa using rd_win _ _ _ _ _ 0 16 hSig (by omega)
    rw [h0, hsk]
    apply walkSpec_congr
    intro l hl2
    obtain ⟨k, hk, hB, hsrc⟩ := treeLevels_mem _ l hl2
    refine ⟨hPre _ ?_, ?_⟩
    · rw [hB]; exact heights_mem k hk
    · rw [rd_take _ _ _ _ (by omega), hsrc,
        rd_win _ _ _ _ _ (16 * (k + 1)) 16 hSig (by omega)]
      congr 1; omega
  have e : st' = run H cd s st (treeOps (Model.forsX i md) (sigAt i) (0xd6 + 16 * i)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, c, spec]; simp [treeCalls, List.append_assoc]
  · rw [e, root, spec]; rfl
  · intro a k h1 h2 h3; rw [e]; exact fr a k h1 h2 h3

/-- SIG's chunks: which one holds tree i, where in the signature it starts,
how long it is. -/
def chunkOf (i : Nat) : Nat := if i < 4 then 0 else if i < 8 then 1 else if i < 11 then 2 else 3
def chunkOff : Nat → Nat | 0 => 16 | 1 => 848 | 2 => 1680 | _ => 2304
def chunkLen : Nat → Nat | 0 => 832 | 1 => 832 | _ => 624

/-- Tree i's writes miss `k` bytes at `a`. -/
def treeMisses (i a k : Nat) : Bool :=
  leafMisses a k && (treeLevels (sigAt i)).all (fun l => l.misses a k) &&
    (a + k ≤ 0xd6 + 16 * i || 0xd6 + 16 * i + 32 ≤ a)

/-- What the trees don't write, checked for each: the prefixes while a tree
remains to read them (tree 13's root spills over H_11's seed, read no
more), T's prefix, the roots before, and the chunk of SIG; and where tree
i's part of the signature is in its chunk. -/
theorem frame_facts : ∀ i < 14,
    (i + 1 < 14 → prefixes.all (fun B => treeMisses i B 0x52) = true) ∧
      treeMisses i 0x80 0x36 = true ∧
      (List.range i).all (fun j => treeMisses i (0xd6 + 16 * j) 16) = true ∧
      treeMisses i 0x7fe (chunkLen (chunkOf i)) = true ∧
      208 * sigSlot i + 208 ≤ chunkLen (chunkOf i) ∧
      chunkOff (chunkOf i) + 208 * sigSlot i = 16 + 208 * i := by
  decide

/-- After the first i trees: the prefixes as the prefills left them (while
trees remain), T's prefix too, the i roots in their slots, and the calls
the trees made. -/
structure Inv (H : List Byte → List Byte) (cd memP : Mem) (s : Nat) (md : BitVec 256)
    (base : List (List Byte)) (st : St) (i : Nat) : Prop where
  pre : i < 14 → ∀ B ∈ prefixes, rd st.mem B 0x52 = rd memP B 0x52
  tk : rd st.mem 0x80 0x36 = rd memP 0x80 0x36
  roots : ∀ j < i, rd st.mem (0xd6 + 16 * j) 16 = rootOf H cd memP s md j
  calls : st.calls = base ++ (List.range i).flatMap (treeCalls H cd memP s md)

/-- SIG holds chunk c of the signature. -/
def SigOK (cd : Mem) (s : Nat) (st : St) (c : Nat) : Prop :=
  rd st.mem 0x7fe (chunkLen c) = rd cd (s + chunkOff c) (chunkLen c)

theorem treeInv (H : List Byte → List Byte) (cd : Mem) (s : Nat) (hHL : ∀ x, (H x).length = 32)
    (memP : Mem) (md : BitVec 256) (base : List (List Byte)) (i : Nat) (hi : i < 14) (st : St)
    (hI : Inv H cd memP s md base st i) (hS : SigOK cd s st (chunkOf i)) :
    Inv H cd memP s md base (run H cd s st (forsTree md i)) (i + 1) ∧
      SigOK cd s (run H cd s st (forsTree md i)) (chunkOf i) := by
  obtain ⟨fPre, fTk, fRoots, fSig, fIn, fOff⟩ := frame_facts i hi
  have hSig : rd st.mem (sigAt i) 208 = rd cd (s + 16 + 208 * i) 208 := by
    have := rd_win _ _ _ _ _ (208 * sigSlot i) 208 hS fIn
    simp only [sigAt]; rw [this, Nat.add_assoc, fOff, ← Nat.add_assoc]
  obtain ⟨c, root, fr⟩ := treeStep H cd s hHL memP md i hi st (hI.pre hi) hSig
  have keep : ∀ a k, treeMisses i a k = true →
      rd (run H cd s st (forsTree md i)).mem a k = rd st.mem a k := by
    intro a k h
    simp only [treeMisses, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact fr a k h.1.1 h.1.2 h.2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro hi1 B hB
    rw [keep B 0x52 (List.all_eq_true.mp (fPre hi1) B hB), hI.pre hi B hB]
  · rw [keep _ _ fTk, hI.tk]
  · intro j hj
    by_cases hji : j < i
    · rw [keep _ _ (List.all_eq_true.mp fRoots j (List.mem_range.mpr hji)), hI.roots j hji]
    · have : j = i := by omega
      subst this; exact root
  · rw [c, hI.calls, List.range_succ, List.flatMap_append]; simp
  · unfold SigOK; rw [keep _ _ fSig]; exact hS

theorem copyInv (H : List Byte → List Byte) (cd : Mem) (s : Nat) (memP : Mem) (md : BitVec 256)
    (base : List (List Byte)) (i c : Nat) (hi : i ≤ 14) (st : St) (hI : Inv H cd memP s md base st i)
    (hfar : ∀ B ∈ prefixes, B + 0x52 ≤ 0x7fe) :
    Inv H cd memP s md base (run H cd s st [.cdcopy 0x7fe (chunkOff c) (chunkLen c)]) i ∧
      SigOK cd s (run H cd s st [.cdcopy 0x7fe (chunkOff c) (chunkLen c)]) c := by
  simp only [run_cons, run_nil, step]
  have keep : ∀ a k, a + k ≤ 0x7fe → rd (wr st.mem 0x7fe (rd cd (s + chunkOff c) (chunkLen c))) a k =
      rd st.mem a k := fun a k h => rd_wr_out _ _ _ _ _ (Or.inl h)
  refine ⟨⟨?_, ?_, ?_, hI.calls⟩, ?_⟩
  · intro hi B hB; rw [keep _ _ (hfar B hB), hI.pre hi B hB]
  · rw [keep _ _ (by omega), hI.tk]
  · intro j hj
    rw [keep _ _ (by omega), hI.roots j hj]
  · unfold SigOK
    have := rd_wr_self st.mem 0x7fe (rd cd (s + chunkOff c) (chunkLen c))
    simpa using this

theorem rd_wr_self' (m : Mem) (a : Nat) (bs : List Byte) (n : Nat) (h : bs.length = n) :
    rd (wr m a bs) a n = bs := by subst h; exact rd_wr_self m a bs

theorem prefixes_far : ∀ B ∈ prefixes, B + 0x52 ≤ 0x7fe := by decide

/-- `n` slots of 16 bytes from `a`, read at once. -/
theorem rd_slots (m : Mem) (a : Nat) (R : Nat → List Byte) :
    ∀ n, (∀ j < n, rd m (a + 16 * j) 16 = R j) → rd m a (16 * n) = (List.range n).flatMap R
  | 0, _ => rfl
  | n + 1, h => by
    rw [show 16 * (n + 1) = 16 * n + 16 by omega, rd_add, rd_slots m a R n (fun j hj => h j (by omega)),
      h n (by omega), List.range_succ, List.flatMap_append]
    simp

/-- The prefills write no hash, and leave SIG holding the first chunk. -/
theorem seg0 (H : List Byte → List Byte) (cd : Mem) (s : Nat) (st0 : St) (pk md idxTree idxLeaf : BitVec 256) :
    (run H cd s st0 (Model.forsOpsSeg0 pk md idxTree idxLeaf)).calls = st0.calls ∧
      SigOK cd s (run H cd s st0 (Model.forsOpsSeg0 pk md idxTree idxLeaf)) 0 := by
  simp only [Model.forsOpsSeg0, run_cons, run_nil]
  refine ⟨by simp only [step], ?_⟩
  unfold SigOK
  simp only [step, chunkLen, chunkOff]
  exact rd_wr_self' _ _ _ _ (rd_length _ _ _)

/-- T_k: the FORS_ROOTS address, then the hash over T: T's prefix, the
address and the 14 roots. -/
theorem tkStep (H : List Byte → List Byte) (cd : Mem) (s : Nat) (memP : Mem) (md : BitVec 256)
    (base : List (List Byte)) (idxTree idxLeaf pk : BitVec 256) (st : St)
    (I : Inv H cd memP s md base st 14) :
    (run H cd s st (Model.forsOpsSeg4 pk md idxTree idxLeaf)).calls =
      base ++ (List.range 14).flatMap (treeCalls H cd memP s md) ++
        [rd memP 0x80 0x36 ++ bytes (Model.forsRootsAdrs idxTree idxLeaf) ++
          (List.range 14).flatMap (rootOf H cd memP s md)] := by
  simp only [Model.forsOpsSeg4, run_cons, run_nil, step, Addr.at]
  rw [I.calls]
  have hT : rd (wr st.mem 0xb6 (bytes (Model.forsRootsAdrs idxTree idxLeaf))) 0x80 310 =
      rd memP 0x80 0x36 ++ bytes (Model.forsRootsAdrs idxTree idxLeaf) ++
        (List.range 14).flatMap (rootOf H cd memP s md) := by
    rw [show (310 : Nat) = 0x36 + 32 + 16 * 14 from rfl, rd_add, rd_add,
      rd_wr_out _ _ _ 0x80 0x36 (by simp), rd_wr_in _ _ _ (0x80 + 0x36) 32 (by omega) (by simp),
      rd_wr_out _ _ _ (0x80 + 0x36 + 32) (16 * 14) (by simp), I.tk,
      rd_slots _ _ _ 14 (fun j hj => I.roots j hj)]
    simp [List.take_of_length_le]
  simp only [Model.forsRootsAdrs] at hT ⊢
  rw [hT]

/-- **The FORS section.** Run from any state, with any hash function H,
the verifier's FORS code (Model.forsOps, generated) makes exactly these
SHA-256 calls: each of the 14 trees' 13 (`treeCalls`: F over its secret
value, then each level over the buffer's prefix, the tree index and the
node and authentication node in FIPS 205's order, its secret value and
authentication nodes the signature's bytes at s + 16 + 208 · i), then T_k
over T's prefix, the FORS_ROOTS address and the 14 roots. `memP` is the
memory the prefills leave, whose buffer prefixes the trees read. -/
theorem fors (H : List Byte → List Byte) (cd : Mem) (s : Nat) (hHL : ∀ x, (H x).length = 32)
    (st0 : St) (pk md idxTree idxLeaf : BitVec 256) :
    let memP := (run H cd s st0 (Model.forsOpsSeg0 pk md idxTree idxLeaf)).mem
    (run H cd s st0 (Model.forsOps pk md idxTree idxLeaf)).calls =
      st0.calls ++ (List.range 14).flatMap (treeCalls H cd memP s md) ++
        [rd memP 0x80 0x36 ++ bytes (Model.forsRootsAdrs idxTree idxLeaf) ++
          (List.range 14).flatMap (rootOf H cd memP s md)] := by
  intro memP
  obtain ⟨c0, S⟩ := seg0 H cd s st0 pk md idxTree idxLeaf
  have I : Inv H cd memP s md st0.calls (run H cd s st0 (Model.forsOpsSeg0 pk md idxTree idxLeaf)) 0 :=
    ⟨fun _ _ _ => rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _), by simp [c0]⟩
  simp only [Model.forsOps, forsBlock0, forsBlock1, forsBlock2, forsBlock3, forsBlock4, forsBlock5,
    forsBlock6, forsBlock7, forsBlock8, forsBlock9, forsBlock10, forsBlock11, forsBlock12, forsBlock13,
    run_append]
  -- the copies between the chunks, as copyInv states them
  have e1 : Model.forsOpsSeg1 pk md idxTree idxLeaf = [.cdcopy 0x7fe (chunkOff 1) (chunkLen 1)] := rfl
  have e2 : Model.forsOpsSeg2 pk md idxTree idxLeaf = [.cdcopy 0x7fe (chunkOff 2) (chunkLen 2)] := rfl
  have e3 : Model.forsOpsSeg3 pk md idxTree idxLeaf = [.cdcopy 0x7fe (chunkOff 3) (chunkLen 3)] := rfl
  rw [e1, e2, e3]
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 0 (by decide) _ I S
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 1 (by decide) _ I S
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 2 (by decide) _ I S
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 3 (by decide) _ I S
  obtain ⟨I, S⟩ := copyInv H cd s memP md st0.calls 4 1 (by decide) _ I prefixes_far
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 4 (by decide) _ I S
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 5 (by decide) _ I S
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 6 (by decide) _ I S
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 7 (by decide) _ I S
  obtain ⟨I, S⟩ := copyInv H cd s memP md st0.calls 8 2 (by decide) _ I prefixes_far
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 8 (by decide) _ I S
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 9 (by decide) _ I S
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 10 (by decide) _ I S
  obtain ⟨I, S⟩ := copyInv H cd s memP md st0.calls 11 3 (by decide) _ I prefixes_far
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 11 (by decide) _ I S
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 12 (by decide) _ I S
  obtain ⟨I, S⟩ := treeInv H cd s hHL memP md st0.calls 13 (by decide) _ I S
  exact tkStep H cd s memP md st0.calls idxTree idxLeaf pk _ I

end Layout
