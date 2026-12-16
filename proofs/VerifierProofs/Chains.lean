import VerifierProofs.Bytecode

/-!
# The WOTS+ chains' bytecode

Each of a layer's 35 chains is a `verbatim` block of raw bytecode. Here is
`script/check_chains.py`'s template for them, in Lean (`chainB`, `chain32B`),
and what running it does (Bytecode.lean's semantics), for every digit:
`chain_run` and `chain32_run`. The blocks the verifier holds are the
template's, byte for byte (ChainLayout.lean checks each against it by
evaluation), so these theorems are about the verifier's own bytes.

A chain hashes in buffer W: its input is the 102 bytes from 0x01, ADRSc's
last byte, the hash address, at 0x56, the payload at 0x57. A step writes
its hash address at 0x56 and calls SHA-256 on W, its output over the
payload (`wStep`); the last step's output goes to the chain's slot tp in T
instead. A chain entered at the step with hash address j runs steps j..14
(`wRun`); one with digit 15 runs none and copies the payload to tp.
-/
namespace Chains
open Mem Bytecode

/-! ## The template (check_chains.py's `step`, `chain` and `chain32`) -/

/-- A step's hash-address write: `CALLVALUE PUSH2 0x0056 MSTORE8` for 0,
`PUSH2 0x0056 MSTORE8` for 1 (the flag, 1, is the address),
`PUSH1 j PUSH1 0x56 MSTORE8` for the rest. -/
def addrB (j : Nat) : List Byte :=
  if j = 0 then [0x34, 0x61, 0x00, 0x56, 0x53]
  else if j = 1 then [0x61, 0x00, 0x56, 0x53]
  else [0x60, BitVec.ofNat 8 j, 0x60, 0x56, 0x53]

/-- A step's call, `staticcall(gas(), 2, f, 102, out, 32)`: for hash
address 1 its arguments pushed in order (`RETURNDATASIZE PUSH1 0x57 PUSH1
0x66 PUSH1 1 PUSH1 2 GAS STATICCALL`), else `PUSH1 0x57` (or `PUSH2 out`
for the chain's end) `PUSH1 0x66 RETURNDATASIZE SWAP3 PUSH1 2 GAS
STATICCALL`. -/
def callB (j tp : Nat) : List Byte :=
  if j = 1 then [0x3d, 0x60, 0x57, 0x60, 0x66, 0x60, 0x01, 0x60, 0x02, 0x5a, 0xfa]
  else (if j = 14 then [0x61, BitVec.ofNat 8 (tp / 256), BitVec.ofNat 8 tp] else [0x60, 0x57]) ++
    [0x60, 0x66, 0x3d, 0x92, 0x60, 0x02, 0x5a, 0xfa]

/-- The step with hash address j, with or without a JUMPDEST first; the
last, 14, writes its output to tp. -/
def stepB (jd : Bool) (j tp : Nat) : List Byte := (if jd then [0x5b] else []) ++ addrB j ++ callB j tp

/-- Where step j's output goes: the payload, or for the last step, tp. -/
def outOf (tp j : Nat) : Nat := if j = 14 then tp else 0x57

/-- Chains 0..31, 33 and 34, for T slot tp: `PC ADD JUMP` to the entry
offset; at 3, digit 15's path (`JUMPDEST PUSH1 0x57 MLOAD PUSH2 tp MSTORE
PC PUSH1 249 ADD JUMP`, then 3 INVALIDs); at 19 + 16 j the step with hash
address j; at 260 a JUMPDEST. -/
def chainB (tp : Nat) : List Byte :=
  [0x58, 0x01, 0x56, 0x5b, 0x60, 0x57, 0x51, 0x61, BitVec.ofNat 8 (tp / 256), BitVec.ofNat 8 tp, 0x52,
    0x58, 0x60, 249, 0x01, 0x56, 0xfe, 0xfe, 0xfe] ++
  (List.range 15).flatMap (fun j => stepB true j tp) ++ [0x5b]

/-- Chain 32: `PC PUSH1 20 ADD JUMPI`, then the 15 steps with a JUMPDEST
only on the step with hash address 1, at 20. -/
def chain32B (tp : Nat) : List Byte :=
  [0x58, 0x60, 20, 0x01, 0x57] ++ (List.range 15).flatMap (fun j => stepB (j == 1) j tp)

/-! ## What the steps do -/

/-- A step: hash address j at 0x56, then SHA-256 of W's 102 bytes from
0x01, its 32 bytes to `out`. The new memory, and the call's input. -/
def wStep (H : List Byte → List Byte) (m : Mem) (j : Nat) (out : Nat) : Mem × List Byte :=
  let m1 := wr m 0x56 [BitVec.ofNat 8 j]
  (wr m1 out ((H (rd m1 1 102)).take 32), rd m1 1 102)

/-- The last n steps, hash addresses 15 − n .. 14, the last one's output
to tp: the memory they leave, and their calls' inputs. -/
def wRun (H : List Byte → List Byte) (tp : Nat) : Nat → Mem → Mem × List (List Byte)
  | 0, m => (m, [])
  | n + 1, m =>
    let r := wStep H m (14 - n) (outOf tp (14 - n))
    let q := wRun H tp n r.1
    (q.1, r.2 :: q.2)

/-! ## The pieces, run -/

macro "nrm" : tactic => `(tactic| try simp only [Nat.add_assoc, Nat.reduceAdd])

section
variable (H : List Byte → List Byte) (code : List Byte) {pc : Nat} {s : List (BitVec 256)} {m : Mem}
  {c : List (List Byte)}

theorem window_sub {code l : List Byte} {pc n : Nat} (h : (code.drop pc).take n = l) (k n' : Nat)
    (hk : k + n' ≤ n) : (code.drop (pc + k)).take n' = (l.drop k).take n' := by
  subst h
  rw [List.drop_take, List.take_take, ← List.drop_drop, Nat.min_eq_left (by omega)]

theorem toNat_byte (v : Nat) (h : v < 256) : (BitVec.ofNat 8 v).toNat = v := by
  simp [BitVec.toNat_ofNat]; omega

/-- Hash address j ≥ 2: `PUSH1 j PUSH1 0x56 MSTORE8`. -/
theorem run_addr (j : Nat) (hj : j < 256) (hpc : pc + 5 ≤ code.length)
    (hw : (code.drop pc).take 5 = [0x60, BitVec.ofNat 8 j, 0x60, 0x56, 0x53]) (r : Nat) :
    exec H code ⟨pc, s, m, c, r⟩ = exec H code ⟨pc + 5, s, wr m 0x56 [BitVec.ofNat 8 j], c, r⟩ := by
  have g := fun k hk => getD_window code _ pc 5 k hw hk
  have g0 := Nat.add_zero pc ▸ g 0 (by omega)
  refine (x_push1 H code _ (by omega) g0 (g 1 (by omega))).trans ?_
  refine (x_push1 H code _ (by omega) (g 2 (by omega)) (g 3 (by omega))).trans ?_
  refine (x_mstore8 H code _ _ (by omega) (g 4 (by omega))).trans ?_
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp [toNat_byte j hj]

/-- Hash address 0: `CALLVALUE PUSH2 0x0056 MSTORE8`. -/
theorem run_addr0 (hpc : pc + 5 ≤ code.length) (hw : (code.drop pc).take 5 = [0x34, 0x61, 0x00, 0x56, 0x53])
    (r : Nat) :
    exec H code ⟨pc, s, m, c, r⟩ = exec H code ⟨pc + 5, s, wr m 0x56 [BitVec.ofNat 8 0], c, r⟩ := by
  have g := fun k hk => getD_window code _ pc 5 k hw hk
  have g0 := Nat.add_zero pc ▸ g 0 (by omega)
  refine (x_callvalue H code (by omega) g0).trans ?_
  refine (x_push2 H code _ _ (by omega) (g 1 (by omega)) (g 2 (by omega)) (g 3 (by omega))).trans ?_
  refine (x_mstore8 H code _ _ (by omega) (g 4 (by omega))).trans ?_
  rfl

/-- Hash address 1: `PUSH2 0x0056 MSTORE8`, the flag 1 the value. -/
theorem run_addr1 (hpc : pc + 4 ≤ code.length) (hw : (code.drop pc).take 4 = [0x61, 0x00, 0x56, 0x53])
    (r : Nat) :
    exec H code ⟨pc, 1 :: s, m, c, r⟩ = exec H code ⟨pc + 4, s, wr m 0x56 [BitVec.ofNat 8 1], c, r⟩ := by
  have g := fun k hk => getD_window code _ pc 4 k hw hk
  have g0 := Nat.add_zero pc ▸ g 0 (by omega)
  refine (x_push2 H code _ _ (by omega) g0 (g 1 (by omega)) (g 2 (by omega))).trans ?_
  refine (x_mstore8 H code _ _ (by omega) (g 3 (by omega))).trans ?_
  rfl

/-- The call, output to the payload: `PUSH1 0x57 PUSH1 0x66 RETURNDATASIZE
SWAP3 PUSH1 2 GAS STATICCALL`. -/
theorem run_call57 (hpc : pc + 10 ≤ code.length)
    (hw : (code.drop pc).take 10 = [0x60, 0x57, 0x60, 0x66, 0x3d, 0x92, 0x60, 0x02, 0x5a, 0xfa]) :
    exec H code ⟨pc, 1 :: s, m, c, 32⟩ =
      exec H code ⟨pc + 10, 1 :: s, wr m 0x57 ((H (rd m 1 102)).take 32), c ++ [rd m 1 102], 32⟩ := by
  have g := fun k hk => getD_window code _ pc 10 k hw hk
  have g0 := Nat.add_zero pc ▸ g 0 (by omega)
  refine (x_push1 H code _ (by omega) g0 (g 1 (by omega))).trans ?_
  refine (x_push1 H code _ (by omega) (g 2 (by omega)) (g 3 (by omega))).trans ?_
  refine (x_rds H code (by omega) (g 4 (by omega))).trans ?_
  refine (x_swap3 H code _ _ _ _ (by omega) (g 5 (by omega))).trans ?_
  refine (x_push1 H code _ (by omega) (g 6 (by omega)) (g 7 (by omega))).trans ?_
  refine (x_gas H code (by omega) (g 8 (by omega))).trans ?_
  refine (x_staticcall H code _ _ _ _ _ (by omega) (g 9 (by omega))).trans ?_
  rfl

/-- The call, output to tp: `PUSH2 tp PUSH1 0x66 RETURNDATASIZE SWAP3
PUSH1 2 GAS STATICCALL`. -/
theorem run_callTp (tp : Nat) (htp : tp < 65536) (hpc : pc + 11 ≤ code.length)
    (hw : (code.drop pc).take 11 = [0x61, BitVec.ofNat 8 (tp / 256), BitVec.ofNat 8 tp, 0x60, 0x66, 0x3d,
      0x92, 0x60, 0x02, 0x5a, 0xfa]) :
    exec H code ⟨pc, 1 :: s, m, c, 32⟩ =
      exec H code ⟨pc + 11, 1 :: s, wr m tp ((H (rd m 1 102)).take 32), c ++ [rd m 1 102], 32⟩ := by
  have g := fun k hk => getD_window code _ pc 11 k hw hk
  have g0 := Nat.add_zero pc ▸ g 0 (by omega)
  refine (x_push2 H code _ _ (by omega) g0 (g 1 (by omega)) (g 2 (by omega))).trans ?_
  refine (x_push1 H code _ (by omega) (g 3 (by omega)) (g 4 (by omega))).trans ?_
  refine (x_rds H code (by omega) (g 5 (by omega))).trans ?_
  refine (x_swap3 H code _ _ _ _ (by omega) (g 6 (by omega))).trans ?_
  refine (x_push1 H code _ (by omega) (g 7 (by omega)) (g 8 (by omega))).trans ?_
  refine (x_gas H code (by omega) (g 9 (by omega))).trans ?_
  refine (x_staticcall H code _ _ _ _ _ (by omega) (g 10 (by omega))).trans ?_
  have : (BitVec.ofNat 256 ((BitVec.ofNat 8 (tp / 256)).toNat * 256 + (BitVec.ofNat 8 tp).toNat)).toNat = tp := by
    simp [BitVec.toNat_ofNat]; omega
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [this]
  rfl

/-- The call for hash address 1: `RETURNDATASIZE PUSH1 0x57 PUSH1 0x66
PUSH1 1 PUSH1 2 GAS STATICCALL`. -/
theorem run_call1 (hpc : pc + 11 ≤ code.length)
    (hw : (code.drop pc).take 11 = [0x3d, 0x60, 0x57, 0x60, 0x66, 0x60, 0x01, 0x60, 0x02, 0x5a, 0xfa]) :
    exec H code ⟨pc, s, m, c, 32⟩ =
      exec H code ⟨pc + 11, 1 :: s, wr m 0x57 ((H (rd m 1 102)).take 32), c ++ [rd m 1 102], 32⟩ := by
  have g := fun k hk => getD_window code _ pc 11 k hw hk
  have g0 := Nat.add_zero pc ▸ g 0 (by omega)
  refine (x_rds H code (by omega) g0).trans ?_
  refine (x_push1 H code _ (by omega) (g 1 (by omega)) (g 2 (by omega))).trans ?_
  refine (x_push1 H code _ (by omega) (g 3 (by omega)) (g 4 (by omega))).trans ?_
  refine (x_push1 H code _ (by omega) (g 5 (by omega)) (g 6 (by omega))).trans ?_
  refine (x_push1 H code _ (by omega) (g 7 (by omega)) (g 8 (by omega))).trans ?_
  refine (x_gas H code (by omega) (g 9 (by omega))).trans ?_
  refine (x_staticcall H code _ _ _ _ _ (by omega) (g 10 (by omega))).trans ?_
  rfl

/-- A step's body, hash address j < 15 and its call. -/
theorem run_body (j tp : Nat) (hj : j < 15) (htp : tp < 65536)
    (hpc : pc + (addrB j ++ callB j tp).length ≤ code.length)
    (hw : (code.drop pc).take (addrB j ++ callB j tp).length = addrB j ++ callB j tp) :
    exec H code ⟨pc, 1 :: s, m, c, 32⟩ =
      exec H code ⟨pc + (addrB j ++ callB j tp).length, 1 :: s, (wStep H m j (outOf tp j)).1,
        c ++ [(wStep H m j (outOf tp j)).2], 32⟩ := by
  by_cases h0 : j = 0
  · subst h0
    have hl : (addrB 0 ++ callB 0 tp).length = 15 := rfl
    rw [hl] at hpc hw ⊢
    refine (run_addr0 H code (by omega) ((window_sub hw 0 5 (by omega)).trans rfl) _).trans ?_
    refine (run_call57 H code (by omega) ((window_sub hw 5 10 (by omega)).trans rfl)).trans ?_
    rfl
  by_cases h1 : j = 1
  · subst h1
    have hl : (addrB 1 ++ callB 1 tp).length = 15 := rfl
    rw [hl] at hpc hw ⊢
    refine (run_addr1 H code (by omega) ((window_sub hw 0 4 (by omega)).trans rfl) _).trans ?_
    refine (run_call1 H code (by omega) ((window_sub hw 4 11 (by omega)).trans rfl)).trans ?_
    rfl
  by_cases h14 : j = 14
  · subst h14
    have hl : (addrB 14 ++ callB 14 tp).length = 16 := by
      simp [addrB, callB]
    rw [hl] at hpc hw ⊢
    have w1 := window_sub hw 0 5 (by omega)
    have w2 := window_sub hw 5 11 (by omega)
    simp only [addrB, callB, ↓reduceIte, Nat.reduceEqDiff, Nat.add_zero, List.cons_append, List.nil_append,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero] at w1 w2
    rw [run_addr H code 14 (by omega) (by omega) w1, run_callTp H code tp htp (by omega) w2]
    simp [wStep, outOf]
  · have hl : (addrB j ++ callB j tp).length = 15 := by
      simp [addrB, callB, h0, h1, h14]
    rw [hl] at hpc hw ⊢
    have w1 := window_sub hw 0 5 (by omega)
    have w2 := window_sub hw 5 10 (by omega)
    simp only [addrB, callB, h0, h1, h14, ↓reduceIte, Nat.add_zero, List.cons_append, List.nil_append,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero] at w1 w2
    rw [run_addr H code j (by omega) (by omega) w1, run_call57 H code (by omega) w2]
    simp [wStep, outOf, h14]

/-- A step, with or without its JUMPDEST. -/
theorem run_step (jd : Bool) (j tp : Nat) (hj : j < 15) (htp : tp < 65536)
    (hpc : pc + (stepB jd j tp).length ≤ code.length)
    (hw : (code.drop pc).take (stepB jd j tp).length = stepB jd j tp) :
    exec H code ⟨pc, 1 :: s, m, c, 32⟩ =
      exec H code ⟨pc + (stepB jd j tp).length, 1 :: s, (wStep H m j (outOf tp j)).1,
        c ++ [(wStep H m j (outOf tp j)).2], 32⟩ := by
  cases jd
  · simp only [stepB, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hpc hw ⊢
    exact run_body H code j tp hj htp hpc hw
  · simp only [stepB, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons] at hpc hw ⊢
    have g0 := Nat.add_zero pc ▸ getD_window code _ pc _ 0 hw (by omega)
    rw [x_jumpdest H code (by omega) g0]
    have hw' := window_sub hw 1 (addrB j ++ callB j tp).length (by omega)
    simp only [List.drop_succ_cons, List.drop_zero, List.take_length] at hw'
    rw [run_body H code j tp hj htp (by omega) hw', Nat.add_assoc, Nat.add_comm 1]

end


set_option maxRecDepth 10000 in
theorem chainB_len (tp : Nat) : (chainB tp).length = 261 := by
  rfl

theorem chainB_win (tp : Nat) :
    ∀ j < 15, ((chainB tp).drop (19 + 16 * j)).take (stepB true j tp).length = stepB true j tp := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem stepB_len (jd : Bool) (j tp : Nat) :
    (stepB jd j tp).length = (if jd then 1 else 0) + (if j = 14 then 16 else 15) := by
  unfold stepB addrB callB
  by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> by_cases h14 : j = 14 <;> cases jd <;>
    simp [h0, h1, h14] <;> omega

/-- Steps 14 − n .. 14 of a chain, then its JUMPDEST at 260: the run ends
with the flag 1, the memory and calls `wRun` says. -/
theorem chain_steps (H : List Byte → List Byte) (tp : Nat) (htp : tp < 65536) :
    ∀ n, n < 15 → ∀ (m : Mem) (c : List (List Byte)),
      exec H (chainB tp) ⟨19 + 16 * (14 - n), [1], m, c, 32⟩ =
        some ⟨261, [1], (wRun H tp (n + 1) m).1, c ++ (wRun H tp (n + 1) m).2, 32⟩ := by
  intro n
  induction n with
  | zero =>
    intro _ m c
    have hw := chainB_win tp 14 (by omega)
    rw [run_step H (chainB tp) true 14 tp (by omega) htp
      (by rw [chainB_len, stepB_len]; simp) hw]
    rw [stepB_len]
    simp only [↓reduceIte, Nat.reduceAdd, Nat.reduceMul]
    rw [x_jumpdest H (chainB tp) (by rw [chainB_len]; omega) rfl, exec_end _ _ _ (by rw [chainB_len])]
    simp [wRun]
  | succ n ih =>
    intro hn m c
    have hw := chainB_win tp (13 - n) (by omega)
    rw [show 14 - (n + 1) = 13 - n by omega,
      run_step H (chainB tp) true (13 - n) tp (by omega) htp
        (by rw [chainB_len, stepB_len]; simp only [↓reduceIte, show ¬(13 - n = 14) by omega]; omega) hw]
    rw [stepB_len]
    simp only [↓reduceIte, show ¬(13 - n = 14) by omega]
    rw [show 19 + 16 * (13 - n) + (1 + 15) = 19 + 16 * (14 - n) by omega]
    rw [ih (by omega)]
    simp only [wRun, show 14 - (n + 1) = 13 - n by omega, List.append_assoc,
      List.singleton_append]

/-- What chain tp leaves for digit d: for d < 15 the steps d..14, for 15
its payload copied to tp. -/
def chainSpec (H : List Byte → List Byte) (tp : Nat) (m : Mem) (d : Nat) : Mem × List (List Byte) :=
  if d = 15 then (wr m tp (bytes (ofBytes (rd m 0x57 32))), []) else wRun H tp (15 - d) m

/-- **A chain's bytecode, run** for any digit d < 16, entered at offset
(16 d + 19) mod 256 with the flag 1 under it (and returndatasize 32): it
runs off its end with the flag 1, its memory and calls `chainSpec`'s. -/
theorem chain_run (H : List Byte → List Byte) (tp : Nat) (htp : tp < 65536) (d : Nat) (hd : d < 16)
    (m : Mem) :
    exec H (chainB tp) ⟨0, [BitVec.ofNat 256 ((16 * d + 19) % 256), 1], m, [], 32⟩ =
      some ⟨261, [1], (chainSpec H tp m d).1, (chainSpec H tp m d).2, 32⟩ := by
  have hl := chainB_len tp
  rw [x_pc H (chainB tp) (by omega) rfl, x_add H (chainB tp) _ _ (by omega) rfl]
  have ht : (BitVec.ofNat 256 0 + BitVec.ofNat 256 ((16 * d + 19) % 256)).toNat = (16 * d + 19) % 256 := by
    simp [BitVec.toNat_ofNat]; omega
  by_cases h15 : d = 15
  · subst h15
    refine (x_jump H (chainB tp) (3 : BitVec 256) (by omega) rfl rfl (by decide)).trans ?_
    rw [show (3 : BitVec 256).toNat = 3 from rfl]
    refine (x_jumpdest H (chainB tp) (by omega) rfl).trans ?_
    refine (x_push1 H (chainB tp) 0x57 (by omega) rfl rfl).trans ?_
    refine (x_mload H (chainB tp) _ (by omega) rfl).trans ?_
    refine (x_push2 H (chainB tp) _ _ (by omega) rfl rfl rfl).trans ?_
    refine (x_mstore H (chainB tp) _ _ (by omega) rfl).trans ?_
    refine (x_pc H (chainB tp) (by omega) rfl).trans ?_
    refine (x_push1 H (chainB tp) 249 (by omega) rfl rfl).trans ?_
    refine (x_add H (chainB tp) _ _ (by omega) rfl).trans ?_
    refine (x_jump H (chainB tp) (260 : BitVec 256) (by omega) rfl rfl (by decide)).trans ?_
    rw [show (260 : BitVec 256).toNat = 260 from rfl]
    refine (x_jumpdest H (chainB tp) (by omega) rfl).trans ?_
    rw [exec_end _ _ _ (show 260 + 1 = (chainB tp).length by rw [hl])]
    have e8 : (chainB tp).getD 8 0 = BitVec.ofNat 8 (tp / 256) := rfl
    have e9 : (chainB tp).getD 9 0 = BitVec.ofNat 8 tp := rfl
    simp only [Nat.reduceAdd, e8, e9]
    have htp' : (BitVec.ofNat 256 ((BitVec.ofNat 8 (tp / 256)).toNat * 256 + (BitVec.ofNat 8 tp).toNat)).toNat = tp := by
      simp [BitVec.toNat_ofNat]; omega
    simp only [chainSpec, ↓reduceIte]
    rw [htp']
    rfl
  · have hd' : (16 * d + 19) % 256 = 19 + 16 * (14 - (14 - d)) := by omega
    have hv : validJump (chainB tp) ((BitVec.ofNat 256 0 + BitVec.ofNat 256 ((16 * d + 19) % 256)).toNat) = true := by
      rw [ht, hd', show 14 - (14 - d) = d by omega]
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
          d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [x_jump H (chainB tp) _ (by omega) rfl hv (by rw [ht]; omega), ht, hd',
      chain_steps H tp htp (14 - d) (by omega)]
    simp only [chainSpec, h15, ↓reduceIte, List.nil_append, show 14 - d + 1 = 15 - d by omega]

/-! ## Chain 32 -/

/-- Where chain 32's step j starts: 5, 20 for the one with the JUMPDEST,
then 15 bytes a step. -/
def pos32 (j : Nat) : Nat := 5 + 15 * j + (if 2 ≤ j then 1 else 0)

set_option maxRecDepth 10000 in
theorem chain32B_len (tp : Nat) : (chain32B tp).length = 232 := by
  rfl

theorem chain32B_win (tp : Nat) :
    ∀ j < 15, ((chain32B tp).drop (pos32 j)).take (stepB (j == 1) j tp).length = stepB (j == 1) j tp := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem chain32_steps (H : List Byte → List Byte) (tp : Nat) (htp : tp < 65536) :
    ∀ n, n < 15 → ∀ (m : Mem) (c : List (List Byte)),
      exec H (chain32B tp) ⟨pos32 (14 - n), [1], m, c, 32⟩ =
        some ⟨232, [1], (wRun H tp (n + 1) m).1, c ++ (wRun H tp (n + 1) m).2, 32⟩ := by
  intro n
  induction n with
  | zero =>
    intro _ m c
    have hw := chain32B_win tp 14 (by omega)
    rw [run_step H (chain32B tp) _ 14 tp (by omega) htp
      (by rw [chain32B_len, stepB_len]; simp [pos32]) hw]
    rw [stepB_len, exec_end _ _ _ (by rw [chain32B_len]; rfl)]
    simp [wRun, pos32]
  | succ n ih =>
    intro hn m c
    have hw := chain32B_win tp (13 - n) (by omega)
    rw [show 14 - (n + 1) = 13 - n by omega,
      run_step H (chain32B tp) _ (13 - n) tp (by omega) htp
        (by rw [chain32B_len, stepB_len]; simp only [↓reduceIte, show ¬(13 - n = 14) by omega, pos32]
            split <;> split <;> omega) hw]
    rw [stepB_len]
    simp only [↓reduceIte, show ¬(13 - n = 14) by omega]
    rw [show pos32 (13 - n) + ((if (13 - n == 1) = true then 1 else 0) + 15) = pos32 (14 - n) by
      simp only [pos32, beq_iff_eq]; split <;> split <;> split <;> omega]
    rw [ih (by omega)]
    simp only [wRun, show 14 - (n + 1) = 13 - n by omega, List.append_assoc, List.singleton_append]

/-- **Chain 32's bytecode, run**, for its digit d ≤ 1, entered with a word
v that is nonzero exactly when d is 1 (`and(dd, 0x100)`): it runs the steps
d..14 and off its end with the flag 1. -/
theorem chain32_run (H : List Byte → List Byte) (tp : Nat) (htp : tp < 65536) (d : Nat) (hd : d ≤ 1)
    (v : BitVec 256) (hv : v ≠ 0 ↔ d = 1) (m : Mem) :
    exec H (chain32B tp) ⟨0, [v, 1], m, [], 32⟩ =
      some ⟨232, [1], (wRun H tp (15 - d) m).1, (wRun H tp (15 - d) m).2, 32⟩ := by
  have hl := chain32B_len tp
  refine (x_pc H (chain32B tp) (by omega) rfl).trans ?_
  refine (x_push1 H (chain32B tp) 20 (by omega) rfl rfl).trans ?_
  refine (x_add H (chain32B tp) _ _ (by omega) rfl).trans ?_
  by_cases h1 : d = 1
  · subst h1
    refine (x_jumpi_taken H (chain32B tp) (20 : BitVec 256) v (by omega) rfl (hv.mpr rfl) rfl
      (by decide)).trans ?_
    rw [show (20 : BitVec 256).toNat = 14 - 13 + 19 from rfl,
      show 14 - 13 + 19 = pos32 (14 - 13) from rfl, chain32_steps H tp htp 13 (by omega)]
    simp
  · have hd0 : d = 0 := by omega
    subst hd0
    have hv0 : v = 0 := by
      rcases Classical.em (v = 0) with h | h
      · exact h
      · exact absurd (hv.mp h) h1
    subst hv0
    refine (x_jumpi_not H (chain32B tp) (20 : BitVec 256) (by omega) rfl).trans ?_
    rw [show 3 + 1 + 1 = pos32 (14 - 14) from rfl, chain32_steps H tp htp 14 (by omega)]
    simp

end Chains
