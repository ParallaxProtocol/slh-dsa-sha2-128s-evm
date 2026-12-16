import VerifierProofs
import Lean
open Lean Elab Command

/-! Fails unless every theorem in `VerifierProofs` rests only on Lean's own
axioms and those `bv_decide` declares for what its compiled LRAT checker
found (`<theorem>._native.bv_decide.ax_*`): no `sorry`, and no axiom of the
proofs' own. `make proofs` and CI run it (`lake env lean Axioms.lean`). -/

def bvDecide (a : Name) : Bool :=
  a.components.contains `_native && a.components.contains `bv_decide

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound, ``Lean.ofReduceBool]
  let mut n : Nat := 0
  let mut seen : NameSet := {}
  for (c, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | continue
    unless (`VerifierProofs).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if let .axiomInfo _ := info then
      unless bvDecide c do throwError m!"{c} is an axiom"
    if let .thmInfo _ := info then
      n := n + 1
      for a in ← collectAxioms c do
        if bvDecide a then continue
        unless allowed.contains a do throwError m!"{c} rests on {a}"
        seen := seen.insert a
  if n < 100 then throwError m!"only {n} theorems found"
  logInfo m!"{n} theorems, resting on {seen.toList} and bv_decide's only"
