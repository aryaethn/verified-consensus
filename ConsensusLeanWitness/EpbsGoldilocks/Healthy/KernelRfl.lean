module
public import ConsensusLean.Init
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.AuxLemma

/-! # `kernel_rfl`

`kernel_rfl` closes a closed goal `a = b` by `Eq.refl a`, checked by the kernel alone, the way
`decide +kernel` checks `decide p = true`: the elaborator does not unfold `a` or `b`. The kit uses
it for equalities between data that has no decidable equality, such as a tally's frame, whose sides
are equal by evaluation. -/

public section

open Lean Elab Tactic Meta

/-- Close a closed goal `a = b` by `Eq.refl a`, checked by the kernel only. -/
syntax (name := kernelRfl) "kernel_rfl" : tactic

@[tactic kernelRfl] meta def evalKernelRfl : Tactic := fun _ => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if ty.hasFVar || ty.hasMVar then throwError "kernel_rfl: the goal must be closed"
  let some (_, a, _) := ty.eq? | throwError "kernel_rfl: the goal is not an equality"
  let pf ← mkEqRefl a
  let n ← withOptions (Elab.async.set · false) <| mkAuxLemma [] ty pf
  g.assign (mkConst n)
  replaceMainGoal []

end
