module
public import ConsensusLean.Spec.Problem.Basic
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import Mathlib.Order.Lattice

public section

/-! # NetService block row: the sample-deadline arithmetic

The block row for a child binding its parent FULL needs the reader's sample of the parent
strictly before `D = max τ g + Δ`. `ServiceR`'s third clause gives it before `if e₀ < a + Δ then
a + Δ else e₀ + Δ` with `a = max t w`. With `t := max τ g`, `w := max g 0` and the envelope at
the reader by `a + Δ − 1` (the acceptor's relay under PSync), that deadline is `D`
(`sample_deadline_eq` in S4's `Lemmas/Service/SampleTiming`, and `avail_point` here). Stock
Goldilocks has no such step: its acceptance has no payload dependency. -/

namespace Consensus.EpbsGoldilocks

/-- With `0 ≤ τ`, the availability point `max (max τ g) (max g 0)` is `max τ g`. -/
theorem avail_point (τ g : Time) (hτ : 0 ≤ τ) : max (max τ g) (max g 0) = max τ g :=
  max_eq_left (max_le (le_max_right _ _) (hτ.trans (le_max_left _ _)))

end Consensus.EpbsGoldilocks

end
