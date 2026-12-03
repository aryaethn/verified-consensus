module
public import ConsensusLean.Spec.Problem.Basic
import Mathlib.Order.Lattice

public section

/-! # NetService block row: the sample-deadline arithmetic

The block row for a child binding its parent FULL needs the reader's sample of the parent strictly
before `D = max τ g + Δ`. `ServiceR`'s third clause gives it before
`if e₀ < a + Δ then a + Δ else e₀ + Δ` with `a = max t w`. With `t := max τ g`, `w := max g 0` and
the envelope at the reader by `a + Δ − 1` (the acceptor's relay under PSync), that deadline is `D`
(`sample_deadline_eq`, `avail_point`). Stock Goldilocks has no such step: its acceptance has no
payload dependency. -/

namespace Consensus.EpbsGoldilocks

/-- An envelope held by `a + Δ − 1` gives `ServiceR` deadline `a + Δ`. -/
theorem sample_deadline_eq (a e₀ Δ : Time) (he : e₀ ≤ a + Δ - 1) :
    (if e₀ < a + Δ then a + Δ else e₀ + Δ) = a + Δ := by
  have h : e₀ < a + Δ := by unfold Time at *; omega
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- With `0 ≤ τ`, the availability point `max (max τ g) (max g 0)` is `max τ g`. -/
theorem avail_point (τ g : Time) (hτ : 0 ≤ τ) : max (max τ g) (max g 0) = max τ g :=
  max_eq_left (max_le (le_max_right _ _) (hτ.trans (le_max_left _ _)))

end Consensus.EpbsGoldilocks

end
