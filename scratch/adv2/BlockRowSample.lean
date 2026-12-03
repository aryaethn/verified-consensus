module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

/-! # adv2: the FULL-binding block row under ServiceR (scratch)

`ServiceR`'s third clause (`Statements/Protocol.lean:77-86`) gives the reader's sample strictly
before `d := if e₀ < a+Δ then a+Δ else e₀+Δ`, with `a = max t w`. The block row needs acceptance
strictly before `max τ g + Δ`.

* `sample_deadline_eq`: if the envelope reached the reader by `a + Δ − 1` (PSync's inclusive
  bound on the accepting node's relay), then `d = a + Δ`. Taking `t := max τ g` (availability
  extended by clause 2) and `w := max g 0 ≤ t` gives exactly the row's deadline.
* `sample_deadline_late`: control. If the envelope reached the reader only at `a + Δ` or later,
  `d = e₀ + Δ > a + Δ`, and ServiceR no longer meets the row. Under Healthy this needs an
  envelope with no honest holder before `a`, which an honest acceptor of the child excludes. -/

namespace Consensus.EpbsGoldilocks.Test.Adv2.BlockRow

set_option linter.deprecated false

theorem sample_deadline_eq (a e₀ Δ : Time) (he : e₀ ≤ a + Δ - 1) :
    (if e₀ < a + Δ then a + Δ else e₀ + Δ) = a + Δ := by
  have : e₀ < a + Δ := by unfold Time at *; omega
  rw [if_pos this]

theorem sample_deadline_late (a e₀ Δ : Time) (hΔ : 0 < Δ) (he : a + Δ ≤ e₀) :
    (if e₀ < a + Δ then a + Δ else e₀ + Δ) = e₀ + Δ ∧ a + Δ < e₀ + Δ := by
  unfold Time at *
  rw [if_neg (by omega)]
  exact ⟨rfl, by omega⟩

/-- The availability point: with `τ` the acceptance (or own proposal) time and `g` the GST,
`a = max (max τ g) (max g 0) = max τ g` when `0 ≤ τ`. -/
theorem avail_point (τ g : Time) (hτ : 0 ≤ τ) : max (max τ g) (max g 0) = max τ g :=
  max_eq_left (max_le (le_max_right _ _) (hτ.trans (le_max_left _ _)))

end Consensus.EpbsGoldilocks.Test.Adv2.BlockRow

end
