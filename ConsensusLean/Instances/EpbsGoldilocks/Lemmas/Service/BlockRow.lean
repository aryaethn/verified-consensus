module
public import ConsensusLean.Spec.Problem.Basic
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith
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

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **No honest restart after GST under Healthy** (adv2's step 5). A restart event happens only at
a wake; under Healthy a node honest in `[max g 0, horizon]` is awake there, so a wake at `t` with
the node honest at `t` has `t ≤ max g 0`. Stock Goldilocks uses the same full-participation fact. -/
theorem restart_le_of_healthy {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g : Time} (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {y : V} {t : Time} (he : Model.Event.restart y t ∈ r.2.events)
    (hy : r.2.point.HonestAt y t) : t ≤ max g 0 := by
  obtain ⟨-, ⟨-, haw⟩, -⟩ := hh
  obtain ⟨-, hwake⟩ := hv.restart_at_wake y t he
  obtain ⟨-, hprev⟩ := hwake
  by_contra hlt
  have h1 : max g 0 ≤ t - 1 := by unfold Time at *; omega
  have hth : t ≤ r.2.horizon := (hv.in_horizon _ he).2
  have hy' : r.2.point.HonestAt y (t - 1) := fun hf => hy (r.2.faultyAt_mono (by linarith) hf)
  have := haw y (t - 1) h1 (show t - 1 ≤ r.2.horizon by linarith) hy'
  change r.1.awake y (t - 1) = true at this
  rw [hprev] at this
  cases this


end Consensus.EpbsGoldilocks

end
