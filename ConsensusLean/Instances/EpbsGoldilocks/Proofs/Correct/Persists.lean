module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The outage read point protects the L0 stable ledger once refined ancestry is
transported to a prefix of the two readers' actual confirmed ledgers. -/
theorem persists_of_outageReadPoint (service : RegimeService ep V)
    (outage : OutageReadPoint ep V)
    (prefix_of_extends : ∀ (r : (epbsSystem ep V).Run) x T y t,
      (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
      ReadyRead ep r x T → ReadyRead ep r y t →
      RunExtends r (confirmedRead r x T) (confirmedRead r y t) →
      ((epbsSystem ep V).trace r).readAt .confirmed x T <+:
        ((epbsSystem ep V).trace r).readAt .confirmed y t) : Persists ep V := by
  intro g hg T b₀ b₁ r hv hout
  change epbsSchema.output .stable = some g at hg
  have hg' : Output.confirmed = g := Option.some.inj hg
  subst g
  change (epbsSystem ep V).Valid r ∧ (∃ avail, Admissible ep r avail) at hv
  change OutagePolicy r T b₀ b₁ at hout
  obtain ⟨hv, avail, havail⟩ := hv
  by_cases hx : (epbsSystem ep V).Excuse r
  · exact Or.inr hx
  refine Or.inl ?_
  intro x hxT t ht hth y hyt
  change b₁ + 9 * r.1.ΔAC ≤ t at ht
  change t ≤ r.2.horizon at hth
  have hTt : T ≤ t := calc
    T ≤ T + ((epbsContract ep).params.lag : Time) * r.1.ΔAC := by
      exact le_add_of_nonneg_right (Int.mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le)
    _ ≤ b₀ := hout.1.2.1
    _ ≤ b₁ := hout.1.2.2.1
    _ ≤ b₁ + 9 * r.1.ΔAC := by
      exact le_add_of_nonneg_right (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
    _ ≤ t := ht
  have hsource : ReadyRead ep r x T := ⟨hout.1.1, hTt.trans hth, hxT⟩
  have hreader : ReadyRead ep r y t := ⟨hout.1.1.trans hTt, hth, hyt⟩
  obtain ⟨hpre, hpost⟩ := service.outage r T b₀ b₁ hv hx ⟨avail, havail⟩ hout
  exact prefix_of_extends r x T y t hv hx hsource hreader
    (outage.protection r avail T b₀ b₁ hv hx havail hout hpre hpost x hsource t ht y hreader)

end Consensus.EpbsGoldilocks.Correct

end
