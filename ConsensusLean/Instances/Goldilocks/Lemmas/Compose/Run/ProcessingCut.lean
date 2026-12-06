module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model

public section

/-! # Service at the processing cut over any node trace -/

namespace Consensus.Goldilocks.RunTrace

variable {P : Params} {A : NodeAC P} {tr : RunTrace A} {H : Time → Set (Fin P.n)}

/-- Re-observe service at an earlier cut when a restart enlarged the deadline.
Only monotone time and shrinking honesty are needed from the run. -/
theorem service_at_processing_cut_of_time_mono (hmono : Monotone tr.time)
    (hanti : Antitone H)
    {y : Fin P.n} {τ Δ : Time} {inScope processed : Nat → Prop}
    (earlier : ∀ {k j}, k ≤ j → y ∈ H (tr.time j) → inScope j → inScope k)
    (step : ∀ j, y ∈ H (tr.time j) → tr.IsCall y j → inScope j →
      tr.deadline y j τ Δ ≤ tr.time j →
      ∃ k ≤ j, tr.IsCall y k ∧ processed k ∧ tr.time k < tr.deadline y j τ Δ)
    {j : Nat} (hy : y ∈ H (tr.time j)) (hj : tr.IsCall y j) (hs : inScope j)
    (hd : tr.deadline y j τ Δ ≤ tr.time j) :
    ∃ k ≤ j, processed k ∧ tr.time k < tr.deadline y k τ Δ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨k, hkj, hc, hp, ht⟩ := step j hy hj hs hd
    by_cases hk : tr.time k < tr.deadline y k τ Δ
    · exact ⟨k, hkj, hp, hk⟩
    · have hkj' : k < j := lt_of_le_of_ne hkj (by rintro rfl; exact hk ht)
      obtain ⟨l, hl, hl', hlt⟩ := ih k hkj' (hanti (hmono hkj) hy) hc
        (earlier hkj hy hs) (le_of_not_gt hk)
      exact ⟨l, hl.trans hkj, hl', hlt⟩

end Consensus.Goldilocks.RunTrace
