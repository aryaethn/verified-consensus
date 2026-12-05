module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Ballots

/-! # Equal scores from agreement on the scoring votes only

`Declaration.score_eq_of_restricted`: two declarations give the same score, each under its own
scoring predicate, when they have the same participants, the same equivocators, and, for each
non-equivocating participant, a supported vote scoring on one side exactly when there is one on
the other. Votes that score on neither side need not agree, so two views can differ on votes whose
targets are outside the compared region. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {α : Type}

/-- **Scores agree from agreement on the scoring votes.** With equal participant sets, the same
participants equivocating (more than one held vote) on both sides, and, for every
non-equivocating participant `k`, a held supported vote of `k` satisfying `P` in `d` exactly when
there is one satisfying `Q` in `e`, the scores `d.score P w` and `e.score Q w` are equal, for
either wildcard flag `w`. -/
theorem Declaration.score_eq_of_restricted {d e : Declaration n α} {P Q : α → Prop}
    (hPart : d.participants = e.participants)
    (hEquiv : ∀ k ∈ d.participants,
      1 < (d.held.filter fun v => v.signer = k).card ↔
        1 < (e.held.filter fun v => v.signer = k).card)
    (hSingle : ∀ k ∈ d.participants, (d.held.filter fun v => v.signer = k).card ≤ 1 →
      ((∃ v ∈ d.held, v.signer = k ∧ v ∈ d.support ∧ P v.target) ↔
        (∃ v ∈ e.held, v.signer = k ∧ v ∈ e.support ∧ Q v.target)))
    (w : Bool) : d.score P w = e.score Q w := by
  classical
  unfold Declaration.score
  rw [← hPart]
  congr 1
  refine Finset.filter_congr fun k hk => ?_
  by_cases hw : 1 < (d.held.filter fun v => v.signer = k).card
  · simp only [hw, (hEquiv k hk).mp hw, ite_true]
  · have hw' : ¬ 1 < (e.held.filter fun v => v.signer = k).card := fun h => hw ((hEquiv k hk).mpr h)
    simp only [hw, hw', ite_false, Finset.mem_filter]
    have h := hSingle k hk (Nat.le_of_not_gt hw)
    constructor
    · rintro ⟨v, ⟨hv, hvk⟩, hvs, hvP⟩
      obtain ⟨u, hu, huk, hus, huQ⟩ := h.mp ⟨v, hv, hvk, hvs, hvP⟩
      exact ⟨u, ⟨hu, huk⟩, hus, huQ⟩
    · rintro ⟨u, ⟨hu, huk⟩, hus, huQ⟩
      obtain ⟨v, hv, hvk, hvs, hvP⟩ := h.mpr ⟨u, hu, huk, hus, huQ⟩
      exact ⟨v, ⟨hv, hvk⟩, hvs, hvP⟩

end Consensus.EpbsGoldilocks

end
