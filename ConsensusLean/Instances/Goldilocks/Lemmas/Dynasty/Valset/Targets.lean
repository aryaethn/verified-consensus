module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Valset
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.Stamps

public section
namespace Consensus.Goldilocks.Dynasty

theorem handoff_live : HandoffLiveAt := by
  sorry

theorem adoption : AdoptionAt := by
  sorry

theorem stamps : Stamps := by
  intro S A V _ _ cfg C K H M hM _ _ _ r hv _
  by_cases hx : r.2.HashCollision
  · exact Or.inr hx
  · exact Or.inl (faithful_stamps S A cfg C K H M hM r hv hx)

end Consensus.Goldilocks.Dynasty
end
