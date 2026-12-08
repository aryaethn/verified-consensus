module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Valset
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Stamps

public section
namespace Consensus.Goldilocks.Dynasty

theorem handoff_live : HandoffLiveAt := by
  sorry

theorem adoption : AdoptionAt := by
  sorry

theorem stamps : Stamps := by
  intro S A V _ _ cfg C K H M hM gst
  dsimp only
  intro r hv _
  by_cases hc : (Shape.WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Excuse r
  · exact Or.inr hc
  · exact Or.inl (Binding.faithful_stamps S A cfg C K H M hM r hv hc)

end Consensus.Goldilocks.Dynasty
end
