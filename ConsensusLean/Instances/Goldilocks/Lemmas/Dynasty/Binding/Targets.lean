module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ClientHistory

public section
namespace Consensus.Goldilocks.Dynasty

theorem valset_bindings : ValsetBindings := by
  sorry

theorem guard_idle : GuardIdle := by
  intro S V _ _ cfg C F M _ W _ _ r hv
  exact Guard.engine_guardIdle S _ r.2 hv

end Consensus.Goldilocks.Dynasty
end
