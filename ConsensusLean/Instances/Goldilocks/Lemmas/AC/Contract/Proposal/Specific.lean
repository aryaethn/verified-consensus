module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions

public section

/-! # Proposal contract: unlocking does not write the stored state -/

namespace Consensus.Goldilocks.AC

/-- A proposal reads the state without changing it, even when no proposal is returned. -/
theorem acProposal_state (sp : ACParams) {FGP : Type}
    (a : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (AC.acProposal sp a Φ t).1 = a := by
  unfold acProposal
  split_ifs <;> rfl

end Consensus.Goldilocks.AC

end
