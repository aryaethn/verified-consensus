module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions

public section

/-! # The Goldilocks AC block rule -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- Goldilocks stamps the block, checks optimistic confirmation, then tries to vote. -/
theorem acOnBlock_eq_tryVote (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) (B : Blk sp.n FGP) :
    acOnBlock sp self A Φ t B =
      tryVote sp self (optimisticConfirmation sp (blockReceipt sp A t B) Φ t) Φ t := by
  rfl

end Consensus.Goldilocks.AC

end
