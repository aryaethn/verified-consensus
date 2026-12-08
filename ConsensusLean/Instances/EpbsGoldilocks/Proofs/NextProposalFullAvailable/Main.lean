module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally

public section

namespace Consensus.EpbsGoldilocks

/-- The proposer holds a binding envelope of the exact FULL parent in its signed header. -/
theorem nextProposalFullAvailable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams) :
    NextProposalFullAvailable (V := V) ep := by
  intro r _ _ i B C hC hslot t v _ q hq hk _ hB hbind
  exact proposed_parent_ready hC (by omega) q hq hk hB hbind

end Consensus.EpbsGoldilocks

end
