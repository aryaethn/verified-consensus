module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample

public section

namespace Consensus.EpbsGoldilocks

/-- The proposer holds a binding envelope of every FULL ancestor of its parent in its frame. -/
theorem laterProposalRejectsUnavailableFull
    {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams) :
    LaterProposalRejectsUnavailableFull (V := V) ep := by
  intro r _ _ i B C hC hslot v t q hq hk Φ full _ hB hext
  exact proposed_full_ancestor_ready hC (by omega) q hq hk hB hext

end Consensus.EpbsGoldilocks

end
