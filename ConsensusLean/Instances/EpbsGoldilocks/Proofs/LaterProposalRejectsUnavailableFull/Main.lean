module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample

public section

namespace Consensus.EpbsGoldilocks

/-- The proposer sampled every FULL ancestor of its parent in its frame, and its samples are
available at the proposal time. -/
theorem laterProposalRejectsUnavailableFull
    {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams) :
    LaterProposalRejectsUnavailableFull (V := V) ep := by
  intro r avail hv _ hAdm i B C hC hslot v t q hq hk Φ full honest hB hext
  obtain ⟨τ, hτ⟩ := proposed_full_ancestor_sample hC (by omega) q hq hk hB hext
  exact proposal_sample_available hv hC hAdm.relayed honest hτ

end Consensus.EpbsGoldilocks

end
