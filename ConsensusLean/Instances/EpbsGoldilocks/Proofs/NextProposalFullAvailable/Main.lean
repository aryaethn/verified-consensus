module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally

public section

namespace Consensus.EpbsGoldilocks

/-- The exact FULL parent in the signed header was sampled by the proposer. -/
theorem nextProposalFullAvailable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams) :
    NextProposalFullAvailable (V := V) ep := by
  intro r avail hv _ hAdm i B C hC hslot t v honest q hq hk _ hB hbind
  obtain ⟨τ, hτ⟩ := proposed_parent_sample hC (by omega) q hq hk hB hbind
  exact proposal_sample_available hv hC hAdm.relayed honest hτ

end Consensus.EpbsGoldilocks

end
