module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally

public section

namespace Consensus.EpbsGoldilocks

/-- A FULL node in the proposer's recorded domain already has a sound local sample.
Thus an unavailable FULL node cannot meet the domain hypothesis of the old split. -/
theorem laterProposalRejectsUnavailableFull
    {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams) :
    LaterProposalRejectsUnavailableFull (V := V) ep := by
  intro r avail hv _ hAdm i B C hC hslot v t q hq hk a dom hd Φ h full
    honest hB hf _ _ _ _ _ hUnavailable
  obtain ⟨τ, hτ⟩ := proposed_domain_sample hC (by omega) q hq hk a dom hd hB hf
  exact (hUnavailable (proposal_sample_available hv hC hAdm honest hτ)).elim

end Consensus.EpbsGoldilocks

end
