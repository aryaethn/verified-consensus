module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadsAssembly
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore

/-! # The post-drain opening's HEAD unanimity

`FinalOpeningHeads` from `heads_target_proposal_of_drained` at the opening's own slot: every
honest logged HEAD of the opening's slot is an emitted HEAD (`emittedAt_of_honestHeadAt`), and
every emitted HEAD of that slot targets the opening. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The post-drain opening fixes the target of all honest HEADs of its slot**
(`FinalOpeningHeads`), from the drained HEAD unanimity `heads_target_proposal_of_drained`. -/
theorem finalOpeningHeads_of_drained (g a z : Time) : FinalOpeningHeads (r := r) g a z := by
  refine ⟨fun i Q hh hD hQ _ hz x k e ℓ em v hx he hc hem hm hvs _ => ?_⟩
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  obtain ⟨avail, hAdm⟩ := hh.2.1
  have hT := heads_target_proposal_of_drained hh.1.1 hh.1.2 hD hAdm hQ le_rfl hz
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hk : k < r.2.events.length :=
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp hp).1).1
  exact headsTargetProposal_iff.mp hT v k
    (emittedAt_of_honestHeadAt hh.1.1 (honestHeadAt_iff.mpr ⟨hk, hx, e, hp, ℓ, hc, em, hem, hm⟩))
    hvs

end Consensus.EpbsGoldilocks

end
