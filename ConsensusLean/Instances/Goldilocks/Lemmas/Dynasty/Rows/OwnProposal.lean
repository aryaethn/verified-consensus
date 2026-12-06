module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DutyProposal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Replay
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Reach

public section
namespace Consensus.Goldilocks.Dynasty
open Goldilocks.AsChainShape

/-- Even an unused registry key replays the initial chain, so a native client
never creates an ill-formed attestation from a reachable store. -/
theorem native_attest_wellFormed {sp : AC.ACParams} {R : Registry sp.n}
    {acp₀ : AC.Payload sp.n} {st : Store sp.toParams (AC.Payload sp.n) R}
    (reach : Store.Reachable AsChainShape.encodeAC acp₀ st)
    {record next : FG.Record} {self : Fin sp.n} {H : Blk sp} {a : FG.Att sp.n}
    (ha : st.toStore.attest record self H = some (a, next)) : a.WellFormed := by
  have ordered := replay_ordered _
    (Store.chains_replay reach (st.σ H.root).Th)
  exact Compose.createAtt_wellFormed ordered.one_le_h ordered.hj_lt_h
    (fun p hp => lt_of_le_of_lt (ordered.pending p hp).2 ordered.hj_lt_h) ha

/-- Proposal filtering supplies the replay validity check at its held parent.
Only well-formedness of the actual pool remains external to the filter. -/
theorem proposalAttestations_valid {sp : AC.ACParams} {R : Registry sp.n}
    (st : Store sp.toParams (AC.Payload sp.n) R) (H : Blk sp)
    (wf : ∀ a ∈ st.atts, a.WellFormed) :
    ∀ a ∈ st.toStore.proposalAttestations H,
      a.WellFormed ∧ (st.chainState H.root).toChainState.validAtt a := by
  classical
  intro a ha
  obtain ⟨ha, hv⟩ := List.mem_filter.mp ha
  exact ⟨wf a ha, (of_decide_eq_true hv).1⟩

/-- An own proposal with a fresh root is admitted by the native registry-indexed
handler. The parent comes from the actual frame, not a second store. -/
theorem own_proposal_admitted {sp : AC.ACParams} {R : Registry sp.n}
    {acp₀ : AC.Payload sp.n} {st : Store sp.toParams (AC.Payload sp.n) R}
    (reach : Store.Reachable AsChainShape.encodeAC acp₀ st)
    {H B : Blk sp} (head : H ∈ st.toStore.toFrame.tree)
    (parent : B.parent = some H.root) (fresh : st.blocks B.root = none)
    (slot : H.slot < B.slot)
    (atts : B.fgPayload = st.toStore.proposalAttestations H)
    (wf : ∀ a ∈ st.atts, a.WellFormed) :
    ∃ next, st.onBlock AsChainShape.encodeAC B = some next := by
  have held : H ∈ st.toStore.tree := head.1
  have ancestry : Goldilocks.Anc (insert B st.toStore.tree) st.F B :=
    (head.2.mono (Set.subset_insert _ _)).tail
      ⟨Set.mem_insert_of_mem _ held, Set.mem_insert _ _, parent⟩
  have prior : (st.chainState H.root).s < (Store.blockView AsChainShape.encodeAC B).slot := by
    change (st.σ H.root).s < B.slot
    rw [Store.block_slot reach held]
    exact slot
  have valid : ∀ a ∈ (Store.blockView AsChainShape.encodeAC B).atts,
      a.WellFormed ∧ (st.chainState H.root).toChainState.validAtt a := by
    change ∀ a ∈ B.fgPayload, _
    rw [atts]
    exact proposalAttestations_valid st H wf
  obtain ⟨next, transition⟩ : ∃ next,
      stateTransition { sp.toParams.fg with registry := R } (st.chainState H.root)
        (Store.blockView AsChainShape.encodeAC B) = some next :=
    ⟨_, (stateTransition_eq_some _).mpr ⟨⟨prior, valid⟩, rfl⟩⟩
  exact Simulation.onBlock_of_ready st B H.root parent fresh
    (Option.isSome_iff_exists.mpr ⟨H, held⟩) ancestry next transition

end Consensus.Goldilocks.Dynasty
end
