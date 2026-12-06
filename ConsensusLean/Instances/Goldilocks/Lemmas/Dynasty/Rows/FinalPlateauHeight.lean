module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CacheAdoption
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnAdmission
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal

public section

/-! # Native full-frame witnesses and plateau proposal heights -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- Selected replay puts a maximum-height viable head above cached finality. -/
theorem final_full_frame (Q : FinalQueryAt S A V cfg M)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)) :
    ∃ B ∈ (Node.frame (Q.trace.state y i)).tree,
      B ∈ (Node.frame (Q.trace.state y i)).viableHeads ∧
      (Node.frame (Q.trace.state y i)).Anc (Node.frame (Q.trace.state y i)).F B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let st := ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state y i).fg
  have hr := Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn y i
  obtain ⟨hF, _, _, _, hmax, ⟨B, hB, hh⟩, C, hC, hCF⟩ := Store.cache_invariants hr
  have inv := store_chain_invariant hr C.root
  have hlt : (st.σ C.root).hF < (st.σ B.root).h := by
    have hc := hmax C hC
    rw [hh]
    exact lt_of_lt_of_le (lt_of_le_of_lt inv.hF_le_hj inv.hj_lt_h) hc
  have hfB := native_finalized_cover S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget y y i i (Q.trace.time i) (Q.trace.time i)
    (Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid i)
    (fun q hq => Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hq.le)
    hy (Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid i)
    (fun q hq => Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hq.le)
    hy hC hF hB hCF.symm hlt
  rw [projectedTrace_state, Simulation.project_eq]
  simp only [Node.frame_eq]
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [Goldilocks.Store.toFrame_tree]
    exact ⟨hB, hfB⟩
  · rw [Goldilocks.Store.toFrame_viableHeads]
    exact ⟨hB, hfB, (Goldilocks.Store.isViable_iff _ _).2 (Or.inl hh.ge)⟩
  · change Anc st.toStore.toFrame.tree st.toStore.toFrame.F B
    rw [Goldilocks.Store.toFrame_tree, Goldilocks.Store.toFrame_F]
    exact Anc.restrict .refl hfB

/-- An actual own proposal inherits the plateau floor from its viable parent. -/
theorem final_proposal_window_height (Q : FinalQueryAt S A V cfg M)
    {af bf : Time} {m : Nat} {top : Prop} {J : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) af bf m top J)
    {z : Fin (Fintype.card V)} {q k : Nat} {B : Blk Q.params}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time k))
    (ht : Q.trace.time k = Q.params.ts B.slot)
    (hlo : af ≤ Q.trace.time k)
    (hhi : Q.trace.time k ≤ bf) :
    m - 1 ≤ ((Q.trace.state z (k + 1)).fg.σ B.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  obtain ⟨ell, _, _, _, _, _, hq, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hfull := final_full_frame Q (hq ▸ hz)
  have place := ownProposalAt_window_placement S policy Q.run.2 Q.hn Q.valid Q.noCollision
    (projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision)
    ho hz ht hlo hhi hfull
  exact (Healing.Growing.proposal_window_witness_of_placement hm win place
    (Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid)).1

end Consensus.Goldilocks.Dynasty.FinalProgress
end
