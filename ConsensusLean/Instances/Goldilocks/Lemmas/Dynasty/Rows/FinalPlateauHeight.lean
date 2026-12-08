module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CacheAdoption
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnAdmission
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls

public section

/-! # Native full-frame witnesses and plateau proposal heights -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- Selected replay puts a maximum-height viable head above cached finality. -/
theorem final_full_frame (Q : HealthyQueryAt S A V cfg M cap)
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

/-- The frame of an honest AC call has a nonempty viable tree: the maximum-height viable head
above cached finality (`final_full_frame`) is in it. -/
theorem final_call_viableTree_nonempty (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)} (hc : Q.trace.projAC.CallAt y j ell) :
    (ell.frame.viableTree ell.frame.tree).Nonempty := by
  rw [Simulation.projectedTrace_call_frame S _ Q.run.2 Q.hn (Compose.projAC_callAt.mp hc)]
  obtain ⟨B, hB, hv, hFB⟩ := final_full_frame Q hy
  exact ⟨B, Frame.mem_viableTree_iff.mpr ⟨hB, hFB, B, hB, hv, .refl⟩⟩

/-- An actual own proposal inherits the plateau floor from its viable parent. -/
theorem final_proposal_window_height (Q : HealthyQueryAt S A V cfg M cap)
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

open Consensus.Goldilocks.Dynasty.Simulation in
private theorem held_tree_mono (Q : HealthyQueryAt S A V cfg M cap)
    (y : Fin (Fintype.card V)) {a b : Nat} (hab : a ≤ b) :
    (Q.trace.state y a).fg.tree ⊆ (Q.trace.state y b).fg.tree := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  suffices hs : ∀ k, ((nativeTrace S policy Q.run.2 Q.hn).state y k).fg.tree ⊆
      ((nativeTrace S policy Q.run.2 Q.hn).state y (k + 1)).fg.tree by
    have hm : ((nativeTrace S policy Q.run.2 Q.hn).state y a).fg.tree ⊆
        ((nativeTrace S policy Q.run.2 Q.hn).state y b).fg.tree := by
      induction hab with
      | refl => exact Set.Subset.rfl
      | @step b hab ih => exact Set.Subset.trans ih (hs b)
    rw [projectedTrace_state, projectedTrace_state, project_eq, project_eq]
    exact hm
  intro k
  by_cases hc : ∃ c, (nativeTrace S policy Q.run.2 Q.hn).CallAt y k c
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S policy Q.run.2 Q.hn hc.2
    have ht := nativeTrace_at S policy Q.run.2 Q.hn he hg
    rw [Trace.state, ite_eq_left ⟨hc.1, by rw [hc.2]; simp⟩,
      ← hc.1, hnode, hk, nativeTrace_state_at S policy Q.run.2 Q.hn he
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1), ht.2.2.2.2.2]
    exact timedMicroState_tree_mono S policy Q.run.2 Q.hn e.node i (Nat.le_succ j)
  · have hs : ¬ ((nativeTrace S policy Q.run.2 Q.hn).node k = y ∧
        (nativeTrace S policy Q.run.2 Q.hn).label k ≠ none) := by
      rintro ⟨hy, hl⟩
      obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.mp hl
      exact hc ⟨c, hy, hc'⟩
    rw [Trace.state, ite_eq_right hs]

/-- Held proposal entries survive later cuts unchanged, even if those cuts refuse blocks. -/
theorem final_held_height_carry (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {a b : Nat} {B : Blk Q.params}
    (hab : a ≤ b) (hB : B ∈ (Q.trace.state y a).fg.tree)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time b)) :
    B ∈ (Q.trace.state y b).fg.tree ∧
      ((Q.trace.state y a).fg.σ B.root).h = ((Q.trace.state y b).fg.σ B.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hBb := held_tree_mono Q y hab hB
  have ha : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time a) := by
    intro hf
    exact hy (Q.run.2.faultyAt_mono
      (Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hab) hf)
  have hs := native_stores_shared_sigma S policy Q.run.2 Q.hn Q.valid Q.noCollision y y a b
    (by simpa only [← projectedTrace_time] using ha)
    (by simpa only [← projectedTrace_time] using hy)
    (by rw [projectedTrace_state, Simulation.project_eq] at hB; exact hB)
    (by rw [projectedTrace_state, Simulation.project_eq] at hBb; exact hBb)
  refine ⟨hBb, ?_⟩
  rw [projectedTrace_state, projectedTrace_state, Simulation.project_eq, Simulation.project_eq]
  exact congrArg FG.ChainState.h hs

/-- Every honest proposal observation inherits the plateau floor from its
actual accepted own source, including observations that refuse the block. -/
theorem final_honest_proposal_window_height (Q : HealthyQueryAt S A V cfg M cap)
    {af bf : Time} {m : Nat} {top : Prop} {J : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) af bf m top J)
    {u : Nat} {z : Fin (Fintype.card V)} {k : Nat} {B : Blk Q.params}
    (hp : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    (hlo : af ≤ Q.params.toParams.slotTime u)
    (hhi : Q.params.toParams.slotTime u ≤ bf) :
    m - 1 ≤ ((Q.trace.state z (k + 1)).fg.σ B.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts B.slot) := by
    intro hf
    apply hp.honest
    apply Q.run.2.faultyAt_mono (show Q.params.ts B.slot ≤
      Q.params.toParams.slotTime u + Q.params.Δ by
        rw [hp.slot]; exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  obtain ⟨q, hqk, ho, ht⟩ := Simulation.projectedTrace_proposes_ownProposalAt_before
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hp.proposes hz
  have hfloor := final_proposal_window_height Q win ho (ht ▸ hz) ht
    (by rw [ht, hp.slot]; exact hlo)
    (by rw [ht, hp.slot]; exact hhi)
  have held := ownProposalAt_placement S policy Q.run.2 Q.hn Q.valid Q.noCollision
    ho (ht ▸ hz)
  obtain ⟨_, _, _, _, _, _, _, _, _, hB, _⟩ := held
  have hb := held_tree_mono Q z (Nat.succ_le_succ hqk) hB
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have ht' : Q.trace.time k = Q.params.ts B.slot := hp.proposes.2.2
  have hnon := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid k
  have G := heldStoreGeometry S policy Q.run.2 Q.hn (Q.params.ts B.slot)
    Q.valid Q.noCollision
  have same := G.shared_state z (q + 1 + 1) (Q.params.ts B.slot) z (k + 1)
    (Q.params.ts B.slot) (ht' ▸ hnon) le_rfl
    (fun r hr => (hm (show r ≤ k by omega)).trans_eq ht') hz
    (ht' ▸ hnon) le_rfl (fun r hr => (hm (by omega)).trans_eq ht') hz B hB hb
  exact (congrArg FG.ChainState.h same) ▸ hfloor

end Consensus.Goldilocks.Dynasty.FinalProgress
end
