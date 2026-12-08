module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
theorem final_viable_head_persists_at_cut (Q : HealthyQueryAt S A V cfg M cap)
    {af bf : Time} {m : Nat} {top : Prop} {J B : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hbf : bf ≤ Q.deadline)
    {y : Fin (Fintype.card V)} {a i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hai : a ≤ i) (halo : af ≤ Q.trace.time a) (hihi : Q.trace.time i ≤ bf)
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y a ell)
    (hv : B ∈ ell.frame.viableHeads) :
    B ∈ (Q.trace.state y i).fg.toFrame.viableTree (Q.trace.state y i).fg.toFrame.tree ∧
      (Q.trace.state y i).fg.toFrame.viableAncestor B = B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn H facts
    (by funext y i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
  have geom := heldStoreGeometry S policy Q.run.2 Q.hn bf Q.valid Q.noCollision
  have hhorizon : ∀ horizon ∈ Q.trace.observationHorizon, bf ≤ horizon := by
    intro horizon hh
    have heq := congrArg (fun tr => tr.observationHorizon)
      (projectedTrace_projAC S policy Q.run.2 Q.hn)
    have hhor : Q.trace.observationHorizon = some Q.run.2.horizon := by
      simpa only [RunTrace.projAC, Simulation.nativeACTrace_observationHorizon_eq] using heq
    rw [hhor] at hh
    exact Option.some.inj (Option.mem_def.mp hh) ▸ hbf.trans Q.deadline_bounded
  have input : ∀ v j src a, v ∈ H (Q.trace.time j) →
      Q.trace.CallAt v j (.fg (.attest src (some a))) →
      let σ := (Q.trace.state v j).fg.σ ((Q.trace.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
    intro v j src a _ _
    have reach := Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn v j
    have inv := store_chain_invariant reach
      (((Q.trace.state v j).fg.σ src.root).Th)
    rw [projectedTrace_state, Simulation.project_eq] at inv
    rw [projectedTrace_state, Simulation.project_eq]
    exact ⟨inv.one_le_h, inv.hj_lt_h,
      fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩
  obtain ⟨hB, hFB, hhead⟩ := Healing.viableHead_persists_of_window_atWith
    facts crossing hr input
    (Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn
      Q.valid Q.noCollision) win geom hhorizon
    (by intro y j hy _ hjb pair q root k hc
        exact facts.live_mono pair Q.deadline _ (final_counted_budget Q hy hc)
          (hjb.trans hbf)) hy hai halo hihi hc hv
  have hvi := Frame.mem_viableTree_iff.mpr ⟨hB, hFB, B, hB, hhead, .refl⟩
  refine ⟨hvi, ?_⟩
  exact Frame.viableAncestor_self_of_candidate
    (geom.frameOK y i (Q.trace.time i) (hr.time_nonneg i) hihi
      (fun q hq => hr.time_mono hq.le) hy)
    (Frame.ancestorCandidate_iff.mpr (Or.inr hvi))

theorem final_viable_head_persists (Q : HealthyQueryAt S A V cfg M cap)
    {af bf : Time} {m : Nat} {top : Prop} {J B : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hbf : bf ≤ Q.deadline)
    {y : Fin (Fintype.card V)} {a i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hai : a ≤ i) (halo : af ≤ Q.trace.time a) (hihi : Q.trace.time i ≤ bf)
    {ell next : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y a ell)
    (hn : Q.trace.projAC.CallAt y i next)
    (hv : B ∈ ell.frame.viableHeads) :
    B ∈ next.frame.viableTree next.frame.tree ∧ next.frame.viableAncestor B = B := by
  have h := final_viable_head_persists_at_cut Q win hbf hy hai halo hihi hc hv
  have hf := Simulation.projectedTrace_call_frame S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn (Compose.projAC_callAt.mp hn)
  simpa only [hf, Node.frame_eq] using h

theorem final_viable_head_persists_interval (Q : HealthyQueryAt S A V cfg M cap)
    {af bf : Time} {m : Nat} {top : Prop} {J B : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hbf : bf ≤ Q.deadline)
    {y : Fin (Fintype.card V)} {a i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (halo : af ≤ Q.trace.time a) (hihi : Q.trace.time i ≤ bf)
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y a ell) (hv : B ∈ ell.frame.viableHeads) :
    ∀ q, a ≤ q → q ≤ i → B ∈ (Q.trace.state y q).fg.toFrame.tree ∧
      (Q.trace.state y q).fg.toFrame.viableAncestor B = B := by
  intro q haq hqi
  have hm := Simulation.projectedTrace_time_mono S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid
  obtain ⟨hB, hfix⟩ := final_viable_head_persists_at_cut Q win hbf
    (fun hf => hy (Q.run.2.faultyAt_mono (hm hqi) hf)) haq halo
    ((hm hqi).trans hihi) hc hv
  exact ⟨hB.1, hfix⟩
end Consensus.Goldilocks.Dynasty.FinalProgress
end
