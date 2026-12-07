module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalPlateauHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.SelectedReport
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- Prefix honesty suffices to compare a held source entry with a native report. -/
theorem final_prefix_candidate_report_height (Q : HealthyQueryAt S A V cfg M cap)
    {z y : Fin (Fintype.card V)} {k j : Nat} {B P : Blk Q.params}
    {t : Time} (ht : 0 ≤ t)
    (hprefix : ∀ q < k, Q.trace.time q ≤ t)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    (hB : B ∈ (Q.trace.state z k).fg.tree)
    (hBP : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B P)
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y j ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y j) (Q.trace.time j))
    (hPc : P ∈ AC.toFGCandidates Q.params (Q.trace.projAC.state y j)
      ell.frame (Q.trace.time j)) :
    ∃ R, Generic.ReportAt Q.trace y j R ∧
      ((Q.trace.state z k).fg.σ B.root).h ≤ ((Q.trace.state y j).fg.σ R.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨R, hR, hPR⟩ := Healing.Growing.native_candidate_report hac hy hc hcall hjoin hPc
  have hcall' := Compose.projAC_callAt.mp hc
  have hf := Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn hcall'
  have hRframe := AC.toFG_mem_frame hR.2.2
  have hRy : R ∈ (Q.trace.state y j).fg.tree := by
    rw [hf, Node.frame_eq, Goldilocks.Store.toFrame_tree] at hRframe
    exact hRframe.1
  have sub : ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state y j).fg.toStore.tree ⊆
      Q.trace.HonestBlocksAt H := by
    intro X hX
    refine ⟨y, j, Q.trace.time j,
      Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid j,
      fun q hq => Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hq.le,
      hy, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact hX
  have anc := store_lift_ancestry
    (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn y j) sub
    (Simulation.projectedTrace_honest_blocks_root_injective S policy Q.run.2 Q.hn
      Q.valid Q.noCollision) (hBP.trans hPR)
    (by rw [projectedTrace_state, Simulation.project_eq] at hRy; exact hRy)
  have hBy : B ∈ ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state y j).fg.tree := by
    by_cases he : B = R
    · rw [he]
      rw [projectedTrace_state, Simulation.project_eq] at hRy
      exact hRy
    · exact (anc.mem he).1
  have hj0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid j
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have G := heldStoreGeometry S policy Q.run.2 Q.hn (max t (Q.trace.time j))
    Q.valid Q.noCollision
  have eq := G.shared_state z k t y j (Q.trace.time j) ht (le_max_left _ _)
    hprefix hz hj0 (le_max_right _ _) (fun q hq => hm hq.le) hy B hB
    (by rw [projectedTrace_state, Simulation.project_eq]; exact hBy)
  refine ⟨R, ⟨ell, hcall', hcall, ?_⟩, ?_⟩
  · rw [projectedTrace_projAC] at hR
    rw [projectedTrace_ac_state]
    simpa only [Simulation.nativeACTrace_time_eq, ← projectedTrace_time] using hR.2.2
  · rw [eq, projectedTrace_state, Simulation.project_eq]
    exact store_ancestry_height
      (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn y j) anc

/-- A native live candidate yields a report no lower than its held source entry. -/
theorem final_candidate_report_height (Q : HealthyQueryAt S A V cfg M cap)
    {z y : Fin (Fintype.card V)} {k j : Nat} {B P : Blk Q.params}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    (hB : B ∈ (Q.trace.state z k).fg.tree)
    (hBP : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B P)
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y j ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y j) (Q.trace.time j))
    (hPc : P ∈ AC.toFGCandidates Q.params (Q.trace.projAC.state y j)
      ell.frame (Q.trace.time j)) :
    ∃ R, Generic.ReportAt Q.trace y j R ∧
      ((Q.trace.state z k).fg.σ B.root).h ≤ ((Q.trace.state y j).fg.σ R.root).h := by
  exact final_prefix_candidate_report_height Q
    (Simulation.projectedTrace_time_nonneg S _ Q.run.2 Q.hn Q.valid k)
    (fun q hq => Simulation.projectedTrace_time_mono S _ Q.run.2 Q.hn Q.valid hq.le)
    hz hy hB hBP hc hcall hjoin hPc
end Consensus.Goldilocks.Dynasty.FinalProgress
end
