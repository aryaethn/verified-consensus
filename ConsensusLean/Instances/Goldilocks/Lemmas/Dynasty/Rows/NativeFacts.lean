module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.SelectedFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Results.Spec.NodeCanonicalTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSignSources
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.FGProjection

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- Native primitive facts at the run's existing observation horizon.
The run packaging is independent of sleepy invariants and arming. -/
theorem native_sleepy_facts {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (projectedTrace_goldilocksRun : Growing.GoldilocksRunWith
      (OnBlockLaw.dynasty (policyRegistry ((P (Fintype.card V)).toFGPolicy))
        (AsChainShape.encodeAC (sp := S.params (Model.pubOf run.1) hn)))
      (Simulation.nativeEventLabels S (fun n => (P n).toFGPolicy) run.2 hn
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (NodeAsChainShape.CanonicalTrace.runProposer run.2 hn)
        (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot))
      (NodeAsChainShape.CanonicalTrace.runProposer run.2 hn)
      (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (Simulation.nativeACTrace S (fun n => (P n).toFGPolicy) run.2 hn).init) :
    Compose.Growing.SleepyKernel.Facts
      (OnBlockLaw.dynasty (policyRegistry ((P (Fintype.card V)).toFGPolicy))
        (AsChainShape.encodeAC (sp := S.params (Model.pubOf run.1) hn)))
      (Simulation.nativeEventLabels S (fun n => (P n).toFGPolicy) run.2 hn
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (NodeAsChainShape.CanonicalTrace.runProposer run.2 hn)
        (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot))
      run.2.horizon (NodeAsChainShape.CanonicalTrace.runProposer run.2 hn)
      (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (Simulation.nativeACTrace S (fun n => (P n).toFGPolicy) run.2 hn).init := by
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  let proposer := NodeAsChainShape.CanonicalTrace.runProposer run.2 hn
  let dg := Goldilocks.Simulation.dgOf (n := Fintype.card V) run.2.hash S.genesisRoot
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  apply Compose.Growing.SleepyKernel.selected_facts projectedTrace_goldilocksRun
    (Simulation.nativeEventLabels_eventPairing S policy run.2 hn tr proposer dg)
    (Simulation.nativeEventLabels_tickCalendar S policy run.2 hn hv tr proposer dg)
    (Simulation.projectedTrace_selectedEventLaws S policy run.2 hn hv H proposer dg)
    (projectedTrace_acRun S policy run.2 hn hv rfl hcol)
    (Simulation.projectedTrace_honest_blocks_coherent S policy run.2 hn hv hcol)
    (heldStoreGeometry S policy run.2 hn run.2.horizon hv hcol)
    (quorum := selectedQuorumFacts S P run hn hv hcol hobs)
  · intro d _
    exact (Simulation.nativeTrace_attestSources S policy run.2 hn tr
      (projectedTrace_time S policy run.2 hn)
      (projectedTrace_callAt S policy run.2 hn)
      (projectedTrace_state S policy run.2 hn) (H d)).upTo
        projectedTrace_goldilocksRun.time_mono d
  · intro y i t d cfg Q root j ht hi hy _ hd hc
    rw [selectedQuorumFacts_cacheBudget_iff]
    rw [selectedQuorumFacts_counted_iff] at hc
    exact selectedBudget_mono run.2
      ((selectedBudget_iff run.2 cfg run.2.horizon).mpr
        (native_heldCounted_budget S P run hn hv hobs.1 y i t ht
          (fun k hk => by simpa only [projectedTrace_time] using hi k hk) hy hc)) hd

end Consensus.Goldilocks.Dynasty
end
