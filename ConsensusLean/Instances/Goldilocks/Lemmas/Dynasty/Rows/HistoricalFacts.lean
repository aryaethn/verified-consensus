module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SignedCache
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
public import ConsensusLean.Instances.Goldilocks.Results.Spec.NodeCanonicalTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSignSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.FGProjection

public section

/-! # Native sleepy suppliers under consumption-time pair budgets -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- Primitive native suppliers retain honest historical signatures rather than
requiring their signers to stay honest until the observation horizon. -/
theorem native_sleepy_historicalFacts {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run) :
    Compose.Growing.SleepyKernel.HistoricalFacts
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
  have hrun := Simulation.projectedTrace_goldilocksRun S policy run.2 hn hv hcol
  refine ⟨hrun,
    Simulation.nativeEventLabels_eventPairing S policy run.2 hn tr proposer dg,
    Simulation.nativeEventLabels_tickCalendar S policy run.2 hn hv tr proposer dg,
    Simulation.projectedTrace_selectedEventLaws S policy run.2 hn hv H proposer dg,
    projectedTrace_acRun S policy run.2 hn hv rfl hcol,
    Simulation.projectedTrace_honest_blocks_coherent S policy run.2 hn hv hcol,
    heldStoreGeometry S policy run.2 hn run.2.horizon hv hcol, ?_, ?_⟩
  · intro d _
    exact (Simulation.nativeTrace_attestSources S policy run.2 hn tr
      (projectedTrace_time S policy run.2 hn)
      (projectedTrace_callAt S policy run.2 hn)
      (projectedTrace_state S policy run.2 hn) (H d)).upTo hrun.time_mono d
  · intro y i t ht _ hi hy X hX
    exact Simulation.native_cache_signed S P run hn hv hcol ahead hahead hb y i t ht hi hy hX

end Consensus.Goldilocks.Dynasty
end
