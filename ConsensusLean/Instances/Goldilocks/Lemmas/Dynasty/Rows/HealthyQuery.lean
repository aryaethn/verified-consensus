module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Decoder
import ConsensusLean.Lemmas.Model.Laws

/-! # Healthy queries on the native run

A healthy query fixes the native run, its healthy regime, the progress premise of one
capability through a window end `stop`, a matured query time and an honest ready reader at
an actual cut no earlier than the query. The reset, regime and vote lemmas of the healthy
dynasty rows read only this data; the final read adds the full-horizon window and the
reserved final latency (`FinalQueryAt`). -/

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

namespace FinalProgress

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (M : Valset.Policy (Valset.Slot V))

/-- A healthy query at capability `cap`: progress holds from readiness through `stop`, the
query is matured, and the reader is ready at an actual cut no earlier than the query. -/
structure HealthyQueryAt (cap : Capability) where
  run : (WSys (AsChainShape.goldilocks S
    (fun n => (cfg.policies M n).toFGPolicy)) V).Run
  hn : 1 ≤ Fintype.card V
  index : (goldilocksContract A (contract_coefficients S A)).Idx
  gst : Time
  query : Time
  stop : Time
  reader : V
  cut : Nat
  valid : run.2.ExecutionValid
  noCollision : ¬ run.2.HashCollision
  observationBudget : Valset.FGObservationBudget
    (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V)
    (AsChainShape.interface S (cfg.policies M)) run
  healthy : (WSys (AsChainShape.goldilocks S
    (fun n => (cfg.policies M n).toFGPolicy)) V).Healthy
      (shapeProgress (Shape.unweighted (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy))) V).toExternal
      (goldilocksContract A (contract_coefficients S A)) gst run
  progress : (WSys (AsChainShape.goldilocks S
    (fun n => (cfg.policies M n).toFGPolicy)) V).prog
      (shapeProgress (Shape.unweighted (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy))) V)
      (goldilocksContract A (contract_coefficients S A)) cap index
      ((WSys (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy)) V).ready
        (goldilocksContract A (contract_coefficients S A)) gst run) stop run
  stop_bounded : stop ≤ run.2.horizon
  mature : (WSys (AsChainShape.goldilocks S
    (fun n => (cfg.policies M n).toFGPolicy)) V).heal
      (goldilocksContract A (contract_coefficients S A)) cap index gst run ≤ query
  query_stop : query ≤ stop
  cut_bound : cut ≤ run.2.events.length
  query_deadline : query ≤ run.2.cutTime cut
  ready : run.2.point.Ready
    ((WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).cDur
      (goldilocksContract A (contract_coefficients S A)) run) reader (run.2.cutTime cut)

namespace HealthyQueryAt
variable {S A V cfg M} {cap : Capability} (Q : HealthyQueryAt S A V cfg M cap)

abbrev params := S.params (Model.pubOf Q.run.1) Q.hn

noncomputable abbrev trace := projectedTrace S
  (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn

noncomputable abbrev readerCut := Simulation.nativeCutMap S
  (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.cut

noncomputable abbrev readerKey := Q.run.2.key.symm Q.reader

theorem reader_state :
    Q.trace.state Q.readerKey Q.readerCut =
      Simulation.project ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).node := by
  rw [projectedTrace_state_boundary]
  simp only [Simulation.stateAt, Equiv.apply_symm_apply]

/-- Honesty is the native run's time-indexed honesty, clamped at its horizon. -/
def keys (t : Time) : Set (Fin (Fintype.card V)) :=
  {y | Q.run.2.key y ∉ Q.run.2.faultyAt (min t Q.run.2.horizon)}

theorem mem_keys (t : Time) (y : Fin (Fintype.card V)) :
    y ∈ Q.keys t ↔ Q.run.2.key y ∉ Q.run.2.faultyAt (min t Q.run.2.horizon) := by rfl

noncomputable abbrev deadline : Time := Q.run.2.cutTime Q.cut

theorem deadline_bounded : Q.deadline ≤ Q.run.2.horizon :=
  ((Model.sysOf_laws _ _ V).trace Q.run Q.valid).cutTime_le_horizon Q.cut Q.cut_bound

/-- A held block's decoded public time is its actual slot time. -/
theorem blockTime_eq {B : Blk Q.params}
    (hb : ((Q.run.2.stateBefore Q.cut Q.reader).st.1 Q.hn).fg.blocks B.root = some B) :
    AsChainShape.blockTime S (cfg.policies M) Q.run B.root =
      Q.params.toParams.slotTime B.slot := by
  have slot := (Binding.decoder_fields S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
    Q.reader Q.cut Q.cut_bound Q.ready.1 hb).2.1
  simp only [AsChainShape.blockTime, dite_eq_left Q.hn, slot]

end HealthyQueryAt
end FinalProgress
end Consensus.Goldilocks.Dynasty
end
