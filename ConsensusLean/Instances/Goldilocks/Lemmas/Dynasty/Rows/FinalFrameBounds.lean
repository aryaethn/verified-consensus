module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.FrameBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeCatchRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.SysLog

public section

/-! # Native frame bounds in the selected final query's reset interval -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

private theorem final_frame_timing (Q : FinalQueryAt S A V cfg M) :
    0 ≤ Healing.cutZ Q.params.toParams Q.gst ∧
    Healing.cutZ Q.params.toParams Q.gst + Q.params.Δ + 1 ≤
      Q.start + 4 * Q.params.Δ ∧
    AC.gbar Q.gst + 2 * Q.params.Δ ≤ Q.start + 4 * Q.params.Δ := by
  have hlo := Healing.lt_cutZ Q.params Q.gst
  have hhi := Healing.cutZ_le Q.params Q.gst
  have hg := le_max_right Q.gst 0
  have hΔ := Q.run.1.ΔAC_pos
  change AC.gbar Q.gst + 8 * Q.run.1.ΔAC < _ at hlo
  change _ ≤ AC.gbar Q.gst + 12 * Q.run.1.ΔAC at hhi
  change 0 ≤ _ ∧ _ + Q.run.1.ΔAC + 1 ≤
    AC.gbar Q.gst + 19 * Q.run.1.ΔAC + 1 + 4 * Q.run.1.ΔAC ∧
    AC.gbar Q.gst + 2 * Q.run.1.ΔAC ≤
    AC.gbar Q.gst + 19 * Q.run.1.ΔAC + 1 + 4 * Q.run.1.ΔAC
  dsimp only [AC.gbar] at hlo hhi ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem final_native_awake (Q : FinalQueryAt S A V cfg M)
    (y : Fin (Fintype.card V)) (t : Time)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (ht : AC.gbar Q.gst ≤ t) (hb : t ≤ Q.deadline) : Q.trace.awake y t := by
  rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff]
  have hhealthy := Q.healthy.2.1.2
  refine ⟨hhealthy (Q.run.2.key y) t ht (hb.trans Q.deadline_bounded) hy,
    (le_max_right Q.gst 0).trans ht, hb.trans Q.deadline_bounded⟩

set_option backward.isDefEq.respectTransparency false in
/-- The final query supplies snapshot timing and native catch-up; local execution
and relay service remain independent suppliers. -/
theorem final_native_bounds (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) Q.trace ini ownOrigin)
    (ΔF hold : Time)
    (_ : Generic.Service Q.trace H Q.gst ΔF Q.deadline hold)
    (y : Fin (Fintype.card V)) (i : Nat)
    (_ : y ∈ H (Q.trace.time i))
    (_ : Q.start + 4 * Q.params.Δ ≤ Q.trace.time i)
    (_ : Q.trace.time i ≤ Q.deadline),
    Healing.Growing.HZ Q.trace H Q.gst ≤ (Q.trace.state y i).fg.hmax ∧
      (Q.trace.state y i).fg.hj < (Q.trace.state y i).fg.hmax := by
  intro H law labels proposer dg ini ownOrigin hrun ΔF hold svc y i hy hlo hib
  have htim := final_frame_timing Q
  have hnet : Q.run.2.log.PSync Q.run.2.point Q.gst := by
    apply (Model.sysOf_delivers_iff Q.run.2 _ _ _).mp
    exact Q.healthy.1
  have catchup := Simulation.projectedTrace_catchRun S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
    hnet (fun v u hu hub _ hv => Q.healthy.2.1.2 v u hu hub hv)
  exact native_HZ_le_hmax_of_awake S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget law labels proposer dg ini ownOrigin hrun
    Q.gst ΔF Q.deadline (2 * Q.params.Δ) hold svc catchup
    (final_native_awake Q) htim.1 y i hy (htim.2.1.trans hlo) hib
    (hib.trans Q.deadline_bounded) (htim.2.2.trans hlo)

set_option backward.isDefEq.respectTransparency false in
/-- The final query pays the exact two-delay frame comparison without an
additional wakefulness, catch-up or coherence hypothesis. -/
theorem final_native_frame_lag (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) Q.trace ini ownOrigin)
    (ΔF hold : Time)
    (_ : Generic.Service Q.trace H Q.gst ΔF Q.deadline hold)
    (x z : Fin (Fintype.card V)) (i m : Nat)
    (_ : x ∈ H (Q.trace.time i)) (_ : z ∈ H (Q.trace.time m))
    (_ : Q.start + 4 * Q.params.Δ ≤ Q.trace.time i)
    (_ : Q.trace.time i + 2 * Q.params.Δ ≤ Q.trace.time m)
    (_ : Q.trace.time m ≤ Q.deadline),
    Generic.frameKey (goldilocksNode Q.params) (Q.trace.state x i).fg ≤
      Generic.frameKey (goldilocksNode Q.params) (Q.trace.state z m).fg := by
  intro H law labels proposer dg ini ownOrigin hrun ΔF hold svc x z i m hx hz hlo him hmb
  have htim := final_frame_timing Q
  have hnet : Q.run.2.log.PSync Q.run.2.point Q.gst := by
    apply (Model.sysOf_delivers_iff Q.run.2 _ _ _).mp
    exact Q.healthy.1
  have catchup := Simulation.projectedTrace_catchRun S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
    hnet (fun v u hu hub _ hv => Q.healthy.2.1.2 v u hu hub hv)
  have hc := Simulation.projectedTrace_honest_blocks_coherent S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
  apply native_frameKey_lag_of_awake S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget law labels proposer dg ini ownOrigin hrun
    Q.gst ΔF Q.deadline (2 * Q.params.Δ) hold (Q.start + 4 * Q.params.Δ)
    svc catchup hc (final_native_awake Q) ?_ x z i m hx hz hlo him hmb
    (hmb.trans Q.deadline_bounded) ?_
  · linarith [htim.2.1, Q.params.toParams.hΔ]
  · exact htim.2.2.trans (hlo.trans (by linarith [Q.params.toParams.hΔ]))
end Consensus.Goldilocks.Dynasty.FinalProgress
end
