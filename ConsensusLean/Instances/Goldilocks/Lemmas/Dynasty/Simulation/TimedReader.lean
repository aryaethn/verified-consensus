module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedClock
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Unit-time ticks bound the ready reader's clock lag, including a cut just
before its tick and a cut just after its restart. -/
theorem stored_now_ge_cutTime_sub_one (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) {c : Time} (hc : 0 ≤ c)
    (hr : rho.point.Ready (c + 1) v (rho.cutTime i)) :
    rho.cutTime i - 1 ≤ (stateAt S epochOf rho hn v i).envelope.now := by
  obtain ⟨hn0, _⟩ := now_bounds_cut S epochOf rho hn hv v hi
  by_cases ht : 0 ≤ rho.cutTime i - 1
  · have hth : rho.cutTime i - 1 ≤ rho.horizon := by
      cases i with
      | zero => simp [Model.Run.cutTime] at ht
      | succ i =>
        have he := List.getElem?_eq_getElem (show i < rho.events.length by omega)
        have hb := (hv.in_horizon _ (List.mem_of_getElem? he)).2
        simp only [Model.Run.cutTime, he]
        linarith
    have hw : E.awake v (rho.cutTime i - 1) = true :=
      hr.2 _ (max_le ht (by linarith)) (by linarith)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
      (hv.tick_total v (rho.cutTime i - 1) ht hth
        (fun h => hr.1 (rho.faultyAt_mono
          (sub_le_self _ (by decide : (0 : Int) ≤ 1)) h)) hw)
    have hji : j < i := by
      cases i with
      | zero => simp [Model.Run.cutTime] at ht
      | succ k =>
        have he := List.getElem?_eq_getElem (show k < rho.events.length by omega)
        have htime : rho.cutTime (k + 1) = (rho.events[k]).time := by
          simp [Model.Run.cutTime, he]
        by_contra h
        have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt
          rho hv he hj (show k < j by omega)
        change (rho.events[k]).time < rho.cutTime (k + 1) - 1 ∨
          (rho.events[k]).time = rho.cutTime (k + 1) - 1 ∧ _ at horder
        rw [htime] at horder
        rcases horder with horder | ⟨horder, _⟩ <;> linarith
    have hclock := now_after_local_event S epochOf rho hn hv (v := v) hj rfl
    have hm := now_mono S epochOf rho hn hv v (show j + 1 ≤ i by omega)
    dsimp only at hm
    rw [hclock] at hm
    exact hm
  · linarith

/-- The extra unit of ready history pays for the retained clock's one-unit lag. -/
theorem ready_at_stored_now (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) {c : Time} (hc : 0 ≤ c)
    (hr : rho.point.Ready (c + 1) v (rho.cutTime i)) :
    rho.point.Ready c v (stateAt S epochOf rho hn v i).envelope.now := by
  obtain ⟨_, hnT⟩ := now_bounds_cut S epochOf rho hn hv v hi
  have hlag := stored_now_ge_cutTime_sub_one S epochOf rho hn hv hi hc hr
  refine ⟨fun h => hr.1 (rho.faultyAt_mono hnT h),
    fun τ hlo hhi => hr.2 τ ?_ (hhi.trans hnT)⟩
  apply max_le
  · exact (le_max_left _ _).trans hlo
  · have := (le_max_right _ _).trans hlo
    linarith

end Consensus.Goldilocks.Dynasty.Simulation

end
