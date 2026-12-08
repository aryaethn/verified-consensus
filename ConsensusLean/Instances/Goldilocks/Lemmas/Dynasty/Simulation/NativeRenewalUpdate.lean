module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportJoined
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Continuous wakefulness through a renewal deadline supplies its actual
joined AC update, independently of whether that tick signs a report. -/
theorem projectedTrace_update_of_awake (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {r : Nat} {b : Time}
    (hy : rho.key y ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts r + 6 * (S.params (pubOf E) hn).Δ))
    (hb : b ≤ (S.params (pubOf E) hn).ts r)
    (hw : ∀ t, b ≤ t →
      t ≤ (S.params (pubOf E) hn).ts r + 6 * (S.params (pubOf E) hn).Δ →
      (projectedTrace S epochOf rho hn).awake y t) :
    ∃ k l, AC.UpdateAt (projectedTrace S epochOf rho hn).projAC y k r l := by
  let sp := S.params (pubOf E) hn
  have hΔ := sp.toParams.hΔ
  have hp : sp.toParams.IsPublic (sp.ts r + 6 * sp.Δ) := by
    refine ⟨4 * (r : Int) + 6, ?_⟩
    simp only [AC.ACParams.ts]
    ring
  have ht : b ≤ sp.ts r + 6 * sp.Δ := by linarith
  have ha := hw _ ht le_rfl
  rw [projectedTrace_projAC] at ⊢
  have ha' : (nativeACTrace S epochOf rho hn).awake y (sp.ts r + 6 * sp.Δ) := by
    rw [nativeACTrace_awake_iff]
    exact (projectedTrace_awake S epochOf rho hn y _).mp ha
  obtain ⟨k, l, hc, hl, htime⟩ := nativeACTrace_tick_of_awake S epochOf rho hn hv hy hp ha'
  refine ⟨k, l, hc, hl, htime, ?_⟩
  have htime' : (projectedTrace S epochOf rho hn).time k = sp.ts r + 6 * sp.Δ := by
    simpa only [nativeACTrace_time_eq, projectedTrace_time] using htime
  have hs : sp.slot (sp.ts r + 6 * sp.Δ) = r + 1 := by
    apply AC.slot_of_mem sp (r + 1)
    all_goals simp only [AC.ACParams.ts]; push_cast; linarith
  have hj := projectedTrace_joined_of_awake S epochOf rho hn hv hcol
    (htime' ▸ hy) (b := b) ?_ ?_
  · simpa only [projectedTrace_projAC, projectedTrace_time, nativeACTrace_time_eq] using hj
  · rw [htime', hs, show ((r + 1 : Nat) : Int) - 1 = r by omega]
    exact hb
  · intro t hbt htk
    exact hw t hbt (htime' ▸ htk)

end Consensus.Goldilocks.Dynasty.Simulation

end
