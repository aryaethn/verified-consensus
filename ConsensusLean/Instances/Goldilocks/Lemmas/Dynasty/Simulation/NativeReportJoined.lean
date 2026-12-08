module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A native AC state is joined once its actual earlier restarts are at or
before the previous-slot boundary. Only honesty at the reading cut is needed. -/
theorem projectedTrace_joined_of_restarts (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hrs : ∀ k < i, (projectedTrace S epochOf rho hn).RestartAt y k →
      (projectedTrace S epochOf rho hn).time k ≤
        (S.params (pubOf E) hn).ts
          (((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time i) : Int) - 1)) :
    AC.joined (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y i)
      ((projectedTrace S epochOf rho hn).time i) := by
  let tr := (projectedTrace S epochOf rho hn).projAC
  have hr := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hd : 0 ≤ tr.time i := projectedTrace_time_nonneg S epochOf rho hn hv i
  have hp := hr.localRun.upTo hd
  have hj := AC.joined_state_of_restarts hp.toU hr.vstart hy i ?_
  · rw [Trace.upTo_state tr y (fun k hk => hr.localRun.time_mono hk.le)] at hj
    exact hj
  · intro k hki hk
    obtain ⟨l, hc, hl⟩ := hk
    obtain ⟨_, hc⟩ := (Trace.upTo_callAt _).mp hc
    exact hrs k hki ⟨l, Compose.projAC_callAt.mp hc, hl⟩

/-- Continuous native wakefulness bounds every restart by the interval start,
so a reader is joined once that start is before its previous-slot boundary. -/
theorem projectedTrace_joined_of_awake (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {i : Nat} {b : Time}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hb : b ≤ (S.params (pubOf E) hn).ts
      (((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time i) : Int) - 1))
    (hw : ∀ t, b ≤ t → t ≤ (projectedTrace S epochOf rho hn).time i →
      (projectedTrace S epochOf rho hn).awake y t) :
    AC.joined (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y i)
      ((projectedTrace S epochOf rho hn).time i) := by
  apply projectedTrace_joined_of_restarts S epochOf rho hn hv hcol hy
  intro k hki hk
  have hkb := projectedTrace_time_mono S epochOf rho hn hv hki.le
  have hrestart : (projectedTrace S epochOf rho hn).time k ≤ b := by
    by_contra! hlt
    obtain ⟨l, hc, hl⟩ := hk
    have hnative := (nativeACTrace_callAt S epochOf rho hn y k l).mpr
      ((projectedTrace_callAt S epochOf rho hn y k _).mp hc)
    obtain ⟨r, t, he, _, ht⟩ := nativeACTrace_restart_origin S epochOf rho hn ⟨l, hnative, hl⟩
    obtain ⟨_, _, hs⟩ := hv.restart_at_wake _ _ (List.mem_of_getElem? he)
    have ht' : (projectedTrace S epochOf rho hn).time k = t := by
      simpa only [nativeACTrace_time_eq, projectedTrace_time] using ht
    have hbt : b < t := ht' ▸ hlt
    have hti : t ≤ (projectedTrace S epochOf rho hn).time i := ht' ▸ hkb
    have ha := ((nativeTrace_awake_iff S epochOf rho hn y (t - 1)).mp
      ((projectedTrace_awake S epochOf rho hn y (t - 1)).mp
        (hw _ (Int.le_sub_one_of_lt hbt) ((sub_one_lt t).le.trans hti)))).1
    rw [hs] at ha
    cases ha
  exact hrestart.trans hb

end Consensus.Goldilocks.Dynasty.Simulation

end
