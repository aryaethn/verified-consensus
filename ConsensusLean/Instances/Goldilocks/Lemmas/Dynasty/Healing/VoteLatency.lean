module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReportOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native reports have zero signing-call latency, regardless of the calendar
that decides when reports occur. The same source and unchanged FG state supply
the height inequality, reflexive ancestry and original-report witness. -/
theorem projectedTrace_voteLatency_zero
    (H : Time → Set (Fin (Fintype.card V))) :
    Generic.VoteLatencyAt (projectedTrace S epochOf rho hn) H 0 := by
  refine ⟨fun y i B hreport _ => ?_⟩
  obtain ⟨l, hc, hl, hb⟩ := hreport
  have hc' := (projectedTrace_callAt S epochOf rho hn y i (.ac l)).mp hc
  have hb' : ((goldilocksNode (S.params (pubOf E) hn)).toFG
      ((nativeTrace S epochOf rho hn).state y i).ac l.frame
      ((nativeTrace S epochOf rho hn).time i)).2 = some B := by
    rw [Dynasty.projectedTrace_state S epochOf rho hn y i, project_eq, projectedTrace_time] at hb
    exact hb
  obtain ⟨signed, hs, ht, hf⟩ := nativeTrace_report_next S epochOf rho hn y i l B hc' hl hb'
  refine ⟨i + 1, by omega, ?_, B, signed,
    (projectedTrace_callAt S epochOf rho hn y (i + 1) _).mpr hs, ?_, .refl,
    i, le_rfl, by omega, l, hc, hl, hb⟩
  · simp only [projectedTrace_time, ht, add_zero, le_refl]
  · rw [Dynasty.projectedTrace_state S epochOf rho hn y i,
      Dynasty.projectedTrace_state S epochOf rho hn y (i + 1), project_eq, project_eq, hf]

end Consensus.Goldilocks.Dynasty.Simulation
