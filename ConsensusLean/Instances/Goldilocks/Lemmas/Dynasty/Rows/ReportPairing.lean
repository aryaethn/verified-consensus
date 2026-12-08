module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReportOrigin

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A projected native report supplies the actual adjacent client attempt,
including a suppressed signature, without a stock handler execution. -/
theorem projected_report_next {y : Fin (Fintype.card V)} {k : Nat}
    {C : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.ac l)) (hl : l.call = .toFG)
    (ht : ((goldilocksNode (S.params (pubOf E) hn)).toFG
      ((projectedTrace S epochOf rho hn).state y k).ac l.frame
      ((projectedTrace S epochOf rho hn).time k)).2 = some C) :
    ∃ signed, (projectedTrace S epochOf rho hn).CallAt y (k + 1) (.fg (.attest C signed)) ∧
      (projectedTrace S epochOf rho hn).time (k + 1) = (projectedTrace S epochOf rho hn).time k ∧
      ((projectedTrace S epochOf rho hn).state y (k + 1)).fg =
        ((projectedTrace S epochOf rho hn).state y k).fg := by
  rw [projectedTrace_callAt] at hc
  rw [projectedTrace_state, Simulation.project_eq, projectedTrace_time] at ht
  obtain ⟨signed, hs, htime, hfg⟩ :=
    Simulation.nativeTrace_report_next S epochOf rho hn y k l C hc hl ht
  refine ⟨signed, (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hs, ?_, ?_⟩
  · simpa only [projectedTrace_time] using htime
  · rw [projectedTrace_state, projectedTrace_state, Simulation.project_eq,
      Simulation.project_eq]
    exact congrArg (·.toStore) hfg

end Consensus.Goldilocks.Dynasty
end
