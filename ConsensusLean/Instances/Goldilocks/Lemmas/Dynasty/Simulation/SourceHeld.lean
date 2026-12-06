module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

theorem projectedTrace_report_held {y : Fin (Fintype.card V)} {k : Nat}
    {C : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hr : Generic.ReportAt (projectedTrace S P rho hn) y k C) :
    C ∈ ((projectedTrace S P rho hn).state y k).fg.tree := by
  obtain ⟨l, hc, _, hr⟩ := hr
  have hfr := projectedTrace_call_frame S P rho hn hc
  have hok : FrameOK l.frame := by
    rw [hfr, projectedTrace_state, project_eq]
    exact nativeTrace_frame_ok S P rho hn y k
  have hm := (AC.toFG_source hok hr).1.1
  rw [hfr] at hm
  exact hm.1

theorem projectedTrace_attest_held {y : Fin (Fintype.card V)} {k : Nat}
    {C : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    {signed : Option (FG.Att (Fintype.card V))}
    (hc : (projectedTrace S P rho hn).CallAt y k (.fg (.attest C signed))) :
    C ∈ ((projectedTrace S P rho hn).state y k).fg.tree := by
  obtain ⟨j, _, hr, _, hfg⟩ := projectedTrace_sign_source S P rho hn hc
  rw [hfg]
  exact projectedTrace_report_held S P rho hn hr

theorem projectedTrace_sign_wellFormed {y : Fin (Fintype.card V)} {k : Nat}
    {C : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S P rho hn).CallAt y k (.fg (.attest C (some a)))) :
    a.WellFormed := by
  have hl := nativeTrace_cutStepWith S P rho hn
    ((projectedTrace_callAt S P rho hn y k _).mp hc).2
  rw [((projectedTrace_callAt S P rho hn y k _).mp hc).1] at hl
  have hcl := hl.1
  rw [project_eq, project_eq] at hcl
  change ((nativeTrace S P rho hn).state y k).record.createAtt y
    (((nativeTrace S P rho hn).state y k).fg.σ
      (((nativeTrace S P rho hn).state y k).fg.σ C.root).Th) = some (a, _) at hcl
  obtain ⟨h1, hj, hp⟩ := Store.entry_input (nativeTrace_reachable S P rho hn y k)
    (((nativeTrace S P rho hn).state y k).fg.σ C.root).Th
  exact Compose.createAtt_wellFormed h1 hj hp hcl

/-- Well-formedness at an actual signing cut, in the vocabulary of the healing kernels. -/
theorem projectedTrace_signAt_wellFormed {y : Fin (Fintype.card V)} {k : Nat}
    {a : FG.Att (Fintype.card V)}
    (hs : (projectedTrace S P rho hn).SignAt y k a) : a.WellFormed := by
  obtain ⟨C, hc⟩ := hs
  exact projectedTrace_sign_wellFormed S P rho hn hc

end Consensus.Goldilocks.Dynasty.Simulation
end
