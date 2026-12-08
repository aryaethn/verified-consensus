module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSignSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedSourceCalls

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every AC call uses the actual native pre-state frame. -/
theorem projectedTrace_call_frame {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.ac l)) :
    l.frame = Goldilocks.Node.frame ((projectedTrace S epochOf rho hn).state y k) := by
  have hcn := (projectedTrace_callAt S epochOf rho hn y k _).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hy : y = rho.ownKey e.node := hcn.1.symm.trans hnode
  rw [projectedTrace_state, hy, hk, nativeTrace_state_at S epochOf rho hn he
    (List.getElem?_eq_some_iff.mp hg).1.le]
  rw [project_eq]
  exact (timedMicroState_ac_law S epochOf rho hn e.node i j _ l hg).1

/-- A native attestation attempt immediately follows its actual source report.
The source update changes AC only, so the FG state is identical at both cuts. -/
theorem projectedTrace_sign_source {y : Fin (Fintype.card V)} {k : Nat}
    {C : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    {signed : Option (FG.Att (Fintype.card V))}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.fg (.attest C signed))) :
    ∃ j, k = j + 1 ∧ Generic.ReportAt (projectedTrace S epochOf rho hn) y j C ∧
      (projectedTrace S epochOf rho hn).time j = (projectedTrace S epochOf rho hn).time k ∧
      ((projectedTrace S epochOf rho hn).state y k).fg =
        ((projectedTrace S epochOf rho hn).state y j).fg := by
  obtain ⟨j, hj, l, hl, hcall, ht, htarget, hfg⟩ :=
      nativeTrace_sign_source S epochOf rho hn y k C signed
    ((projectedTrace_callAt S epochOf rho hn y k _).mp hc)
  refine ⟨j, hj, ⟨l, (projectedTrace_callAt S epochOf rho hn y j _).mpr hl,
    hcall, ?_⟩, ?_, ?_⟩
  · rw [projectedTrace_state, projectedTrace_time, project_eq]
    exact htarget
  · simpa only [projectedTrace_time] using ht
  · rw [projectedTrace_state, projectedTrace_state, project_eq, project_eq]
    exact congrArg (fun fg => fg.toStore) hfg

/-- The native cut history supplies the selected execution call correspondences
without honesty or horizon assumptions. -/
theorem projectedTrace_sourceCalls (H : Time → Set (Fin (Fintype.card V)))
    (horizon : Time) :
    Generic.SelectedSourceCalls (projectedTrace S epochOf rho hn) H horizon where
  frame _ _ _ _ _ hc := projectedTrace_call_frame S epochOf rho hn hc
  source _ _ _ _ _ _ hc := projectedTrace_sign_source S epochOf rho hn hc

end Consensus.Goldilocks.Dynasty.Simulation
end
