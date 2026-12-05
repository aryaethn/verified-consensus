module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Forget registry bookkeeping only. Labels, event addresses, times and awake
intervals remain those of the native execution, not a replay of stock handlers. -/
noncomputable def projectedTrace : RunTrace (goldilocksNode (S.params (Model.pubOf E) hn)) where
  init y := Simulation.project ((Simulation.nativeTrace S P rho hn).init y)
  node := (Simulation.nativeTrace S P rho hn).node
  time := (Simulation.nativeTrace S P rho hn).time
  event := (Simulation.nativeTrace S P rho hn).event
  pos := (Simulation.nativeTrace S P rho hn).pos
  label := (Simulation.nativeTrace S P rho hn).label
  post k := Simulation.project ((Simulation.nativeTrace S P rho hn).post k)
  awake := (Simulation.nativeTrace S P rho hn).awake
  observationHorizon := (Simulation.nativeTrace S P rho hn).observationHorizon

theorem projectedTrace_node (k : Nat) :
    (projectedTrace S P rho hn).node k = (Simulation.nativeTrace S P rho hn).node k := by rfl

theorem projectedTrace_label (k : Nat) :
    (projectedTrace S P rho hn).label k = (Simulation.nativeTrace S P rho hn).label k := by rfl

theorem projectedTrace_post (k : Nat) :
    (projectedTrace S P rho hn).post k =
      Simulation.project ((Simulation.nativeTrace S P rho hn).post k) := by rfl

theorem projectedTrace_state (y : Fin (Fintype.card V)) (k : Nat) :
    (projectedTrace S P rho hn).state y k =
      Simulation.project ((Simulation.nativeTrace S P rho hn).state y k) := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Trace.state, Trace.state]
    rw [projectedTrace_node, projectedTrace_label, projectedTrace_post]
    split <;> simp_all

theorem projectedTrace_callAt (y : Fin (Fintype.card V)) (k : Nat)
    (c : Cut (goldilocksNode (S.params (Model.pubOf E) hn))) :
    (projectedTrace S P rho hn).CallAt y k c ↔
      (Simulation.nativeTrace S P rho hn).CallAt y k c := by rfl

theorem projectedTrace_time (k : Nat) :
    (projectedTrace S P rho hn).time k = (Simulation.nativeTrace S P rho hn).time k := by rfl

theorem projectedTrace_ac_state (y : Fin (Fintype.card V)) (k : Nat) :
    ((projectedTrace S P rho hn).state y k).ac =
      (Simulation.nativeACTrace S P rho hn).state y k := by
  rw [projectedTrace_state, Simulation.project_eq, Simulation.nativeACTrace_state]

theorem projectedTrace_state_boundary (i : Nat) (y : Fin (Fintype.card V)) :
    (projectedTrace S P rho hn).state y (Simulation.nativeCutMap S P rho hn i) =
      Simulation.project (Simulation.stateAt S P rho hn (rho.key y) i).node := by
  rw [projectedTrace_state, Simulation.nativeTrace_state_boundary]

theorem projectedTrace_projAC_callAt (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn))) :
    (projectedTrace S P rho hn).projAC.CallAt y k l ↔
      (Simulation.nativeACTrace S P rho hn).CallAt y k l := by
  rw [Simulation.nativeACTrace_callAt]
  simp only [Trace.CallAt, RunTrace.projAC, projectedTrace]
  cases h : (Simulation.nativeTrace S P rho hn).label k with
  | none => simp
  | some c => cases c <;> simp [RunTrace.acLabel]

end Consensus.Goldilocks.Dynasty
end
