module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.GenericPremises
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Premises
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Joining on the projected execution reads precisely the native AC restarts. -/
theorem projectedTrace_joined_iff (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (t : Time) :
    (projectedTrace S P rho hn).JoinedAt y t ↔
      AC.JoinedAt (Simulation.nativeACTrace S P rho hn) y t := by
  rw [← projectedTrace_projAC S P rho hn]
  exact Compose.projAC_joinedAt_iff (tr := projectedTrace S P rho hn)
    (fun k => (projectedTrace_time S P rho hn k).symm ▸
      Simulation.nativeTrace_time_nonneg S P rho hn hv k) y t

/-- Fault-bound populations agree exactly: both use the same awake intervals
and actual restart-based joining test. -/
theorem projectedTrace_honestAwakeJoined (hv : rho.ExecutionValid)
    (H : Set (Fin (Fintype.card V))) (t : Time) :
    (projectedTrace S P rho hn).honestAwakeJoined H t =
      AC.honestAwakeJoined (Simulation.nativeACTrace S P rho hn) H t := by
  unfold RunTrace.honestAwakeJoined AC.honestAwakeJoined
  congr 1
  ext y
  have ha : (projectedTrace S P rho hn).awake y t ↔
      (Simulation.nativeTrace S P rho hn).awake y t := projectedTrace_awake S P rho hn y t
  exact Iff.rfl.and ((ha.trans (Simulation.nativeACTrace_awake_iff S P rho hn y t).symm).and
    (projectedTrace_joined_iff S P rho hn hv y t))

end Consensus.Goldilocks.Dynasty
end
