module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.VoteProvenance
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Pool membership also covers the intermediate optimistic-check states:
their pools survive to the post-call state. Only the AC contract is needed. -/
theorem projectedTrace_committeeP (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))} {U} {ini}
    (hr : Growing.ACLocalRun (goldilocksNode (S.params (Model.pubOf E) hn)) H U
      (Simulation.nativeACTrace S epochOf rho hn) ini) :
    AC.CommitteePAt (voteK S epochOf rho) (projectedTrace S epochOf rho hn).projAC H := by
  rw [projectedTrace_projAC]
  refine ⟨fun _ y _ i _ s v hp => nativeACTrace_pool_member S epochOf rho hn hv y i s v hp,
    fun y i l A hy hp s v hvp => ?_⟩
  have hr' := hr.upTo (hr.time_nonneg i)
  have hp' : AC.OptimisticPoint
      ((Simulation.nativeACTrace S epochOf rho hn).upTo
        ((Simulation.nativeACTrace S epochOf rho hn).time i)) y i l A :=
    (AC.upTo_optimisticPoint hr.time_mono).mpr ⟨le_rfl, hp⟩
  have hpost := AC.optimisticPoint_pool_postU hr'.toU hy hp' s hvp
  rw [Trace.upTo_state _ y (i := i + 1)
    (fun k hk => hr.time_mono (Nat.le_of_lt_succ hk))] at hpost
  exact nativeACTrace_pool_member S epochOf rho hn hv y (i + 1) s v hpost

/-- The native selected committees satisfy the stock consumer interface once
the independent AC scheduling contract is supplied. -/
theorem projectedTrace_committeeFacts (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))} {U} {ini}
    (hr : Growing.ACLocalRun (goldilocksNode (S.params (Model.pubOf E) hn)) H U
      (Simulation.nativeACTrace S epochOf rho hn) ini) :
    Compose.Growing.CommitteeFacts (projectedTrace S epochOf rho hn) H (voteK S epochOf rho) := by
  refine ⟨voteK_ncard S epochOf rho hn hv,
    projectedTrace_committeeP S epochOf rho hn hv hr, ?_⟩
  intro t _ x _ i _ s
  rw [projectedTrace_ac_state]
  exact nativeACTrace_gate S epochOf rho hn hv x i s

/-- The native AC contract supplies the committee facts without an extra premise. -/
theorem native_committeeFacts (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    Compose.Growing.CommitteeFacts (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) (voteK S epochOf rho) := by
  have hr := (projectedTrace_acRun S epochOf rho hn hv rfl hcol).localRun
  rw [projectedTrace_projAC] at hr
  exact projectedTrace_committeeFacts S epochOf rho hn hv hr

end Consensus.Goldilocks.Dynasty
end
