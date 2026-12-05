module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.VoteProvenance
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Pool membership also covers the intermediate optimistic-check states:
their pools survive to the post-call state. Only the AC contract is needed. -/
theorem projectedTrace_committeeP (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))} {U}
    (hr : Growing.ACLocalRun (goldilocksNode (S.params (Model.pubOf E) hn)) H U
      (Simulation.nativeACTrace S P rho hn))
    (hmsg : ∀ y i l v, (Simulation.nativeACTrace S P rho hn).CallAt y i l →
      l.call = .message v → v.val ∈ (voteK S P rho).committee v.slot) :
    AC.CommitteePAt (voteK S P rho) (projectedTrace S P rho hn).projAC H := by
  rw [projectedTrace_projAC]
  refine ⟨fun _ y _ i _ s v hp => nativeACTrace_pool_member S P rho hn hv hmsg y i s v hp,
    fun y i l A hy hp s v hvp => ?_⟩
  have hr' := hr.upTo (hr.time_nonneg i)
  have hp' : AC.OptimisticPoint
      ((Simulation.nativeACTrace S P rho hn).upTo
        ((Simulation.nativeACTrace S P rho hn).time i)) y i l A :=
    (AC.upTo_optimisticPoint hr.time_mono).mpr ⟨le_rfl, hp⟩
  have hpost := AC.optimisticPoint_pool_postU hr'.toU hy hp' s hvp
  rw [Trace.upTo_state _ y (i := i + 1)
    (fun k hk => hr.time_mono (Nat.le_of_lt_succ hk))] at hpost
  exact nativeACTrace_pool_member S P rho hn hv hmsg y (i + 1) s v hpost

/-- The native selected committees satisfy the stock consumer interface once
checked-message membership and the independent AC scheduling contract are supplied. -/
theorem projectedTrace_committeeFacts (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))} {U}
    (hr : Growing.ACLocalRun (goldilocksNode (S.params (Model.pubOf E) hn)) H U
      (Simulation.nativeACTrace S P rho hn))
    (hmsg : ∀ y i l v, (Simulation.nativeACTrace S P rho hn).CallAt y i l →
      l.call = .message v → v.val ∈ (voteK S P rho).committee v.slot) :
    Compose.Growing.CommitteeFacts (projectedTrace S P rho hn) H (voteK S P rho) := by
  refine ⟨voteK_ncard S P rho hn hv,
    projectedTrace_committeeP S P rho hn hv hr hmsg, ?_⟩
  intro t _ x _ i _ s
  rw [projectedTrace_ac_state]
  exact nativeACTrace_gate S P rho hn hv x i s

end Consensus.Goldilocks.Dynasty
end
