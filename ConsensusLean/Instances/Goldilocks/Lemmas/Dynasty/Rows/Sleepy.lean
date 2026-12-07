module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Joined
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Growing

public section

/-! # Native inputs to the finite sleepy rows

These bridges use the actual dynasty execution. In particular, frame validity
and the population counts do not assume execution of the stock FG handler.
The service bridge keeps native AC synchrony and node acceptance relay separate.
-/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every projected reader sees a reachable native frame, independently of
honesty and of the choice of quorum tests. -/
theorem projectedTrace_frame_ok (y : Fin (Fintype.card V)) (i : Nat) :
    FrameOK (Goldilocks.Node.frame ((projectedTrace S P rho hn).state y i)) := by
  rw [projectedTrace_state, Simulation.project_eq]
  exact Simulation.nativeTrace_frame_ok S P rho hn y i

/-- The sleepy population count is exactly the native AC count, including
the actual restart-based joining test. -/
theorem projectedTrace_faultBound_iff (hv : rho.ExecutionValid)
    (H : Time → Set (Fin (Fintype.card V))) (t d : Time) :
    (projectedTrace S P rho hn).FaultBoundAt H t d ↔
      (H d)ᶜ.ncard <
        AC.honestAwakeJoined (Simulation.nativeACTrace S P rho hn) (H d) t := by
  change (H d)ᶜ.ncard < (projectedTrace S P rho hn).honestAwakeJoined (H d) t ↔ _
  rw [projectedTrace_honestAwakeJoined S P rho hn hv]

/-- Native AC synchrony supplies both AC fields of the finite sleepy
service. Only the node-level acceptance relay remains a separate input. -/
theorem projectedTrace_sleepyService
    {H : Time → Set (Fin (Fintype.card V))} {ΔF b : Time}
    (hΔF : 0 < ΔF)
    (hs : SyncACAt (goldilocksNode (S.params (Model.pubOf E) hn)) H
      ((projectedTrace S P rho hn).HonestBlocksAt H) 0 b
      (Simulation.nativeACTrace S P rho hn))
    (relay : ∀ x i B, x ∈ H ((projectedTrace S P rho hn).time i) →
      (projectedTrace S P rho hn).AcceptAt x i B →
      0 ≤ (projectedTrace S P rho hn).time i →
      ∀ y j, y ∈ H ((projectedTrace S P rho hn).time j) →
        (projectedTrace S P rho hn).IsCall y j →
        (projectedTrace S P rho hn).deadline y j
          ((projectedTrace S P rho hn).time i) (S.params (Model.pubOf E) hn).Δ ≤ b →
        (projectedTrace S P rho hn).deadline y j
          ((projectedTrace S P rho hn).time i) (S.params (Model.pubOf E) hn).Δ ≤
            (projectedTrace S P rho hn).time j →
        Anc ((projectedTrace S P rho hn).HonestBlocksAt H)
          ((projectedTrace S P rho hn).state y j).fg.F B →
        (projectedTrace S P rho hn).BlockAcceptedBy y j
          ((projectedTrace S P rho hn).time i) B) :
    Compose.Growing.SleepyServiceBefore (projectedTrace S P rho hn) H ΔF b := by
  have hs' : SyncACAt (goldilocksNode (S.params (Model.pubOf E) hn)) H
      ((projectedTrace S P rho hn).HonestBlocksAt H) 0 b
      (projectedTrace S P rho hn).projAC := by
    rwa [projectedTrace_projAC]
  have source_le (y : Fin (Fintype.card V)) (j : Nat) (t : Time) :
      t ≤ (projectedTrace S P rho hn).projAC.deadline y j t := by
    unfold ACTrace.deadline
    cases (projectedTrace S P rho hn).projAC.lastWake y j with
    | bot => exact le_add_of_nonneg_right (S.params (Model.pubOf E) hn).toParams.hΔ.le
    | coe w =>
      exact (le_max_left t w).trans
        (le_add_of_nonneg_right (S.params (Model.pubOf E) hn).toParams.hΔ.le)
  refine ⟨hΔF, ?_, ?_, relay⟩
  · intro x i v hx hv hi y j l hy hc hb hj
    apply (AC.messageServedBefore_iff _ _ _ _).mpr
    exact Or.inl (hs'.1 x i v hx hv hi ((source_le y j _).trans hb) y j l hy hc hj)
  · intro x i B hx hB hi y j l hy hc hb hj ha
    exact hs'.2 x i B hx hB hi ((source_le y j _).trans hb) y j l hy hc hj ha

end Consensus.Goldilocks.Dynasty
end
