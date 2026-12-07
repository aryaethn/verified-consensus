module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State

public section

/-! # The dynasty counting phases as quorum-parametric steps

The dynasty finalization/pruning phase and height events are the generic quorum steps at the
dual quorum of the pre-step configuration. -/

namespace Consensus.Goldilocks.FG

/-- Native dynasty receipts use exactly the generic finalization/pruning phase,
regardless of the quorum decision procedure carried by the execution certificate. -/
theorem Dynasty_finalizedCountingState_quorumStep {n : Nat} {App : Type}
    (c : Dynasty.Cfg n App) (σ : ChainState n)
    (D : DecidablePred (Dynasty.dualQuorum c)) :
    @QuorumStep.finalizePrune n (Dynasty.dualQuorum c) D σ =
      Dynasty.finalizedCountingState c σ := by
  have hb : @QuorumStep.bestFinal n (Dynasty.dualQuorum c) D σ =
      Dynasty.bestFinal c σ := by
    rw [QuorumStep.bestFinal_eq_fold]
    unfold Dynasty.bestFinal
    congr 1
    funext acc p
    by_cases h : Dynasty.dualQuorum c (σ.fin p.1)
    · simp only [h, ite_eq_left]
      cases acc with
      | none => rfl
      | some r => by_cases hr : r.1 < p.1 <;> simp [hr]
    · simp [h]
  rw [QuorumStep.finalizePrune_eq_select]
  unfold Dynasty.finalizedCountingState
  rw [hb]
  cases Dynasty.bestFinal c σ <;> rfl

theorem Dynasty_heightEvents_quorumStep {n : Nat} {App : Type} (gp : FGParams)
    (c : Dynasty.Cfg n App) (σ : ChainState n) :
    Dynasty.heightEvents gp c σ = QuorumStep.heightEvents (Dynasty.dualQuorum c) gp.δt σ := by
  rw [QuorumStep.heightEvents_eq, Dynasty_finalizedCountingState_quorumStep]
  unfold Dynasty.heightEvents
  simp only [QuorumStep.justifies_iff, QuorumStep.timesOut_iff, Dynasty.JustificationGuard,
    FGParams.KW]
  congr 1

end Consensus.Goldilocks.FG

end
