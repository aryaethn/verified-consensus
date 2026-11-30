module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

/-! # G4(c): payment evidence does not affect the AC interface -/

public section

namespace Consensus.EpbsGoldilocks

theorem payment_non_interference (ep : EpbsParams) : PaymentNonInterference ep := by
  intro p hn sp ac self A Φ t
  dsimp only [sp, ac]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    cases c <;> simp only [Goldilocks.ACInterface.step, eraseCall, epbsAC] <;>
      simp only [eraseState_idem, eraseFrame_idem]
    rename_i B
    change Beacon sp.n at B
    rw [eraseState_idem]
    rfl
  all_goals simp only [epbsAC, eraseState_idem, eraseFrame_idem]
  rw [eraseState_idem]

end Consensus.EpbsGoldilocks

end
