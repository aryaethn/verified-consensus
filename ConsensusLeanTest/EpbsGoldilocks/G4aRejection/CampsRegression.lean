module
public import ConsensusLeanTest.EpbsGoldilocks.G4aRejection.CacWindow

@[expose] public section

/-! # Regression for the unresolved-FULL-vote gap (fix (a′))

Fix (a′) makes `Confirmation.optimisticSelect` test its 3/4 quorum on
`(actual Φ {V with held := V.support} x).card`. On the `CacWindow` Camps batch, camp X's count on
`(X', PENDING)` then drops from 6 to the 3 resolved honest votes, so no optimistic lock forms
(`camp_x_no_quorum`). Once the fix lands, extend this with the `optimisticSelect` call itself. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.CampsRegression

open CacWindow G4bRejection

/-- Under (a′), camp X's quorum count is the 3 resolved honest `X'` votes. -/
theorem actual_resolved_xP :
    (Confirmation.actual Φ { V with held := V.support } xP).card = 3 := by
  classical
  have hx := tree_mem 1 (by decide)
  have hy := tree_mem 2 (by decide)
  have hne : ¬Extends Φ xP yE := not_ext _ _ (by decide) (by decide)
  have h : Confirmation.actual Φ { V with held := V.support } xP = {0, 1, 2} := by
    unfold Confirmation.actual
    simp only [V, honest, Finset.filter_insert, Finset.filter_singleton, hv, ext_xP_xE, hne, hx,
      hy, true_and, false_and, ite_true, ite_false]
    decide
  rw [h]; rfl

/-- **No lock.** `3 · 8 > 4 · 3`: camp X's optimistic test fails under (a′). -/
theorem camp_x_no_quorum :
    ¬ 3 * 8 ≤ 4 * (Confirmation.actual Φ { V with held := V.support } xP).card := by
  rw [actual_resolved_xP]; decide

end Consensus.EpbsGoldilocks.Test.G4aRejection.CampsRegression

end
