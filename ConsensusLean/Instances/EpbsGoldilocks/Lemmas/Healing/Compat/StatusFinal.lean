module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus

/-! # The final case of the status carry

`StatusFinalCase` (StatusCast.lean) for high sources: the source's beacon is in the cast frame,
or the cast frame's finalized block is above the source with its status (`statusFinal_at_cast`,
JointStatus.lean, X4's route). Its comparability premise, with the sources held before the cast,
comes from the carry before the cast (`sourcesComparable_before`), not from the status carry it
serves. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`StatusFinalCase` for high sources.** -/
theorem statusFinalCase_of_prior (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {Q : Lock → Nat → Prop} {z : Time} (hA : AttSourcedByLock r Q H)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root)
    (hC : RefinedCountedBefore r Q) (hS : RefinedSameSlot r Q)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b) :
    StatusFinalCase r Q z := by
  rw [statusFinalCase_iff]
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe
  exact statusFinal_at_cast hv hnc hf hA hQh hL hc hab
    (fun L' n' hL' hn' => sourcesComparable_before hv hnc hC hS hQz hBA hL hst hc hjz hlt hprior
      hL' hn') hq hqe

end Consensus.EpbsGoldilocks

end
