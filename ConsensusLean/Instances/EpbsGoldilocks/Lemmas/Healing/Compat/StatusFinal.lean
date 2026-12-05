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

/-- Finality only queries comparison against high fast attestation sources. Their label floor
comes from the release, not from the cast; in particular this does not assert that their
counted ballots are in the warm window. -/
theorem statusFinalCase_of_resetFast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    {Q : Lock → Nat → Prop} (hQh : ∀ L n, Q L n → HighAt r (resetHeight r g) L.target.root)
    (hcmp : ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → StatusPrior r Q z j →
      ∀ l m, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l m →
        m ≤ j → NodesComparable r L.target l.target) :
    StatusFinalCase r Q z := by
  rw [statusFinalCase_iff]
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe
  exact statusFinal_at_cast_of_attSources hv hnc hf (attSourcedByLockBy_resetFast hv hnc hD hF)
    (fun _ _ hl => (highLock_iff.mp hl).2) (hQh L n hL) hc hjz hab
    (hcmp L n hL hst c j hc hjz hlt hprior) hq hqe

/-- Compare finality witnesses by the carry to the later source's counted ballot. Only
fast attestation witnesses enter this comparison, including when the carried source is slow. -/
theorem statusFinalCase_of_resetFast_carry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    {Q : Lock → Nat → Prop} (hQh : ∀ L n, Q L n → HighAt r (resetHeight r g) L.target.root)
    (hQFast : ∀ l m, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l m →
      m ≤ r.2.events.length → r.2.cutTime m ≤ z → Q l m)
    (hC : RefinedCountedBefore r Q) (hS : RefinedSameSlot r Q)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b) :
    StatusFinalCase r Q z := by
  refine statusFinalCase_of_resetFast hv hnc hD hf hF hQh ?_
  intro L n hL hst c j hc hjz hlt hprior l m hl hm
  have hj := emittedAt_lt_length hv hc
  have hmz := (cutTime_le hv (hm.trans (Nat.le_succ j)) hj).trans hjz
  exact sourcesComparable_before hv hnc hC hS hQz hBA hL hst hc hjz hlt hprior
    (hQFast l m hl (hm.trans hj.le) hmz) hm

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
