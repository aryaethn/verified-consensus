module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalParentLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # `FinalParentLine` from HEAD unanimity at the source

The next-slot ballots, the high source and its lock lines of `finalParentLine_of_lines` all
follow from the drain once every slot-`C.slot` HEAD targets `⟨C, PENDING⟩`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

open Goldilocks in
/-- **`FinalParentLine` from HEAD unanimity at the source.** It suffices that every emitted
HEAD of slot `C.slot` targets `⟨C, PENDING⟩` (`HeadsTargetProposal`) for every post-drain
honest proposal `C` closing by `z`; this is the input of `finalGapTwoInputs_of_heads`. The
next-slot ballots are `nextBallotsAbove_of_drained_heads`, the high source
`highAt_proposal_of_drained`, and the lock lines up to `D`'s proposal tick
`highLock_rootsComparable_of_drained_heads`. -/
theorem finalParentLine_of_heads {g a z : Time}
    (heads : ∀ u i (C : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
      HonestProposal r i C → u ≤ C.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      HeadsTargetProposal r C) :
    FinalParentLine r g a z := by
  refine finalParentLine_of_lines
    fun u i j C D healthy drained hC hD hu hgap hclose hz => ?_
  have hHT := heads u i C healthy drained hC hu hclose
  obtain ⟨⟨hv, hnc⟩, ⟨avail, hAdm⟩, -⟩ := healthy
  have : Nonempty V := ⟨r.2.key D.proposer⟩
  have hΔ := r.1.ΔAC_pos
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.mul_nonneg (by decide) hΔ.le)
  have hCz : slotStart r C.slot ≤ z := (mono (by omega)).trans hz
  have hcz : slotStart r (C.slot + 1) + 2 * r.1.ΔAC ≤ z := by
    have h3 : slotStart r (C.slot + 3) ≤ slotStart r D.slot := mono hgap
    have hstart : slotStart r (C.slot + 3) = slotStart r (C.slot + 1) + 8 * r.1.ΔAC := by
      simp only [slotStart, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_add]
      linarith only
    linarith only [h3, hstart, hz, hΔ]
  have hsz : slotStart r (D.slot - 1) + 2 * r.1.ΔAC ≤ z := by
    have hstart : slotStart r D.slot = slotStart r (D.slot - 1) + 4 * r.1.ΔAC := by
      have hD1 : D.slot = (D.slot - 1) + 1 := by omega
      conv_lhs => rw [hD1]
      simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [hstart, hz, hΔ]
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have htime := proposed_evtTime hD.1
  refine ⟨nextBallotsAbove_iff.mp (nextBallotsAbove_of_drained_heads hv hnc drained hAdm hC hu
      hHT (by omega) hsz),
    highAt_proposal_of_drained hv hnc drained hAdm hC hu hCz, fun l n hn hl => ?_⟩
  refine highLock_rootsComparable_of_drained_heads hv hnc drained hAdm hC hu hHT hcz hl
    (by omega) ?_
  have hnj : r.2.cutTime n ≤ r.2.cutTime (j + 1) := cutTime_le hv (by omega) hj
  have hev : r.2.cutTime (j + 1) = slotStart r D.slot := htime
  exact hnj.trans (hev.le.trans hz)

end Consensus.EpbsGoldilocks

end
