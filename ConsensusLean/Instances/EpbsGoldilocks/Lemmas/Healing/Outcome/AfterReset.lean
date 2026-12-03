module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Assembling the post-reset proposal line

An adjacent proposal has to transfer directly: it can be signed before the
opening proposal's six-delay read. For a gap of at least two slots there is
time for the six-delay report, followed by transfer to the later parent. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks (Anc)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run} {u : Nat} {z : Time}

private theorem slotStart_mono : Monotone (slotStart r) := by
  intro s t h
  exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h)
    (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)

private theorem slotStart_add (s k : Nat) :
    slotStart r (s + k) = slotStart r s + slotStart r k := by
  simp only [slotStart, Nat.cast_add, Int.mul_add]

/-- Separate the adjacent and gap-two transfers from the gap-three-or-later
report route. The gap-two parent is not supplied by `report_follow`. -/
theorem heal_after_reset_of_transfers (hv : (epbsSystem ep V).Valid r)
    (proposalHeld : ∀ i B, HonestProposal r i B → u < B.slot →
      slotStart r B.slot + 6 * r.1.ΔAC ≤ z →
      B ∈ (Reads.atCut r (r.2.key B.proposer) (i + 1)).node.fg.tree)
    (nextParent : ∀ i j B C, HonestProposal r i B → HonestProposal r j C → u ≤ B.slot →
      C.slot = B.slot + 1 → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Anc (HonestBlocks r) B P)
    (gapTwoReportParent : ∀ i j B C, HonestProposal r i B → HonestProposal r j C →
      u ≤ B.slot → C.slot = B.slot + 2 → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Anc (HonestBlocks r) B P)
    (openingReport : ∀ i j B C, HonestProposal r i B → HonestProposal r j C →
      u ≤ B.slot → B.slot + 3 ≤ C.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      ∃ y k p Φ E R, ReportEntry r y k p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        r.2.point.HonestAt y (evtTime r k) ∧ slotStart r B.slot ≤ evtTime r k ∧
        evtTime r k ≤ slotStart r B.slot + 6 * r.1.ΔAC ∧ Anc (HonestBlocks r) B R ∧
        (evtTime r k + r.1.ΔAC ≤ evtTime r j →
          ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Anc (HonestBlocks r) R P)) :
    HealedFrom r u z := by
  intro i j B C hB hC hu hBC hCz
  have hΔ : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
  have hCtime := proposed_evtTime hC.1
  have hCm := honestBlocks_of_proposal_held hv hC (proposalHeld j C hC (hu.trans_lt hBC) hCz)
  by_cases hn : C.slot = B.slot + 1
  · obtain ⟨P, hP, he, hBP⟩ := nextParent i j B C hB hC hu hn hCz
    exact hBP.tail ⟨hP, hCm, he⟩
  by_cases htwoSlots : C.slot = B.slot + 2
  · obtain ⟨P, hP, he, hBP⟩ := gapTwoReportParent i j B C hB hC hu htwoSlots hCz
    exact hBP.tail ⟨hP, hCm, he⟩
  have hnext : slotStart r (B.slot + 2) ≤ slotStart r C.slot := slotStart_mono (by omega)
  rw [slotStart_add] at hnext
  have htwo : slotStart r 2 = 8 * r.1.ΔAC := by
    change 4 * r.1.ΔAC * 2 = 8 * r.1.ΔAC
    rw [Int.mul_comm (4 * r.1.ΔAC) 2, ← Int.mul_assoc]
    rfl
  rw [htwo] at hnext
  obtain ⟨_, k, _, _, _, _, _, _, _, _, _, ht, hBR, reportParent⟩ :=
    openingReport i j B C hB hC hu (by omega) hCz
  obtain ⟨P, hP, hp, hRP⟩ := reportParent (by linarith only [ht, hnext, hCtime, hΔ])
  exact (hBR.trans hRP).tail ⟨hP, hCm, hp⟩

end Consensus.EpbsGoldilocks

end
