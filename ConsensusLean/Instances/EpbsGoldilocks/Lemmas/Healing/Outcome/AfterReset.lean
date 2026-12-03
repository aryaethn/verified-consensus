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

/-- Compose the adjacent-slot transfer or the report and later-parent transfer.
The latter uses the actual report and pays one AC delay after its event. -/
theorem heal_after_reset_of_transfers
    (proposalMem : ∀ i B, HonestProposal r i B → evtTime r i ≤ z → B ∈ HonestBlocks r)
    (nextParent : ∀ i j B C, HonestProposal r i B → HonestProposal r j C → u ≤ B.slot →
      C.slot = B.slot + 1 → slotStart r C.slot ≤ z →
      ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Anc (HonestBlocks r) B P)
    (openingReport : ∀ i B, HonestProposal r i B → u ≤ B.slot →
      slotStart r B.slot + 6*r.1.ΔAC ≤ z →
      ∃ y j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        r.2.point.HonestAt y (evtTime r j) ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r B.slot + 6*r.1.ΔAC ∧ Anc (HonestBlocks r) B R)
    (reportParent : ∀ y j p Φ E R, ReportEntry r y j p Φ E → R ∈ Φ.tree → eraseBlock R = E →
      r.2.point.HonestAt y (evtTime r j) → slotStart r u ≤ evtTime r j →
      ∀ k C, HonestProposal r k C → evtTime r k ≤ z →
      evtTime r j + r.1.ΔAC ≤ evtTime r k →
      ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Anc (HonestBlocks r) R P) :
    HealedFrom r u z := by
  intro i j B C hB hC hu hBC hCz
  have hΔ : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
  have hCtime := proposed_evtTime hC.1
  have hCslot : slotStart r C.slot ≤ z := by
    exact (le_add_of_nonneg_right (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) hΔ.le)).trans hCz
  have hCz' : evtTime r j ≤ z := hCtime.symm ▸ hCslot
  have hCm := proposalMem j C hC hCz'
  by_cases hn : C.slot = B.slot + 1
  · obtain ⟨P, hP, he, hBP⟩ := nextParent i j B C hB hC hu hn hCslot
    exact hBP.tail ⟨hP, hCm, he⟩
  have hnext : slotStart r (B.slot + 2) ≤ slotStart r C.slot := slotStart_mono (by omega)
  rw [slotStart_add] at hnext
  have htwo : slotStart r 2 = 8 * r.1.ΔAC := by
    change 4 * r.1.ΔAC * 2 = 8 * r.1.ΔAC
    rw [Int.mul_comm (4 * r.1.ΔAC) 2, ← Int.mul_assoc]
    rfl
  rw [htwo] at hnext
  have hBz : slotStart r B.slot + 6*r.1.ΔAC ≤ z := by linarith only [hnext, hCslot, hΔ]
  obtain ⟨y, k, p, Φ, E, R, hreport, hR, he, hy, hstart, ht, hBR⟩ := openingReport i B hB hu hBz
  obtain ⟨P, hP, hp, hRP⟩ := reportParent y k p Φ E R hreport hR he hy
    ((slotStart_mono hu).trans hstart) j C hC hCz' (by linarith only [ht, hnext, hCtime, hΔ])
  exact (hBR.trans hRP).tail ⟨hP, hCm, hp⟩

end Consensus.EpbsGoldilocks

end
