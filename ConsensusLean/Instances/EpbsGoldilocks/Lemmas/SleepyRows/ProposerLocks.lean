module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # Comparability of locks at the Sleepy proposal read -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

set_option linter.unusedVariables false in
/-- The proposer's unexpired locks are comparable with an earlier confirmation in its read frame.
Each stored lock lies below an earlier writing confirmation. Sleepy event safety compares that
writer with the given confirmation even if the latter has the proposal's timestamp. -/
theorem proposerLocks_comparable_of_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {j p t : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (hx : SlottedConfirmation r y j p t x) (hj : evtTime r j ≤ 4 * r.1.ΔAC * C.slot)
    (hxΦ : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root) :
    ∀ l ∈ (eraseState (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node.ac).locks, C.slot ≤ l.expiry →
      (∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = l.target.root) →
      Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)) x l.target ∨
      Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)) l.target x := by
  intro l hl _ hlΦ
  let w := r.2.key C.proposer
  let T := 4 * r.1.ΔAC * (C.slot : Int)
  have hv := hrun.1.1
  have hi := (List.getElem?_eq_some_iff.mp hC.1).1
  have hcut : HonestCut r w i := ⟨hi.le, honestAt_of_le (cutTime_le hv (Nat.le_succ i)
    (Nat.succ_le_of_lt hi)) hready.2.2.1⟩
  have hs : C.slot - 1 + 1 = C.slot := by have := hC.slot_pos; omega
  have hlocks := Family.locks_proposalRead r hv (s := C.slot - 1) (t := T)
    (by rw [hs]) hC.1
  change l ∈ (proposalRead ep r i w T).node.ac.locks at hl
  rw [hlocks] at hl
  obtain ⟨k, hki, q, z, hz, hlz⟩ := lockOrigin_slotted_atCut hv i hcut l hl
  -- The timestamp bound need not order events within a single timestamp.
  let n := max i (j + 1)
  have hn : n ≤ r.2.events.length := max_le hi.le (Nat.succ_le_of_lt hx.event_lt_length)
  have hz' : EventWithin r n z := ⟨w, k, q, hki.trans_le (le_max_left ..),
    honestAt_of_le (cutTime_le hv (Nat.succ_le_of_lt hki) hi.le) hcut.2,
    confirmedEvent_iff_exists_slot.mpr ⟨_, hz⟩⟩
  have hx' : EventWithin r n x := ⟨y, j, p, (Nat.lt_succ_self j).trans_le (le_max_right ..),
    hy, confirmedEvent_iff_exists_slot.mpr ⟨_, hx⟩⟩
  have hcmp : NodesComparable r l.target x := by
    rcases sleepy_eventSafety hrun hsvc hfr n z x hn hz' hx' with hzx | hxz
    · exact nodesComparable_iff.mpr (Or.inl (hlz.trans hzx))
    · exact nodesComparable_of_common hv hrun.1.2 hlz hxz
  have hΦ : eraseFrame (Goldilocks.Node.frame (proposalRead ep r i w T).node) =
      eraseFrame (Goldilocks.Node.frame (Reads.atCut r w i).node) := by
    change eraseFrame (proposalRead ep r i w (slotStart r C.slot)).node.fg.toFrame = _
    rw [← hs, proposalRead_fg_eq_atCut]
    rfl
  rw [hΦ] at hxΦ hlΦ ⊢
  rcases nodesComparable_iff.mp hcmp with h | h
  · exact Or.inr (extends_frame_of_run hrun.1 hcut hlΦ hxΦ h)
  · exact Or.inl (extends_frame_of_run hrun.1 hcut hxΦ hlΦ h)

end Consensus.EpbsGoldilocks

end
