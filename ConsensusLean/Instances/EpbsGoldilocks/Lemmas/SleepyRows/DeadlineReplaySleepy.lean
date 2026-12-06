module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastLockLines
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.RecordLockSeedProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest

/-! # The Sleepy deadline replay comparisons

The live locks below the proposal (the first conjunct of `DeadlineReplayCompare`) by
`castLockLines_raw`. Its raw lock lines come from the events before a deadline cast being
compatible with the proposal (`rawLockLines_of_events`): every lock of an honest cut before the
proposal's slot is anchored below genesis or an earlier event (`cut_locks_anchored`), so it is
comparable with the proposal, and an older slow lock's target is below it, since a stored block
before the slot start is of an earlier slot. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Raw lock lines from compatible early events**: if every event before an event `j` at or
after the proposal's slot start is compatible with `⟨Q, PENDING⟩`, every fast lock of an honest
cut before the slot start is comparable with it, and every slow lock's target there is below
it. -/
theorem rawLockLines_of_events (hrun : SleepyRun r) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨Q.root, .pending⟩)
    {j : Nat} (hjt : slotStart r Q.slot ≤ evtTime r j)
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨Q.root, .pending⟩) :
    FastLocksComparable r Q ∧
    ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
        Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ Q.slot →
        RunExtends r l.target ⟨Q.root, .pending⟩ := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  -- a lock of an honest cut before the slot start is anchored below an event before `j`
  have cmp : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot → ∀ l ∈ (Reads.atCut r v n).node.ac.locks,
      RunExtends r l.target ⟨Q.root, .pending⟩ ∨
        (1 ≤ n ∧ RunExtends r ⟨Q.root, .pending⟩ l.target) := by
    intro v n hn hvn hcut l hl
    have hnj : n ≤ j := by
      by_contra hc
      have h1 : r.2.cutTime (j + 1) ≤ r.2.cutTime n := hlaws.cutTime_mono (j + 1) n (by omega) hn
      have h2 : evtTime r j = r.2.cutTime (j + 1) := rfl
      linarith
    rcases cut_locks_anchored hv ⟨hn, hvn⟩ hl with hg | ⟨x, ⟨w, k, p, hk, hw, hx⟩, hlx⟩
    · rw [hg]
      exact Or.inl hgb
    · rcases hP x ⟨w, k, p, by omega, hw, hx⟩ with hxQ | hQx
      · exact Or.inl (runExtends_trans hlx hxQ)
      · rcases run_extends_total hrun.1 hQx hlx with h | h
        · exact Or.inr ⟨by omega, h⟩
        · exact Or.inl h
  refine ⟨fastLocksComparable_iff.mpr fun v n hn hvn hcut l hl _ _ => ?_,
    fun v n hn hvn hcut l hl _ _ hls => ?_⟩
  · rcases cmp v n hn hvn hcut l hl with h | ⟨-, h⟩
    · exact nodesComparable_iff.mpr (Or.inr h)
    · exact nodesComparable_iff.mpr (Or.inl h)
  · rcases cmp v n hn hvn hcut l hl with h | ⟨hn1, h⟩
    · exact h
    exfalso
    -- the lock target's block is stored before the slot start, so of an earlier slot
    obtain ⟨T, hT, hTr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
    have hnl : n - 1 < r.2.events.length := by omega
    have hTs := store_slot_le hv v hnl (by omega) hT
    have hev : evtTime r (n - 1) = r.2.cutTime n := by
      rw [show n = n - 1 + 1 by omega]
      rfl
    have hlt : evtTime r (n - 1) < 4 * r.1.ΔAC * ((Q.slot - 1 + 1 : Nat) : Int) := by
      rw [hev, show Q.slot - 1 + 1 = Q.slot by omega]
      exact hcut
    have hTs' := hTs.trans (Family.slot_le_of_lt (Reads.atCut r v n) hlt)
    -- and above the proposal
    have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
    have hTH := store_subset_honestBlocks hv hn hvn hT
    have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
      (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
    obtain ⟨G, -, hext⟩ := runExtends_iff.mp h
    obtain ⟨B, hB, hBr, hQB⟩ := slot_le_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj hext hQH rfl
    obtain rfl : B = T := hinj hB hTH (hBr.trans hTr.symm)
    omega

/-- **The live locks below the proposal at a Sleepy deadline cast** (the first conjunct of
`DeadlineReplayCompare`): `castLockLines_raw` with the raw lock lines from the compatibility of
the events before the cast with the proposal (`rawLockLines_of_events`) and the fault charge of
the cast's committee at the cast plus five delays (`committee_half_at`). -/
theorem deadline_castLiveBelow_sleepy (hrun : SleepyRun r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hB : Proposed ep r i Q)
    (hhold : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j →
      a.target = ⟨Q.root, .pending⟩)
    (hMem : Q ∈ q.frame.tree)
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨Q.root, .pending⟩)
    {A : State (Fintype.card V)} (hCL : CastLocks r y j h A) :
    CastLiveBelow (sp := Family.params (Reads.atCut r y j)) A q ⟨Q.root, .pending⟩ := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ := r.1.ΔAC_pos
  have hpos := Proposed.slot_pos hB
  have hQ : HonestProposal r i Q := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * Q.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hB]
    exact hhold
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1).1
  have hvh : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf => hhold
    (r.2.faultyAt_mono (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith) hf)
  have hgb := genesis_le_store hv ⟨hil, hvh⟩ (proposal_held_after hv hnc hQ hpos)
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hjt : evtTime r j = q.time := by simpa only [evtTime, Model.Run.cutTime, hev] using het
  have hjH : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j + 1) hjl
  have hts : slotStart r Q.slot = 4 * r.1.ΔAC * (Q.slot : Int) := rfl
  obtain ⟨hFast, hSlow⟩ := rawLockLines_of_events hrun hQ hpos hgb
    (show slotStart r Q.slot ≤ evtTime r j by rw [hjt, ht]; linarith) hP
  have hHalf := committee_half_at hrun y (m := Q.slot) (t := q.time)
    (by rw [ht, hts]; positivity) (by rw [ht, hts]; linarith)
    (by rw [ht, hts]; push_cast; linarith) (hjt ▸ hjH)
  exact castLockLines_raw hv hnc hQ hpos hHalf hq hh hs ht hy
    (le_min (by linarith) (hjt ▸ hjH)) hMem hCL hFast hSlow hcasts

end Consensus.EpbsGoldilocks

end
