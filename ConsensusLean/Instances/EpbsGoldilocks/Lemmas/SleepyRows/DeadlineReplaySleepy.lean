module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastLockLines
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlinePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineSameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.PreFloorLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerFloorVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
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

/-- The far end of a frame path from a node rooted in the frame is rooted in the frame. -/
private theorem root_of_extends_right'' {n : Nat} {Φ : Frame n} {a b : Node}
    (ha : ∃ A ∈ Φ.tree, A.root = a.root) (h : Extends Φ a b) :
    ∃ B ∈ Φ.tree, B.root = b.root := by
  induction h with
  | refl => exact ha
  | tail _ he _ =>
    obtain ⟨D, hD, -, ⟨-, hbr, -⟩ | ⟨-, C, hC, hCr, -⟩⟩ := he
    · exact ⟨D, hD, hbr.symm⟩
    · exact ⟨C, hC, hCr⟩

open Family Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix, given a cover of its anchor**
(`deadline_prefix_of_window'` without the window): when the proposer's anchor `ap` is rooted in
the cast frame, it is below `⟨Q, PENDING⟩` there (`runExtends_in_cast`), the splits below it are
eligible (`deadline_prefix_domain`), and a cover of `ap` in the cast's views gives the status,
child and end callbacks (`deadline_prefix_of_cover`); otherwise the callbacks are vacuous. -/
theorem deadline_prefix_of_anchorCover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hcover : (∃ X ∈ q.frame.tree, X.root = ap.root) →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) := by
  intro sp
  by_cases hapq : ∃ X ∈ q.frame.tree, X.root = ap.root
  swap
  · -- the anchor is not rooted in the cast frame: every callback is vacuous
    refine ⟨fun C D st _ hD _ _ hDa => (hapq (root_of_extends_right'' ⟨D, hD, rfl⟩ hDa)).elim,
      fun C D st _ hD _ _ hDa => (hapq (root_of_extends_right'' ⟨D, hD, rfl⟩ hDa)).elim,
      fun C hC hr _ => (hapq ⟨C, hC, hr.symm⟩).elim⟩
  set w := r.2.key Q.proposer with hwdef
  have hΔ := r.1.ΔAC_pos
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hwi1 : r.2.point.HonestAt w (r.2.cutTime (i + 1)) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (show evtTime r i ≤ _ by rw [hit]; linarith only [hΔ]) hf)
  have hev : r.2.events[i]? = some (.tick w (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    have h := hQ.1.1
    rw [hQk] at h
    exact h
  have hP := proposed_read_walkInput r hQk hQ.1 hp hpk
  obtain ⟨-, hfrp, htp, -, hpar, hpay⟩ := proposed_read_walk r hQk hQ.1 hp hpk
  obtain ⟨-, hap, -, hwalk⟩ := proposer_walk_head_eq hP hpd
  have hTreeP := (AC.lockSlot_iff.mp (Family.lockSlot_proposalRead (ep := ep) r hv rfl hev).1).1
  -- the anchor is rooted in the proposer frame
  have hFmemP : p.frame.F ∈ p.frame.tree := by
    rw [hfrp]
    exact ⟨_, ⟨(Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.lockSlot_proposalRead (ep := ep) r hv rfl hev).2).1).1, .refl⟩,
      rfl⟩
  have hapR : ∃ X ∈ p.frame.tree, X.root = ap.root := by
    rw [hap]
    rcases AC.anchor_cases (sp := Family.params (Reads.atCut r w i))
        (A := AC.unlock _ (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac)
          p.frame p.time (AC.views _ (eraseState (proposalRead ep r i w
            (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true)
          ((Family.params (Reads.atCut r w i)).slot p.time - 1))
        (Φ := p.frame) (t := p.time) with hF | ⟨l', hl', hl'e⟩
    · rw [hF]; exact ⟨p.frame.F, hFmemP, rfl⟩
    · rw [← hl'e]
      obtain ⟨-, -, -, -, -, -, -, ⟨X, hX, hXr, -⟩, -⟩ := AC.mem_live hl'
      exact ⟨X, hX.1, hXr⟩
  -- the anchor is below the proposer's walk head
  obtain ⟨H, hHdef⟩ : ∃ H, H = (AC.walk (Family.params (Reads.atCut r w i))
      (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time
      true).2.1 := ⟨_, rfl⟩
  obtain ⟨hbA, hbAr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r w i)) (Φ := p.frame) hapR
  have hapH : Extends p.frame ap H := by
    rw [hHdef, hwalk]
    have h := headWalk_extends (Φ := p.frame) ap ((Family.params (Reads.atCut r w i)).slot p.time)
      p.heads p.heads (AC.splitCount (Family.params (Reads.atCut r w i))
        (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame
        ((Family.params (Reads.atCut r w i)).slot p.time) true) dp
      (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).holds
      p.frame.tree.ncard _ ap.status hbA
    have he : (⟨(AC.beacon (Family.params (Reads.atCut r w i)) p.frame ap).root, ap.status⟩ :
        Node) = ap := by rw [hbAr]
    rw [he] at h
    exact h
  have hHR := root_of_extends_right'' hapR hapH
  obtain ⟨hbH, hbHr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r w i)) (Φ := p.frame) hHR
  set Hb := AC.beacon (Family.params (Reads.atCut r w i)) p.frame H with hHbdef
  -- the proposal binds the walk head's beacon
  have hpar' : Q.parent = some Hb.root := by
    rw [hHbdef, hHdef, hfrp, htp]; exact hpar
  have hpay' : Q.acPayload.parentPayload =
      (if H.status = .full then some Hb.acPayload.bid.digest else none) := by
    rw [hHbdef, hHdef, hfrp, htp]; exact hpay
  -- the walk head's beacon, unerased: an honest block below the proposal
  obtain ⟨-, htr⟩ := tally_frame_retained r.2 (show r.2.ExecutionValid from hv) w i hil p hp
  obtain ⟨X₀, hX₀, hX₀e⟩ := htr hbH
  have hX₀H : X₀ ∈ HonestBlocks r := store_subset_honestBlocks hv hil hwi1 hX₀
  have hCpos : 0 < Q.slot := by omega
  have hQH : Q ∈ HonestBlocks r := honestProposal_mem_honestBlocks hv hnc hQ hCpos
  have hX₀r : X₀.root = Hb.root := by rw [← hX₀e]; rfl
  have hX₀s : X₀.slot ≤ k := by
    have h1 : Hb ∈ p.frame.tree := hbH
    rw [hfrp] at h1
    obtain ⟨Y, ⟨hY, -⟩, hYe⟩ := h1
    have h2 := hTreeP Y hY
    have : Y.slot = Hb.slot := by rw [← hYe]; rfl
    have : X₀.slot = Hb.slot := by rw [← hX₀e]; rfl
    omega
  have hbind : ∀ st : Status, st = (if H.status = .full then .full else .empty) →
      ChildBinds X₀ Q st := by
    intro st hst
    refine ⟨by rw [hpar', hX₀r], by omega, ?_⟩
    have hd : X₀.acPayload.bid.digest = Hb.acPayload.bid.digest := by rw [← hX₀e]; rfl
    by_cases hf : H.status = .full
    · simp only [hf, ↓reduceIte] at hst hpay'; subst hst; rw [hpay', hd]
    · simp only [hf, ↓reduceIte] at hst hpay'; subst hst; exact hpay'
  have hHQ : RunExtends r H ⟨Q.root, .pending⟩ := by
    have hHr : H.root = X₀.root := by rw [hX₀r, hHbdef]; exact hbHr.symm
    have hHe : H = ⟨X₀.root, H.status⟩ := by
      cases H; simp only [Node.mk.injEq, and_true]; exact hHr
    refine runExtends_iff.mpr ⟨Q, hQH, ?_⟩
    rw [hHe]
    by_cases hf : H.status = .full
    · rw [hf]
      exact .single ⟨X₀, hX₀H, rfl, Or.inr ⟨rfl, Q, hQH, rfl, hbind .full (by simp [hf])⟩⟩
    · have hE := hbind .empty (by simp [hf])
      have hstep : Extends ⟨HonestBlocks r, Q, ∅⟩ ⟨X₀.root, .empty⟩ ⟨Q.root, .pending⟩ :=
        .single ⟨X₀, hX₀H, rfl, Or.inr ⟨rfl, Q, hQH, rfl, hE⟩⟩
      by_cases he : H.status = .empty
      · rw [he]; exact hstep
      · have hp' : H.status = .pending := by
          cases hs : H.status with
          | pending => rfl
          | full => exact absurd hs hf
          | empty => exact absurd hs he
        rw [hp']
        exact (Relation.ReflTransGen.single ⟨X₀, hX₀H, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩).trans
          hstep
  have hRun : RunExtends r ap ⟨Q.root, .pending⟩ :=
    runExtends_trans (runExtends_of_tally hv hil hwi1 hp hapH) hHQ
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hqh
  have hj1 : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hevj] using hevt
  have hLine : Extends q.frame ap ⟨Q.root, .pending⟩ :=
    runExtends_in_cast hv hnc hq hqh hj1 (hcut ▸ hy) hRun hapq ⟨Q, hQu.1, rfl⟩
  obtain ⟨S, E, hS, hE, hCount⟩ := hcover hapq
  have hDomain := deadline_prefix_domain hA hqd hFrame hBound hQu hQV hLine fun C hC hCQ => by
    obtain ⟨E', hE', hb', τ, -, hτ⟩ := hReady C hC hCQ
    exact ⟨E', hE', hb', τ, hτ⟩
  exact deadline_prefix_of_cover hFrame.coherent.1 S E hS hE hCount hDomain

open Family Goldilocks Classical in
/-- **The proposer's anchor is anchored**: below the genesis node or an honest event before the
proposal. The anchor is the proposer's finalized root (anchored by `AnchoredFrames`) or the
domain-truncated target of a live lock (`anchor_cases`, `mem_live`, `unlock_target`), which is
below that finalized root or below a stored proposer lock, anchored by `cut_locks_anchored`. -/
theorem proposer_anchor_anchored (hrun : SleepyRun r) (hfr : AnchoredFrames r) {i k : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {ap : Node} {dp : Node → Prop}
    (hpd : p.walkDomain = some (ap, dp)) :
    ∃ x, (x = ⟨ep.genesisRoot, .pending⟩ ∨ EventWithin r i x) ∧ RunExtends r ap x := by
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  set w := r.2.key Q.proposer with hwdef
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hwi : r.2.point.HonestAt w (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hwi1 : r.2.point.HonestAt w (r.2.cutTime (i + 1)) := hwi
  have hwc : r.2.point.HonestAt w (r.2.cutTime i) := fun hf => hwi (r.2.point.faultyAt_mono
    (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1)
      (Nat.le_succ i) hil) hf)
  have hcut : HonestCut r w i := ⟨hil.le, hwc⟩
  have hev : r.2.events[i]? = some (.tick w (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    have h := hQ.1.1
    rw [hQk] at h
    exact h
  have hP := proposed_read_walkInput r hQk hQ.1 hp hpk
  obtain ⟨-, hfrp, -, -, -, -⟩ := proposed_read_walk r hQk hQ.1 hp hpk
  obtain ⟨-, hap, -, -⟩ := proposer_walk_head_eq hP hpd
  have hfg : (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.fg =
      (Reads.atCut r w i).node.fg := proposalRead_fg_eq_atCut r w i k
  have hlocksP := locks_proposalRead (ep := ep) r hv rfl hev
  -- the proposer's finalized root is anchored
  have hFr : p.frame.F.root = (Reads.atCut r w i).node.fg.F.root := by
    rw [hfrp]
    change (eraseBlock (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.fg.F).root = _
    rw [hfg]; rfl
  have hFa : ∃ x, (x = ⟨ep.genesisRoot, .pending⟩ ∨ EventWithin r i x) ∧
      RunExtends r ⟨p.frame.F.root, .pending⟩ x := by
    rw [hFr]
    rcases (hfr w i hcut).1 with hg | ⟨x, hx, hFx⟩
    · refine ⟨_, Or.inl rfl, ?_⟩
      have hF := (Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1).1
      have h := genesis_le_store hv hcut hF
      rw [show (⟨(Reads.atCut r w i).node.fg.F.root, .pending⟩ : Node) =
        ⟨ep.genesisRoot, .pending⟩ from hg] at h ⊢
      exact h
    · exact ⟨x, Or.inr hx, hFx⟩
  rcases AC.anchor_cases (sp := Family.params (Reads.atCut r w i))
      (A := AC.unlock _ (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac)
        p.frame p.time (AC.views _ (eraseState (proposalRead ep r i w
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true)
        ((Family.params (Reads.atCut r w i)).slot p.time - 1))
      (Φ := p.frame) (t := p.time) with hF | ⟨l', hl', hl'e⟩
  · rw [hap, hF]
    exact hFa
  obtain ⟨l₀', h₀', -, -, -, -, -, -, hx₀⟩ := AC.mem_live hl'
  obtain ⟨l₁, h₁, hl₁⟩ := AC.unlock_target h₀'
  rw [hap, ← hl'e]
  rcases hl₁ with hFp | h01
  · rw [hFp] at hx₀
    obtain ⟨x, hx, hFx⟩ := hFa
    exact ⟨x, hx, runExtends_trans (runExtends_of_tally hv hil hwi1 hp hx₀) hFx⟩
  obtain ⟨L, hL, -, -, -, -, -, -, h1L⟩ := AC.mem_live h₁
  have hapLr : RunExtends r l'.target L.target :=
    runExtends_of_tally hv hil hwi1 hp (hx₀.trans (h01.trans h1L))
  have hL0 : L ∈ (Reads.atCut r w i).node.ac.locks := by
    have : L ∈ (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.locks := hL
    rwa [hlocksP] at this
  rcases cut_locks_anchored hv hcut hL0 with hg | ⟨x, hx, hLx⟩
  · exact ⟨_, Or.inl rfl, hg ▸ hapLr⟩
  · exact ⟨x, Or.inr hx, runExtends_trans hapLr hLx⟩

open Classical in
/-- **A cover of a line every honest predecessor HEAD carries**: at an honest cast of slot
`k + 1`, if every honest slot-`k` HEAD extends a node `ap` rooted in the cast frame, the honest
slot-`k` voters retained at the cast plus five delays are a strict majority of the cast view, each
holding one supported ballot above `ap` (`nextSlot_view_certificate`). Their targets are above the
frame's finalized root because `ap` is, so no floor premise enters. -/
theorem deadline_cover_of_carry (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {k : Nat} {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hs : h.slot = k + 1)
    (hy : r.2.point.HonestAt y q.time) {ap : Node}
    (hapq : ∃ X ∈ q.frame.tree, X.root = ap.root)
    (hcarry : ∀ a e, EmittedAt r a e → a.slot = k → RunExtends r ap a.target) :
    ∃ S E : Finset (Fin (Fintype.card V)),
      (∀ x ∈ S, x ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
          ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
            Extends q.frame ap a.target)) ∧
      (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
      q.heads.participants.card + E.card < 2 * S.card := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hky := emitted_signer_key hv hq hh
  rw [← hky] at hq hy
  obtain ⟨hsend, htime, _, _⟩ := head_cast_sends hv hq hh
  have hyj : r.2.point.HonestAt (r.2.key h.signer) (evtTime r j) := htime.symm ▸ hy
  have hjl := hsend.2.1
  have hj1 : j + 1 ≤ r.2.events.length := hjl
  have hFj := castFrame_root_above_cut hrun.1 hjl hyj hq hh
  have hjh : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j + 1) hjl
  -- the frame's finalized root is below `ap`, hence below every honest slot-`k` HEAD
  have hFap : RunExtends r ⟨q.frame.F.root, .pending⟩ ap := by
    obtain ⟨st, -, hbt, hf, -, -, -, -, -⟩ := Family.castStore_in_cut hq hh
    have hanch : ∀ z : Node, (∃ X ∈ q.frame.tree, X.root = z.root) →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ z := by
      rw [hf]; exact AC.erase_anchored hbt
    exact runExtends_of_tally hv hjl hyj hq (hanch ap hapq)
  have floor {c i} (hc : EmittedAt r c i) (hcs : c.slot = k) :
      RunExtends r ⟨q.frame.F.root, .pending⟩ c.target :=
    runExtends_trans hFap (hcarry c i hc hcs)
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 k)
  change (r.2.sel (.c1 k)).card = min ep.headSeats (Fintype.card V) at hsel
  have hne : (r.2.sel (.c1 k)).Nonempty := Finset.card_pos.mp (by
    rw [hsel]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨r.2.key h.signer⟩))
  have ha := emittedAt_iff.mpr ⟨q, hq, hh, hy⟩
  have target {c i} (hc : EmittedAt r c i) (hcs : c.slot = k) :=
    cast_predecessor_target_stamp hrun.1 hsvc hq hh hyj hjh hc (by omega) (floor hc hcs) hFj
  obtain ⟨_, _, hlo, _⟩ := head_cast_sends hv hq hh
  have hsH : 4 * r.1.ΔAC * k + r.1.ΔAC ≤ r.2.horizon := by
    rw [hs] at hlo
    push_cast at hlo
    linarith [r.1.ΔAC_pos]
  obtain ⟨H, hHP, hcount, hH⟩ := nextSlot_view_certificate hv hsvc hs hq hh hy hjh
    (fun hseats hheld _ => nextSlot_participant_margin hrun hsH hne hseats hheld)
    (x := ap)
    (fun c i hc hcs _ => by
      obtain ⟨B', hB', hBr, _⟩ := target hc hcs
      exact runExtends_in_cast hv hnc hq hh hj1 hyj (hcarry c i hc hcs) hapq ⟨B', hB', hBr⟩)
    (fun W hblocks p e ℓ he hℓ hfr hjoin hrow henv c i hc hcs _ => by
      obtain ⟨B', hB', hBr, hBs, hpending, u, hu, hb⟩ := target hc hcs
      have hbW := hblocks hb
      refine ⟨⟨B', hB', hBr, hBs, hpending⟩, ⟨B', u, hbW, hBr, hu⟩, fun hfull => ?_⟩
      obtain ⟨P, v, hP, hv', hbind⟩ := cast_predecessor_envelope_stamp hrun.1 hsvc hq hh ha hjh
        hc (by omega) hfull he hℓ hfr hjoin (tallyDelta_eq e ▸ hrow) hB' hBr
      exact ⟨P, v, B', u, henv hP, hv', hbW, hBr, hbind⟩)
  refine ⟨H, ∅, fun x hx => ?_, fun x hx hlt => ?_, by simpa using hcount⟩
  · obtain ⟨a, ha', hsig, hsup, hext, -⟩ := hH x hx
    exact ⟨hHP hx, Or.inr ⟨a, ha', hsig, hsup, hext⟩⟩
  · exfalso
    obtain ⟨a, ha', hsig, -, -, huniq⟩ := hH x hx
    have hle : (q.heads.held.filter fun a => a.signer = x).card ≤ 1 :=
      Finset.card_le_one.mpr fun b hb c hc =>
        (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
          (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
    omega

/-- A strict-majority count with equivocators as bad members gives the equivocator-charged
cover count: if fewer participants are outside `S` or equivocating than `S` has members, then
`|P| + |E| < 2|S|` for `E` the equivocating members of `S ⊆ P`. -/
private theorem cover_count {α : Type} [DecidableEq α] (P S : Finset α) (bad : α → Prop)
    [DecidablePred bad] (hSP : S ⊆ P)
    (h : (P.filter fun x => x ∉ S ∨ bad x).card < S.card) :
    P.card + (S.filter bad).card < 2 * S.card := by
  have hsub : (P \ S) ∪ S.filter bad ⊆ P.filter fun x => x ∉ S ∨ bad x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_filter.mpr ⟨hp, Or.inl hn⟩
    · obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hSP hs, Or.inr hb⟩
  have hdis : Disjoint (P \ S) (S.filter bad) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mp hx').1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at h1
  have h2 := Finset.card_sdiff_add_card_eq_card hSP
  omega

open Classical in
/-- **The cover of the proposer's anchor at a Sleepy deadline cast**, by the label of the event
anchoring it (`proposer_anchor_anchored`): below a label-`< k` event or genesis, every honest
slot-`k` HEAD carries the anchor (`headExtends`), and the honest cast view covers it
(`deadline_cover_of_carry`); below a slot-`k` optimistic confirmation, the relayed optimistic
quorum covers it (`hN3`, the Sleepy optimistic cast cover). -/
theorem deadline_anchorCover_sleepy (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    (hfr : AnchoredFrames r) {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hQk : Q.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {ap : Node} {dp : Node → Prop}
    (hpd : p.walkDomain = some (ap, dp))
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {A : State (Fintype.card V)} (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hN3 : ∀ {v₀ : V} {j' p' : Nat} {x : Node} {P b : Beacon (Fintype.card V)},
      SlottedConfirmation r v₀ j' p' k x → r.2.point.HonestAt v₀ (evtTime r j') →
      evtTime r j' < slotStart r (k + 1) → RunExtends r ap x → P ∈ HonestBlocks r →
      P.root = ap.root → b ∈ q.frame.tree → b.root = P.root →
      let sp := Family.params (Reads.atCut r y j)
      ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
        (∀ x ∈ S, x ∈ (AC.views sp A q.frame q.time false).participants ∧
          (1 < ((AC.views sp A q.frame q.time false).held.filter
              fun (v : HeadVote sp.n) => v.signer = x).card ∨
            ∃ c ∈ (AC.views sp A q.frame q.time false).held, c.signer = x ∧
              c ∈ (AC.views sp A q.frame q.time false).support ∧ Extends q.frame ap c.target)) ∧
        ((AC.views sp A q.frame q.time false).participants.filter fun x => x ∉ S ∨
          1 < ((AC.views sp A q.frame q.time false).held.filter
            fun (v : HeadVote sp.n) => v.signer = x).card).card < S.card)
    (hNoEarly : ∀ {v₀ : V} {j' p' : Nat} {x : Node}, SlottedConfirmation r v₀ j' p' (k + 1) x →
      r.2.point.HonestAt v₀ (evtTime r j') → j' < i → False) :
    (∃ X ∈ q.frame.tree, X.root = ap.root) →
    ∃ S E : Finset (Fin (Fintype.card V)),
      (∀ x ∈ S, x ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
          ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
            Extends q.frame ap a.target)) ∧
      (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
      q.heads.participants.card + E.card < 2 * S.card := by
  intro hapq
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ := r.1.ΔAC_pos
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hhs : h.slot = k + 1 := hs.trans hQk
  -- every honest slot-`k` HEAD target is above genesis
  have hgen : ∀ a e, EmittedAt r a e →
      RunExtends r ⟨ep.genesisRoot, .pending⟩ a.target := by
    intro a e ha
    obtain ⟨qa, hqa, hqae, hqah⟩ := emittedAt_iff.mp ha
    have hxa : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (e + 1)) := by
      change r.2.point.HonestAt _ (evtTime r e)
      rw [(head_cast_sends hv hqa hqae).2.1]; exact hqah
    have hel : e + 1 ≤ r.2.events.length := by have := emittedAt_lt_length hv ha; omega
    have hsuba := store_subset_honestBlocks hv hel hxa
    obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hqa hqae
    have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (e + 1))).1
    have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hR
    have hGT := Goldilocks.Anc.mono hsuba (hacc.2.2.2 T hT)
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) (hsuba hacc.2.2.1) hGT
      a.target.status
    rw [hTr] at h
    exact h
  -- the honest-carry cover
  have ofCarry : (∀ a e, EmittedAt r a e → a.slot = k → RunExtends r ap a.target) → _ :=
    fun hC => deadline_cover_of_carry hrun hsvc hq hh hhs hy hapq hC
  obtain ⟨x, hx, hapx⟩ := proposer_anchor_anchored hrun hfr hQ hQk hp hpk hpd
  rcases hx with rfl | ⟨w', k', p', hk', hw', hc⟩
  · exact ofCarry fun a e ha _ => runExtends_trans hapx (hgen a e ha)
  obtain ⟨s, hsl⟩ := confirmedEvent_iff_exists_slot.mp hc
  obtain ⟨hlab, htime⟩ := slottedConfirmation_time hv hsl
  have hk'i : evtTime r k' ≤ evtTime r i := Family.evtTime_le_evtTime hv hk'.le hil
  rw [hit, hQk] at hk'i
  change evtTime r k' ≤ 4 * r.1.ΔAC * ((k + 1 : Nat) : Int) at hk'i
  have hsk : s ≤ k := by
    by_contra hc'
    have hs1 : s = k + 1 := by
      by_contra hne
      have : ((k + 2 : Nat) : Int) ≤ (s : Int) := by exact_mod_cast (by omega)
      push_cast at this hk'i
      nlinarith
    exact hNoEarly (hs1 ▸ hsl) hw' hk'
  rcases Nat.lt_or_ge s k with hlt | hge
  · -- an earlier-label event: every honest slot-`k` HEAD carries it
    refine ofCarry fun a e ha has => runExtends_trans hapx ?_
    obtain ⟨w₀, j₀, q₀, e₀, ℓ₀, hw₀, he₀, hc₀, hem₀⟩ :=
      honestLogHead_iff.mp (honestLogHead_of_emitted hv ha)
    exact headExtends r hrun hsvc hfr w' k' p' s x hw' hsl w₀ j₀ q₀ e₀ ℓ₀ a hw₀ he₀ hc₀ hem₀
      (has ▸ hlt)
  -- a slot-`k` optimistic confirmation: the relayed quorum
  have hsk' : s = k := le_antisymm hsk hge
  subst hsk'
  have hstrict : evtTime r k' < slotStart r (s + 1) := by
    change evtTime r k' < 4 * r.1.ΔAC * ((s + 1 : Nat) : Int)
    rcases htime with h1 | h1
    · push_cast; linarith
    · exfalso
      push_cast at h1 hk'i
      linarith
  obtain ⟨X, hX, hXr⟩ := hapq
  obtain ⟨st, -, -, hf, -, hhi, -, -, -⟩ := Family.castStore_in_cut hq hh
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hev] using het
  have hX' := hX
  rw [hf] at hX'
  obtain ⟨X₀, ⟨hX₀, -⟩, hX₀e⟩ := hX'
  have hX₀H : X₀ ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hjl (hcut ▸ hy) (hhi hX₀)
  have hX₀r : X₀.root = ap.root := by rw [← hXr, ← hX₀e]; rfl
  obtain ⟨S, -, hS, hbad⟩ := hN3 hsl hw' hstrict hapx hX₀H hX₀r hX
    (hXr.trans hX₀r.symm)
  -- the walk's views are the cast's heads
  obtain ⟨q', hq', hheads, -, -⟩ :=
    walk_head_fields (sp := Family.params (Reads.atCut r y j)) A q.frame q.time
  rw [hA] at hq'
  have hqh : q.heads = AC.views (Family.params (Reads.atCut r y j)) A q.frame q.time false := by
    have he := congrArg Tally.heads (Option.some.inj hq')
    exact he.trans hheads
  rw [← hqh] at hS hbad
  refine ⟨S, S.filter fun x => 1 < (q.heads.held.filter fun a => a.signer = x).card, hS,
    fun x hx hlt => Finset.mem_filter.mpr ⟨hx, hlt⟩, ?_⟩
  exact cover_count _ S _ (fun x hx => (hS x hx).1) hbad

end Consensus.EpbsGoldilocks

end
