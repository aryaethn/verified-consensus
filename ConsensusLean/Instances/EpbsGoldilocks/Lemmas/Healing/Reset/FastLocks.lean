module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Honest proposals extend recent fast locks

Stock's "honest proposals extend recent fast locks", at the refined level: a fast lock of slot
in `[s - k, s - 1]` held at an honest cut before `ts(s)` is comparable with `⟨b, PENDING⟩` for the
honest slot-`s` proposal `b` (`FastLocksComparable`). A held lock's slot is at most the slot of
its cut (`lockSlot_atCut`), so only slots below `s` occur, in two cases.

* Slot at most `s - 2`: stock's carry (`RegularTransfer.lean:244`, `regular_later_heads_at`,
  second clause: proposals at slot `l.slot + 2` and later extend the lock's block). At the beacon
  level (`OlderFastBeaconCarry`) this settles a PENDING target, because honest beacon children bind
  a status (`runExtends_pending_of_anc`). A FULL or EMPTY target also needs the status carried to
  the proposal (`OlderFastStatusCarry`): beacon ancestry does not tell FULL from EMPTY.
* Slot `s - 1` (`NextSlotFastCarry`, named): such a lock is optimistic (a regular fast lock of
  slot `s - 1` is written at `ts(s) + 2Δ`), so at least `3/4` of the slot-`s - 1` seats hold a
  ballot extending its target. The proposer's walk counts every seat that equivocates for every
  branch, so the target's line outweighs each conflicting sibling when fewer than half of the
  seats are faulty, provided the proposer holds those ballots, their blocks and (for a FULL step)
  the envelope and a sample by `ts(s)`, and its anchor is comparable with the target.

The beacon-level `WindowFastCarry` (FollowSource.lean) does not supply the first case: it is
offset from the slot of the cut holding the lock, not from the lock's slot, so a slot-`s - 2`
regular lock first held in slot `s - 1` reaches only proposals from `ts(s + 1)`. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Recent fast locks are comparable with an honest proposal.** Every fast lock of slot at
least `b.slot - k`, held at an honest cut before `ts(b.slot)`, is comparable with `⟨b, PENDING⟩`.
H's O1 instance takes the cut `endCut(ts s - 1)`. -/
def FastLocksComparable (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
      b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot →
      NodesComparable r ⟨b.root, .pending⟩ l.target

theorem fastLocksComparable_iff {b : Beacon (Fintype.card V)} :
    FastLocksComparable r b ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot →
        NodesComparable r ⟨b.root, .pending⟩ l.target := Iff.rfl

/-- **Named input: stock's fast-lock carry at the beacon level** (`regular_later_heads_at`,
second clause), from the lock's slot: the proposal `b`, at least two slots after a recent fast
lock held at an honest cut before `ts(b.slot)`, is an honest block above an honest block at the
lock's target root. -/
def OlderFastBeaconCarry (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
      b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
      ∃ L ∈ HonestBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HonestBlocks r) L b

theorem olderFastBeaconCarry_iff {b : Beacon (Fintype.card V)} :
    OlderFastBeaconCarry r b ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        ∃ L ∈ HonestBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HonestBlocks r) L b :=
  Iff.rfl

/-- **Named input: the status of an older FULL or EMPTY fast lock is carried to the proposal**
(stock `Clean/FastVotes.lean:136-138` at the node level): `b`'s PENDING node refines the lock's
target. -/
def OlderFastStatusCarry (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
      b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
      l.target.status ≠ .pending → RunExtends r l.target ⟨b.root, .pending⟩

theorem olderFastStatusCarry_iff {b : Beacon (Fintype.card V)} :
    OlderFastStatusCarry r b ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        l.target.status ≠ .pending → RunExtends r l.target ⟨b.root, .pending⟩ := Iff.rfl

/-- **Named input: the next-slot case.** A fast lock of slot `b.slot - 1` held at an honest cut
before `ts(b.slot)` is comparable with `⟨b, PENDING⟩`: the lock's `3/4` quorum of
slot-`b.slot - 1` ballots reaches the proposer by `ts(b.slot)` and its walk keeps the target. -/
def NextSlotFastCarry (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → l.slot + 1 = b.slot →
      NodesComparable r ⟨b.root, .pending⟩ l.target

theorem nextSlotFastCarry_iff {b : Beacon (Fintype.card V)} :
    NextSlotFastCarry r b ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → l.slot + 1 = b.slot →
        NodesComparable r ⟨b.root, .pending⟩ l.target := Iff.rfl

/-- **A lock held before `ts(s)` has slot below `s`** (`lockSlot_atCut`): every tick and
delivery of the node before the cut is no later than the cut. -/
theorem lock_slot_lt_of_cut (hv : (epbsSystem ep V).Valid r) {v : V} {n s : Nat}
    (hn : n ≤ r.2.events.length) (hts : r.2.cutTime n < slotStart r s)
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) : l.slot < s := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h0 : 0 ≤ r.2.cutTime n := by
    cases n with
    | zero => exact le_rfl
    | succ j =>
      have hj : j < r.2.events.length := hn
      have hv' : r.2.ExecutionValid := hv
      simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj]
      exact (hv'.in_horizon _ (List.getElem_mem hj)).1
  have hs : 1 ≤ s := by
    by_contra h
    have : s = 0 := by omega
    subst this
    unfold slotStart at hts
    simp only [Nat.cast_zero, mul_zero] at hts
    linarith
  have hT : ∀ j < n, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s - 1 + 1 : Nat) := by
    intro j hj e he _ _
    have ht := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (j + 1) n (by omega) hn
    change r.2.cutTime (j + 1) ≤ r.2.cutTime n at ht
    simp only [Model.Run.cutTime, he] at ht
    rw [Nat.sub_add_cancel hs]
    exact lt_of_le_of_lt ht hts
  have := ((AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv v hn (s - 1) hT)).2 l hl).1
  omega

/-- **Honest proposals extend recent fast locks** (`FastLocksComparable`), from stock's carry for
locks two or more slots old (beacon level, with the status carried for FULL and EMPTY targets)
and the next-slot case. -/
theorem fastLocksComparable_of_carry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)}
    (hbeacon : OlderFastBeaconCarry r b) (hstatus : OlderFastStatusCarry r b)
    (hnext : NextSlotFastCarry r b) : FastLocksComparable r b := by
  intro v n hn hvn hts l hl hf hk
  have hlt := lock_slot_lt_of_cut hv hn hts hl
  by_cases h1 : l.slot + 1 = b.slot
  · exact hnext v n hn hvn hts l hl hf h1
  have h2 : l.slot + 2 ≤ b.slot := by omega
  by_cases hp : l.target.status = .pending
  · obtain ⟨L, hL, hLr, hLb⟩ := hbeacon v n hn hvn hts l hl hf hk h2
    have hx : l.target = ⟨L.root, .pending⟩ := by
      rw [hLr, ← hp]
    rw [hx]
    exact nodesComparable_iff.mpr
      (Or.inr (runExtends_pending_of_anc (honestChildBinds hv hnc) hL hLb .pending))
  · exact nodesComparable_iff.mpr (Or.inr (hstatus v n hn hvn hts l hl hf hk h2 hp))

end Consensus.EpbsGoldilocks

end
