module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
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

/-- **Named input: the beacon carry for high older locks** (`OlderFastBeaconCarry` for targets
high above `H`; non-high locks go through the reset seed). -/
def OlderFastBeaconCarryHigh (r : (epbsSystem ep V).Run) (H : Nat) (b : Beacon (Fintype.card V)) :
    Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
      b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
      HighAt r H l.target.root →
      ∃ L ∈ HonestBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HonestBlocks r) L b

theorem olderFastBeaconCarryHigh_iff {H : Nat} {b : Beacon (Fintype.card V)} :
    OlderFastBeaconCarryHigh r H b ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        HighAt r H l.target.root →
        ∃ L ∈ HonestBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HonestBlocks r) L b :=
  Iff.rfl

/-- **Named input: the status carry for high older locks** (`OlderFastStatusCarry` for targets
high above `H`). -/
def OlderFastStatusCarryHigh (r : (epbsSystem ep V).Run) (H : Nat) (b : Beacon (Fintype.card V)) :
    Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
      b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
      l.target.status ≠ .pending → HighAt r H l.target.root →
      RunExtends r l.target ⟨b.root, .pending⟩

theorem olderFastStatusCarryHigh_iff {H : Nat} {b : Beacon (Fintype.card V)} :
    OlderFastStatusCarryHigh r H b ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        l.target.status ≠ .pending → HighAt r H l.target.root →
        RunExtends r l.target ⟨b.root, .pending⟩ := Iff.rfl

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


/-! ### Fast locks below the reset height

A fast lock whose target is not high (`HighAt`: held by an honest node above the reset height)
is still comparable with the proposal, through the reset seed (stock
`clean_source_proposal_domain_before_at`, Clean/Domain.lean, which compares every clean source
with the reset seed). A high node `S` that every honest ballot of the window and the proposal
extend (`SeedCarry`) lies above the lock's counted honest ballot target, so it is comparable
with the lock's target; it cannot be below the target (the target would be high,
`highAt_of_runExtends`), so the target is below `S`, hence below `⟨b, PENDING⟩`. -/

/-- **Named input: the reset seed's carry.** A node `S`, high above `H`, extended by
`⟨b, PENDING⟩` and by every ballot of slot at least `σ` emitted before `ts(b.slot)` by a seat of
its slot honest at the horizon. Supplied by the high-lock carry applied to the reset seed lock
(`highSeed_of_drained_le`, a `HighLock` of slot below the window). -/
def SeedCarry (r : (epbsSystem ep V).Run) (H σ : Nat) (b : Beacon (Fintype.card V)) : Prop :=
  ∃ S : Node, HighAt r H S.root ∧ RunExtends r S ⟨b.root, .pending⟩ ∧
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → σ ≤ a.slot → r.2.cutTime (j + 1) < slotStart r b.slot →
      RunExtends r S a.target

theorem seedCarry_iff {H σ : Nat} {b : Beacon (Fintype.card V)} : SeedCarry r H σ b ↔
    ∃ S : Node, HighAt r H S.root ∧ RunExtends r S ⟨b.root, .pending⟩ ∧
      ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
        a.signer ∈ r.2.sel (.c1 a.slot) → σ ≤ a.slot →
        r.2.cutTime (j + 1) < slotStart r b.slot → RunExtends r S a.target := Iff.rfl

/-- **A recent fast lock that is not high is comparable with the proposal** (through the reset
seed). -/
theorem fastLock_comparable_of_seed (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} {b : Beacon (Fintype.card V)}
    (hF : CommitteeHonestHalf r (b.slot - ep.k)) (hseed : SeedCarry r H (b.slot - ep.k) b)
    {v : V} {n : Nat} (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hts : r.2.cutTime n < slotStart r b.slot)
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hf : l.fast = true)
    (hk : b.slot - ep.k ≤ l.slot) (hlow : ¬ HighAt r H l.target.root) :
    NodesComparable r ⟨b.root, .pending⟩ l.target := by
  obtain ⟨S, hSH, hSb, hSa⟩ := hseed
  have hJ : JointLock r (b.slot - ep.k) l n :=
    jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr ⟨hn, v, hvn, hl, hf, hk⟩))
  obtain ⟨⟨R, hR, hRr⟩, a, j, hj, ha, has, hext, hah, hseat⟩ :=
    refinedCountedBefore_of_run_horizon hv hF l n hJ
  have hjn : r.2.cutTime (j + 1) ≤ r.2.cutTime n :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (j + 1) n
      (by omega) hn
  have hSa' := hSa a j ha hah (has ▸ hseat) (has ▸ hk) (lt_of_le_of_lt hjn hts)
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hext hSa') with h | h
  · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans h hSb))
  · exfalso
    obtain ⟨y, i, t, hi, ht0, hit, hyt, hRy⟩ := hR
    have hyi : r.2.point.HonestAt y (r.2.cutTime i) := by
      refine fun hfy => hyt (r.2.faultyAt_mono ?_ hfy)
      cases i with
      | zero => exact ht0
      | succ i' => exact hit i' (Nat.lt_succ_self i')
    exact hlow (highAt_of_runExtends hv hnc hSH (s := S.status) h hi hyi ⟨R, hRy, hRr⟩)

/-- **Only high fast locks need a carry.** `FastLocksComparable` from the comparability of its
high locks (above `H`) and the reset seed's carry, which handles the rest
(`fastLock_comparable_of_seed`). -/
theorem fastLocksComparable_of_high (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} {b : Beacon (Fintype.card V)}
    (hF : CommitteeHonestHalf r (b.slot - ep.k)) (hseed : SeedCarry r H (b.slot - ep.k) b)
    (hhigh : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → HighAt r H l.target.root →
        NodesComparable r ⟨b.root, .pending⟩ l.target) :
    FastLocksComparable r b := by
  intro v n hn hvn hts l hl hf hk
  by_cases hH : HighAt r H l.target.root
  · exact hhigh v n hn hvn hts l hl hf hk hH
  · exact fastLock_comparable_of_seed hv hnc hF hseed hn hvn hts hl hf hk hH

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

/-- **Honest proposals extend recent fast locks, from high-only older carries.** Non-high locks go
through the reset seed (`fastLocksComparable_of_high`); high locks two or more slots old through
the high beacon carry (PENDING targets) and the high status carry (FULL or EMPTY targets), and
locks of the previous slot through the next-slot case. -/
theorem fastLocksComparable_of_high_carry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} {b : Beacon (Fintype.card V)}
    (hF : CommitteeHonestHalf r (b.slot - ep.k)) (hseed : SeedCarry r H (b.slot - ep.k) b)
    (hbeacon : OlderFastBeaconCarryHigh r H b) (hstatus : OlderFastStatusCarryHigh r H b)
    (hnext : NextSlotFastCarry r b) : FastLocksComparable r b := by
  refine fastLocksComparable_of_high hv hnc hF hseed fun v n hn hvn hts l hl hf hk hH => ?_
  have hlt := lock_slot_lt_of_cut hv hn hts hl
  by_cases h1 : l.slot + 1 = b.slot
  · exact hnext v n hn hvn hts l hl hf h1
  have h2 : l.slot + 2 ≤ b.slot := by omega
  by_cases hp : l.target.status = .pending
  · obtain ⟨L, hL, hLr, hLb⟩ := hbeacon v n hn hvn hts l hl hf hk h2 hH
    have hx : l.target = ⟨L.root, .pending⟩ := by
      rw [hLr, ← hp]
    rw [hx]
    exact nodesComparable_iff.mpr
      (Or.inr (runExtends_pending_of_anc (honestChildBinds hv hnc) hL hLb .pending))
  · exact nodesComparable_iff.mpr (Or.inr (hstatus v n hn hvn hts l hl hf hk h2 hp hH))

end Consensus.EpbsGoldilocks

end
