module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Model.Laws

/-! # Recent fast locks over their effective targets

The fast-lock carries of `FastLocks.lean` stated over the effective target `effTarget r l` of a
lock instead of its raw target (the frame-window path). A presented `⟨B, EMPTY⟩` target that no
honest exact-target ballot had in its walk domain is read as `⟨B, PENDING⟩`: later honest
proposals need not cross its EMPTY edge, so the raw status carry fails for it while the
effective one holds. The effective target is below the raw target (`effTarget_runExtends`), so
every raw carry gives the effective one (`fastLocksComparableEff_of_raw`,
`olderFastStatusCarryEff_of_raw`, `nextSlotFastCarryEff_of_raw`): the drained path keeps the raw
form and transfers. The beacon carry `OlderFastBeaconCarry` reads only the target's root, which
the effective target keeps (`effTarget_root`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Recent fast locks are comparable with an honest proposal, over effective targets**
(`FastLocksComparable` with `effTarget r l` for `l.target`). -/
def FastLocksComparableEff (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
      b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot →
      NodesComparable r ⟨b.root, .pending⟩ (effTarget r l)

theorem fastLocksComparableEff_iff {b : Beacon (Fintype.card V)} :
    FastLocksComparableEff r b ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot →
        NodesComparable r ⟨b.root, .pending⟩ (effTarget r l) := Iff.rfl

/-- **Named input: the effective status of an older fast lock is carried to the proposal**
(`OlderFastStatusCarry` over effective targets): for a FULL or EMPTY effective target, `b`'s
PENDING node refines it. -/
def OlderFastStatusCarryEff (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
      b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
      (effTarget r l).status ≠ .pending → RunExtends r (effTarget r l) ⟨b.root, .pending⟩

theorem olderFastStatusCarryEff_iff {b : Beacon (Fintype.card V)} :
    OlderFastStatusCarryEff r b ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        (effTarget r l).status ≠ .pending → RunExtends r (effTarget r l) ⟨b.root, .pending⟩ :=
  Iff.rfl

/-- **Named input: the next-slot case over effective targets** (`NextSlotFastCarry` with
`effTarget r l` for `l.target`). -/
def NextSlotFastCarryEff (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → l.slot + 1 = b.slot →
      NodesComparable r ⟨b.root, .pending⟩ (effTarget r l)

theorem nextSlotFastCarryEff_iff {b : Beacon (Fintype.card V)} :
    NextSlotFastCarryEff r b ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → l.slot + 1 = b.slot →
        NodesComparable r ⟨b.root, .pending⟩ (effTarget r l) := Iff.rfl

/-- **A lock FULL or EMPTY in effect has its raw target as effective target** (`effTarget_cases`:
otherwise the effective target is PENDING). -/
theorem effTarget_eq_of_status_ne_pending {l : Lock} (h : (effTarget r l).status ≠ .pending) :
    effTarget r l = l.target := by
  rcases effTarget_cases (r := r) (l := l) with he | ⟨he, -⟩
  · exact he
  · rw [he] at h
    exact (h rfl).elim

/-- **A held lock's effective target is run-below its raw target** (E1b at the block of the
target's root in the holder's store). -/
theorem effTarget_runExtends_of_held (hv : (epbsSystem ep V).Valid r) {v : V} {n : Nat}
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n)) {l : Lock}
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks) : RunExtends r (effTarget r l) l.target := by
  obtain ⟨L, hL, hLr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
  exact effTarget_runExtends (store_subset_honestBlocks hv hn hvn hL) hLr

/-- **Comparability with a held lock's raw target gives comparability with its effective
target**: the effective target is below the raw target, which orders it against anything below
the raw target (`nodesComparable_of_common`). -/
theorem nodesComparable_effTarget_of_raw (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {n : Nat} (hn : n ≤ r.2.events.length)
    (hvn : r.2.point.HonestAt v (r.2.cutTime n)) {l : Lock}
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks) {x : Node}
    (hx : NodesComparable r x l.target) : NodesComparable r x (effTarget r l) := by
  have he := effTarget_runExtends_of_held hv hn hvn hl
  rcases nodesComparable_iff.mp hx with h | h
  · exact nodesComparable_of_common hv hnc h he
  · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans he h))

/-- **The raw comparability gives the effective one** (`FastLocksComparable` →
`FastLocksComparableEff`). -/
theorem fastLocksComparableEff_of_raw (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)}
    (h : FastLocksComparable r b) : FastLocksComparableEff r b :=
  fastLocksComparableEff_iff.mpr fun v n hn hvn hts l hl hf hk =>
    nodesComparable_effTarget_of_raw hv hnc hn hvn hl
      (fastLocksComparable_iff.mp h v n hn hvn hts l hl hf hk)

/-- **The raw next-slot carry gives the effective one.** -/
theorem nextSlotFastCarryEff_of_raw (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)}
    (h : NextSlotFastCarry r b) : NextSlotFastCarryEff r b :=
  nextSlotFastCarryEff_iff.mpr fun v n hn hvn hts l hl hf hs =>
    nodesComparable_effTarget_of_raw hv hnc hn hvn hl
      (nextSlotFastCarry_iff.mp h v n hn hvn hts l hl hf hs)

/-- **The raw status carry gives the effective one**: a FULL or EMPTY effective target is the
raw target. -/
theorem olderFastStatusCarryEff_of_raw {b : Beacon (Fintype.card V)}
    (h : OlderFastStatusCarry r b) : OlderFastStatusCarryEff r b := by
  rw [olderFastStatusCarryEff_iff]
  intro v n hn hvn hts l hl hf hk h2 hst
  have he := effTarget_eq_of_status_ne_pending hst
  rw [he] at hst ⊢
  exact olderFastStatusCarry_iff.mp h v n hn hvn hts l hl hf hk h2 hst

/-- **Honest proposals extend recent fast locks in effect** (`FastLocksComparableEff`), from the
beacon carry for locks two or more slots old (an effectively PENDING target is the PENDING node
of the raw root), the effective status carry for effectively FULL or EMPTY targets, and the
effective next-slot case (`fastLocksComparable_of_carry` over effective targets). -/
theorem fastLocksComparableEff_of_carry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)}
    (hbeacon : OlderFastBeaconCarry r b) (hstatus : OlderFastStatusCarryEff r b)
    (hnext : NextSlotFastCarryEff r b) : FastLocksComparableEff r b := by
  rw [fastLocksComparableEff_iff]
  intro v n hn hvn hts l hl hf hk
  have hlt := lock_slot_lt_of_cut hv hn hts hl
  by_cases h1 : l.slot + 1 = b.slot
  · exact nextSlotFastCarryEff_iff.mp hnext v n hn hvn hts l hl hf h1
  have h2 : l.slot + 2 ≤ b.slot := by omega
  by_cases hp : (effTarget r l).status = .pending
  · obtain ⟨L, hL, hLr, hLb⟩ := olderFastBeaconCarry_iff.mp hbeacon v n hn hvn hts l hl hf hk h2
    have hx : effTarget r l = ⟨L.root, .pending⟩ := by
      rw [hLr, ← hp, ← effTarget_root (r := r) (l := l)]
    rw [hx]
    exact nodesComparable_iff.mpr
      (Or.inr (runExtends_pending_of_anc (honestChildBinds hv hnc) hL hLb .pending))
  · exact nodesComparable_iff.mpr (Or.inr
      (olderFastStatusCarryEff_iff.mp hstatus v n hn hvn hts l hl hf hk h2 hp))

end Consensus.EpbsGoldilocks

end
