module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocksEff

/-! # Honest proposals extend older slow locks (frame-window form)

`OlderSlowCarry r b`: every slow lock of slot in `[b.slot − k, b.slot − 2]` held at an honest cut
before `ts(b.slot)` has its target refined-below `⟨b, PENDING⟩`. The slow half of the older-lock
carry that item 10's lock lines consume (`OlderFastBeaconCarry`, `OlderFastStatusCarry` are the
fast half, Reset/FastLocks.lean). Slow locks of slots `b.slot − 1` and `b.slot` are not held
before the cast (`no_prevSlot_slowLock`, `slowLock_late`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The carry of older slow locks into a proposal `b`.** -/
def OlderSlowCarry (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
      b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
      RunExtends r l.target ⟨b.root, .pending⟩

theorem olderSlowCarry_iff {b : Beacon (Fintype.card V)} : OlderSlowCarry r b ↔
    ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        RunExtends r l.target ⟨b.root, .pending⟩ := Iff.rfl

/-- The older slow-lock carry after filtering the written target's status. -/
def OlderSlowCarryEff (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r b.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
      b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
      RunExtends r (effTarget r l) ⟨b.root, .pending⟩

theorem olderSlowCarryEff_iff {b : Beacon (Fintype.card V)} : OlderSlowCarryEff r b ↔
    ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        RunExtends r (effTarget r l) ⟨b.root, .pending⟩ := Iff.rfl

theorem olderSlowCarryEff_of_raw (hv : (epbsSystem ep V).Valid r) {b : Beacon (Fintype.card V)}
    (h : OlderSlowCarry r b) : OlderSlowCarryEff r b := by
  refine olderSlowCarryEff_iff.mpr fun v n hn hh ht l hl hs hlo hhi => ?_
  exact runExtends_trans (effTarget_runExtends_of_held hv hn hh hl)
    (olderSlowCarry_iff.mp h v n hn hh ht l hl hs hlo hhi)

/-- **A held slow lock is below a regular confirmation of its slot** (step A of the slow carry,
stock `lock_selection_candidate_provenance`): an honest writer, honest after its event `j`
before the cut, appended a regular tally of the lock's slot confirming `x`, and the lock's target
is refined-below `x` (`lock_writer_atCut`; an optimistic read writes only fast locks). -/
theorem slowLock_regular_writer (hv : (epbsSystem ep V).Valid r) {l : Lock} {n : Nat} {v : V}
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hslow : l.fast = false) :
    ∃ w j q x, WrittenBy r l n w j q x ∧ q.kind = .regular ∧
      Confirmation.getConfirmation q.frame q.slot q.heads = some x := by
  obtain ⟨w, j, q, x, hW, hko⟩ := lock_writer_atCut hv hn hvn hl
  obtain ⟨-, -, -, -, -, -, hc, -⟩ := writtenBy_iff.mp hW
  rcases Compat.confirms_iff.mp hc with ⟨hk, hx⟩ | ⟨hk, -⟩
  · exact ⟨w, j, q, x, hW, hk, hx⟩
  · exact absurd (hko hk) (by rw [hslow]; decide)

end Consensus.EpbsGoldilocks

end
