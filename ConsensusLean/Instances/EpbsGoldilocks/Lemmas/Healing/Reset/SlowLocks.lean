module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing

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

end Consensus.EpbsGoldilocks

end
