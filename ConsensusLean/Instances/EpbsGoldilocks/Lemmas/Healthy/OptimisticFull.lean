module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ViableLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViableHead
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The optimistic FULL read: the payload side

G4(b) conjunct 3 reads `⟨b, FULL⟩` in the slot-`(s+1)` batch. Beyond the beacon read (conjunct 2),
a FULL node needs its payload ready at the reader: an envelope binding `b` held, and a sample of
its payload. `PromptRelease` has `b`'s honest builder release the binding envelope in the
proposal's first delay; the builder holds it after the release
(`event_holds_released_envelope`), so it was admitted by then (`envelope_admitted`); after the
GST it reaches every honest reader within a delay (`envelope_held_before_of_max`), and the
availability service samples it within a further delay of the reader's wake
(`sample_before_max`). Stock Goldilocks has no payload and no analogue. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A stored block is of a slot at most the slot of every event from the cut's last one on**
(`blockSlots_atCut`): its AC block entry is of its slot, at most its stamp's, and the stamp is at
most that event's time. -/
theorem store_slot_le (hv : (epbsSystem ep V).Valid r) (y : V) {k m : Nat}
    (hm : m < r.2.events.length) (hkm : k ≤ m + 1) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r y k).node.fg.tree) :
    B.slot ≤ (Family.params (Reads.atCut r y k)).slot (evtTime r m) := by
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).1 B hB
  have hs := blockSlots_iff.mp (blockSlots_atCut r y k) _ hu
  have hu' := blocks_stamp_le hv y k _ hu m hkm hm
  change B.slot ≤ _ at hs
  refine hs.trans ?_
  by_cases h0 : 0 ≤ u
  · exact ProtocolBlocks.slot_mono _ h0 hu'
  · have h' : (Family.params (Reads.atCut r y k)).slot u = 0 := by
      change Nat.findGreatest
        (fun x => (Family.params (Reads.atCut r y k)).toParams.slotTime x ≤ u) u.toNat = 0
      rw [Int.toNat_eq_zero.mpr (le_of_lt (not_le.mp h0))]; rfl
    rw [h']
    exact Nat.zero_le _

end Consensus.EpbsGoldilocks

end
