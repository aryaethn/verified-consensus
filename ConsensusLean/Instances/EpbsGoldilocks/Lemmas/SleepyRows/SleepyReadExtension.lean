module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.EarlyReadCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadFrameProof

/-! # Directional read extension on the Sleepy path

The `extension` field of `SleepyInvariant` from the Sleepy run, AC service through the horizon,
anchored frames, event safety and `headExtends` (premises, avoiding an import cycle with the
cast carry), with the walk domain (`readDomainAt_of_sleepy`) and the reads before the slot-1
update (`earlyReadCover_of_sameSlot`) discharged, and the lock half of the same-slot cover
(`sameSlotCoverAt_of_seed`) and the read frame (`readFrameAt_of_sleepy`). The named inputs left
are `RecordLockSeed` (the shape of `optimistic_select_held_expiry`) and `SameSlotFullCover` (the
FULL tip case). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Directional read extension on the Sleepy path** from `ReadFrameAt` and
`SameSlotCoverAt`. -/
theorem sleepy_read_extension_of_frame {r : (epbsSystem ep V).Run} (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hext : ∀ y i p s x, r.2.point.HonestAt y (evtTime r i) → SlottedConfirmation r y i p s x →
      ∀ w (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j))))
        (a : HeadVote (Fintype.card V)), r.2.point.HonestAt w (evtTime r j) →
        (eventLog r w j)[q]? = some e → e.cut = .ac ℓ → (∃ em ∈ ℓ.emits, em.msg = .head a) →
        s < a.slot → RunExtends r x a.target)
    (hFrame : ReadFrameAt r) (hSame : SameSlotCoverAt r) :
    ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
      RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j) :=
  sleepy_read_extension hrun hsvc hfr hsafe hext hFrame hSame
    (earlyReadCover_of_sameSlot hrun hsvc hfr hsafe (readDomainAt_of_sleepy hrun hfr hsafe)
      hFrame hSame)

/-- **Directional read extension on the Sleepy path** from `ReadFrameAt`, `RecordLockSeed` and
`SameSlotFullCover`. -/
theorem sleepy_read_extension_of_seed {r : (epbsSystem ep V).Run} (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hext : ∀ y i p s x, r.2.point.HonestAt y (evtTime r i) → SlottedConfirmation r y i p s x →
      ∀ w (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j))))
        (a : HeadVote (Fintype.card V)), r.2.point.HonestAt w (evtTime r j) →
        (eventLog r w j)[q]? = some e → e.cut = .ac ℓ → (∃ em ∈ ℓ.emits, em.msg = .head a) →
        s < a.slot → RunExtends r x a.target)
    (hFrame : ReadFrameAt r) (hseed : RecordLockSeed r) (hfull : SameSlotFullCover r) :
    ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
      RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j) :=
  sleepy_read_extension_of_frame hrun hsvc hfr hsafe hext hFrame
    (sameSlotCoverAt_of_seed hrun hfr hsafe hseed hfull)

/-- **Directional read extension on the Sleepy path** (the `extension` field of
`SleepyInvariant`) from `RecordLockSeed` and `SameSlotFullCover`. -/
theorem sleepy_read_extension_of_lockSeed {r : (epbsSystem ep V).Run} (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hext : ∀ y i p s x, r.2.point.HonestAt y (evtTime r i) → SlottedConfirmation r y i p s x →
      ∀ w (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j))))
        (a : HeadVote (Fintype.card V)), r.2.point.HonestAt w (evtTime r j) →
        (eventLog r w j)[q]? = some e → e.cut = .ac ℓ → (∃ em ∈ ℓ.emits, em.msg = .head a) →
        s < a.slot → RunExtends r x a.target)
    (hseed : RecordLockSeed r) (hfull : SameSlotFullCover r) :
    ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
      RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j) :=
  sleepy_read_extension_of_seed hrun hsvc hfr hsafe hext (readFrameAt_of_sleepy hrun hfr hsafe)
    hseed hfull

end Consensus.EpbsGoldilocks

end
