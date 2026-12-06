module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SleepyReadExtension
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.RecordLockSeedProof

/-! # The Sleepy invariant from its two remaining named inputs

`SleepyInvariant` (event safety and directional read extension) on a Sleepy run under AC service
through the horizon with anchored frames: event safety is `sleepy_eventSafety`, and read
extension is `sleepy_read_extension_of_lockSeed` with event safety and `headExtends`
discharged. The named inputs left are `RecordLockSeed` (the conclusion of
`optimistic_select_held_expiry`) and `SameSlotFullCover` (the FULL tip case);
`sleepyInvariant_of_selectionStable` replaces the seed by `RecordSelectionStable`
(`recordLockSeed_of_sleepy`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **The Sleepy invariant** from `RecordLockSeed` and `SameSlotFullCover`. -/
theorem sleepyInvariant_of_lockSeed {r : (epbsSystem ep V).Run} (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hseed : RecordLockSeed r) (hfull : SameSlotFullCover r) : SleepyInvariant r :=
  have hsafe := sleepy_eventSafety hrun hsvc hfr
  ⟨hsafe, sleepy_read_extension_of_lockSeed hrun hsvc hfr hsafe
    (headExtends r hrun hsvc hfr) hseed hfull⟩

/-- **The Sleepy invariant** from `RecordSelectionStable` and `SameSlotFullCover`. -/
theorem sleepyInvariant_of_selectionStable {r : (epbsSystem ep V).Run} (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hstab : RecordSelectionStable r) (hfull : SameSlotFullCover r) : SleepyInvariant r :=
  sleepyInvariant_of_lockSeed hrun hsvc hfr
    (recordLockSeed_of_sleepy hrun hfr (sleepy_eventSafety hrun hsvc hfr) hstab) hfull

end Consensus.EpbsGoldilocks

end
