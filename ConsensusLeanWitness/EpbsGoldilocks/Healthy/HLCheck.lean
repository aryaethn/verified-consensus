module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Segs
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G1b
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G3b
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G4b
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G5b

@[expose] public section

/-! # Healthy kit: the kernel check of HL

HL is the run of HK's generator to the horizon `62` (`esOf 62`, `RHof 62`). Its facts are decided
in segments of times (`Segs.lean`), one kernel evaluation per segment, with the envelope releases
given as a list (`envHL`) that the segment checks verify. This module imports the other
kernel-check modules of the kit only so that Lake builds it after them: run alongside them, their
peaks add up. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

-- The checks run one after another: in parallel their peaks add up.
set_option Elab.async false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `14`.
theorem hlPre14 : PreOk envHL (envSlots 0 14) (slotsFT 0 14) 14 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `22`.
theorem hlSeg22 : SegOk envHL (envSlots 14 22) (slotsFT 14 22) 14 22 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `30`.
theorem hlSeg30 : SegOk envHL (envSlots 22 30) (slotsFT 22 30) 22 30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `38`.
theorem hlSeg38 : SegOk envHL (envSlots 30 38) (slotsFT 30 38) 30 38 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `46`.
theorem hlSeg46 : SegOk envHL (envSlots 38 46) (slotsFT 38 46) 38 46 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `52`.
theorem hlSeg52 : SegOk envHL (envSlots 46 52) (slotsFT 46 52) 46 52 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `57`.
theorem hlSeg57 : SegOk envHL (envSlots 52 57) (slotsFT 52 57) 52 57 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `62`.
theorem hlSeg62 : SegOk envHL (envSlots 57 62) (slotsFT 57 62) 57 62 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `62`.
theorem hlServ : ServOkOf 62 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `62`.
theorem hlCutTime : CutTimeOkOf 62 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `62`.
theorem hlEnd : EndOkOf 62 := by decide +kernel

theorem hlPre' : PreOk envHL (envSlots 0 14 ++ envSlots 14 22 ++ envSlots 22 30 ++
    envSlots 30 38 ++ envSlots 38 46 ++ envSlots 46 52 ++ envSlots 52 57 ++ envSlots 57 62)
    (slotsFT 0 14 ++ slotsFT 14 22 ++ slotsFT 22 30 ++ slotsFT 30 38 ++ slotsFT 38 46 ++
      slotsFT 46 52 ++ slotsFT 52 57 ++ slotsFT 57 62) 62 :=
  ((((((hlPre14.seg hlSeg22 (by decide)).seg hlSeg30 (by decide)).seg hlSeg38 (by decide)).seg
    hlSeg46 (by decide)).seg hlSeg52 (by decide)).seg hlSeg57 (by decide)).seg hlSeg62 (by decide)

theorem hlPre : PreOk envHL envHL (slotsFT 0 62) 62 := by
  have h := hlPre'
  rwa [show envSlots 0 14 ++ envSlots 14 22 ++ envSlots 22 30 ++ envSlots 30 38 ++
      envSlots 38 46 ++ envSlots 46 52 ++ envSlots 52 57 ++ envSlots 57 62 = envHL by decide,
    show slotsFT 0 14 ++ slotsFT 14 22 ++ slotsFT 22 30 ++ slotsFT 30 38 ++ slotsFT 38 46 ++
      slotsFT 46 52 ++ slotsFT 52 57 ++ slotsFT 57 62 = slotsFT 0 62 by decide] at h

theorem hlNodup : (slotsFT 0 62).Nodup := by decide

/-- Everything the kit decides about HL. -/
theorem hlOk : HKOkOf 62 := (hkOk_of_pre hlPre hlNodup).1

/-- **HL is a valid run without excuse, admissible for its released envelopes.** -/
theorem hl_valid : (epbsSystem epH VH).Valid (RHof 62) ∧ ¬ (epbsSystem epH VH).Excuse (RHof 62) ∧
    Admissible epH (RHof 62) (availOf 62) :=
  ⟨hk_valid hlOk, hk_noExcuse hlOk, hk_admissible hlOk hlServ hlCutTime
    (hkOk_of_pre hlPre hlNodup).2.1 (hkOk_of_pre hlPre hlNodup).2.2⟩

end Consensus.EpbsGoldilocks.Healthy

end
