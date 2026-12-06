module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastMemSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineReplaySleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineViableSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastWitnessSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOldTreeSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineScoreSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineSplitsSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOlderReadySleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlinePtcSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The Sleepy supplier of the deadline replay comparisons

`DeadlineReplayCompare` for the Sleepy read path, conjunct by conjunct: the live locks below the
proposal (`deadline_castLiveBelow_sleepy`), the prefix callbacks from the cover of the proposer's
anchor (`deadline_prefix_of_anchorCover` with `deadline_anchorCover_sleepy`), the FULL and EMPTY
split comparisons (`deadlineSplits_sleepy`), the older split readiness
(`deadlineOlderReady_sleepy`) and the PTC comparisons (`deadlinePtc_sleepy`). The inputs are the
compatibility of the events before a deadline cast with the proposal (`DeadlineEventsCompatible`)
and the absence of an honest optimistic confirmation of a proposal's slot before the proposal
(`hNoEarly`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **`DeadlineEventsCompatible` at a deadline cast**: the events before an honest deadline
cast of a ready, held proposal's slot are compatible with it (the cast is at the slot start plus
one delay). This is the early-events premise of `deadlineViable_sleepy`. -/
theorem deadlineEventsCompatible_cast (hP : DeadlineEventsCompatible ep V) :
    ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r →
    ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
    ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
    r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
      q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
        a.target = ⟨B.root, .pending⟩) →
      ∀ x, EventWithin r j x → CompatibleNodes r x ⟨B.root, .pending⟩ := by
  intro r hrun hsvc hfr i B hB hready hhold y j q h hq hh _ ht _ hc
  obtain ⟨ev, hev, het⟩ := cast_event r hrun.1.1 hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hjB : evtTime r j ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC := by
    rw [(Family.evtTime_of hev).trans het, ht]; rfl
  exact deadlineEventsCompatible_iff.mp hP r hrun hsvc hfr hB hready hhold hjl hjB hc

open Goldilocks in
/-- **The Sleepy supplier of `DeadlineReplayCompare`.** -/
theorem deadlineReplayCompare_sleepy (hP : DeadlineEventsCompatible ep V)
    (hNoEarly : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ∀ {i : Nat} {Q : Beacon (Fintype.card V)}, HonestProposal r i Q → 0 < Q.slot →
      ∀ {v : V} {j' p : Nat} {x : Node}, SlottedConfirmation r v j' p Q.slot x →
        r.2.point.HonestAt v (evtTime r j') → j' < i → False) :
    SleepyDeadlineFamily ep V DeadlineReplayCompare := by
  have mem := deadlineCastMem_sleepy_of_compatible hP
  have oldTree := deadlineOldTree_sleepy mem
  have score := deadlineScoreAgree_sleepy mem oldTree
  have hPcast := deadlineEventsCompatible_cast hP
  have viable := deadlineViable_sleepy mem hPcast
  refine sleepyDeadlineFamily_iff.mpr fun r hrun hsvc hfr i Q hB hready hhold => ?_
  refine deadlineReplayCompare_iff.mpr fun y j q h hq hh hs ht hy hcasts k p hk hp hpk
    A ap aq dp dq hA hCS hPL hCL hKeep hPd hQd => ?_
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hpos := Proposed.slot_pos hB
  have hQ : HonestProposal r i Q := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * Q.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hB]
    exact hhold
  have hMem := (deadlineCastMem_iff.mp (sleepyDeadlineFamily_iff.mp mem r hrun hsvc hfr hB hready
    hhold)) y j q h hq hh hs ht hy hcasts
  have hPj := hPcast r hrun hsvc hfr hB hready hhold y j q h hq hh hs ht hy hcasts
  -- the live locks
  have hR1 := deadline_castLiveBelow_sleepy hrun hB hhold hq hh hs ht hy hcasts hMem hPj hCL
  -- the prefix callbacks
  obtain ⟨hLower, -, hslA, -, -, -, -, -, -, -, -, -, hRecA, -⟩ := castState_iff.mp hCS
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hjc1 : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hcut1 : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, hev] using het
  have hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q := by
    rw [← hslA, hs]
    exact uniqueProposal_of_castReceipts (j := j + 1) hv hQ hjc1 (hcut1.symm ▸ hy)
      (hcut1.trans ht).le hRecA hMem
  have hFrame := deadline_cast_frame_ok hv hq hh
  have hBound : BoundTree q.frame.tree := by
    have hKeepF := (tally_frame_retained r.2 hv y j (by omega) q hq).2
    have hBd := boundTree_erase
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    exact boundTree_iff.mpr fun C hC D hD => boundTree_iff.mp hBd C (hKeepF hC) D (hKeepF hD)
  have hQV := ((deadlineViable_iff.mp (sleepyDeadlineFamily_iff.mp viable r hrun hsvc hfr hB
    hready hhold)) y j q h hq hh hs ht hy hcasts k p hk hp hpk).2.2.2
  have hReady := deadline_full_line_ready_sleepy hrun hsvc hfr hB hready hhold hq hh hs ht hy
    hcasts hMem A hLower.2.2.1 hLower.2.2.2
  obtain ⟨hR2, hR3, hR4⟩ := deadline_prefix_of_anchorCover hv hnc hQ hk hq hh hs hy hp hpk hA
    hPd hQd hFrame hBound hQu hQV hReady
    (deadline_anchorCover_sleepy hrun hsvc hfr hQ hk hp hpk hPd hq hh hs hy hA hCS
      fun hx hv' hj' => hNoEarly r hrun hQ hpos (hk ▸ hx) hv' hj')
  -- the splits, the older split and the PTC
  obtain ⟨hR5, hR7⟩ := deadlineSplits_sleepy mem oldTree viable score r hrun hsvc hfr hB hready
    hhold y j q h hq hh hs ht hy hcasts k p hk hp hpk A ap aq dp dq hA hCS hPL hCL hKeep hPd hQd
  have hR6 := deadlineOlderReady_sleepy r hrun hsvc hfr hB hready hhold y j q h hq hh hs ht hy
    hcasts k p hk hp hpk A ap aq dp dq hA hCS hPL hCL hKeep hPd hQd
  obtain ⟨hR8, hR9⟩ := deadlinePtc_sleepy r hrun hsvc hfr hB hready hhold y j q h hq hh hs ht hy
    hcasts k p hk hp hpk A ap aq dp dq hA hCS hPL hCL hKeep hPd hQd
  exact ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩

end Consensus.EpbsGoldilocks

end
