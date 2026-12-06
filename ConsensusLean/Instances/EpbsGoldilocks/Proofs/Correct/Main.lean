module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Adequate
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Final
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealedSafe
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Laws
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Nested
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.NonFraming
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Realizable
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepySafe
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepyRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.EarlySeed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Layer1
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowHeldCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastLockLines
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineScoreSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastWitnessSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOldTreeSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineViableSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastMemSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineReplayCompareSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.HealDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OpeningHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RegularBeacon
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalParentLineRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotRoots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OpeningLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowProposalCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CrossedParent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FinalOpening
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Assemble the restricted-system theorem once its remaining behaviour rows hold. -/
theorem correct_of_rows (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (healthyLive : HealthyLive ep V)
    (sleepySafe : SleepySafe ep V) (sleepyLive : SleepyLive ep V) (healedSafe : HealedSafe ep V)
    (persists : Persists ep V) : EpbsGoldilocksCorrect (V := V) ep := by
  intro hfg htimeout
  exact ⟨⟨laws, contractAdmissible hfg htimeout, serves, nonFraming, nested, finalMonotone,
    finalAccountable, healthyLive, sleepySafe, sleepyLive, healedSafe, persists⟩,
    adequate, realizable hfg htimeout⟩

/-- Full participation gives each honest receiver a call at GST + Δ, strictly before
the first event at or after GST + 2Δ. The floor at that call is no later than the
cutoff floor, so Healthy block service applies using the cutoff ancestry. -/
private theorem healthyService_of_regime (service : RegimeService ep V)
    (r : (epbsSystem ep V).Run) (g z : Time) (healthy : HealthyRun r g) (hz : z ≤ r.2.horizon) :
    NetService r g z ∧ CatchRun r g (2 * r.1.ΔAC) ∧
      ∀ y i, r.2.point.HonestAt y (evtTime r i) → RestartAt r y i → evtTime r i ≤ z →
        evtTime r i ≤ max g 0 := by
  obtain ⟨⟨hv, hnc⟩, hadm, hh⟩ := healthy
  have net := service.healthy r g hv hnc hadm hh
  refine ⟨⟨net.deltaF, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x i m hx hm y j hy hc hj hd
    exact net.message x i m hx hm y j hy hc (hj.trans hz) hd
  · intro x i B hx hB y j hy hc hj hd hF
    exact net.block x i B hx hB y j hy hc (hj.trans hz) hd hF
  · intro x i a hx ha y j hy hc hj hd
    exact net.signedRow x i a hx ha y j hy hc (hj.trans hz) hd
  · intro x i B hx hB hi y j hy hj hF
    let t := max g 0 + r.1.ΔAC
    have hΔ := r.1.ΔAC_pos
    have hgt : max g 0 ≤ t := le_add_of_nonneg_right hΔ.le
    have htt : t < max g 0 + 2 * r.1.ΔAC := by dsimp [t]; linarith
    have he := List.getElem?_eq_getElem hj.1
    have hjz : evtTime r j ≤ r.2.horizon := by
      rw [evtTime_of_getElem he]
      exact (hv.in_horizon _ (List.mem_of_getElem? he)).2
    have htz := htt.le.trans (hj.2.1.trans hjz)
    have hyt := honestAt_of_le htt.le hy
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp
      (hv.tick_total y t ((le_max_right g 0).trans hgt) htz hyt (hh.2.1.2 y t hgt htz hyt))
    have hpt : evtTime r p = t := evtTime_of_getElem hp
    have hpj := lt_of_evtTime_lt hv (List.getElem?_eq_some_iff.mp hp).1
      (hpt ▸ htt.trans_le hj.2.1)
    have hjcut : r.2.point.HonestAt y (r.2.cutTime j) := by
      apply honestAt_of_le _ hy
      cases j with
      | zero => simp [Model.Run.cutTime]; linarith [le_max_right g (0 : Time)]
      | succ j => exact (hj.2.2 j (Nat.lt_succ_self j)).le
    have hFp := ((Family.F_anc_le hv y hpj.le).mono
      (store_subset_honestBlocks hv hj.1.le hjcut)).trans hF
    have hmax : max (evtTime r i) g = max g 0 := by
      apply le_antisymm (max_le hi.le (le_max_left g 0))
      exact max_le (le_max_right _ _) ((evtTime_nonneg hv i).trans (le_max_left _ _))
    have hdp : deadline r y p (max (evtTime r i) g) r.1.ΔAC = evtTime r p := by
      rw [hmax, deadline_eq_of_healthy hv hh y p le_rfl, hpt]
    obtain ⟨k, hk, ha, -⟩ := net.block x i B hx (.inl hB) y p (hpt.symm ▸ hyt)
      (Family.tick_isCall hv hp) (hpt.symm ▸ htz) hdp.le hFp
    exact ⟨k, hk.trans_lt hpj, ha⟩
  · intro y i _ hR _
    obtain ⟨t, ht⟩ := Family.restart_event hv hR
    rw [evtTime_of_getElem ht]
    exact restart_event_le_gst_of_healthy hv hh (List.mem_of_getElem? ht)

/-- The viable supplier's events premise, at a deadline cast, from `DeadlineEventsCompatible`: the
cast's event is at its time, the deadline of its slot. -/
private theorem viableEvents_of_compatible (hP : DeadlineEventsCompatible ep V) :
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
  intro r hrun hsvc hfr i B hB hready hhold y j q h hq hqh _ ht _ hcasts
  obtain ⟨e, he, het⟩ := cast_event r hrun.1.1 hq hqh
  have hj : evtTime r j ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC := by
    rw [evtTime_of_getElem he, het, ht]; exact le_rfl
  exact deadlineEventsCompatible_iff.mp hP r hrun hsvc hfr hB hready hhold hj hcasts

section ReadPoints

variable (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (service : RegimeService ep V)
    (localRead : LocalReadPoint ep V) (sleepy : SleepyLayer1Rest ep V)
    (eventsCompatible : DeadlineEventsCompatible ep V)
    (noEarly : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ∀ {i : Nat} {Q : Beacon (Fintype.card V)}, HonestProposal r i Q → 0 < Q.slot →
      ∀ {v : V} {j' p : Nat} {x : Node}, SlottedConfirmation r v j' p Q.slot x →
        r.2.point.HonestAt v (evtTime r j') → j' < i → False)
    (healthy : HealthyReadPoint ep V) (outage : OutageReadPoint ep V)
    (seed : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      EarlySeed r s₀)
    (kept : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot → Q.slot + 1 ≤ N →
      KeptDemotedLockBelow r Q)
    (healAfterReset : ∀ (r : (epbsSystem ep V).Run) g a u z,
      CleanRun r → (∃ avail, Admissible ep r avail) → DrainedAt ep r g a u z → HealedFrom r u z)
    (unan : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningHeads r g a z)

include nonFraming finalMonotone finalAccountable service localRead sleepy eventsCompatible
  noEarly healthy outage
  seed kept healAfterReset unan

private theorem correct_of_readPoints_transfer
    (transfer : ∀ (r : (epbsSystem ep V).Run) g a z, ShortHorizonParentTransfer r g a z) :
    EpbsGoldilocksCorrect (V := V) ep := by
  intro hfg htimeout
  have reset := resetHealBudgetSupply_of_rise acHealing_proposal_height
    (acHealing_report_follow_of_earlySeed seed kept)
    (healthyService_of_regime service)
  have line (r : (epbsSystem ep V).Run) g a z := finalOpeningLine_of_heads (unan r g a z)
  have anchorSeed (r : (epbsSystem ep V).Run) g a z : FinalAnchorSeed r g a z := by
    rw [finalAnchorSeed_iff]
    intro j Q i B run
    have hs := finalAnchorSeed_of_suppliers
      (finalAnchorReportCover_of_drained g a z) finalCrossedParent_of_run
      (unan r g a z).supply (finalOpeningOrigin r g a z).supply
      (fun u dr => healAfterReset r g a u z run.1 run.2.1 dr) (line r g a z).supply
    exact (finalAnchorSeed_iff r g a z).mp hs j Q i B run
  exact correct_of_rows nonFraming finalMonotone finalAccountable
    (healthyLive_of_anchor_steps htimeout reset healthy localRead anchorSeed transfer
      finalProposalRows (fun r g a z =>
        finalCloseRows_of_report_cover r (finalAnchorReportCover_of_drained g a z)
          finalCrossedParent_of_run
          (unan r g a z) (line r g a z)))
    (sleepySafe_of (SleepyRowInputs.of_layer1 (sleepyLayer1_of_rest sleepy) service))
    (sleepyLive_of (SleepyRowInputs.of_layer1 (sleepyLayer1_of_rest sleepy) service)
      (sleepyReadInputs_of_sleepy nextSlotCarry_of_sleepy
        (deadlineCast_of_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible)
          (deadlineCastWitness_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible))
          (deadlineOldTree_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible))
          (deadlineViable_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible)
            (viableEvents_of_compatible eventsCompatible))
          (deadlineScoreAgree_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible)
            (deadlineOldTree_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible)))
          (deadlineReplayCompare_sleepy eventsCompatible noEarly))))
    (healedSafe_of_readPoint htimeout reset healAfterReset healthy localRead)
    (persists_of_outageReadPoint service outage)
    hfg htimeout

/-- Assemble the five AC rows using source HEAD unanimity for both parent-transfer gaps. -/
theorem correct_of_readPoints
    (heads : ∀ (r : (epbsSystem ep V).Run) g a z u i (C : Beacon (Fintype.card V)),
      HealthyRun r g → DrainedAt ep r g a u z → HonestProposal r i C → u ≤ C.slot →
      slotStart r C.slot + 6 * r.1.ΔAC ≤ z → HeadsTargetProposal r C) :
    EpbsGoldilocksCorrect (V := V) ep :=
  correct_of_readPoints_transfer nonFraming finalMonotone finalAccountable service localRead sleepy
    eventsCompatible noEarly healthy outage
    seed kept healAfterReset unan
    (fun r g a z => finalParentTransfer_of_line r
      (finalGapTwoInputs_of_heads (heads r g a z)) (finalParentLine_of_heads (heads r g a z)))

/-- Assemble the five AC rows using the held parent at the exact gap-two accepting call. -/
theorem correct_of_readPoints_gapTwoParent
    (gapTwo : ∀ (r : (epbsSystem ep V).Run) g a z, FinalGapTwoParent r g a z)
    (parentLine : ∀ (r : (epbsSystem ep V).Run) g a z, FinalParentLine r g a z) :
    EpbsGoldilocksCorrect (V := V) ep :=
  correct_of_readPoints_transfer nonFraming finalMonotone finalAccountable service localRead sleepy
    eventsCompatible noEarly healthy outage
    seed kept healAfterReset unan
    (fun r g a z => finalParentTransfer_of_gapTwoParent r (gapTwo r g a z) (parentLine r g a z))

end ReadPoints

section ReadPointsWarm

variable (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (service : RegimeService ep V)
    (localRead : LocalReadPoint ep V) (sleepy : SleepyLayer1Rest ep V)
    (eventsCompatible : DeadlineEventsCompatible ep V)
    (noEarly : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ∀ {i : Nat} {Q : Beacon (Fintype.card V)}, HonestProposal r i Q → 0 < Q.slot →
      ∀ {v : V} {j' p : Nat} {x : Node}, SlottedConfirmation r v j' p Q.slot x →
        r.2.point.HonestAt v (evtTime r j') → j' < i → False)
    (outage : OutageReadPoint ep V)
    (warm : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      WarmWindowInputs r g s₀ N M top J)
    (covers : ∀ (r : (epbsSystem ep V).Run) g a i B z, CleanRun r →
      (∃ avail, Admissible ep r avail) → HonestProposal r i B → DrainedAt ep r g a B.slot z →
      max g 0 + 4 * r.1.ΔAC ≤ evtTime r i → evtTime r i + 6 * r.1.ΔAC ≤ z →
      HealedReadCovers r B z)

include nonFraming finalMonotone finalAccountable service localRead sleepy eventsCompatible
  noEarly outage warm covers

/-- **The five AC rows without the early seed** (the planned replacement of
`correct_of_readPoints`): report_follow from the seedless window inputs
(`acHealing_report_follow_of_window_warm`, its window fast-lock carry lane R's
`windowFastCarry_of_window_warm`), the heal after a reset from Joint's
`heal_after_reset_of_drained` (no named input), the healed read point's `healed` field from
`healthyReadPoint_healed` (named input `covers`, D3's read covers), its `proposal` field from
`healthyReadPoint_proposal_of_drained` (no named input), its `finalized` field from the anchor
steps (`healthyReadPoint_finalized_of_anchor_steps`), and source HEAD unanimity for
both parent-transfer gaps from `heads_target_proposal_of_drained` and the opening's HEAD unanimity
from `finalOpeningHeads_of_drained` (no named inputs). -/
theorem correct_of_readPoints_warm : EpbsGoldilocksCorrect (V := V) ep := by
  have healAfterReset : ∀ (r : (epbsSystem ep V).Run) g a u z, CleanRun r →
      (∃ avail, Admissible ep r avail) → DrainedAt ep r g a u z → HealedFrom r u z :=
    fun r g a u z hc ha hd => heal_after_reset_of_drained r g a u z hc ha hd
  have heads : ∀ (r : (epbsSystem ep V).Run) g a z u i (C : Beacon (Fintype.card V)),
      HealthyRun r g → DrainedAt ep r g a u z → HonestProposal r i C → u ≤ C.slot →
      slotStart r C.slot + 6 * r.1.ΔAC ≤ z → HeadsTargetProposal r C := by
    intro r g a z u i C hh hD hC hu hz
    have : Nonempty V := ⟨r.2.key C.proposer⟩
    obtain ⟨avail, hAdm⟩ := hh.2.1
    exact heads_target_proposal_of_drained hh.1.1 hh.1.2 hD hAdm hC hu
      (by linarith only [hz, r.1.ΔAC_pos])
  have unan (r : (epbsSystem ep V).Run) g a z : FinalOpeningHeads r g a z :=
    finalOpeningHeads_of_drained (r := r) g a z
  intro hfg htimeout
  have reset := resetHealBudgetSupply_of_rise acHealing_proposal_height
    (acHealing_report_follow_of_window_warm
      (fun _ _ _ _ _ _ _ _ => windowFastCarry_of_window_warm) warm)
    (healthyService_of_regime service)
  have line (r : (epbsSystem ep V).Run) g a z := finalOpeningLine_of_heads (unan r g a z)
  have anchorSeed (r : (epbsSystem ep V).Run) g a z : FinalAnchorSeed r g a z := by
    rw [finalAnchorSeed_iff]
    intro j Q i B run
    have hs := finalAnchorSeed_of_suppliers
      (finalAnchorReportCover_of_drained g a z) finalCrossedParent_of_run
      (unan r g a z).supply (finalOpeningOrigin r g a z).supply
      (fun u dr => healAfterReset r g a u z run.1 run.2.1 dr) (line r g a z).supply
    exact (finalAnchorSeed_iff r g a z).mp hs j Q i B run
  have transfer (r : (epbsSystem ep V).Run) g a z : ShortHorizonParentTransfer r g a z :=
    finalParentTransfer_of_line r
      (finalGapTwoInputs_of_heads (heads r g a z)) (finalParentLine_of_heads (heads r g a z))
  have rows (r : (epbsSystem ep V).Run) g a z : FinalCloseRows r g a z :=
    finalCloseRows_of_report_cover r (finalAnchorReportCover_of_drained g a z)
      finalCrossedParent_of_run (unan r g a z) (line r g a z)
  have healthy : HealthyReadPoint ep V :=
    ⟨healthyReadPoint_healed covers, healthyReadPoint_proposal_of_drained,
      healthyReadPoint_finalized_of_anchor_steps reset anchorSeed transfer finalProposalRows rows⟩
  exact correct_of_rows nonFraming finalMonotone finalAccountable
    (healthyLive_of_anchor_steps htimeout reset healthy localRead anchorSeed transfer
      finalProposalRows rows)
    (sleepySafe_of (SleepyRowInputs.of_layer1 (sleepyLayer1_of_rest sleepy) service))
    (sleepyLive_of (SleepyRowInputs.of_layer1 (sleepyLayer1_of_rest sleepy) service)
      (sleepyReadInputs_of_sleepy nextSlotCarry_of_sleepy
        (deadlineCast_of_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible)
          (deadlineCastWitness_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible))
          (deadlineOldTree_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible))
          (deadlineViable_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible)
            (viableEvents_of_compatible eventsCompatible))
          (deadlineScoreAgree_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible)
            (deadlineOldTree_sleepy (deadlineCastMem_sleepy_of_compatible eventsCompatible)))
          (deadlineReplayCompare_sleepy eventsCompatible noEarly))))
    (healedSafe_of_readPoint htimeout reset healAfterReset healthy localRead)
    (persists_of_outageReadPoint service outage)
    hfg htimeout

end ReadPointsWarm

open Classical in
private theorem healthyCommittee {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    [Nonempty V] {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hg : g ≤ 4 * r.1.ΔAC * σ) : CommitteeHonestHalf r σ := by
  rw [committeeHonestHalf_iff]
  intro s hs ht
  have hΔ := r.1.ΔAC_pos
  have hσs : 4 * r.1.ΔAC * (σ : Int) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by linarith)
  have h0 : (0 : Int) ≤ 4 * r.1.ΔAC * s := by positivity
  have hK := hH.2.2.2 (4 * r.1.ΔAC * s) (max_le (hg.trans hσs) h0) ht
  have hsel : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env ((epbsProgress ep V).ext r)
      (4 * r.1.ΔAC * s) = (r.2.sel (.c1 s)).map r.2.key.toEmbedding := by
    change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) _ = _
    simp only [Model.sysExternal]
    have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole (4 * r.1.ΔAC * s) =
        some (Role.c1 s) := by
      change some (Role.c1 ((4 * r.1.ΔAC * s) / (4 * r.1.ΔAC)).toNat) = _
      rw [Int.mul_ediv_cancel_left _ (by linarith : 4 * r.1.ΔAC ≠ 0), Int.toNat_natCast]
    rw [hp]
  have hβ : (epbsContract ep).params.βK = 1 / 2 := rfl
  rw [hsel, hβ] at hK
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min Fintype.card_pos ep.headSeats_pos)
  change (_ → ((r.2.point.faultyAt r.2.horizon ∩ _).card : ℚ) < _) at hK
  have hK := hK hne.map
  have hf : (r.2.point.faultyAt r.2.horizon ∩ (r.2.sel (.c1 s)).map r.2.key.toEmbedding).card =
      ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_map, Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro k _
    simp [EnvPoint.HonestAt]
  rw [hf, Finset.card_map, hcard] at hK
  have hK' : (2 : ℚ) * ((r.2.sel (.c1 s)).filter
      fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
      (min (Fintype.card V) ep.headSeats : Nat) := by linarith only [hK]
  exact_mod_cast hK'

private theorem gst_le_prev_of_drained {r : (epbsSystem ep V).Run} {g a z : Time} {s : Nat}
    (hD : DrainedAt ep r g a s z) : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) := by
  obtain ⟨y, i, row, hy, hs, hh, he⟩ := hD.2.2.2.1.2.1.1
  have hca : resetCut r g < a := by
    by_contra! hle
    rw [he, max_eq_left hle] at hy
    have h := signed_height_le_at_resetCut hy hs (he.symm ▸ hle)
    omega
  have hΔ := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  have hgn := g_lt_slot_start g _ h4
  rw [resetCut_eq] at hca
  have hc : ((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) ≤ (a / (4 * r.1.ΔAC)).toNat := by
    have h := Int.ediv_le_ediv h4 hca.le
    rw [Int.mul_ediv_cancel_left _ h4.ne'] at h
    simpa only [Int.toNat_natCast] using Int.toNat_le_toNat h
  have hd : drainTime ep r a ≤ s := hD.2.2.2.2.1
  unfold drainTime at hd
  refine hgn.le.trans (mul_le_mul_of_nonneg_left ?_ h4.le)
  exact_mod_cast (show (g / (4 * r.1.ΔAC)).toNat + 1 ≤ s - 1 by omega)

private theorem healthyCastFrame {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {b : Beacon (Fintype.card V)}
    (hP : Proposed ep r i b) (hbH : b ∈ HonestBlocks r)
    {w : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r w j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hext : Extends q.frame ⟨b.root, .pending⟩ a.target) :
    (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
      Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree := by
  obtain ⟨A, -, hslot, -, -, hinj, -, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast r hv hq ha
  obtain ⟨ev, hev, ht⟩ := cast_event r hv hq ha
  have ht0 : 0 ≤ q.time := ht ▸ (hv.in_horizon _ (List.mem_of_getElem? hev)).1
  refine ⟨?_, hinj, ?_⟩
  · intro B hB
    have hBs := cast_frame_slot_le hv hq ha B hB
    exact (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w j)) ht0 B.slot).2
      (hslot ▸ (by exact_mod_cast hBs))
  · have hF := cast_frame_F_mem r hv hq ha
    obtain ⟨D, hD, hDr⟩ := tryHead_target_root A q.frame q.time self hF e he a hem
    obtain ⟨C, hC, hCr⟩ := root_of_extends_left ⟨D, hD, hDr⟩ hext
    obtain ⟨st, -, -, hf, -, hhi, -⟩ := Family.castStore_in_cut hq ha
    rw [hf] at hC
    obtain ⟨X, hX, rfl⟩ := hC
    have hXb : X = b := (heldBlocks_coherent hv hnc).1
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hhi hX.1⟩) (honestBlocks_subset_held hbH) hCr
    subst X
    have hbe : eraseBlock b = b := by
      obtain ⟨-, -, -, it, -, -, hbit⟩ := hP
      rw [hbit]; rfl
    rw [hf]
    exact ⟨b, hX, hbe⟩

private theorem healthyPromptBallots {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {b : Beacon (Fintype.card V)}
    (hP : Proposed ep r i b) (hb : b ∈ HonestBlocks r) {den : Nat} (hden : 1 ≤ den)
    (hB : HealthyBatch ep r b.slot den ⟨b.root, .pending⟩)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon) :
    (∀ a j, EmittedAt r a j → a.slot = b.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target.root = b.root) ∧
    ∃ a j, EmittedAt r a j ∧ a.slot = b.slot ∧ a.target.root = b.root ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC := by
  classical
  have hΔ := r.1.ΔAC_pos
  have hFrame : ∀ (w : V) j, ∀ q ∈ Reads.talliesAt r w j, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) → r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree := by
    intro w j q hq _ hcast _
    obtain ⟨a, ha, -, hext⟩ := hcast
    exact healthyCastFrame hv hnc hP hb (w := w) (j := j) hq ha hext
  have hRoot : ∀ a j, EmittedAt r a j → a.slot = b.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target.root = b.root :=
    fun _ _ ha hs hh => healthyBallot_root hv hB hH hFrame ha hh (hs ▸ emittedAt_seated hv ha) hs
  refine ⟨hRoot, ?_⟩
  let seats := (r.2.sel (.c1 b.slot)).map r.2.key.toEmbedding
  have hfb : den * (seats ∩ r.2.point.faultyAt r.2.horizon).card < seats.card := hB.2.1
  have hne : (seats \ r.2.point.faultyAt r.2.horizon).Nonempty := by
    by_contra! h
    rw [Finset.inter_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp h)] at hfb
    exact (not_lt_of_ge (Nat.le_mul_of_pos_left _ hden)) hfb
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hk, hhon⟩ := Finset.mem_sdiff.mp hw
  change w ∈ (r.2.sel (.c1 b.slot)).map r.2.key.toEmbedding at hk
  obtain ⟨k, hks, rfl⟩ := Finset.mem_map.mp hk
  obtain ⟨j, _, _, a, -, hu, -, -, -, -, hka, has, q, hq, -, he, hqu, -, -, -⟩ :=
    hB.2.2 k hks (fun hf => hhon (r.2.point.faultyAt_mono hH hf))
  have hhonq : r.2.point.HonestAt (r.2.key k) q.time := by
    rw [hqu]
    exact fun hf => hhon (r.2.point.faultyAt_mono (by linarith) hf)
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨q, hka ▸ hq, he, hka ▸ hhonq⟩
  have hr := hRoot a j ha has (hka ▸ hhon)
  have haj : r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC :=
    has ▸ (emittedAt_time hv ha).2
  exact ⟨a, j, ha, has, hr, haj⟩

/-- The Healthy six-delay beacon read. -/
theorem healthyBeacon : Batch.HealthyBeacon (V := V) ep := by
  dsimp only [Batch.HealthyBeacon, Batch.ForProposal, Batch.BeaconAtSix]
  intro r avail hv hnc hadm i b hP hready hB hDr hprop v hread
  classical
  obtain ⟨g, aR, hD⟩ := hDr
  have : Nonempty V := ⟨v⟩
  have hΔ := r.1.ΔAC_pos
  have hg := gst_le_prev_of_drained hD
  have hgb : g ≤ 4 * r.1.ΔAC * b.slot := hg.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le b.slot 1) (by linarith))
  have hs : 1 ≤ b.slot := proposed_slot_pos hP
  have hz : 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC ≤ r.2.horizon := hread.2.1
  have hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon := by linarith
  have hb := honestBlocks_of_proposal_held hv ⟨hP, hprop⟩
    (proposal_held_after hv hnc ⟨hP, hprop⟩ hs)
  obtain ⟨-, a, j, ha, has, hr, haj⟩ := healthyPromptBallots hv hnc hP hb (by decide) hB hH
  have hab : BallotAbove r b.root a := ballotAbove_iff.mpr ⟨b, hb, rfl, b, hb, hr.symm, .refl⟩
  have hVoted : LineVotedBy r b (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC) :=
    lineVotedBy_iff.mpr ⟨a, j, ha, haj.trans (by linarith), has.ge, hab⟩
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  exact onChain_regular_beacon hv hnc hD le_rfl
    (healthyCommittee hv hD.2.2.1 (g_le_floor g _ (by linarith)))
    hK hB (by
      intro w j q hq _ hcast _
      obtain ⟨a, ha, -, hext⟩ := hcast
      exact healthyCastFrame hv hnc hP hb hq ha hext) hb hs hg ha haj has hr hVoted
    (healthyCommittee hv hD.2.2.1 hgb) hread

/-- The reset signature supplies the seed. A prompt ballot for the proposal carries it,
so the seed's PENDING node is already on the proposal's line without a proposer walk premise. -/
private theorem seedCarry_of_openingBallot {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR z : Time} {b : Beacon (Fintype.card V)}
    (hD : DrainedAt ep r g aR b.slot z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {c : HeadVote (Fintype.card V)} {k : Nat} (hc : EmittedAt r c k) (hcs : c.slot = b.slot)
    (hcr : c.target.root = b.root) (hcz : r.2.cutTime (k + 1) ≤ z) :
    SeedCarry r (resetHeight r g) (b.slot - ep.k) b := by
  obtain ⟨y, i, att, hy, hs, hah, hia⟩ := hD.2.2.2.1.2.1.1
  obtain ⟨l, hL, hls, -⟩ := highLock_of_signAt hv hnc hD hF hs hy (by omega)
  have hi : i < r.2.events.length := by obtain ⟨_, hi, _⟩ := hs; exact hi
  have hiz : evtTime r i ≤ z := hia ▸ hD.2.2.2.1.2.2.1
  have hbz : slotStart r b.slot ≤ z := hcs ▸ (emittedAt_time hv hc).1.trans hcz
  have hd := hD.2.2.2.2.1
  unfold drainTime at hd
  rw [hia] at hls
  have hcarry := highCarry_of_drained hv hnc hD hF hK l (i + 1) hL hi hiz
  have hbind := honestChildBinds hv hnc
  obtain ⟨R, hR, hRr, T, _, hTr, hRT⟩ := ballotAbove_iff.mp (hcarry c k hc hcz (by omega))
  refine seedCarry_iff.mpr ⟨⟨l.target.root, .pending⟩, (highLock_iff.mp hL).2, ?_, ?_⟩
  · rw [← hRr, ← hcr, ← hTr]
    exact runExtends_pending_of_anc hbind hR hRT .pending
  · intro d j hj _ _ hds hjt
    obtain ⟨P, hP, hPr, U, _, hUr, hPU⟩ :=
      ballotAbove_iff.mp (hcarry d j hj (hjt.le.trans hbz) (by omega))
    have h := runExtends_pending_of_anc hbind hP hPU d.target.status
    rw [hPr, hUr] at h
    exact h

/-- The early optimistic beacon read is independent of the five correctness rows. -/
theorem optimisticBeacon : Batch.OptimisticBeacon (V := V) ep := by
  classical
  intro r avail hv hnc hadm i b hP _ _ _ hB hRD hprop v hRR hAJ
  obtain ⟨g, aR, hD, -⟩ := hRD
  have : Nonempty V := ⟨v⟩
  have hΔ := r.1.ΔAC_pos
  have hs := proposed_slot_pos hP
  have hb := honestBlocks_of_proposal_held hv ⟨hP, hprop⟩
    (proposal_held_after hv hnc ⟨hP, hprop⟩ hs)
  obtain ⟨hRoot, c, k, hc, hcs, hcr, hck⟩ :=
    healthyPromptBallots hv hnc hP hb (by decide) hB hRR.2.1
  have hF := healthyCommittee hv hD.2.2.1 (g_le_floor g _ (by linarith))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  have hcz : r.2.cutTime (k + 1) ≤ 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC := by linarith
  have hA := attSourcedByLock_of_drained hv hnc hD
  have hseed := seedCarry_of_openingBallot hv hnc hD hF hK hc hcs hcr hcz
  have hti := Proposed.evtTime_eq_slotStart hP
  obtain ⟨q, hq, _, hqa⟩ := post_snapshot_event_of_reset hD.2.2.2.1.2.1
    (resetCut_lt_of_isReset hD.2.2.2.1.2.1)
  have haR := (evtTime_nonneg hv q).trans hqa
  have hbefore : aR < slotStart r b.slot :=
    (slotStart_drain_bounds (r := r) (ep := ep) haR).1.trans_le
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hD.2.2.2.2.1) (by positivity))
  have hqi : q < i := lt_of_evtTime_lt hv hq (hti.symm ▸ hqa.trans_lt hbefore)
  have hy : r.2.point.HonestAt (r.2.key b.proposer) (evtTime r i) := by
    rw [hti]
    exact fun hf => hprop (r.2.point.faultyAt_mono (le_add_of_nonneg_right hΔ.le) hf)
  have hi := (List.getElem?_eq_some_iff.mp hP.1).1
  have hcut : HonestCut r (r.2.key b.proposer) i :=
    ⟨hi.le, honestAt_of_le (cutTime_le hv (Nat.le_succ i) hi) hy⟩
  have hz : slotStart r b.slot ≤ slotStart r b.slot + 2 * r.1.ΔAC :=
    le_add_of_nonneg_right (by positivity)
  have hFLC := fastLocksComparable_of_drained_run hv hnc hD hadm hP
    (show b.slot = b.slot - 1 + 1 by omega) (show i = i - 1 + 1 by omega) hb hcut hy (hti.symm ▸ hz)
  let m := ((epbsSystem ep V).trace r).endCut (slotStart r b.slot - 1)
  have hm : m ≤ r.2.events.length := Nat.findGreatest_le _
  have hmC : r.2.cutTime m < slotStart r b.slot := by
    by_cases hm0 : m = 0
    · rw [hm0]
      exact Int.mul_pos (by positivity) (show (0 : Int) < b.slot by omega)
    · have ht : r.2.cutTime m ≤ slotStart r b.slot - 1 :=
        Nat.findGreatest_of_ne_zero rfl hm0
      exact ht.trans_lt (sub_lt_self _ (by decide))
  have slow : ∀ l ∈ (Reads.atCut r v m).node.ac.locks, l.fast = false → b.slot ≤ l.expiry →
      NodesComparable r ⟨b.root, .pending⟩ l.target := by
    intro l hl hf he
    have hlt := lock_slot_lt_of_cut hv hm hmC hl
    by_cases hgap : l.slot + 2 ≤ b.slot
    · have hExp := Family.lockExpiry_atCut r v m l hl
      change l.expiry ≤ l.slot + ep.k at hExp
      have hDrain := hD.2.2.2.2.1
      unfold drainTime at hDrain
      have hRead := (sub_le_self (slotStart r b.slot) (by decide : (0 : Time) ≤ 1)).trans hz
      have hsrc : SourceLock r (b.slot - ep.k) l m := sourceLock_iff.mpr
        (Or.inr ⟨hm, v, readAt_honest hRR hRead, hl, by omega⟩)
      exact nodesComparable_iff.mpr (Or.inr (slowLock_runExtends_proposal_of_ballotCarry
        hv hnc ⟨hP, hprop⟩ hD hsrc (hmC.le.trans hz) hf (by omega) hgap hadm
        (hti.symm ▸ hz) hmC hseed))
    · exact (no_prevSlot_slowLock hv hm (hmC.trans_le hz) hl hf (by omega)).elim
  obtain ⟨-, hfb, hPH⟩ := hB
  let Hn := (r.2.sel (.c1 b.slot)).filter
    (fun k => r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
  have hFault := honestSeats_fault hfb hRR.2.1
  have hHne : Hn.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    change 4 * (r.2.sel (.c1 b.slot) \ Hn).card < (r.2.sel (.c1 b.slot)).card at hFault
    rw [he, Finset.sdiff_empty] at hFault
    omega
  suffices hline : ∀ u, 4 * r.1.ΔAC * b.slot ≤ u → u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC →
      HonestTargetsOnLineBefore r (resetHeight r g) b (((epbsSystem ep V).trace r).endCut u) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        resetHeight r g + 1 ≤ ((localAt ep r v u).node.fg.σ b.root).h) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b) by
    exact optimisticBeacon_read hv (honestBlocks_rootInj hv hnc) hb v Hn hs
      (Finset.filter_subset _ _) hFault (sel_c1_card hv b.slot)
      (fun k hk => (Finset.mem_filter.mp hk).2) hHne hPH hAJ
      (window_arrivals hv (honestBlocks_rootInj hv hnc) hb hPH hRR Hn (Finset.filter_subset _ _)
        fun k hk => (Finset.mem_filter.mp hk).2)
      hFLC (readAt_honest hRR (by linarith)) slow hD
      (fun u h₀ h₁ => (hline u h₀ h₁).2.2)
      fun u h₀ h₁ => ⟨readAt_honest hRR (by linarith), readAt_honestRead hRR hAJ h₀ h₁,
        readAt_slot hv hRR hAJ h₀ h₁, (hline u h₀ h₁).1, (hline u h₀ h₁).2.1,
        fun Y hY => (readAt_store_slot hv h₁ Y hY).trans (Nat.le_succ _)⟩
  intro u hu₀ hu₁
  have hvoted := lineVotedBy_iff.mpr ⟨c, k, hc, hcz, hcs.ge,
    ballotAbove_iff.mpr ⟨b, hb, rfl, b, hb, hcr.symm, .refl⟩⟩
  let j := ((epbsSystem ep V).trace r).endCut u
  have hj : j ≤ r.2.events.length := Nat.findGreatest_le _
  have hjt : r.2.cutTime j ≤ u := by
    by_cases hz : j = 0
    · rw [hz]; exact (by positivity : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot).trans hu₀
    · exact Nat.findGreatest_of_ne_zero rfl hz
  have hlines l n (hn : n ≤ j)
      (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n) :
      RootsComparable r l.target.root b.root := by
    refine rootsComparable_high hv hnc hD hb hF hK hvoted hl (hn.trans hj)
      ((cutTime_le hv hn hj).trans (hjt.trans hu₁.le)) ?_
    intro d m hd hdh hm hds B hB hBr
    have hmt := (cutTime_le hv (by omega : m + 1 ≤ j) hj).trans hjt
    have hs : d.slot = b.slot := by
      by_contra h
      have hnext : (4 * r.1.ΔAC * (b.slot + 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * d.slot :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (show b.slot + 1 ≤ d.slot by omega))
          (by linarith)
      push_cast at hnext
      linarith [(emittedAt_time hv hd).1]
    have hBb := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hB)
      (honestBlocks_subset_held hb) (hBr.trans (hRoot d m hd hs hdh))
    subst B
    exact Or.inl .refl
  have hh : b ∈ (Reads.atCut r v j).node.fg.tree → _ :=
    hHigh_of_drained hv hnc hD hF hK hc hcz hcs.ge hb hcr
  refine ⟨honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc) hA hlines, hh, ?_⟩
  intro hheld
  have hvj := readAt_honest hRR hu₁.le
  exact finalized_anc_candidate hv hnc hD hA hj hvj hheld (by have := hh hheld; omega)
    hj hvj hlines hheld (fun B hB => (readAt_store_slot hv hu₁ B hB).trans (Nat.le_succ _))

end Consensus.EpbsGoldilocks.Correct

end
