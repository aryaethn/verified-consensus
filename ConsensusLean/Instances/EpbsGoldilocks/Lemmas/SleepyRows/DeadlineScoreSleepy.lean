module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineHeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.ProposerHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.ProposerHeadBacking
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ScoreRestricted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The score agreement of Sleepy deadline casts

`DeadlineScoreAgree` for every ready, held proposal of a Sleepy run served through its horizon:
the proposer's tally and an honest deadline cast of its slot have equal participant counts and
equal scores at the shared old nodes above the effective floor. This is the healthy
`deadline_heads_agree_of_net` with the AC service from time `0` in place of the network service
from the GST (`headRelayRow_of_service`, `envelopeRelayAt_of_service`), the proposer's restarts
before its awake window (`ready_restart_le`), and the two frame facts the healthy proof derives
from the GST (the proposer's old tree inside the cast frame above the floor, and the caster's
extra old blocks late) taken, in their guarded form, from the old-tree family
`DeadlineOldTree`, with the proposal in the cast frame from `DeadlineCastMem`. -/

public section

namespace Consensus.EpbsGoldilocks

open Model Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

private theorem proposalRead_correspondence' (r : (epbsSystem ep V).Run) (i : Nat) (v : V)
    (t : Time) : BlockCorrespondence (proposalRead ep r i v t) := by
  let nd := r.2.stateBefore i v
  let pre : Model.Node (RunProto r) :=
    ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  have h := r.2.runDuties_invariant BlockCorrespondence v [.tick t] pre
    (fun _ d _ h => h.act d) (fun _ o ds _ h => h.recordOwn o ds)
    (BlockCorrespondence.clock r (blockCorrespondence_atCut r v i) t _)
  rw (config := {transparency := .default}) [r.2.runDuties_cons] at h
  exact h

/-- **Score agreement at the deadline casts of a ready, held proposal of a Sleepy run served
through its horizon**, given the proposal in every cast frame (`DeadlineCastMem`) and the
proposer's old tree in the caster's (`DeadlineOldTree`). -/
theorem deadlineScoreAgree_of_oldTree {r : (epbsSystem ep V).Run} (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQP : Proposed ep r i Q) (hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i + r.1.ΔAC))
    (hMemS : DeadlineCastMem r i Q) (hOldS : DeadlineOldTree r i Q) :
    DeadlineScoreAgree r i Q := by
  have hMemF := deadlineCastMem_iff.mp hMemS
  have hOldF := deadlineOldTree_iff.mp hOldS
  refine deadlineScoreAgree_iff.mpr ?_
  intro y j q h hq hh hs ht hy hcasts k p hk hp hpk
  classical
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  have hQ : HonestProposal r i Q := by
    refine ⟨hQP, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * Q.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hQP]
    exact hhold
  have hMem : Q ∈ q.frame.tree := hMemF y j q h hq hh hs ht hy hcasts
  obtain ⟨hSubOld, hLateOld, -⟩ := hOldF y j q h hq hh hs ht hy hcasts k p hk hp hpk
  have hk0 : (0 : Time) ≤ slotStart r k :=
    mul_nonneg (mul_nonneg (by decide) hΔ.le) (by positivity)
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQP
  have hstep : slotStart r Q.slot = slotStart r k + 4 * r.1.ΔAC := by
    rw [hk]; simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  -- the AC calls and the AC service at the proposal and at the cast
  have hil := (List.getElem?_eq_some_iff.mp hQP.1).1
  have hiH : evtTime r i ≤ r.2.horizon := by
    rw [evtTime_of_getElem hQP.1]; exact (hv.in_horizon _ (List.mem_of_getElem? hQP.1)).2
  obtain ⟨idx, e, he, hpe⟩ := (mem_talliesAt_iff hv).mp hp
  obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hpe
  obtain ⟨⟨-, -, eq, heq, ℓq, hℓq, -⟩, hjt, -, -⟩ := head_cast_sends hv hq hh
  obtain ⟨idq, hidq⟩ := List.mem_iff_getElem?.mp heq
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hh
  have hjH : evtTime r j ≤ r.2.horizon := by
    rw [evtTime_of_getElem hev]; exact (hv.in_horizon _ (List.mem_of_getElem? hev)).2
  have hrow := headRelayRow_of_service hv hsvc
  have hHeadP : HeadRelayAt r 0 (r.2.key Q.proposer) i :=
    headRelayAt_of_row hrow hready.2.2.1 ⟨idx, e, ℓ, he, hℓ⟩ hiH
  have hHeadQ : HeadRelayAt r 0 y j :=
    headRelayAt_of_row hrow (hjt ▸ hy) ⟨idq, eq, ℓq, hidq, hℓq⟩ hjH
  have hEnvP := envelopeRelayAt_of_service hv hsvc hready.2.2.1 ⟨idx, e, ℓ, he, hℓ⟩ hiH
  have hEnvQ := envelopeRelayAt_of_service hv hsvc (hjt ▸ hy) ⟨idq, eq, ℓq, hidq, hℓq⟩ hjH
  -- the proposer's restarts are before its awake window
  have hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l → evtTime r l ≤ slotStart r k := by
    intro l hl hR
    have hli : evtTime r l ≤ evtTime r i := Family.evtTime_le_evtTime hv hl hil
    have := ready_restart_le hv hready hR hli
    rw [hit, hstep] at this
    exact this.trans (max_le hk0 (by linarith))
  have hsync := admissionSync_of_headRelayAt hv hQP hk hHeadP hk0 hrs hp hpk
  -- the cast's actual input
  obtain ⟨A, -, ⟨hLower0, hk', hslot', htime', hjoin', hinj', hW0, hH', hPtc', hB1', hB2', hEmit',
    hRec', hEnv', hObs', hDecl'⟩, hKeep, -⟩ := walkInput_of_head_cast_ptc_locks r hv hq hh
  have hCS : CastState r y j q h A := castState_iff.mpr ⟨hLower0, hk', hslot', htime', hjoin',
    hinj', hW0, hH', hPtc', hB1', hB2', hEmit', hRec', hEnv', hObs', hDecl'⟩
  obtain ⟨-, -, hMerge, hSlots, -, hHeld⟩ :=
    cast_heads_carrier_of_honestProposal hv hQ hk hp hpk hq hh hs hy hMem hsync hCS
  have hBack := deadline_proposer_heads_backed_of_relayAt hv hQ hk hp hpk hq hh hs ht hHeadQ hk0
    hCS
  obtain ⟨hLower, -, -, -, -, -, hW, -, -, hABlocks, hARoot, -, -, hAEnvUp, -, -⟩ :=
    castState_iff.mp hCS
  obtain ⟨-, hpFrame, hpTime, -, -, -⟩ := proposed_read_walk r hk hQP hp hpk
  have hCorr := proposalRead_correspondence' r i (r.2.key Q.proposer)
    (4 * r.1.ΔAC * (k + 1 : Nat))
  have hPRoot (v : HeadVote (Fintype.card V)) (_ : v ∈ p.heads.support) (B u)
      (hB : (B, u) ∈ (eraseState (proposalRead ep r i
        (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).blocks)
      (hBr : B.root = v.target.root) (C) (hC : C ∈ p.frame.tree)
      (hCr : C.root = v.target.root) : C = B := by
    rw [hCorr.erase] at hB
    exact hCorr.frame_eq hB (hpFrame ▸ hC) (hCr.trans hBr.symm)
  -- a name the proposer supports, above the floor, is resolved at the cast
  have hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time := ht ▸ hQ.2
  have hdl : q.time = 4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC := by rw [ht, hk]; rfl
  have he' : r.2.events[i]? = some (.tick (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    rw [← hk]; exact hQP.1
  have hResolve (v : HeadVote (Fintype.card V)) (hvS : v ∈ p.heads.support)
      (hAbove : ∀ X ∈ p.frame.tree, X.root = v.target.root → q.frame.F ∈ p.frame.tree →
        p.frame.Anc q.frame.F X) : A.headStamp q.frame v < ⊤ :=
    resolvedAtCast_of_shared (proposer_heads_eq_read hQP hk hp hpk) hvS
      (fun X hX hXr hXs => hSubOld X hX hXs (hAbove X hX hXr)) hPRoot hABlocks
      fun _ _ _ E _ hE => transport_envelopes_of_relayAt hv hQP hk
        (proposalRead_envelope_admitted hv he' hE) hq hh (hs.trans hk) hhon hdl hEnvQ hk0
        hLower.2.2.1
  have hPBlocks : ∀ B ∈ p.frame.tree, ∃ t, (B, t) ∈ (eraseState (proposalRead ep r i
      (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).blocks := by
    rw [hpFrame, hCorr.erase]
    exact fun _ => hCorr.frame
  -- a name of the cast's frozen support that the proposer holds, above the floor, is supported
  have hFreeze : Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) =
      4 * r.1.ΔAC * k + 3 * r.1.ΔAC := by
    unfold Goldilocks.AC.freeze Goldilocks.AC.ACParams.ts
    rw [show ((k + 1 : Nat) : Int) - 1 = k by omega]
    rfl
  have hReflect : ∀ v ∈ (A.headView q.frame k (Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1)))).support,
      v ∈ p.heads.held →
      (∀ X ∈ q.frame.tree, X.root = v.target.root → q.frame.F ∉ p.frame.tree →
        q.frame.Anc p.frame.F X) → v ∈ p.heads.support := by
    intro v hv' hheld hAbove
    refine resolvedAtProposal_of_relayAt hv hQP hk hready hEnvP hk0 hq hh hy hAEnvUp hARoot
      (proposer_heads_eq_read hQP hk hp hpk) hv' hheld ?_ hPBlocks hFreeze.le
    intro X hX hXr hXs
    by_contra hXp
    have hlate := (hLateOld X hX hXs hXp (hAbove X hX hXr)).1 A hW hKeep
    obtain ⟨-, ⟨B, u, hBu, hBr, hu⟩, -⟩ :=
      headStamp_lt_iff_parts.mp (Finset.mem_filter.mp hv').2
    have hlt : A.targetStamp ⟨X.root, .pending⟩ < Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1)) := by
      unfold State.targetStamp
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by cases h))]
      exact stamp_lt_iff_entry.mpr ⟨(B, u), hBu, hBr.trans hXr.symm, hu⟩
    exact absurd hlate (not_le.mpr hlt)
  have hRoot := deadline_frames_root_inj hrun.1 hQ hk hp hpk hq hh hy
  have hpSlot : (Family.params (Reads.atCut r (r.2.key Q.proposer) i)).slot p.time = k + 1 :=
    hpTime ▸ slot_at_start r _ (k + 1)
  have hTargets := tally_proposer_support _ _ (proposed_read_walkInput r hk hQP hp hpk) hpSlot
  have hAgree := headMerge_restricted (resolved := fun v => A.headStamp q.frame v < ⊤)
    (fun v hv => ⟨hSlots v hv, hBack v hv⟩) hHeld
  have hPart : p.heads.participants.card = q.heads.participants.card := by
    rw [hMerge]; exact congrArg Finset.card hAgree.1
  refine ⟨hPart, fun Y hY hYs hAboveP hAboveQ st => ?_⟩
  obtain ⟨hFwd, hFrozen, hRev⟩ := deadline_scoring_inputs (deadline_proposer_frame_ok hk hQ hp hpk)
    (deadline_cast_frame_ok hv hq hh) hSubOld (fun _ => hRoot) hTargets hResolve hReflect
    hY hYs hAboveP hAboveQ st
  rw [hMerge]
  refine Declaration.score_eq_of_restricted hAgree.1 (fun s hs => (hAgree.2 s hs).1) ?_ true
  intro s hs hle
  exact exists_congr fun v => by
    simpa only [Finset.mem_filter, and_assoc] using
      (hAgree.2 s hs).2 hle _ _ hFwd hFrozen hRev v

/-- **The Sleepy supplier of the score-agreement family**, from the suppliers of the
proposal-in-cast-frame and old-tree families (`deadlineScoreAgree_of_oldTree`). -/
theorem deadlineScoreAgree_sleepy (mem : SleepyDeadlineFamily ep V DeadlineCastMem)
    (oldTree : SleepyDeadlineFamily ep V DeadlineOldTree) :
    SleepyDeadlineFamily ep V DeadlineScoreAgree :=
  sleepyDeadlineFamily_iff.mpr fun r hrun hsvc hfr _ _ hQ hready hhold =>
    deadlineScoreAgree_of_oldTree hrun hsvc hQ hready hhold
      (sleepyDeadlineFamily_iff.mp mem r hrun hsvc hfr hQ hready hhold)
      (sleepyDeadlineFamily_iff.mp oldTree r hrun hsvc hfr hQ hready hhold)

end Consensus.EpbsGoldilocks

end
