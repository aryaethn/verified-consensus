module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineHeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ScoreRestricted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlinePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineSameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.ProposerHeadBacking
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.ProposerHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.AnchorSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusHonestCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Model

private theorem proposalRead_correspondence {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} (r : (epbsSystem ep V).Run) (i : Nat) (v : V) (t : Time) :
    BlockCorrespondence (proposalRead ep r i v t) := by
  let nd := r.2.stateBefore i v
  let pre : Model.Node (RunProto r) :=
    ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  have h := r.2.runDuties_invariant BlockCorrespondence v [.tick t] pre
    (fun _ d _ h => h.act d) (fun _ o ds _ h => h.recordOwn o ds)
    (BlockCorrespondence.clock r (blockCorrespondence_atCut r v i) t _)
  rw (config := {transparency := .default}) [r.2.runDuties_cons] at h
  exact h

/-- In the healthy regime the proposer stays awake over the previous slot. -/
theorem deadline_proposer_awake {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} (hHealthy : HealthyRun r g)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hk : Q.slot = k + 1)
    (hg : g ≤ slotStart r k) :
    r.2.point.AwakeOnClosed (r.2.key Q.proposer) (slotStart r k) (slotStart r (k + 1)) := by
  intro t hlo hhi
  have hHor := (hHealthy.1.1.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
  rw [← hk] at hhi
  have h0 : 0 ≤ slotStart r k :=
    mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (by positivity)
  exact hHealthy.2.2.2.1.2 _ t ((max_le hg h0).trans hlo) (hhi.trans hHor)
    (fun hf => hQ.2 (r.2.point.faultyAt_mono
      (hhi.trans (Int.le_add_of_nonneg_right r.1.ΔAC_pos.le)) hf))

/-- Deadline replay needs global agreement on the number of participants, but needs
score equality only at nodes above the effective floor. Both use the recorded cast input. -/
theorem deadline_heads_agree_of_net {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time}
    (hHealthy : HealthyRun r g) (hnet : NetService r g z)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hk : Q.slot = k + 1)
    (hg : g ≤ slotStart r k) (hgQ : max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot)
    (hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i))
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hs : h.slot = Q.slot) (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    (hy : r.2.point.HonestAt y q.time) (hz : q.time ≤ z)
    (hMem : Q ∈ q.frame.tree) {A : State (Fintype.card V)} (hCS : CastState r y j q h A)
    (hKeep : ∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
      (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) :
    p.heads.participants.card = q.heads.participants.card ∧
      ∀ Y ∈ p.frame.tree, Y.slot ≤ k →
        (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ st : Status,
        p.heads.score (Extends p.frame ⟨Y.root, st⟩) true =
          q.heads.score (Extends q.frame ⟨Y.root, st⟩) true := by
  classical
  have hv := hHealthy.1.1
  have hΔ := r.1.ΔAC_pos
  have hi : evtTime r i = slotStart r Q.slot := Family.evtTime_of hQ.1.1
  have hiz : evtTime r i ≤ z := by linarith
  have hip : IsCall r (r.2.key Q.proposer) i := proposal_isCall hQ.1 (by omega)
  obtain ⟨⟨-, hj, e, he, -⟩, hjt, -, -⟩ := head_cast_sends hv hq hh
  have hjc : IsCall r y j := ⟨hj, fun hn => by simp [hn] at he⟩
  have hHeadP := headRelayAt_of_net hnet hready.2.2.1 hip hiz
  have hHeadQ := headRelayAt_of_net hnet (hjt ▸ hy) hjc (hjt ▸ hz)
  have hEnvP := envelopeRelayAt_of_net hv hnet hready.2.2.1 hip hiz
  have hEnvQ := envelopeRelayAt_of_net hv hnet (hjt ▸ hy) hjc (hjt ▸ hz)
  have hg' : max g 0 ≤ slotStart r Q.slot := by linarith
  have hsync := admissionSync_of_headRelayAt hv hQ.1 hk hHeadP hg
    (restarts_le_of_healthy hv hHealthy.2.2 hg _ _) hp hpk
  obtain ⟨-, -, hMerge, hSlots, -, hHeld⟩ :=
    cast_heads_carrier_of_honestProposal hv hQ hk hp hpk hq hh hs hy hMem hsync hCS
  have hBack := deadline_proposer_heads_backed_of_relayAt hv hQ hk hp hpk hq hh hs ht hHeadQ hg hCS
  obtain ⟨hLower, -, -, -, -, -, hW, -, -, hABlocks, hARoot, -, -, hAEnvUp, -, -⟩ :=
    castState_iff.mp hCS
  obtain ⟨-, hpFrame, hpTime, -, -, -⟩ := proposed_read_walk r hk hQ.1 hp hpk
  have hCorr := proposalRead_correspondence r i (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))
  have hPRoot (v : HeadVote (Fintype.card V)) (_ : v ∈ p.heads.support) (B u)
      (hB : (B, u) ∈ (eraseState (proposalRead ep r i
        (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).blocks)
      (hBr : B.root = v.target.root) (C) (hC : C ∈ p.frame.tree)
      (hCr : C.root = v.target.root) : C = B := by
    rw [hCorr.erase] at hB
    exact hCorr.frame_eq hB (hpFrame ▸ hC) (hCr.trans hBr.symm)
  have hResolve (v) := resolvedAtCast_of_floor_relayAt hHealthy hnet hQ hk hg' hp hpk hq hh hs ht hy
    hz hEnvQ hg hMem hLower.2.2.1 hABlocks hPRoot (v := v)
  have hPBlocks : ∀ B ∈ p.frame.tree, ∃ t, (B, t) ∈ (eraseState (proposalRead ep r i
      (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).blocks := by
    rw [hpFrame, hCorr.erase]
    exact fun _ => hCorr.frame
  have hReflect := resolvedAtProposal_of_floor_relayAt hHealthy hQ hk hgQ hready hEnvP hg
    hp hpk hq hh ht hy hW hKeep hAEnvUp hARoot hPBlocks
  have hSub := deadline_sub_cast_of_served hHealthy hnet hQ hk hg' hp hpk hq hh hs ht hy hz hMem
  have hRoot := deadline_frames_root_inj hHealthy.1 hQ hk hp hpk hq hh hy
  have hpSlot : (Family.params (Reads.atCut r (r.2.key Q.proposer) i)).slot p.time = k + 1 :=
    hpTime ▸ slot_at_start r _ (k + 1)
  have hTargets := tally_proposer_support _ _ (proposed_read_walkInput r hk hQ.1 hp hpk) hpSlot
  have hAgree := headMerge_restricted (resolved := fun v => A.headStamp q.frame v < ⊤)
    (fun v hv => ⟨hSlots v hv, hBack v hv⟩) hHeld
  have hPart := congrArg Finset.card hAgree.1
  rw [← hMerge] at hPart
  refine ⟨hPart, fun Y hY hYs hAboveP hAboveQ st => ?_⟩
  obtain ⟨hFwd, hFrozen, hRev⟩ := deadline_scoring_inputs (deadline_proposer_frame_ok hk hQ hp hpk)
    (deadline_cast_frame_ok hv hq hh) hSub (fun _ => hRoot) hTargets hResolve hReflect
    hY hYs hAboveP hAboveQ st
  rw [hMerge]
  refine Declaration.score_eq_of_restricted hAgree.1 (fun s hs => (hAgree.2 s hs).1) ?_ true
  intro s hs hle
  exact exists_congr fun v => by
    simpa only [Finset.mem_filter, and_assoc] using
      (hAgree.2 s hs).2 hle _ _ hFwd hFrozen hRev v

set_option linter.unusedVariables false in
theorem deadline_heads_agree {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z b : Time}
    (hHealthy : HealthyRun r g) (hnet : NetService r g z) (hsvc : ACServiceBefore r b)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hk : Q.slot = k + 1)
    (hg : g ≤ slotStart r k) (hgQ : max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot)
    (hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i))
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hs : h.slot = Q.slot) (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    (hy : r.2.point.HonestAt y q.time) (hz : q.time ≤ z) (hb : q.time ≤ b)
    (hMem : Q ∈ q.frame.tree) {A : State (Fintype.card V)} (hCS : CastState r y j q h A)
    (hKeep : ∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
      (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) :
    p.heads.participants.card = q.heads.participants.card ∧
      ∀ Y ∈ p.frame.tree, Y.slot ≤ k →
        (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ st : Status,
        p.heads.score (Extends p.frame ⟨Y.root, st⟩) true =
          q.heads.score (Extends q.frame ⟨Y.root, st⟩) true :=
  deadline_heads_agree_of_net hHealthy hnet hQ hk hg hgQ hready hp hpk hq hh hs ht hy hz
    hMem hCS hKeep

/-- The two deadline PTC comparisons use the same cast input as the HEAD comparison.
The recorded cast retains its PTC pool in the next cut; the separate lower pool bound
comes from the same witness construction. -/
theorem deadline_ptc_of_castState {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time}
    (hHealthy : HealthyRun r g) (hnet : NetService r g z)
    {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hg : g ≤ slotStart r k)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A)
    (hpre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc) :
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ w t, (w, t) ∈ A.ptc → w.slot = k →
      t < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) → P.ptc.counts w) ∧
    (∀ w t, (w, t) ∈ P.ptc → w.slot = k → A.ptc.counts w) := by
  have hRestart := restarts_le_of_healthy hHealthy.1.1 hHealthy.2.2 hg
  obtain ⟨-, -, -, -, -, -, -, -, hpost, -⟩ := castState_iff.mp hCS
  exact deadline_ptc_of_relay hHealthy hnet hQ hQs hq hh hs ht hy hz hg
    (hRestart _ _) (hRestart _ _) hpre hpost

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks FGProjection.RunCuts in
set_option backward.isDefEq.respectTransparency false in
/-- The proposer's finalized floor is covered by an older high joint lock, or by a high joint
lock with a writer before the proposal. The reset seed supplies the low-justification case. -/
private theorem deadline_finalized_source [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i k : Nat}
    {Q : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR Q.slot z)
    (hQ : Proposed ep r i Q) (hQk : Q.slot = k + 1)
    (hcut : HonestCut r (r.2.key Q.proposer) i) (hz : slotStart r Q.slot ≤ z) :
    ∃ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
      n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z ∧
      RunExtends r ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ l.target ∧
      (l.slot < k ∨ (l.slot = k ∧ r.2.cutTime n < slotStart r Q.slot)) := by
  classical
  let w := r.2.key Q.proposer
  let S := (Reads.atCut r w i).node.fg
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1
  have hcache := Store.cache_invariants _ _ _ _ hR
  have hF := store_subset_honestBlocks hv hcut.1 hcut.2 hcache.1
  have hcoh := heldBlocks_coherent hv hnc
  have hΔ := r.1.ΔAC_pos
  have hCH := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g (4 * r.1.ΔAC) (by positivity))
  have held (y : V) (j : Nat) : (Reads.atCut r y j).node.fg.tree ⊆ HeldBlocks r :=
    fun _ h => mem_heldBlocks.mpr ⟨y, j, h⟩
  have finish {l : Lock} {X : Beacon (Fintype.card V)}
      (hr : X.root = l.target.root) (hFX : Goldilocks.Anc (HonestBlocks r) S.F X) :
      RunExtends r ⟨S.F.root, .pending⟩ l.target := by
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hF hFX l.target.status
    rwa [hr] at h
  by_cases hJ : resetHeight r g + 1 ≤ S.hj
  · obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ :=
      ProtocolBlocks.J_honest_att hR (drained_faulty_lt_q hD (Reads.atCut r w i)) hJ
    have hn0 : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨w⟩
    have ht : (4 * r.1.ΔAC * Q.slot : Time) = 4 * r.1.ΔAC * (k + 1 : Nat) := by rw [hQk]
    obtain ⟨e, hei, t, o, hsend, ho, hm, het⟩ :=
      held_att_released_before_tick hv hn0 ht hQ.1 hY ha haH
    obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
      attSourcedByLock_iff.mp (attSourcedByLock_of_drained hv hnc hD) e _ t o hsend ho haH a hm hah
    have hTJ : T = S.J := hcoh.1 hT (held w i hcache.2.1) (hTr.trans haT)
    have hFL : Goldilocks.Anc (HeldBlocks r) S.F L :=
      (Goldilocks.Anc.mono (held w i) hcache.2.2.1).trans (hTJ ▸ hTL)
    obtain ⟨⟨X, hX, hXr⟩, -⟩ := refinedCountedBefore_of_run_horizon hv hCH l (e + 1)
      (highLock_iff.mp hl).1
    have hXL : X = L := hcoh.1 (honestBlocks_subset_held hX) hL (hXr.trans hLr.symm)
    have hFX : Goldilocks.Anc (HonestBlocks r) S.F X := by
      obtain ⟨y, j, u, hj, h0, htime, hy, hX⟩ := hX
      exact Goldilocks.Anc.mono (fun _ h => ⟨y, j, u, hj, h0, htime, hy, h⟩)
        (store_anc_of_held_anc hcoh (hXL ▸ hFL) hX)
    have he := Nat.succ_le_of_lt hei
    have hslot := jointLock_slot_le_of_cutTime hv (highLock_iff.mp hl).1 (he.trans hcut.1) het
    have htime : r.2.cutTime (e + 1) < slotStart r Q.slot := by rw [hQk]; exact het
    exact ⟨l, e + 1, hl, he.trans hcut.1, htime.le.trans hz, finish hXr hFX,
      (Nat.lt_or_eq_of_le hslot).imp_right fun h => ⟨h, htime⟩⟩
  · obtain ⟨l, n, hl, hn, hnz, hla, -⟩ := highSeed_of_drained_held hv hnc hD hCH
    obtain ⟨x, e, he, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp (highLock_iff.mp hl).2
    have hR' := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x e)).1
    change ¬ resetHeight r g + 1 ≤ (Reads.atCut r w i).node.fg.hj at hJ
    have hFault := horizon_faults_below_intersection hD.2.2.1.2.1.1
    have hFX := ProtocolBlocks.F_anc_of_hj_lt_of_safe hR hR' hcoh (held w i) (held x e) hFault
      (fun a b ha hb hab => held_atts_not_slashable r hv (S := HeldBlocks r) (fun _ h => h)
        (let ⟨Y, hY, h⟩ := ha; ⟨Y, held w i hY, h⟩)
        (let ⟨Y, hY, h⟩ := hb; ⟨Y, held x e hY, h⟩) hab) hX (by omega)
    have hfloor := drained_source_floor hD (s := Q.slot) le_rfl
    exact ⟨l, n, hl, hn, hnz, finish hXr (hFX.mono (store_subset_honestBlocks hv he hx)),
      Or.inl (by omega)⟩

open Goldilocks in
set_option backward.isDefEq.respectTransparency false in
/-- The status, child and end callbacks for the actual recorded HEAD cast after drain.
An older anchor source is carried by honest previous-slot HEADs. A source from the immediately
previous slot instead supplies its optimistic quorum. -/
theorem deadline_prefix_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hu : u ≤ Q.slot) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hs : h.slot = Q.slot) (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    (hy : r.2.point.HonestAt y q.time) (hz : q.time ≤ z)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A) (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds A.sampled id) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) := by
  classical
  intro sp
  by_cases hapq : ∃ X ∈ q.frame.tree, X.root = ap.root
  swap
  · exact ⟨fun _ D _ _ hD _ _ hDa => (hapq (root_of_extends ⟨D, hD, rfl⟩ hDa)).elim,
      fun _ D _ _ hD _ _ hDa => (hapq (root_of_extends ⟨D, hD, rfl⟩ hDa)).elim,
      fun C hC hr _ => (hapq ⟨C, hC, hr.symm⟩).elim⟩
  have hΔ := r.1.ΔAC_pos
  have hK := ep.two_le_k
  have hQz : slotStart r Q.slot ≤ z := by linarith
  obtain ⟨s, i₀, hQs, hi₀, hDQ, hQH, hcut, hpy, hzi⟩ :=
    proposal_setup_of_drained hv hnc hD hQ hu hQz
  have hsk : s = k := by omega
  subst s
  let w := r.2.key Q.proposer
  let t : Time := 4 * r.1.ΔAC * (k + 1 : Nat)
  let L := proposalRead ep r i w t
  let Aₚ := eraseState L.node.ac
  let spₚ := Family.params (Reads.atCut r w i)
  have he : r.2.events[i]? = some (.tick w t) := by simpa only [hQk] using hQ.1.1
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have hti : r.2.cutTime i ≤ slotStart r Q.slot :=
    (cutTime_le hv (Nat.le_succ i) hi).trans_eq (Family.evtTime_of hQ.1.1)
  have hstart : slotStart r Q.slot = slotStart r k + 4 * r.1.ΔAC := by
    rw [hQk]; simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hEmitTime : ∀ c e, EmittedAt r c e → c.slot = k →
      r.2.cutTime (e + 1) < slotStart r Q.slot := by
    intro c e hc hs
    have h := (emittedAt_time hv hc).2
    rw [hs] at h
    change r.2.cutTime (e + 1) ≤ slotStart r k + r.1.ΔAC at h
    linarith
  have hjz c e hc hs := (hEmitTime c e hc hs).le.trans hQz
  have hfloor := drained_source_floor hDQ (s := Q.slot) le_rfl
  have hgst := gstSlot_add_le_of_drained hDQ
  rw [toNat_max_ediv g _ (by positivity)] at hgst
  have hk : 1 ≤ k := by omega
  have hPrev : Q.slot - ep.k ≤ k - 1 := by omega
  have hGST : g ≤ slotStart r (k - 1) := (gst_le_of_drained hDQ).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hPrev) (by positivity))
  have hg : g ≤ slotStart r k := hGST.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le k 1) (by positivity))
  have hnet := hD.2.2.2.1.1
  have hHealthy : HealthyRun r g := ⟨⟨hv, hnc⟩, ⟨avail, hAdm⟩, hD.2.2.1⟩
  have hCH := committeeHonestHalf_of_drained hv hDQ
  have hP := proposed_read_walkInput r hQk hQ.1 hp hpk
  obtain ⟨-, hfrp, htp, -, -, -⟩ := proposed_read_walk r hQk hQ.1 hp hpk
  obtain ⟨-, hap, -, hwalk⟩ := proposer_walk_head_eq hP hpd
  have hslotp : spₚ.slot p.time = k + 1 := by rw [htp]; exact Family.slot_slotStart _ k
  have hFrameP := deadline_proposer_frame_ok hQk hQ hp hpk
  have hapP : ∃ X ∈ p.frame.tree, X.root = ap.root := by
    rw [hap]
    exact AC.anchor_root (sp := spₚ) (Φ := p.frame) hFrameP.rooted.1
  obtain ⟨hb, hbr⟩ := AC.beacon_spec (sp := spₚ) hapP
  have hapW : Extends p.frame ap (AC.walk spₚ Aₚ p.frame p.time true).2.1 := by
    rw [hwalk]
    have h := headWalk_extends (Φ := p.frame) ap (spₚ.slot p.time) p.heads p.heads
      (AC.splitCount spₚ Aₚ p.frame (spₚ.slot p.time) true) dp Aₚ.holds p.frame.tree.ncard
      (AC.beacon spₚ p.frame ap) ap.status hb
    rwa [hbr] at h
  have hreadTime : (4 * r.1.ΔAC * Q.slot : Time) = t := by
    change _ = 4 * r.1.ΔAC * (k + 1 : Nat)
    rw [hQk]
  have hLineR := proposed_runExtends_of_walk hv hnc hQ.1 (by omega) hQH hcut
    (x := ap) (by rw [hreadTime]; exact hfrp ▸ hapP)
    (by
      rw [hreadTime, ← hfrp]
      change Extends p.frame ap (AC.walk spₚ Aₚ p.frame t true).2.1
      have hpt : p.time = t := htp
      rwa [← hpt])
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hc : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hev] using het
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hHon := hc.symm ▸ hy
  have hFrame := deadline_cast_frame_ok hv hq hh
  have hMem := hFrame.viableHeads_subset hQV
  obtain ⟨-, -, hSlot, -, -, -, -, -, -, -, -, -, hReceipts, -⟩ := castState_iff.mp hCS
  have hQu := uniqueProposal_of_castReceipts hv hQ hj hHon (hc.trans ht).le hReceipts hMem
  rw [← hs, hSlot] at hQu
  have hLine := runExtends_in_cast hv hnc hq hh hj hHon hLineR hapq ⟨Q, hMem, rfl⟩
  have hBound : BoundTree q.frame.tree := by
    obtain ⟨idx, -, -, -, -, -, hf⟩ := cast_call_store hv hq hh
    rw [hf]
    apply boundTree_erase
    rw [boundTree_iff]
    intro C hC P hP hpar
    have hKeep := (fgBeforeCall_tree_bounds (r := r) y j idx).2
    rcases (honestChildBinds_iff.mp (honestChildBinds hv hnc)) P
      (store_subset_honestBlocks hv hj hHon (hKeep hP.1)) C
      (store_subset_honestBlocks hv hj hHon (hKeep hC.1)) hpar with h | h
    · exact ⟨.full, h⟩
    · exact ⟨.empty, h⟩
  have coverOfCarry (hCarry : ∀ c e, EmittedAt r c e → c.slot = k →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r ap c.target) :
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧ Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card := by
    obtain ⟨S, hcount, hS⟩ := deadline_prefix_honest_cover hv hnc hD hq hh hy (hs.trans hQk)
      hGST hk (by linarith) hCS hapq hCarry
    refine ⟨S, ∅, fun x hx => ?_, fun x hx hlt => ?_, by simpa using hcount⟩
    · obtain ⟨hpart, a, ha, hsig, hsup, hext, -⟩ := hS x hx
      exact ⟨hpart, Or.inr ⟨a, ha, hsig, hsup, hext⟩⟩
    · obtain ⟨-, a, -, -, -, -, huniq⟩ := hS x hx
      have hle : (q.heads.held.filter fun a => a.signer = x).card ≤ 1 :=
        Finset.card_le_one.mpr fun b hb c hc =>
          (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
            (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
      omega
  have hsources : ap = ⟨(Reads.atCut r w i).node.fg.F.root, .pending⟩ ∨
      ∃ l ∈ (Reads.atCut r w i).node.ac.locks, Q.slot ≤ l.expiry ∧ l.slot ≤ k ∧
        RunExtends r ap l.target := by
    have hsrc := proposer_anchor_source hv hQ.1 (by omega) hcut.2
    dsimp only at hsrc
    rw [hreadTime] at hsrc
    rw [hap, hfrp, htp]
    rcases hsrc with hF | ⟨l, hl, hexp, -, -, hrun⟩
    · left
      rw [hF]
      change (⟨(eraseBlock L.node.fg.F).root, .pending⟩ : Node) = _
      rw [show L.node.fg = (Reads.atCut r w i).node.fg from proposalRead_fg_eq_atCut r w i k]
      rfl
    · right
      have hlocks := Family.locks_proposalRead r hv rfl he
      have hL : l ∈ Aₚ.locks := hlocks.symm ▸ hl
      have hsl := (AC.lockSlot_iff.mp (Family.lockSlot_proposalRead r hv rfl he).1).2 l hL
      have hExp : spₚ.slot p.time ≤ l.expiry := htp.symm ▸ hexp
      exact ⟨l, hl, hQk.symm ▸ (hslotp ▸ hExp), hsl.1, hrun⟩
  -- The rest of the assembly chooses honest carry or the optimistic writer cover.
  obtain ⟨S, E, hS, hE, hCount⟩ : ∃ S E : Finset (Fin (Fintype.card V)),
      (∀ x ∈ S, x ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
          ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧ Extends q.frame ap a.target)) ∧
      (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
      q.heads.participants.card + E.card < 2 * S.card := by
    have highCarry {l : Lock} {n : Nat}
        (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
        (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) (hls : l.slot < k)
        (ha : RunExtends r ap l.target) := coverOfCarry fun c e hc hcs _ =>
      runExtends_trans ha (lockCarry_of_highLock hv hnc hDQ hAdm hl hn hnz (C := Q)
        (by omega) hQz c e hc (by omega) (hEmitTime c e hc hcs).le)
    rcases hsources with hF | ⟨l, hl, hexp, hls, hapl⟩
    · obtain ⟨l, n, hl, hn, hnz, hFl, htime⟩ :=
        deadline_finalized_source hv hnc hDQ hQ.1 hQk hcut hQz
      have hapl : RunExtends r ap l.target := hF.symm ▸ hFl
      rcases htime with hls | ⟨hls, hnt⟩
      · exact highCarry hl hn hnz hls hapl
      obtain ⟨w₀, e, p₀, x, hW, -⟩ := jointLock_writer hv (highLock_iff.mp hl).1
      have het := cutTime_le hv (Nat.succ_le_of_lt (writtenBy_iff.mp hW).1) hn
      refine deadline_prefix_early_writer_cover hHealthy hnet hD.2.2.2.2.2 hCH
        (by omega) (hls ▸ hg) hW ?_ hapl hq hh (by omega) hy hz hCS hapq
      rw [hls]
      rw [hQk] at hnt
      change r.2.cutTime n < 4 * r.1.ΔAC * (k + 1 : Nat) at hnt
      linarith
    have hExp := Family.lockExpiry_atCut r w i l hl
    change l.expiry ≤ l.slot + ep.k at hExp
    have hrecent : Q.slot - ep.k ≤ l.slot := by omega
    rcases Nat.lt_or_eq_of_le hls with hlt | hls
    · have hiz := hti.trans hQz
      by_cases hf : l.fast = true
      · have hJ : JointLock r (Q.slot - ep.k) l i := jointLock_iff.mpr (Or.inl
          (honestFastLock_iff.mpr ⟨hcut.1, w, hcut.2, hl, hf, hrecent⟩))
        by_cases hH : HighAt r (resetHeight r g) l.target.root
        · have hJ' := jointLock_iff.mpr (Or.inl
            (honestFastLock_iff.mpr ⟨hcut.1, w, hcut.2, hl, hf,
              show (g / (4 * r.1.ΔAC)).toNat + 3 ≤ l.slot by omega⟩))
          exact highCarry (highLock_iff.mpr ⟨hJ', hH⟩) hcut.1 hiz hlt hapl
        obtain ⟨S, hSH, -, hSa⟩ := seedCarry_iff.mp
          (seedCarry_at_proposal hv hnc hDQ hAdm hQ.1 hQk hi₀ hQH hcut hpy hzi)
        obtain ⟨-, c, e, -, hc, hcs, hlc, hch, hseat⟩ :=
          refinedCountedBefore_of_run_horizon hv hCH l i hJ
        have hct := (emittedAt_time hv hc).2
        have hult : 4 * r.1.ΔAC * (l.slot : Time) ≤ slotStart r k :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) (by positivity)
        have hSc := hSa c e hc hch (hcs ▸ hseat) (hcs ▸ hrecent) (by rw [hcs] at hct; linarith)
        have hlS : RunExtends r l.target S := by
          rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hlc hSc) with h | h
          · exact h
          obtain ⟨R₀, hRl, hRr'⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).2.2.1 l hl
          exact (hH (highAt_of_runExtends hv hnc hSH (s := S.status) h hcut.1 hcut.2
            ⟨R₀, hRl, hRr'⟩)).elim
        refine coverOfCarry fun c e hc hcs hch => runExtends_trans hapl (runExtends_trans hlS ?_)
        exact hSa c e hc hch (emittedAt_seated hv hc) (by omega) (hEmitTime c e hc hcs)
      · have hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ Q.slot - ep.k := by omega
        have hSrc : SourceLock r (Q.slot - ep.k) l i := sourceLock_iff.mpr
          (Or.inr ⟨hcut.1, w, hcut.2, hl, hrecent⟩)
        have hCarry := honestCarry_of_slow_drained_resetHigh hv hnc hDQ hAdm hσ hSrc hiz
          (Bool.eq_false_of_not_eq_true hf) hlt hjz
        exact coverOfCarry fun c e hc hs hh => runExtends_trans hapl (hCarry c e hc hs hh)
    · apply deadline_prefix_same_slot_cover hHealthy hnet hD.2.2.2.2.2 hCH (by omega) hg hQ hQk hls
        _ hapl hq hh hs hy hz hCS hapq
      rw [hQk]
      change l ∈ Aₚ.locks
      exact (Family.locks_proposalRead r hv rfl he).symm ▸ hl
  exact deadline_prefix_of_cover hFrame.coherent.1 S E hS hE hCount
    (deadline_prefix_domain hA hqd hFrame hBound hQu hQV hLine hReady)

end Consensus.EpbsGoldilocks
