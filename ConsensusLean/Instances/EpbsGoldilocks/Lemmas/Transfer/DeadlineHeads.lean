module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineHeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ScoreRestricted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.ProposerHeadBacking
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.ProposerHeads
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

/-- Deadline replay needs global agreement on the number of participants, but needs
score equality only at nodes above the effective floor. Both use the recorded cast input. -/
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
          q.heads.score (Extends q.frame ⟨Y.root, st⟩) true := by
  classical
  have hv := hHealthy.1.1
  have hΔ := r.1.ΔAC_pos
  have hi : evtTime r i = slotStart r Q.slot := Family.evtTime_of hQ.1.1
  have hiq : evtTime r i ≤ q.time := by rw [hi, ht]; linarith
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono (ht ▸ hiq) hf)
  have h0 : 0 ≤ slotStart r k := by unfold slotStart; positivity
  have hg' : max g 0 ≤ slotStart r Q.slot := by linarith
  have hrow := headRelayRow_of_service hv hsvc
  have hsync := admissionSync_of_headRelayRow hv hrow hQ.1 hk hyi (hiq.trans hb) h0
    (restarts_le_of_healthy hv hHealthy.2.2 hg _ _) hp hpk
  obtain ⟨-, -, hMerge, hSlots, -, hHeld⟩ :=
    cast_heads_carrier_of_honestProposal hv hQ hk hp hpk hq hh hs hy hMem hsync hCS
  have hBack := deadline_proposer_heads_backed hv hrow hQ hk hp hpk hq hh hs ht hy hb h0 hCS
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
  have hResolve (v) := resolvedAtCast_of_floor hHealthy hnet hsvc hQ hk hg' hp hpk hq hh hs ht hy
    hz hb hMem hLower.2.2.1 hABlocks hPRoot (v := v)
  have hPBlocks : ∀ B ∈ p.frame.tree, ∃ t, (B, t) ∈ (eraseState (proposalRead ep r i
      (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).blocks := by
    rw [hpFrame, hCorr.erase]
    exact fun _ => hCorr.frame
  have hReflect := resolvedAtProposal_of_floor hHealthy hsvc hQ hk hgQ hready hp hpk hq hh ht hy
    hb hW hKeep hAEnvUp hARoot hPBlocks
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

end Consensus.EpbsGoldilocks
