module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RecordedDomainTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTargetLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.InheritedLockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.PresentEmptyResolved
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.PriorWalkWitnessRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.WalkHeadWitness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # A later regular writer's counted supporter settles the receiving cast's start

A lock `L` of a receiving HEAD cast (slot `a.slot`) written by a regular tally of slot
`L.slot = a.slot - 2` is below that tally's confirmation, which is below an honest counted
supporter `b` of slot `L.slot` (`slowCarry_regularSupporter_of_service`). When `L.slot` is in the
frame window (`s + 2 ≤ a.slot`), `b` is emitted inside the window, so its target has a viable
witness `W` in `b`'s store; `W` is held by the receiver before its freeze and is viable in the
cast frame, and the recorded domain contains every node below `W`'s PENDING node
(`supporter_witness_line`). The anchor is then below `W`'s PENDING node, or it is the supporter's
non-PENDING target node at `W` itself: EMPTY at a viable head is in the domain
(`walkStart_of_selected_line`), and FULL needs the receiver's fresh FULL readiness.

The viable witness of an emitted EMPTY target (`emitted_empty_cast_witness`) rests on the open
input `presentEmpty_resolved` (`AC.present` may publish a stopped PENDING tip as EMPTY; the
`present` guard removes that case). The receiver's ready payload of a supporter's FULL target
before its freeze (`supporter_full_ready_before_freeze`) is stated here as an open sub-lemma. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- An honest HEAD emitted in the frame window with an EMPTY target has a viable witness of that
status in its cast store: the target is in the recorded walk domain (`presentEmpty_resolved`, the
`present` guard's open input), so `emitted_domain_cast_witness` applies. -/
theorem emitted_empty_cast_witness {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (_hW : FrameWindow r lo hi M top J)
    {i : Nat} {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a i)
    (_hil : lo ≤ evtTime r i) (_hih : evtTime r i ≤ hi) (hst : a.target.status = .empty) :
    ∃ p < (eventLog r (r.2.key a.signer) i).length,
      ∃ W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree,
        (fgBeforeCall r (r.2.key a.signer) i p).IsViable W ∧
        (W.root = a.target.root ∨ RunExtends r a.target ⟨W.root, .pending⟩) := by
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp ha
  obtain ⟨aq, dq, hWalk, hd⟩ := presentEmpty_resolved hh.1.1 hq hqa hst
  exact emitted_domain_cast_witness hh.1 ha (by rw [hst]; decide) hq hqa hWalk hd

/-- **Open input.** The receiver of a HEAD cast holds, before its freeze, the ready payload of a
FULL target of an honest supporter at least two slots older, at the target's block. -/
theorem supporter_full_ready_before_freeze {g hi : Time} (hh : HealthyRun r g)
    (hnet : NetService r g hi) (hhi : hi ≤ r.2.horizon)
    {b : HeadVote (Fintype.card V)} {k : Nat} (hb : EmittedAt r b k)
    (hbf : b.target.status = .full) (hgb : g ≤ slotStart r b.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjh : evtTime r j ≤ hi) (hlt : b.slot + 2 ≤ a.slot)
    {D : Beacon (Fintype.card V)} (hD : D ∈ HonestBlocks r) (hDr : D.root = b.target.root) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ k' ≤ j, ∃ B₀ ∈ (Reads.atCut r y k').node.fg.tree, B₀.root = D.root ∧
      r.2.cutTime k' < AC.freeze sp (sp.slot q.time) ∧
      ReadyPayload B₀ (Reads.atCut r y k').node.ac.holds
        (Reads.atCut r y k').node.ac.sampled id := by
  sorry

open Classical in
/-- **A viable witness of another honest node's in-window store, held by the deadline of the
receiver's previous slot, is viable in the cast frame and bounds the recorded domain.** -/
theorem supporter_witness_line {g hi : Time} {s M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g hi)
    (hW : FrameWindow r (slotStart r s) hi M top J)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : slotStart r s ≤ evtTime r j)
    (hjh : evtTime r j ≤ hi) (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    {x : V} {k p : Nat} (hp : p < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hkl : slotStart r s ≤ evtTime r k)
    (hkh : evtTime r k ≤ hi) (hkt : evtTime r k ≤ slotStart r (a.slot - 1) + r.1.ΔAC)
    {W : Beacon (Fintype.card V)} (hWt : W ∈ (fgBeforeCall r x k p).tree)
    (hWV : (fgBeforeCall r x k p).IsViable W) :
    eraseBlock W ∈ q.frame.viableHeads ∧ ∀ z, Extends q.frame z ⟨W.root, .pending⟩ → dq z := by
  have hv := hh.1.1
  obtain ⟨hSend, hjt, -, -⟩ := head_cast_sends hv hq hqa
  have hj := hSend.2.1
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hk : k < r.2.events.length := (isCall_of_log_index hp).1
  obtain ⟨e, he, -⟩ := Family.mem_talliesAt_frame hv hq hqa
  have h0 : 0 < (eventLog r y j).length := List.length_pos_of_mem he
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  have hF := floor_anc_of_frameWindow (p := 0) hW hh.1 hp h0 hx hyj hkl hkh hjl hjh hWt hWV hmargin
  have hzero : fgBeforeCall r y j 0 = (Reads.atCut r y j).node.fg := by simp [fgBeforeCall]
  rw [hzero] at hF
  obtain ⟨k₂, hk₂j, hWk₂, hk₂t⟩ := line_stored_before_cast_freeze hv hnet hyj hjh hq hqa hg
    (l := a.slot - 1) (by omega)
    ⟨x, k + 1, Nat.succ_le_of_lt hk, hx, (fgBeforeCall_tree_bounds x k p).2 hWt, hkt⟩ hF
  have hWV' := viable_witness_in_window_cast hh hW hp hx hkl hkh hWt hWV hq hqa hy hjl hjh
    (Or.inr (Family.fg_blocks_mono hv y hk₂j hWk₂))
  have hWs : W.slot < a.slot := by
    by_contra! hslots
    have hΔ := r.1.ΔAC_pos
    have hbound := slotStart_le_of_held hv hk hWt
    have hprod := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hslots)
      (show 0 ≤ 4 * r.1.ΔAC by linarith)
    have ha1 : ((a.slot - 1 : Nat) : Int) + 1 = a.slot := by omega
    unfold slotStart at hkt
    rw [← ha1, mul_add, mul_one] at hprod
    linarith
  obtain ⟨A₀, hA₀⟩ := castState_of_tally hv hq hqa
  have hΦ := deadline_cast_frame_ok hv hq hqa
  obtain ⟨-, hfreeze, -⟩ := cast_times hv hq hqa hs
  refine ⟨hWV', voter_domain_below_early_head hv hq hqa hs hA₀ hΦ hd hWV' hWs hk₂j hWk₂ ?_⟩
  dsimp only
  rw [hfreeze]
  exact hk₂t

open Classical in
/-- **A regular writer two slots back, inside the frame window, settles the recorded start.**
The intermediate case `s + 2 ≤ a.slot` of `deadline_walk_start_or_gate_of_later_regular`: the
writer's counted supporter is emitted inside the window. -/
theorem deadline_walk_start_of_later_regular_inWindow {g hi : Time} {s M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g hi)
    (hWindow : FrameWindow r (slotStart r s) hi M top J)
    (hslack : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s) (hhi : hi ≤ r.2.horizon)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : slotStart r (s + 1) ≤ evtTime r j)
    (hjh : evtTime r j ≤ hi) (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (hroot : ∃ B ∈ q.frame.tree, B.root = aq.root)
    {L : Lock} (haL : Extends q.frame aq L.target)
    {i : Nat} {p : Tally (Fintype.card V)} {x : Node} (hij : i < j)
    (hw : WrittenBy r L (j + 1) y i p x) (hreg : p.kind = .regular) (hLs : L.slot + 2 = a.slot)
    (hs2 : s + 2 ≤ a.slot) :
    let sp := Family.params (Reads.atCut r y j)
    ∀ A, WalkInput sp q false A →
      (dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq)) ∨
        let H := AC.beacon sp q.frame (AC.walk sp A q.frame q.time false).2.1
        H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
          C.parent = some H.root ∧ C.slot = sp.slot q.time := by
  intro sp A hA
  refine Or.inl ?_
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hSend, hjt, -, -⟩ := head_cast_sends hv hq hqa
  have hj := hSend.2.1
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hyc : r.2.point.HonestAt y (r.2.cutTime (j + 1)) := hyj
  have hΦ := deadline_cast_frame_ok hv hq hqa
  have hlow : slotStart r s ≤ evtTime r j :=
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.le_succ s)) (by positivity)).trans hjl
  -- the regular writer and its counted supporter
  obtain ⟨-, hi', hyi1, hp, hps, -, hconf, hLx⟩ := writtenBy_iff.mp hw
  obtain ⟨-, hcf⟩ := (Compat.confirms_iff.mp hconf).resolve_right
    (fun h => by rw [hreg] at h; cases h.1)
  have hcf' : Confirmation.getConfirmation p.frame L.slot p.heads = some x := by
    rw [← hps]; exact hcf
  have hR : RegularRead r y i p L.slot x := regularRead_iff.mpr ⟨hi', hyi1, hp, hreg, hps, hcf'⟩
  have hs1 : 1 ≤ s := by
    by_contra h0
    have h0' : s = 0 := by omega
    subst h0'
    unfold slotStart at hslack
    simp only [Nat.cast_zero, mul_zero] at hslack
    linarith [le_max_right g 0]
  have hgL : g ≤ 4 * r.1.ΔAC * (L.slot - 1 : Nat) := by
    have hle : ((s - 1 : Nat) : Int) ≤ ((L.slot - 1 : Nat) : Int) := by exact_mod_cast (by omega)
    have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * r.1.ΔAC by positivity)
    have hs' : ((s - 1 : Nat) : Int) + 1 = s := by omega
    unfold slotStart at hslack
    rw [← hs', mul_add, mul_one] at hslack
    linarith [le_max_left g 0]
  have hiZ : r.2.cutTime (i + 1) ≤ hi := (Family.evtTime_le_evtTime hv hij.le hj).trans hjh
  obtain ⟨b, -, k, hki, hb, hbs, hbh, hxb⟩ :=
    slowCarry_regularSupporter_of_service hv hnet hhi hh.2.2 hR hiZ (by omega) hgL
  -- the supporter is emitted inside the window, before the previous slot's deadline
  have hk : k < r.2.events.length := emittedAt_lt_length hv hb
  obtain ⟨hblo, hbhi⟩ := emittedAt_time hv hb
  change 4 * r.1.ΔAC * (b.slot : Int) ≤ evtTime r k at hblo
  change evtTime r k ≤ 4 * r.1.ΔAC * (b.slot : Int) + r.1.ΔAC at hbhi
  have hkl : slotStart r s ≤ evtTime r k := by
    refine le_trans ?_ hblo
    unfold slotStart
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (by positivity)
  have hkh : evtTime r k ≤ hi := (Family.evtTime_le_evtTime hv (hki.trans hij.le) hj).trans hjh
  have hkt : evtTime r k ≤ slotStart r (a.slot - 1) + r.1.ΔAC := by
    refine hbhi.trans ?_
    unfold slotStart
    have hle : (b.slot : Int) ≤ ((a.slot - 1 : Nat) : Int) := by exact_mod_cast (by omega)
    linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * r.1.ΔAC by positivity)]
  have hbk : r.2.point.HonestAt (r.2.key b.signer) (evtTime r k) := fun hf => hbh
    (r.2.point.faultyAt_mono (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
      hv).cutTime_le_horizon (k + 1) hk) hf)
  -- the supporter's target block
  have hxroot : ∃ B ∈ p.frame.tree, B.root = x.root := by
    unfold Confirmation.getConfirmation at hcf'
    obtain ⟨⟨B, hB, -, hBr, -⟩, -⟩ := (Confirmation.deepest_spec hcf').1
    exact ⟨B, hB, hBr⟩
  obtain ⟨B', hB', hB'r⟩ := root_of_extends hxroot hxb
  obtain ⟨D, hD, hDB⟩ := (tally_frame_retained r.2 hv y i hi' p hp).2 hB'
  have hDH : D ∈ HonestBlocks r := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi') hyi1 hD
  have hDr : D.root = b.target.root := (congrArg Block.root hDB).trans hB'r
  -- the anchor is below the supporter's target in the run
  have hpath : RunExtends r aq b.target :=
    runExtends_trans (runExtends_of_tally hv hj hyc hq haL)
      (runExtends_trans hLx (runExtends_of_tally hv hi' hyi1 hp hxb))
  -- closing at a witness line of the supporter's target
  obtain ⟨A₀, hA₀⟩ := castState_of_tally hv hq hqa
  have hin := (castState_iff.mp hA₀).2.2.2.2.2.2.1
  have close {x' : V} {k' p' : Nat} (hp' : p' < (eventLog r x' k').length)
      (hx' : r.2.point.HonestAt x' (evtTime r k')) (hkl' : slotStart r s ≤ evtTime r k')
      (hkh' : evtTime r k' ≤ hi) (hkt' : evtTime r k' ≤ slotStart r (a.slot - 1) + r.1.ΔAC)
      {W : Beacon (Fintype.card V)} (hWt : W ∈ (fgBeforeCall r x' k' p').tree)
      (hWV : (fgBeforeCall r x' k' p').IsViable W) {st : Status}
      (h : RunExtends r aq ⟨W.root, st⟩)
      (hfull : st = .full → eraseBlock W ∈ q.frame.viableHeads → aq = ⟨W.root, .full⟩ →
        dq ⟨W.root, .pending⟩ → dq aq) :
      dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq) := by
    obtain ⟨hWV', hline⟩ := supporter_witness_line hh hnet hWindow hq hqa hy hlow hjh hg hs hd
      hp' hx' hkl' hkh' hkt' hWt hWV
    have hin' := runExtends_in_cast hv hh.1.2 hq hqa (Nat.succ_le_of_lt hj) hyc h hroot
      ⟨eraseBlock W, hΦ.viableHeads_subset hWV', rfl⟩
    have sel := fun hp => walkStart_of_selected_line hA hΦ hd hroot (W := eraseBlock W) hline hp
    cases st with
    | pending => exact sel (Or.inl hin')
    | empty =>
      rcases extends_split_cases (by decide) hin' with he | he
      · exact sel (Or.inr ⟨hWV', he⟩)
      · exact sel (Or.inl he)
    | full =>
      rcases extends_split_cases (by decide) hin' with he | he
      · refine ⟨he ▸ hline _ .refl, Or.inr (hfull rfl hWV' he (hline _ .refl))⟩
      · exact sel (Or.inl he)
  have noFull {W : Beacon (Fintype.card V)} {st : Status} (hst : st ≠ .full) :
      st = .full → eraseBlock W ∈ q.frame.viableHeads → aq = ⟨W.root, .full⟩ →
        dq ⟨W.root, .pending⟩ → dq aq :=
    fun h => (hst h).elim
  obtain ⟨qb, hqb, hqbb, -⟩ := emittedAt_iff.mp hb
  have hbt : b.target = ⟨D.root, b.target.status⟩ := by
    rw [hDr]
  cases hst : b.target.status with
  | pending =>
    obtain ⟨p', hp', W, hWt, hWV, hDW⟩ := emitted_target_viable_descendant hWindow hh.1 hb hbk
      hkl hkh (horizon_faults_below_intersection hh.2.2.2.1.1) hDH hDr
    rw [hst] at hbt
    refine close hp' hbk hkl hkh hkt hWt hWV (st := .pending) ?_ (noFull (by decide))
    exact runExtends_trans hpath
      (hbt ▸ runExtends_pending_of_anc (honestChildBinds hv hh.1.2) hDH hDW .pending)
  | empty =>
    obtain ⟨p', hp', W, hWt, hWV, hcase⟩ :=
      emitted_empty_cast_witness hh hWindow hb hkl hkh hst
    rcases hcase with hWr | hext
    · rw [hst, hDr, ← hWr] at hbt
      exact close hp' hbk hkl hkh hkt hWt hWV (st := .empty) (hbt ▸ hpath) (noFull (by decide))
    · exact close hp' hbk hkl hkh hkt hWt hWV (st := .pending) (runExtends_trans hpath hext)
        (noFull (by decide))
  | full =>
    obtain ⟨p', hp', W, hWt, hWV, hcase⟩ := emitted_full_cast_witness hh.1 hb hst hqb hqbb
    rcases hcase with hWr | hext
    · rw [hst, hDr, ← hWr] at hbt
      refine close hp' hbk hkl hkh hkt hWt hWV (st := .full) (hbt ▸ hpath) ?_
      intro _ hWV' haq hP
      have hgb : g ≤ slotStart r b.slot := by
        unfold slotStart
        have := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (show L.slot - 1 ≤ b.slot by omega))
          (show 0 ≤ 4 * r.1.ΔAC by positivity)
        linarith
      obtain ⟨k', hk'j, B₀, hB₀, hB₀r, hk'f, hrdy⟩ := supporter_full_ready_before_freeze hh hnet
        hhi hb hst hgb hq hqa hy hjh (by omega) hDH hDr
      obtain ⟨hready, hstamp, hfresh⟩ := freshFullReady_of_early_ready hv hq hqa hA₀ hk'j hk'f
        hB₀ hrdy
      have hBW : B₀.root = W.root := hB₀r.trans (hDr.trans hWr.symm)
      rw [hBW] at hstamp hfresh
      obtain ⟨Dd, hDd, hDdr, -⟩ := ((walkDomain_voter_iff hin hd _).mp hP).1
      have hDdt : Dd ∈ q.frame.tree := by
        have h := hDd.1
        rw [voterDomainSet_eq (sp := Family.params (Reads.atCut r y j))
          (A := A₀) (Φ := q.frame) (t := q.time)] at h
        split at h
        · exact h
        · exact (voterSet_iff.mp h).1
      rw [haq]
      refine (walkDomain_voter_iff hin hd _).mpr ⟨⟨Dd, hDd, hDdr,
        Or.inr ⟨fun _ => hready Dd hDdt (hDdr.trans hBW.symm), Or.inl ?_⟩⟩,
        Or.inr (Or.inr (Or.inl hstamp)), hfresh⟩
      rw [hΦ.coherent.1 hDdt (hΦ.viableHeads_subset hWV') hDdr]
      exact hWV'
    · exact close hp' hbk hkl hkh hkt hWt hWV (st := .pending) (runExtends_trans hpath hext)
        (noFull (by decide))

end Consensus.EpbsGoldilocks

end
