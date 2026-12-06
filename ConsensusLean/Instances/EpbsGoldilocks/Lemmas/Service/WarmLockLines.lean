module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WarmWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalAboveVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocksEff
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The warm proposer-frame lock lines

`WindowLockLineEff` and `OlderWindowLockLine` at a warm honest proposal `Q` of a frame window
(`windowLockLineEff_of_window_warm`, `olderWindowLockLine_of_window_warm`), with no named input.
For a recent fast lock held before `ts(Q.slot)` and a block `R` of its target's root above the
proposer's finalized block (`lockLine_of_window_warm`):
* `R` is in the viable tree: the lock's counted ballot has a viable descendant of its target's
  block in its cast store (`emitted_target_viable_descendant`), a viable head at the proposal
  (`proposal_holds_cast_witness`);
* for a FULL or EMPTY effective target, `R` is a viable head or has a viable-tree child binding
  that status: the window witness above the effective target stored early by an honest cast of a
  slot in `(l.slot, Q.slot]` (`warmHeldWitnessEff_of_window`) is a viable head at the proposal
  (`proposal_holds_stored_witness`);
and the store-level step from these witnesses is `storeLine_of_witnesses`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A window-height block stored early by an honest caster is a viable head at a later
proposal** (`proposal_holds_cast_witness` with the block's storing cut in place of the cast's
slot bound): a block held by an honest caster at a cut at least `Δ` before the proposal is
accepted by then, so served to the proposer, and viable in its store. -/
theorem proposal_holds_stored_witness {g : Time} {s₀ N M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i j : Nat} {C : Beacon (Fintype.card V)} (hC : HonestProposal r i C) (hCN : C.slot ≤ N)
    (hs₀C : s₀ ≤ C.slot)
    {c : HeadVote (Fintype.card V)} (hc : EmittedAt r c j) (hlo : s₀ ≤ c.slot)
    (hjz : evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC)
    (hLine : LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J W)
    {k : Nat} (hkj : k ≤ j) (hHeld : W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree)
    (hkt : r.2.cutTime k + r.1.ΔAC ≤ slotStart r C.slot) :
    W ∈ (fgBeforeCall r (r.2.key C.proposer) i 0).toFrame.viableHeads := by
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  have htime : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1.1]; rfl
  have hcl := (mono hlo).trans (emittedAt_time hv hc).1
  have hil : slotStart r s₀ ≤ evtTime r i := htime.symm ▸ mono hs₀C
  have hih : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [htime, mono hCN, hΔ]
  have hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i) := fun hf =>
    hC.2 (r.2.point.faultyAt_mono (htime.trans_le (le_add_of_nonneg_right hΔ.le)) hf)
  have hpos : 0 < C.slot := by
    by_contra! h0
    have hz : C.slot = 0 := by omega
    have h1 : slotStart r s₀ ≤ slotStart r C.slot := mono hs₀C
    have h2 : slotStart r C.slot = 0 := by simp [hz, slotStart]
    linarith only [h1, h2, hg, le_max_right g 0, hΔ]
  obtain ⟨p', e, he, -⟩ := proposal_call_logged hC.1 hpos
  have h0 := (Nat.zero_le p').trans_lt (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨q, hq, hqc, hhon⟩ := emittedAt_iff.mp hc
  have hx := (head_cast_sends hv hq hqc).2.1 ▸ hhon
  -- the cast's call store holds `W`
  obtain ⟨p, ec, -, hec, -⟩ := cast_call_store hv hq hqc
  have hp := (List.getElem?_eq_some_iff.mp hec).1
  have hjl : j < r.2.events.length := (isCall_of_log_index hp).1
  have hHeldj : W ∈ (fgBeforeCall r (r.2.key c.signer) j p).tree :=
    (fgBeforeCall_tree_bounds _ j p).1 (held_atCut_mono _ hkj hHeld)
  obtain ⟨hHeight, hTop⟩ := lineHeight_iff.mp hLine _ _ _ hp hx hcl hjz hHeldj
  have hV := isViable_of_frameWindow hW hh.1 hp hx hcl hjz hHeldj hHeight hTop
  rcases held_atCut_source _ k hHeld with hgen | ⟨k', hk', hacc⟩
  · have hMem : W ∈ (fgBeforeCall r (r.2.key C.proposer) i 0).tree := by
      rw [hgen]
      exact ProtocolBlocks.genesis_mem (reachable_fgBeforeCall (r := r) (r.2.key C.proposer) i 0)
    exact ⟨hMem, (fgAtCall_of_frameWindow hW hh.1 hLine
      (horizon_faults_below_intersection hh.2.2.2.1.1) h0 hy hil hih hMem).2.2.1,
      isViable_transfer_of_frameWindow hW hh.1 hp h0 hx hy hcl hjz hil hih hHeldj hMem hV⟩
  have hk'l : k' < r.2.events.length := (Nat.lt_of_lt_of_le hk' hkj).trans hjl
  have hk't : evtTime r k' ≤ r.2.cutTime k :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (k' + 1) k hk'
      (hkj.trans hjl.le)
  have hu : r.2.point.HonestAt (r.2.key c.signer) (evtTime r k') := fun hf =>
    hx (r.2.point.faultyAt_mono (evtTime_mono hv (hk'.le.trans hkj) hjl) hf)
  have hdl : max (evtTime r k') (max g 0) + r.1.ΔAC ≤ evtTime r i := by
    rcases max_cases (evtTime r k') (max g 0) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]; linarith only [hk't, hkt, htime]
    · rw [he]; linarith only [hg, hil, hΔ]
  exact rooted_viable_at_close_of_service hW hh hp h0 hx hy hcl hjz hil hih hHeldj hV
    hnet hu (Or.inl hacc) hih hdl

private theorem honest_anc_of_runExtends' (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    {x y : Node} (hxr : X.root = x.root) (h : RunExtends r x y) :
    ∃ Y ∈ HonestBlocks r, Y.root = y.root ∧ Goldilocks.Anc (HonestBlocks r) X Y := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hxr.symm
  rw [hxe] at hE
  exact anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE

set_option backward.isDefEq.respectTransparency false in
/-- **The line of a block in an honest store from viable-head witnesses.** In the erased frame
of an honest node's store `S` at a cut, a block `R` above `S`'s finalized block is in the viable
tree when a viable head of `S` is above it; and for a FULL or EMPTY node `x` at `R`'s root, `R` is
a viable head or has a viable-tree child binding `x`'s status when a viable head of `S` has `x`'s
root or is above `x` at PENDING. -/
theorem storeLine_of_witnesses (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {i : Nat} (hi : i ≤ r.2.events.length)
    (hyc : r.2.point.HonestAt y (r.2.cutTime i))
    {R : Beacon (Fintype.card V)} (hR : R ∈ (Reads.atCut r y i).node.fg.tree)
    (hFR : (Reads.atCut r y i).node.fg.Anc (Reads.atCut r y i).node.fg.F R) {x : Node}
    (hRr : R.root = x.root)
    (hw1 : ∃ W ∈ (fgBeforeCall r y i 0).toFrame.viableHeads, Goldilocks.Anc (HonestBlocks r) R W)
    (hw2 : x.status ≠ .pending → ∃ W ∈ (fgBeforeCall r y i 0).toFrame.viableHeads,
      W.root = x.root ∨ RunExtends r x ⟨W.root, .pending⟩) :
    let Φ := eraseFrame (Reads.atCut r y i).node.fg.toFrame
    eraseBlock R ∈ Φ.viableTree Φ.tree ∧ (x.status ≠ .pending →
      eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
        ChildBinds (eraseBlock R) C x.status) := by
  intro Φ
  set S := (Reads.atCut r y i).node.fg with hSdef
  have hS0 : fgBeforeCall r y i 0 = S := rfl
  have hsubS : S.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hi hyc
  have hcoh := honestBlocks_coherent ⟨hv, hnc⟩
  have frame_anc : ∀ {X W : Beacon (Fintype.card V)}, S.Anc S.F X → S.Anc X W →
      S.toFrame.Anc X W := by
    intro X W hFX hXW
    induction hXW with
    | refl => exact .refl
    | @tail Y W' hXY hYW ih =>
      exact ih.tail ⟨⟨hYW.1, hFX.trans hXY⟩, ⟨hYW.2.1, (hFX.trans hXY).tail hYW⟩, hYW.2.2⟩
  have inVT : ∀ {X W : Beacon (Fintype.card V)}, X ∈ S.tree → S.Anc S.F X → W ∈ S.tree →
      S.Anc X W → S.IsViable W → eraseBlock X ∈ Φ.viableTree Φ.tree :=
    fun {X W} hX hFX hW hXW hWv => ⟨⟨X, ⟨hX, hFX⟩, rfl⟩, anc_erase (frame_anc .refl hFX),
      eraseBlock W, ⟨W, ⟨hW, hFX.trans hXW⟩, rfl⟩, ⟨W, ⟨hW, hFX.trans hXW, hWv⟩, rfl⟩,
      anc_erase (frame_anc hFX hXW)⟩
  have hRH : R ∈ HonestBlocks r := hsubS hR
  obtain ⟨W1, ⟨hW1S, -, hW1v⟩, hRW1⟩ := hw1
  have hRW1S : S.Anc R W1 := store_anc_of_honest_anc hcoh hsubS hRW1 hW1S
  refine ⟨inVT hR hFR hW1S hRW1S hW1v, fun hst => ?_⟩
  obtain ⟨W, ⟨hWS, hFW, hWv⟩, hWx⟩ := hw2 hst
  have hWH : W ∈ HonestBlocks r := hsubS hWS
  rcases hWx with hWr | hxW
  · obtain rfl : W = R := hcoh.1 hWH hRH (hWr.trans hRr.symm)
    exact Or.inl ⟨W, ⟨hWS, hFW, hWv⟩, rfl⟩
  right
  have hte : x = ⟨R.root, x.status⟩ := by
    cases hxt : x; rw [hxt] at hRr; simp only [Node.mk.injEq, and_true]; exact hRr.symm
  obtain ⟨B0, hB0, hE⟩ := runExtends_iff.mp hxW
  rw [hte] at hE
  rcases hE.cases_head with heq | ⟨z, ⟨D, hD, hDr, hpe | ⟨hzp, C, hC, hCz, hbind⟩⟩, htail⟩
  · exact absurd (congrArg Node.status heq) hst
  · exact absurd hpe.1 hst
  have hDR : D = R := hcoh.1 hD hRH hDr
  rw [hDR] at hbind
  obtain ⟨W', hW', hW'r, hCW⟩ := honest_anc_of_runExtends' hv hnc hC hCz ⟨B0, hB0, htail⟩
  obtain rfl : W' = W := hcoh.1 hW' hWH hW'r
  have hCWS : S.Anc C W' := store_anc_of_honest_anc hcoh hsubS hCW hWS
  have hCS : C ∈ S.tree := anc_mem_left hCWS hWS
  have hRC : S.Anc R C := (show S.Anc R R from .refl).tail ⟨hR, hCS, hbind.1⟩
  exact ⟨eraseBlock C, inVT hCS (hFR.trans hRC) hWS hCWS hWv, hbind⟩

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **The proposer-frame line of a recent fast lock at a warm proposal.** At the honest proposal
`Q` of a frame window with `s₀ + 2k ≤ Q.slot`, for a fast lock `l` held at an honest cut before
`ts(Q.slot)`, of slot in `[Q.slot − k, Q.slot − 1]`, and an honest cast `c` of a slot in
`(l.slot, Q.slot]` counted by the window end: every block `R` of `l`'s target root held above the
proposer's finalized block is in the viable tree of the proposer's erased read frame, and for a
FULL or EMPTY effective target it is a viable head or has a viable-tree child binding that status.
The viable tree: the lock's counted ballot `a` has a viable descendant of its target's block in
its cast store (`emitted_target_viable_descendant`), which is a viable head at the proposal
(`proposal_holds_cast_witness`, `a.slot < Q.slot`). The status: the window witness above the
effective target stored by `c` before `ts(c.slot − 1) + 3Δ` (`warmHeldWitnessEff_of_window`) is a
viable head at the proposal (`proposal_holds_stored_witness`). -/
theorem lockLine_of_window_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQN : Q.slot ≤ N)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot)
    {w : V} {n : Nat} {l : Lock} (hn : n ≤ r.2.events.length)
    (hwn : r.2.point.HonestAt w (r.2.cutTime n)) (hnt : r.2.cutTime n < slotStart r Q.slot)
    (hl : l ∈ (Reads.atCut r w n).node.ac.locks) (hk : Q.slot - ep.k ≤ l.slot)
    (hlQ : l.slot + 1 ≤ Q.slot)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc) (hcs : l.slot < c.slot)
    (hcQ : c.slot ≤ Q.slot) (hcz : r.2.cutTime (jc + 1) ≤ slotStart r N + 2 * r.1.ΔAC) :
    ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
      (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
        (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
      let Φ := eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
      eraseBlock R ∈ Φ.viableTree Φ.tree ∧ ((effTarget r l).status ≠ .pending →
        eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
          ChildBinds (eraseBlock R) C (effTarget r l).status) := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  set z := slotStart r N + 2 * r.1.ΔAC with hzdef
  set y := r.2.key Q.proposer with hydef
  intro X hX hXr hFX
  have : Nonempty V := ⟨y⟩
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  have hCz : slotStart r Q.slot ≤ z := by linarith only [mono hQN, hΔ]
  -- the proposer's store at its proposal
  have hpos : 0 < Q.slot := by omega
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hQ.1 hpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have hil : i < r.2.events.length := (isCall_of_log_index hpp).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hyc : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hyi (r.2.point.faultyAt_mono
    (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1)
      (Nat.le_succ i) hil) hf)
  -- the lock is written at floor `s₀ + k`
  obtain ⟨hσ1, hgσ, -, hCH⟩ := windowFloor_at (σ := s₀ + ep.k) hh hg (Nat.le_add_right _ _)
  have hσl : s₀ + ep.k ≤ l.slot := by omega
  obtain ⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩ := lock_writer_atCut_fast hv hn hwn hl
  have hlW : WrittenAny r (s₀ + ep.k) z l n :=
    ⟨⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩, hσl, hn, hnt.le.trans hCz⟩
  have hw1 : ∃ W ∈ (fgBeforeCall r y i 0).toFrame.viableHeads,
      Goldilocks.Anc (HonestBlocks r) X W := by
    obtain ⟨-, a, ja, hja, ha, has, -, habove, -⟩ :=
      writtenAny_counted hv hnc hnet hb hh.2.2 hCH hσ1 hgσ hlW
    obtain ⟨R', hR', hR'r, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp habove
    have hcoh := honestBlocks_coherent hh.1
    have hXH : X ∈ HonestBlocks r := store_subset_honestBlocks hv hil.le hyc hX
    obtain rfl : R' = X := hcoh.1 hR' hXH (hR'r.trans hXr.symm)
    obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp ha
    have hay := (head_cast_sends hv hq hqa).2.1 ▸ hhon
    have hAl := (mono (show s₀ ≤ a.slot by omega)).trans (emittedAt_time hv ha).1
    have hjan : r.2.cutTime (ja + 1) ≤ r.2.cutTime n :=
      ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (ja + 1) n
        hja hn
    have hAz : evtTime r ja ≤ z := hjan.trans (hnt.le.trans hCz)
    obtain ⟨p', hp', W, hW', hWV, hTW⟩ := emitted_target_viable_descendant hW hh.1 ha hay hAl hAz
      (horizon_faults_below_intersection hh.2.2.2.1.1) hT hTr
    have hLine := lineHeight_of_viable hW hh.1 hp' hay hAl hAz hW' hWV
    exact ⟨W, proposal_holds_cast_witness hh hnet hW hg hQ hQN ha (by omega) (by omega) hLine hp'
      hW', hRT.trans hTW⟩
  have hw2 : (effTarget r l).status ≠ .pending → ∃ W ∈ (fgBeforeCall r y i 0).toFrame.viableHeads,
      W.root = (effTarget r l).root ∨ RunExtends r (effTarget r l) ⟨W.root, .pending⟩ := by
    intro hst
    obtain ⟨W, hLine, -, ⟨k, hkj, hHeld, hkt⟩, href⟩ :=
      warmHeldWitnessEff_iff.mp (warmHeldWitnessEff_of_window hh hnet hb hW hg) l n hlW hst c jc
        hc hcz hcs
    have hkt' : r.2.cutTime k + r.1.ΔAC ≤ slotStart r Q.slot := by
      have h1 : (4 * r.1.ΔAC * (c.slot - 1 : Nat) : Time) + 4 * r.1.ΔAC ≤ slotStart r Q.slot := by
        have h2 := mono (show c.slot - 1 + 1 ≤ Q.slot by omega)
        simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h2
        exact h2
      linarith only [hkt, h1]
    exact ⟨W, proposal_holds_stored_witness hh hnet hW hg hQ hQN (by omega) hc (by omega) hcz
      hLine hkj hHeld hkt', href.symm⟩
  -- the proposer's erased read frame is that of its store at the cut
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * Q.slot)).node.fg =
      (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i (Q.slot - 1)
    rw [show slotStart r (Q.slot - 1 + 1) = 4 * r.1.ΔAC * Q.slot by
      rw [show Q.slot - 1 + 1 = Q.slot by omega]; rfl] at h
    exact h
  intro Φ
  have hΦ : Φ = eraseFrame (Reads.atCut r y i).node.fg.toFrame := by
    change eraseFrame (proposalRead ep r i y (4 * r.1.ΔAC * Q.slot)).node.fg.toFrame = _
    rw [hfg]
  rw [hΦ]
  exact storeLine_of_witnesses hv hnc hil.le hyc hX hFX (hXr.trans effTarget_root.symm)
    hw1 hw2

/-- An honest cast of a warm slot `s` counted by the window end. -/
private theorem warm_honest_cast {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) [Nonempty V] {s : Nat}
    (hs : s₀ + ep.k ≤ s) (hsz : slotStart r s + 3 * r.1.ΔAC ≤ slotStart r N + 2 * r.1.ΔAC) :
    ∃ c jc, EmittedAt r c jc ∧ c.slot = s ∧
      r.2.cutTime (jc + 1) ≤ slotStart r N + 2 * r.1.ΔAC := by
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  obtain ⟨hσ1, hgσ, -, hCH⟩ := windowFloor_at (σ := s₀ + ep.k) hh hg (Nat.le_add_right _ _)
  have hsh : slotStart r s ≤ r.2.horizon := by linarith only [hsz, hb, hΔ]
  obtain ⟨k, hk, hkh⟩ := exists_honest_seat hv hCH hs hsh Fintype.card_pos
  obtain ⟨c, jc, hc, -, hcs⟩ := honest_seat_casts hv hb hh.2.2.2.1.2 s (by omega)
    (hgσ.trans (mono (by omega))) (by change slotStart r s + 3 * r.1.ΔAC ≤ _; exact hsz) k hk hkh
  have ht := (emittedAt_time hv hc).2
  rw [hcs] at ht
  exact ⟨c, jc, hc, hcs, by change _ ≤ slotStart r s + r.1.ΔAC at ht; linarith only [ht, hsz, hΔ]⟩

/-- **`WindowLockLineEff` at a warm honest proposal of a frame window** (`lockLine_of_window_warm`
with an honest cast of `Q`'s slot). -/
theorem windowLockLineEff_of_window_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQN : Q.slot + 1 ≤ N)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) : WindowLockLineEff r i Q := by
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  obtain ⟨c, jc, hc, hcs, hcz⟩ := warm_honest_cast hh hb hg (s := Q.slot) (by omega) (by
    have h := mono hQN
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h
    change 4 * r.1.ΔAC * (Q.slot : Int) + 3 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (N : Int) + 2 * r.1.ΔAC
    linarith only [h, hΔ])
  rw [windowLockLineEff_iff]
  intro w n l hn hwn hnt hl _ hls
  exact lockLine_of_window_warm hh hnet hb hW hg hQ (by omega) hwarm hn hwn hnt hl (by omega)
    (by omega) hc (by omega) (by omega) hcz

/-- **`OlderWindowLockLine` at a warm honest proposal of a frame window**
(`lockLine_of_window_warm` with an honest cast of the slot before `Q`'s). -/
theorem olderWindowLockLine_of_window_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQN : Q.slot ≤ N)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) : OlderWindowLockLine r i Q := by
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  obtain ⟨c, jc, hc, hcs, hcz⟩ := warm_honest_cast hh hb hg (s := Q.slot - 1) (by omega) (by
    have h := mono (show Q.slot - 1 + 1 ≤ N by omega)
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h
    change 4 * r.1.ΔAC * ((Q.slot - 1 : Nat) : Int) + 3 * r.1.ΔAC ≤
      4 * r.1.ΔAC * (N : Int) + 2 * r.1.ΔAC
    linarith only [h, hΔ])
  rw [olderWindowLockLine_iff]
  intro v n hn hvn hts l hl _ hk h2
  exact lockLine_of_window_warm hh hnet hb hW hg hQ hQN hwarm hn hvn hts hl hk (by omega) hc
    (by omega) (by omega) hcz

end Consensus.EpbsGoldilocks

end
