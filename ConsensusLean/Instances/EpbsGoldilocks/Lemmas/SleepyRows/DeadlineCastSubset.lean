module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Carrier
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The deadline cast of a held proposal's slot, the proposer's old tree included

As `SleepyRows/DeadlineCast.lean`, with the deadline replay's tree equality replaced by
inclusion and the walk-set condition on the caster's extra old blocks
(`deadline_walk_of_proposer_replay_of_subset`): a healthy run does not give equality, since a
faulty validator can show the caster alone a late block of an old slot. Inclusion and the
walk-set condition are read above both finalized blocks: the caster may have finalized a newer
block than the proposer. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The inputs of the deadline replay for a proposal `B` proposed at event `i`**, at every
honest deadline cast of `B`'s slot, the proposer's old tree included in the caster's
(`deadline_walk_of_proposer_replay_of_subset`). -/
def DeadlineCastInputsSubset (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V)) :
    Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    let sp := Family.params (Reads.atCut r y j)
    B ∈ q.frame.tree ∧
    (∃ A, WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
      A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
      (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
        (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) ∧
    ∃ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 ∧
      p ∈ Reads.talliesAt r (r.2.key B.proposer) i ∧ p.kind = .proposer ∧
      Goldilocks.FrameOK p.frame ∧ Goldilocks.FrameOK q.frame ∧
      (∀ X ∈ p.frame.tree, X.slot ≤ k →
        (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree) ∧
      (∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
        (∀ A, WalkInput sp q false A →
          (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
            (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
          Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
            A.targetStamp ⟨X.root, .pending⟩) ∧
        ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C) ∧
      (q.frame.F ∈ p.frame.tree →
        ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y) ∧
      (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
      (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
      (∀ X ∈ q.frame.viableHeads, X.slot ≤ k → q.frame.Anc X B → X ∈ p.frame.tree) ∧
      (∀ C ∈ q.frame.tree, C.slot < k → q.frame.Anc C B →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F C) →
        ForkChoice.parentViable p.frame C → ForkChoice.parentViable q.frame C ∨
          q.heads.participants.card < 2 * q.heads.score (Extends q.frame ⟨C.root, .full⟩) true ∨
          q.heads.score (Extends q.frame ⟨C.root, .full⟩) true <
            q.heads.score (Extends q.frame ⟨C.root, .empty⟩) true) ∧
      ScoreViewAgree p.heads q.heads ∧
      (∃ (R : Beacon (Fintype.card V)) (u : Status), R ∈ q.frame.tree ∧ ChildBinds R B u) ∧
      ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
        (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
          ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
      B ∈ q.frame.viableHeads ∧
      let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
      ∀ A ap aq dp dq, WalkInput sp q false A →
        p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
        (∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
          (∃ C ∈ q.frame.tree, C.root = l.target.root) →
          Extends q.frame l.target ⟨B.root, .pending⟩) ∧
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
            (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
          Extends p.frame ap ⟨C.root, .empty⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .full⟩ →
          (C.slot = k ∧ directMajority C (AC.splitCount sp A q.frame (k + 1) false C) ∨
            C.slot < k ∧ OlderFullWins q.frame q.heads C) →
          dp ⟨C.root, .full⟩) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
          Extends p.frame ap ⟨C.root, .full⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
        (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
          t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
        (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)

variable {r : (epbsSystem ep V).Run}

/-- **The cast witness of the subset replay**: the caster's actual walk input, keeping its
blocks (up to erasure) in the next cut (C-AC's `walkInput_of_head_cast_kept`), with the
proposal unique in it (`uniqueProposal_of_castReceipts`) and its FULL ancestors ready, given a
readiness supplier on every input that keeps the cut's payload receipts. -/
theorem castWitness_of_ready (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hMem : B ∈ q.frame.tree)
    (hReady : let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
      A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
      (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
        (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  obtain ⟨A, hLower, -, hslot, -, -, -, hA, -, hPtc, -, -, hEmit, hRec, hKeep⟩ :=
    walkInput_of_head_cast_kept r hv hq hh
  obtain ⟨e, he, het⟩ := cast_event r hv hq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Run.cutTime, he] using het
  have hProposal := uniqueProposal_of_castReceipts (j := j + 1) hv hB hj (hcut.symm ▸ hy)
    (hcut.trans ht).le hRec hMem
  exact ⟨A, hA, hEmit, hslot.symm.trans hs, hProposal, hPtc, hKeep,
    hReady A hLower.2.2.1 hLower.2.2.2⟩

/-- **The deadline replay inputs from their non-routine parts.** The proposer's tally comes
from the proposal (`proposed_parent_status`), both frames are well formed (lane B's
`deadline_cast_frame_ok`, `deadline_proposer_frame_ok`), and the proposal's binding parent is
its parent in the caster's frame: the proposer's finalized block, of an old slot, is shared,
so the proposal is not the caster's finalized block. -/
theorem deadlineCastInputsSubset_of_parts (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hpos : 0 < B.slot)
    (hparts : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
      q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      B ∈ q.frame.tree ∧
    (∃ A, WalkInput sp q false A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) ∧
      ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
        (∀ X ∈ p.frame.tree, X.slot ≤ k →
          (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree) ∧
        (∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
          (∀ A, WalkInput sp q false A →
            (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
              (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
              A.targetStamp ⟨X.root, .pending⟩) ∧
          ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C) ∧
        (q.frame.F ∈ p.frame.tree →
          ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y) ∧
        (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
        (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
        (∀ X ∈ q.frame.viableHeads, X.slot ≤ k → q.frame.Anc X B → X ∈ p.frame.tree) ∧
        (∀ C ∈ q.frame.tree, C.slot < k → q.frame.Anc C B →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F C) →
          ForkChoice.parentViable p.frame C → ForkChoice.parentViable q.frame C ∨
            q.heads.participants.card < 2 * q.heads.score (Extends q.frame ⟨C.root, .full⟩) true ∨
            q.heads.score (Extends q.frame ⟨C.root, .full⟩) true <
              q.heads.score (Extends q.frame ⟨C.root, .empty⟩) true) ∧
        ScoreViewAgree p.heads q.heads ∧
        ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
          (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
            ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
        B ∈ q.frame.viableHeads ∧
        let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
            (∃ C ∈ q.frame.tree, C.root = l.target.root) →
            Extends q.frame l.target ⟨B.root, .pending⟩) ∧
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
              (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .full⟩ →
            (C.slot = k ∧ directMajority C (AC.splitCount sp A q.frame (k + 1) false C) ∨
              C.slot < k ∧ OlderFullWins q.frame q.heads C) →
            dp ⟨C.root, .full⟩) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
            Extends p.frame ap ⟨C.root, .full⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
          (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
            t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
          (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)) :
    DeadlineCastInputsSubset r i B := by
  intro y j q h hq hh hs ht hy
  obtain ⟨hMem, hReady, hrest⟩ := hparts y j q h hq hh hs ht hy
  obtain ⟨k, hk⟩ : ∃ k, B.slot = k + 1 := ⟨B.slot - 1, by omega⟩
  obtain ⟨L, -, p, hp, hpk, -⟩ := proposed_parent_status r hB.1 hpos
  have hFP := deadline_proposer_frame_ok hk hB hp hpk
  have hFQ := deadline_cast_frame_ok hv hq hh
  obtain ⟨hSub, hExtra, hRootPQ, hViable, hParentV, hParV, hOlder, hView, hResolved, hBV, hImp⟩ :=
    hrest k p hk hp hpk
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hh
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have hCastBound : BoundTree q.frame.tree := by
    have hKeep := (tally_frame_retained r.2 hv y j hj q hq).2
    have hBound := boundTree_erase
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    exact boundTree_iff.mpr fun C hC D hD => boundTree_iff.mp hBound C (hKeep hC) D (hKeep hD)
  obtain ⟨-, hpFrame, -, -, -, -⟩ := proposed_read_walk r hk hB.1 hp hpk
  have hTick : r.2.events[i]? = some (Model.Event.tick (r.2.key B.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))) := by simpa only [hk] using hB.1.1
  obtain ⟨hSlot, -⟩ := Family.lockSlot_proposalRead r hv rfl hTick
  have hFs : p.frame.F.slot ≤ k := by
    have hF := hFP.rooted.1
    rw [hpFrame] at hF ⊢
    obtain ⟨F, hF, hEq⟩ := hF
    rw [← hEq]
    exact (AC.lockSlot_iff.mp hSlot).1 F hF.1
  -- the caster's finalized block is of an old slot, so it is not the proposal
  have hqFs : q.frame.F.slot ≤ k := by
    by_cases hqF : q.frame.F ∈ p.frame.tree
    · rw [hpFrame] at hqF
      obtain ⟨F, hF, hEq⟩ := hqF
      rw [← hEq]
      exact (AC.lockSlot_iff.mp hSlot).1 F hF.1
    · have hFq := hSub _ hFP.rooted.1 hFs fun h => (hqF h).elim
      exact (Goldilocks.Anc.slot_le hFQ.coherent (hFQ.rooted.2 p.frame.F hFq)).1.trans hFs
  have hNotFinal : B ≠ q.frame.F := by intro he; rw [← he, hk] at hqFs; omega
  obtain ⟨R, hR, u, hBind⟩ : ∃ R ∈ q.frame.tree, ∃ u, ChildBinds R B u := by
    rcases Relation.ReflTransGen.cases_tail (hFQ.rooted.2 B hMem) with he | ⟨R, _, hEdge⟩
    · exact (hNotFinal he).elim
    · obtain ⟨hR, _, hPar⟩ := hEdge
      obtain ⟨u, hBind⟩ := boundTree_iff.mp hCastBound B hMem R hR hPar
      exact ⟨R, hR, u, hBind⟩
  exact ⟨hMem, hReady, k, p, hk, hp, hpk, hFP, hFQ, hSub, hExtra, hRootPQ, hViable, hParentV,
    hParV, hOlder, hView, ⟨R, u, hR, hBind⟩, hResolved, hBV, hImp⟩


/-- **A deadline HEAD of an honest proposal's slot targets its PENDING node, and the proposal
is a block the caster holds after the cast**, given the subset-form replay inputs. -/
theorem deadline_cast_target_of_subset (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hin : DeadlineCastInputsSubset r i B)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time) :
    h.target = ⟨B.root, .pending⟩ ∧
      ∃ T ∈ (Reads.atCut r y (j + 1)).node.fg.tree, T.root = B.root ∧ T.slot = B.slot := by
  obtain ⟨hMem, hCast, k, p, hBs, hp, hpk, hFP, hFQ, hSub, hExtra, hRootPQ, hViable, hParentV,
    hParV, hOlder, hView, ⟨R, u, hR, hBind⟩, hResolved, hBV, hImp⟩ := hin y j q h hq hh hs ht hy
  obtain ⟨A', ap, aq, dp, dq, hA', hPd, hQd, -, hRes⟩ :=
    deadline_walk_of_proposer_replay_of_subset hv hB hBs hp hpk hq hh hs ht hMem
      hCast hFP hFQ hSub hExtra hRootPQ hViable hParentV hParV hOlder hView hR hBind hResolved
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := hImp A' ap aq dp dq hA' hPd hQd
  refine ⟨(hRes hBV h2 h3 h4 h5 h6 h7 h8 h9).2, ?_⟩
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  obtain ⟨D, hD, hDB⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hMem
  subst hDB
  exact ⟨D, hD, rfl, rfl⟩

/-- **The proposer's and an honest caster's frames agree on roots** on an excuse-free run: both
are erased honest stores, and honest blocks are determined by their roots
(`honestBlocks_root_inj`). -/
theorem deadline_frames_root_inj (hclean : CleanRun r) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hy : r.2.point.HonestAt y q.time) :
    ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y := by
  have hv := hclean.1
  have hinj := honestBlocks_root_inj hclean
  -- the caster's frame: erased blocks of its store after the cast
  obtain ⟨ev, hevj, -⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  obtain ⟨hqt, hqsub⟩ := tally_frame_retained r.2 hv y j hjl q hq
  have hQ : q.frame.tree ⊆ HonestBlocks r := by
    intro Z hZ
    obtain ⟨Z0, hZ0, rfl⟩ := hqsub hZ
    exact (store_honest_erased hv ⟨hjl, hqt ▸ hy⟩ hZ0).1
  -- the proposer's frame: erased blocks of its store at the proposal's cut
  have hev := hB.1.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hti : evtTime r i = 4 * r.1.ΔAC * (B.slot : Int) := evtTime_of_getElem hev
  have hvh : r.2.point.HonestAt (r.2.key B.proposer) (r.2.cutTime i) :=
    honestAt_of_le ((cutTime_le hv (Nat.le_succ i) hil).trans (by
      change evtTime r i ≤ _
      rw [hti]; change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC; linarith [r.1.ΔAC_pos]))
      hB.2
  obtain ⟨-, hfr, -, -, -, -⟩ := proposed_read_walk r hk hB.1 hp hpk
  have hpf : p.frame = eraseFrame (Reads.atCut r (r.2.key B.proposer) i).node.fg.toFrame := by
    rw [hfr]
    change eraseFrame (proposalRead ep r i (r.2.key B.proposer)
      (slotStart r (k + 1))).node.fg.toFrame = _
    rw [proposalRead_fg_eq_atCut r (r.2.key B.proposer) i k]
  have hP : p.frame.tree ⊆ HonestBlocks r := by
    intro X hX
    rw [hpf] at hX
    obtain ⟨X0, hX0, rfl⟩ := hX
    exact (store_honest_erased hv ⟨hil.le, hvh⟩ hX0.1).1
  exact fun X hX Y hY hr => hinj (hP hX) (hQ hY) hr

end Consensus.EpbsGoldilocks

end
