module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The deadline cast of a held proposal's slot

A deadline HEAD of a proposal's slot targets the proposal's PENDING node when the deadline
replay of lane B applies (`deadline_walk_of_proposer_replay_of_ready`, with
`cast_full_line_ready_of_accepted_of_ready`). Its inputs are collected in
`DeadlineCastInputs`, each in its owner's form: the proposal in the cast frame, FULL-ancestor
readiness on the cast input, the proposer's tally with the shared frame geometry and score view,
the proposer walk's parent tip, and the replay's prefix, rival-domain and PTC comparisons. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The inputs of the deadline replay for a proposal `B` proposed at event `i`**, at every
honest deadline cast of `B`'s slot. -/
def DeadlineCastInputs (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V)) :
    Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    let sp := Family.params (Reads.atCut r y j)
    B ∈ q.frame.tree ∧
    (let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) ∧
    ∃ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 ∧
      p ∈ Reads.talliesAt r (r.2.key B.proposer) i ∧ p.kind = .proposer ∧
      Goldilocks.FrameOK p.frame ∧ Goldilocks.FrameOK q.frame ∧
      {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k} ∧
      (∀ X ∈ q.frame.tree, X.slot ≤ k →
        (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads)) ∧
      ScoreViewAgree p.heads q.heads ∧
      (∃ (R : Beacon (Fintype.card V)) (u : Status), R ∈ q.frame.tree ∧ ChildBinds R B u ∧
        (AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1 = ⟨R.root, u⟩) ∧
      let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
      ∀ A ap aq dp dq, WalkInput sp q false A →
        p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
        (∃ W ∈ q.frame.viableHeads, W ∈ q.frame.tree ∧ q.frame.Anc B W ∧
          (A.targetStamp ⟨W.root, .pending⟩ < Goldilocks.AC.ETime.of
            (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
            ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc W C)) ∧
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
          Extends q.frame ap ⟨C.root, .empty⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .full⟩ → dp ⟨C.root, .full⟩) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
          Extends q.frame ap ⟨C.root, .full⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
        (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
          t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
        (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)

variable {r : (epbsSystem ep V).Run}

/-- **A deadline HEAD of an honest proposal's slot targets its PENDING node, and the proposal
is a block the caster holds after the cast**, given the replay inputs. -/
theorem deadline_cast_target (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hin : DeadlineCastInputs r i B)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time) :
    h.target = ⟨B.root, .pending⟩ ∧
      ∃ T ∈ (Reads.atCut r y (j + 1)).node.fg.tree, T.root = B.root ∧ T.slot = B.slot := by
  obtain ⟨hMem, hReady, k, p, hBs, hp, hpk, hFP, hFQ, hTree, hViable, hView,
    ⟨R, u, hR, hBind, hTip⟩, hImp⟩ := hin y j q h hq hh hs ht hy
  obtain ⟨A, hA, hEmit, hSlot, hUnique, -, hRd⟩ :=
    cast_full_line_ready_of_accepted_of_ready hv hB hq hh hs ht hy hMem hReady
  obtain ⟨A', ap, aq, dp, dq, hA', hPd, hQd, hRes⟩ :=
    deadline_walk_of_proposer_replay_of_ready hv hB hBs hp hpk hq hh hs ht hMem
      ⟨A, hA, hEmit, hSlot, hUnique, hRd⟩ hFP hFQ hTree hViable hView hR hBind hTip
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hImp A' ap aq dp dq hA' hPd hQd
  refine ⟨(hRes h1 h2 h3 h4 h5 h6 h7 h8 h9).2, ?_⟩
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  obtain ⟨D, hD, hDB⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hMem
  subst hDB
  exact ⟨D, hD, rfl, rfl⟩

end Consensus.EpbsGoldilocks

end
