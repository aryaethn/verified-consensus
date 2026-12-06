module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit

/-! # The Sleepy deadline replay inputs, by family

`SleepyReadInputs.deadlineCast` asks for `DeadlineCastInputsSubset r i B` for a ready, held proposal
`B`. Its non-routine parts (`deadlineCastInputsSubset_of_parts`) are split here into six families,
each quantified over the honest deadline casts of `B`'s slot whose earlier same-slot casts target
`⟨B, PENDING⟩` (and, from the third on, over the proposer's tally): the proposal in the cast frame,
the cast witness, the proposer's old tree in the caster's, viability, score agreement, and the
replay comparisons. Each family has its own Sleepy supplier (`SleepyDeadlineFamily`);
`deadlineCast_of_sleepy` assembles the field by strong induction over the cast events, as
`heads_target_proposal_of_drained`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The proposal is in the deadline cast frame.** -/
def DeadlineCastMem (r : (epbsSystem ep V).Run) (_i : Nat)
    (B : Beacon (Fintype.card V)) : Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    B ∈ q.frame.tree

theorem deadlineCastMem_iff {r : (epbsSystem ep V).Run} {i : Nat}
    {B : Beacon (Fintype.card V)} :
    DeadlineCastMem r i B ↔
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    B ∈ q.frame.tree := Iff.rfl

/-- **The cast witness**: an actual cast input with its cast state, PTC and lock facts, the
emission, the unique proposal of the slot, and FULL-ancestor readiness below `B`. -/
def DeadlineCastWitness (r : (epbsSystem ep V).Run) (_i : Nat)
    (B : Beacon (Fintype.card V)) : Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    let sp := Family.params (Reads.atCut r y j)
    (∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧ CastLocks r y j h A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)

theorem deadlineCastWitness_iff {r : (epbsSystem ep V).Run} {i : Nat}
    {B : Beacon (Fintype.card V)} :
    DeadlineCastWitness r i B ↔
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    let sp := Family.params (Reads.atCut r y j)
    (∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧ CastLocks r y j h A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) := Iff.rfl

/-- **The proposer's old tree in the caster's**: guarded inclusion, the caster's extra old blocks
late and off the slot-`k + 1` line, and root agreement. -/
def DeadlineOldTree (r : (epbsSystem ep V).Run) (i : Nat)
    (B : Beacon (Fintype.card V)) : Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    let sp := Family.params (Reads.atCut r y j)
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
        ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y)

theorem deadlineOldTree_iff {r : (epbsSystem ep V).Run} {i : Nat}
    {B : Beacon (Fintype.card V)} : DeadlineOldTree r i B ↔
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    let sp := Family.params (Reads.atCut r y j)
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
        ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y) := Iff.rfl

/-- **Viability**: the proposer's viable old heads, `B`'s parent viable at the caster, the proposer
walk's tip (or its EMPTY parent split), and `B` a viable head of the cast frame. -/
def DeadlineViable (r : (epbsSystem ep V).Run) (i : Nat)
    (B : Beacon (Fintype.card V)) : Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    let sp := Family.params (Reads.atCut r y j)
    ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
      p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
      (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
      (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
      ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
        (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
          ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
      B ∈ q.frame.viableHeads

theorem deadlineViable_iff {r : (epbsSystem ep V).Run} {i : Nat}
    {B : Beacon (Fintype.card V)} : DeadlineViable r i B ↔
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    let sp := Family.params (Reads.atCut r y j)
    ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
      p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
      (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
      (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
      ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
        (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
          ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
      B ∈ q.frame.viableHeads := Iff.rfl

/-- **Score agreement**: equal participant counts and equal scores of the shared old nodes in the
proposer's and the caster's views. -/
def DeadlineScoreAgree (r : (epbsSystem ep V).Run) (i : Nat)
    (B : Beacon (Fintype.card V)) : Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
      p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
      p.heads.participants.card = q.heads.participants.card ∧
      (∀ Y ∈ p.frame.tree, Y.slot ≤ k →
        (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
          p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
            q.heads.score (Extends q.frame ⟨Y.root, s⟩) true)

theorem deadlineScoreAgree_iff {r : (epbsSystem ep V).Run} {i : Nat}
    {B : Beacon (Fintype.card V)} : DeadlineScoreAgree r i B ↔
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
      p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
      p.heads.participants.card = q.heads.participants.card ∧
      (∀ Y ∈ p.frame.tree, Y.slot ≤ k →
        (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
          p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
            q.heads.score (Extends q.frame ⟨Y.root, s⟩) true) := Iff.rfl

/-- **The replay comparisons**: live locks below `B`, the cast walk's choices along the proposer's
path, and the prefix, rival-domain and PTC comparisons with the proposer. -/
def DeadlineReplayCompare (r : (epbsSystem ep V).Run) (i : Nat)
    (B : Beacon (Fintype.card V)) : Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    let sp := Family.params (Reads.atCut r y j)
    ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
      p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
      let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
      ∀ A ap aq dp dq, WalkInput sp q false A →
        CastState r y j q h A →
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
        p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
        CastLiveBelow (sp := sp) A q ⟨B.root, .pending⟩ ∧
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
          dq ⟨C.root, .full⟩ → C.slot = k →
          directMajority C (AC.splitCount sp A q.frame (k + 1) false C) → dp ⟨C.root, .full⟩) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
          Extends p.frame ap ⟨C.root, .empty⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
          ReadyPayload C P.holds P.sampled id) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
          Extends p.frame ap ⟨C.root, .full⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
        (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
          t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
        (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)

theorem deadlineReplayCompare_iff {r : (epbsSystem ep V).Run} {i : Nat}
    {B : Beacon (Fintype.card V)} : DeadlineReplayCompare r i B ↔
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    let sp := Family.params (Reads.atCut r y j)
    ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
      p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
      let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
      ∀ A ap aq dp dq, WalkInput sp q false A →
        CastState r y j q h A →
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
        p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
        CastLiveBelow (sp := sp) A q ⟨B.root, .pending⟩ ∧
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
          dq ⟨C.root, .full⟩ → C.slot = k →
          directMajority C (AC.splitCount sp A q.frame (k + 1) false C) → dp ⟨C.root, .full⟩) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
          Extends p.frame ap ⟨C.root, .empty⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
          ReadyPayload C P.holds P.sampled id) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
          Extends p.frame ap ⟨C.root, .full⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
        (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
          t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
        (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v) := Iff.rfl

variable {r : (epbsSystem ep V).Run} in
/-- An honest HEAD of `Q`'s slot targets `⟨Q, PENDING⟩` when the deadline casts at its own event
do (as `emitted_target_of_deadline_at`, kept local to avoid its module's imports). -/
private theorem emitted_target_of_deadline_at' (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (has : a.slot = Q.slot)
    (hdl : ∀ (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r (r.2.key a.signer) j → q.emittedHead = some h → h.slot = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) q.time → q.time = slotStart r Q.slot + r.1.ΔAC →
      h.target = ⟨Q.root, .pending⟩) :
    a.target = ⟨Q.root, .pending⟩ := by
  have hearly := earlyCastSlot_of_valid hv
  have hpend := currentSlotPending_of_valid hv
  obtain ⟨q, hq, hqa, hah⟩ := emittedAt_iff.mp hE
  obtain ⟨A, -, hs, hle, -⟩ := walkInput_of_head_cast r hv hq hqa
  have hsQ : (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time = Q.slot :=
    hs.symm.trans has
  have hdead : (Family.params (Reads.atCut r (r.2.key a.signer) j)).ts Q.slot +
      (Family.params (Reads.atCut r (r.2.key a.signer) j)).Δ = slotStart r Q.slot + r.1.ΔAC := by
    rfl
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨T, hT, hTr, hTs⟩ := earlyCastSlot_iff.mp hearly _ j q a hq hqa hlt
    obtain ⟨s, hs1⟩ : ∃ s, Q.slot = s + 1 := ⟨Q.slot - 1, by omega⟩
    have hqt : q.time ≤ slotStart r Q.slot + r.1.ΔAC := by
      rw [hsQ, hdead] at hle
      exact hle
    have hp : r.2.point.HonestAt (r.2.key Q.proposer) q.time :=
      fun hf => hQ.2 (r.2.point.faultyAt_mono hqt hf)
    have hTQ := slot_succ_tree_unique r hv hs1 hQ.1 hq hqa hp T hT (hTs.trans (has.trans hs1))
    have hroot : T.root = Q.root := by
      have h := congrArg (fun X : Beacon (Fintype.card V) => X.root) hTQ
      exact h
    obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
    obtain ⟨T', hT', hT'T⟩ := (tally_frame_retained r.2 hv _ j hjl q hq).2 hT
    have hT'r : T'.root = T.root := by
      have h := congrArg (fun X : Beacon (Fintype.card V) => X.root) hT'T
      exact h
    have hT's : T'.slot = T.slot := by
      have h := congrArg (fun X : Beacon (Fintype.card V) => X.slot) hT'T
      exact h
    have hst := currentSlotPending_iff.mp hpend a j hE T' hT' (hT'r.trans hTr) (hT's.trans hTs)
    have ht : a.target = ⟨a.target.root, a.target.status⟩ := rfl
    rw [ht, hst, ← hTr, hroot]
  · exact hdl q a hq hqa has hah (by rw [heq, hsQ, hdead])

variable (ep V) in
/-- **A Sleepy supplier of a deadline family**: the family holds for every ready, held proposal
of a Sleepy run served through its horizon with anchored frames. -/
def SleepyDeadlineFamily
    (F : (r : (epbsSystem ep V).Run) → Nat → Beacon (Fintype.card V) → Prop) : Prop :=
  ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r →
    ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
    ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
    r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) → F r i B

theorem sleepyDeadlineFamily_iff
    {F : (r : (epbsSystem ep V).Run) → Nat → Beacon (Fintype.card V) → Prop} :
    SleepyDeadlineFamily ep V F ↔
  ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r →
    ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
    ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
    r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) → F r i B := Iff.rfl

/-- **`SleepyReadInputs.deadlineCast` from the six family suppliers.** -/
theorem deadlineCast_of_sleepy
    (mem : SleepyDeadlineFamily ep V DeadlineCastMem)
    (witness : SleepyDeadlineFamily ep V DeadlineCastWitness)
    (oldTree : SleepyDeadlineFamily ep V DeadlineOldTree)
    (viable : SleepyDeadlineFamily ep V DeadlineViable)
    (score : SleepyDeadlineFamily ep V DeadlineScoreAgree)
    (replay : SleepyDeadlineFamily ep V DeadlineReplayCompare) :
    ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      DeadlineCastInputsSubset r i B := by
  intro r hrun hsvc hfr i B hB hready hhold
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hB]
    exact hhold
  have hm := mem r hrun hsvc hfr hB hready hhold
  have hw := witness r hrun hsvc hfr hB hready hhold
  have ho := oldTree r hrun hsvc hfr hB hready hhold
  have hvi := viable r hrun hsvc hfr hB hready hhold
  have hs := score r hrun hsvc hfr hB hready hhold
  have hrp := replay r hrun hsvc hfr hB hready hhold
  have hv := hrun.1.1
  have hpos := Proposed.slot_pos hB
  have parts : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V))
      (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hsl : h.slot = B.slot)
      (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time),
      (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j → a.target = ⟨B.root, .pending⟩) →
      DeadlineCastInputsAt r i B y j q h := by
    intro y j q h hq hh hsl ht hy hc
    refine deadlineCastInputsAt_of_parts hv hHP hpos hq hh hsl ?_
    refine ⟨hm y j q h hq hh hsl ht hy hc, hw y j q h hq hh hsl ht hy hc, ?_⟩
    intro k p hk hp hpk
    obtain ⟨o1, o2, o3⟩ := ho y j q h hq hh hsl ht hy hc k p hk hp hpk
    obtain ⟨v1, v2, v3, v4⟩ := hvi y j q h hq hh hsl ht hy hc k p hk hp hpk
    obtain ⟨s1, s2⟩ := hs y j q h hq hh hsl ht hy hc k p hk hp hpk
    exact ⟨o1, o2, o3, v1, v2, s1, s2, v3, v4, hrp y j q h hq hh hsl ht hy hc k p hk hp hpk⟩
  -- strong induction over cast events: each cast sees the earlier ones target `B`
  have hall : ∀ n, ∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < n →
      a.target = ⟨B.root, .pending⟩ := by
    intro n
    induction n with
    | zero => intro _ _ _ _ h; omega
    | succ n ih =>
      intro a ja hE has hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact ih a ja hE has hlt'
      · exact emitted_target_of_deadline_at' hv hHP hpos hE has
          fun q h hq hh' hs hy ht => (deadline_cast_target_of_at hv hHP hq hh' hs ht
            (parts _ _ q h hq hh' hs ht hy ih)).1
  refine deadlineCastInputsSubset_of_parts hv hHP hpos fun y j q h hq hh hsl ht hy => ?_
  have hc := hall j
  refine ⟨hm y j q h hq hh hsl ht hy hc, hw y j q h hq hh hsl ht hy hc, ?_⟩
  intro k p hk hp hpk
  obtain ⟨o1, o2, o3⟩ := ho y j q h hq hh hsl ht hy hc k p hk hp hpk
  obtain ⟨v1, v2, v3, v4⟩ := hvi y j q h hq hh hsl ht hy hc k p hk hp hpk
  obtain ⟨s1, s2⟩ := hs y j q h hq hh hsl ht hy hc k p hk hp hpk
  exact ⟨o1, o2, o3, v1, v2, s1, s2, v3, v4, hrp y j q h hq hh hsl ht hy hc k p hk hp hpk⟩

end Consensus.EpbsGoldilocks

end
