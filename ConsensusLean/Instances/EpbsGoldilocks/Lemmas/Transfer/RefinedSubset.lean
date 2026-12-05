module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # The deadline replay with a larger caster tree

`deadline_walk_of_proposer_replay_of_ready` assumes the caster's and the proposer's frames agree
on every block of slot at most `k`. A healthy run does not give that: honest nodes accept
old-slot blocks (`Spec/Family.lean`, only future-slot items are ignored), so a faulty validator
can show the caster alone a late block of an old slot. Here the proposer's old tree is only
included in the caster's. Every extra old block of the caster has a PENDING stamp at or after
the freeze of the cast's slot on the cast's walk input, and no descendant of the cast's slot in
the caster's frame, so the restricted walk set of the voter's walk (`AC.walk`) excludes it and
it is never eligible. Viable-head agreement is required only on the shared old blocks. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

/-- **The deadline replay, the proposer's old tree included in the caster's**: as
`deadline_walk_of_proposer_replay_of_ready`, with tree equality replaced by inclusion and the
freeze condition on the caster's extra old blocks. -/
theorem deadline_walk_of_proposer_replay_of_subset {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hQs : Q.slot = k + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hMem : Q ∈ q.frame.tree)
    (hCast : let sp := Family.params (Reads.atCut r y j)
      ∃ A, WalkInput sp q false A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = Q.slot ∧ AC.uniqueProposal sp A q.frame Q.slot Q ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hFrameP : Goldilocks.FrameOK p.frame) (hFrameQ : Goldilocks.FrameOK q.frame)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.tree)
    (hExtra : ∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
      (∀ A, WalkInput (Family.params (Reads.atCut r y j)) q false A →
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1))
          ≤ A.targetStamp ⟨X.root, .pending⟩) ∧
      ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hView : ScoreViewAgree p.heads q.heads)
    {R : Beacon (Fintype.card V)} {u : Status} (hR : R ∈ q.frame.tree) (hBind : ChildBinds R Q u)
    (hResolved : (AC.walk (Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending) :
    DeadlineReplay (sp := Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) k p q Q h (Reads.atCut r y (j + 1)).node.ac := by
  sorry

end Consensus.EpbsGoldilocks

end
