module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally

/-! # Raw ancestry for healed proposals

The outcome is measured in raw beacons. A refined status step contributes no
raw edge; a binding child contributes exactly one, independent of its binding. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks (Anc)

variable {n : Nat}

/-- Project a refined walk to raw ancestry, using raw representatives from the same frame. -/
theorem anc_of_erased_extends {Φ : Frame n} (hroot : Set.InjOn Goldilocks.Block.root Φ.tree)
    {B C : Beacon n} {a b : Node} (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (ha : B.root = a.root) (hb : C.root = b.root)
    (h : Extends (eraseFrame Φ) a b) : Φ.Anc B C := by
  revert C
  induction h with
  | refl =>
    intro C hC hc
    cases hroot hB hC (ha.trans hc.symm)
    exact .refl
  | @tail x y _ hed ih =>
    intro C hC hc
    obtain ⟨D', ⟨D, hD, rfl⟩, hd, he | he⟩ := hed
    · have hDC := hroot hD hC (he.2.1.symm.trans hc.symm)
      subst C
      exact ih hD hd
    · obtain ⟨_, E', ⟨E, hE, rfl⟩, he, hbind⟩ := he
      have hEC := hroot hE hC (he.trans hc.symm)
      subst C
      exact (ih hD hd).tail ⟨hD, hE, hbind.1⟩

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- A released proposal has the slot clock at the event's post-cut. -/
theorem proposed_evtTime {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : evtTime r i = slotStart r B.slot := by
  simp only [evtTime, Model.Run.cutTime, h.1]
  rfl

/-- Proposal duties never release an item at slot zero. -/
theorem proposed_slot_pos {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : 0 < B.slot := by
  obtain ⟨htick, o, ho, item, hm, ha, _⟩ := h
  exact (released_proposer_item_tick ⟨i, Or.inl htick, ho⟩ hm ha).1

/-- The unique new proposer tally identifies the parent edge of the signed child.
The raw representative need not be the erased head returned by the walk. -/
theorem proposed_parent_of_walk {i : Nat} {C P : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (q : Tally (Fintype.card V))
    (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hk : q.kind = .proposer)
    (hhead : ∀ L : Family.Local ep (Model.pubOf r.1),
      let w := AC.walk (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (slotStart r C.slot) true
      w.1.tallies = q :: (eraseState L.node.ac).tallies → P.root = w.2.2.head.root) :
    C.parent = some P.root := by
  obtain ⟨L, _, q', _, hw, _, huniq, hp, _⟩ := proposed_walk hC (proposed_slot_pos hC)
  have hq' := huniq q hq hk
  subst q'
  exact hp.trans (congrArg some (hhead L hw).symm)

/-- A transfer through an erased proposal walk proves ancestry of the raw signed
child, without having to decide whether it binds the FULL or EMPTY status. -/
theorem anc_proposal_of_erased_extends {Φ : Frame (Fintype.card V)}
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hsub : Φ.tree ⊆ HonestBlocks r)
    {B P C : Beacon (Fintype.card V)} {a b : Node} (hB : B ∈ Φ.tree) (hP : P ∈ Φ.tree)
    (ha : B.root = a.root) (hb : P.root = b.root) (h : Extends (eraseFrame Φ) a b)
    (hC : C ∈ HonestBlocks r) (hedge : C.parent = some P.root) : Anc (HonestBlocks r) B C :=
  ((anc_of_erased_extends hroot hB hP ha hb h).mono hsub).tail ⟨hsub hP, hC, hedge⟩

end Consensus.EpbsGoldilocks

end
