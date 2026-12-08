module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable

public section

/-! # The proposer's walk passes a node whose edges it chooses

The proposer-side counterpart of `walk_through` (`AC/StartPrefix.lean`): the recorded proposer
tally reads the proposer views, its anchor is the anchor after unlocking against them, and the
raw walk head is `headWalk` from that anchor (`proposer_walk_head_eq`); so the head is above every
node above the anchor whose edges the walk chooses (`proposer_walk_through`). The proposer's
domain is unrestricted: a node is in it exactly when it is in the plain walk domain
(third conjunct of `proposer_walk_head_eq`). -/

namespace Consensus.EpbsGoldilocks

variable {sp : Goldilocks.AC.ACParams}

/-- **The recorded proposer walk inputs**: the recorded tally reads the proposer views, its anchor
is the anchor after unlocking against them, its domain is the plain walk domain, and the raw walk
head is `headWalk` from that anchor. -/
theorem proposer_walk_head_eq {p : Tally sp.n} {A : State sp.n} (hA : WalkInput sp p true A)
    {ap : Node} {dp : Node → Prop} (hp : p.walkDomain = some (ap, dp)) :
    p.heads = AC.views sp A p.frame p.time true ∧
    ap = AC.anchor sp (AC.unlock sp A p.frame p.time (AC.views sp A p.frame p.time true)
      (sp.slot p.time - 1)) p.frame p.time ∧
    (∀ x, dp x ↔ AC.domain sp A p.frame p.frame.tree x) ∧
    (AC.walk sp A p.frame p.time true).2.1 = headWalk p.frame ap (sp.slot p.time) p.heads
      (AC.splitCount sp A p.frame (sp.slot p.time) true) p.heads dp A.holds id
      p.frame.tree.ncard (AC.beacon sp p.frame ap) ap.status := by
  classical
  unfold WalkInput at hA
  have hV : AC.views sp A p.frame p.time true = p.heads :=
    congrArg Tally.heads (List.cons.inj hA).1
  have hD : (AC.walk sp A p.frame p.time true).1.tallies.head?.bind Tally.walkDomain =
      some (ap, dp) := by rw [hA]; exact hp
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hD)
  refine ⟨hV.symm, h1.symm, fun x => ?_, ?_⟩
  · subst h2
    simp only [true_or, ite_true, and_true]
    exact ⟨fun h => h.elim id (fun h => h.2.2.2), Or.inl⟩
  · subst h1 h2
    rw [← hV]
    rfl

/-- **The raw proposer walk head is above a node `x` above the recorded anchor**, when the walk
chooses every edge between `ap` and `x` against the recorded views, PTC counts and domain, and,
for a refined `x`, `x`'s status at its beacon `b`. -/
theorem proposer_walk_through {p : Tally sp.n} {A : State sp.n} (hA : WalkInput sp p true A)
    {ap : Node} {dp : Node → Prop} (hp : p.walkDomain = some (ap, dp))
    (hTree : p.frame.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) p.frame.tree)
    {x : Node} {b : Beacon sp.n} (hb : b ∈ p.frame.tree) (hxb : x.root = b.root)
    (hax : Extends p.frame ap x)
    (hStatus : ∀ B C st, B ∈ p.frame.tree → C ∈ p.frame.tree → ChildBinds B C st →
      Extends p.frame ap ⟨B.root, st⟩ → Extends p.frame ⟨C.root, .pending⟩ x →
        chooseStatus p.frame ap (sp.slot p.time) B p.heads
          (AC.splitCount sp A p.frame (sp.slot p.time) true B) dp A.holds id = st)
    (hChild : ∀ B C st, B ∈ p.frame.tree → C ∈ p.frame.tree → ChildBinds B C st →
      Extends p.frame ap ⟨B.root, st⟩ → Extends p.frame ⟨C.root, .pending⟩ x →
      (dp ⟨C.root, .pending⟩ ∧ (B ∉ p.frame.viableHeads ∨ C.slot = sp.slot p.time ∨
        p.heads.participants.card <
          2 * p.heads.score (Extends p.frame ⟨C.root, .pending⟩) true)) ∧
      ∀ D ∈ p.frame.tree, ChildBinds B D st → D ≠ C →
        p.heads.score (Extends p.frame ⟨D.root, .pending⟩) true <
          p.heads.score (Extends p.frame ⟨C.root, .pending⟩) true)
    (hHere : x.status ≠ .pending → chooseStatus p.frame ap (sp.slot p.time) b p.heads
      (AC.splitCount sp A p.frame (sp.slot p.time) true b) dp A.holds id = x.status) :
    Extends p.frame x (AC.walk sp A p.frame p.time true).2.1 := by
  rw [(proposer_walk_head_eq hA hp).2.2.2]
  have har := root_of_extends_left ⟨b, hb, hxb.symm⟩ hax
  obtain ⟨hB, hBr⟩ := AC.beacon_spec (sp := sp) (Φ := p.frame) har
  have hap : (⟨(AC.beacon sp p.frame ap).root, ap.status⟩ : Node) = ap := by
    rw [hBr]
  refine headWalk_through_edges hTree hRoot hb hxb hStatus hChild hHere _ _ _ hB
    (by rw [hap]) (by rw [hap]; exact hax) ?_
  have hsub : {B ∈ p.frame.tree | Extends p.frame ⟨B.root, .pending⟩ ⟨b.root, .pending⟩} ⊆
      p.frame.tree := fun _ h => h.1
  have := Set.ncard_le_ncard hsub hTree
  unfold Confirmation.rank
  simp only [↓reduceIte]
  omega

end Consensus.EpbsGoldilocks

end
