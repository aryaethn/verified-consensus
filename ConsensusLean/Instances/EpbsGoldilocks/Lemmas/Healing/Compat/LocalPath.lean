module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

/-! # Refined paths in a node's store

`LocalExtends L x y`: refined ancestry in the store tree of the node state `L`. Erasure of payment
evidence keeps refined paths (`extends_of_erase`), so a path of a node's erased frame is a path of
its store; the store only grows, so a path stays one (`LocalExtends.mono`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams}

/-- Refined ancestry grows with the tree. -/
theorem extends_mono {n : Nat} {Φ Ψ : Frame n} (h : Φ.tree ⊆ Ψ.tree) {x y : Node}
    (hx : Extends Φ x y) : Extends Ψ x y := by
  induction hx with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hBr, he⟩ := he
    refine ih.tail ⟨B, h hB, hBr, ?_⟩
    rcases he with he | ⟨hp, C, hC, hCr, hb⟩
    · exact Or.inl he
    · exact Or.inr ⟨hp, C, h hC, hCr, hb⟩

/-- **Erasure keeps refined paths**: it changes only the payment evidence of a header, so a
refined path of an erased frame is a path of any tree holding the frame's blocks. -/
theorem extends_of_erase {n : Nat} {Ψ Φ : Frame n} (h : Ψ.tree ⊆ Φ.tree) {x y : Node}
    (hx : Extends (eraseFrame Ψ) x y) : Extends Φ x y := by
  induction hx with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨_, ⟨X, hX, rfl⟩, hBr, he⟩ := he
    refine ih.tail ⟨X, h hX, hBr, ?_⟩
    rcases he with he | ⟨hp, _, ⟨Y, hY, rfl⟩, hCr, hb⟩
    · exact Or.inl he
    · refine Or.inr ⟨hp, Y, h hY, hCr, ?_⟩
      obtain ⟨h1, h2, h3⟩ := hb
      exact ⟨h1, h2, h3⟩

/-- Refined ancestry in the store tree of a node state. -/
def LocalExtends {p : Model.Public} (L : Family.Local ep p) (x y : Node) : Prop :=
  Extends ⟨L.node.fg.tree, L.node.fg.F, ∅⟩ x y

theorem localExtends_iff {p : Model.Public} {L : Family.Local ep p} {x y : Node} :
    LocalExtends L x y ↔ Extends ⟨L.node.fg.tree, L.node.fg.F, ∅⟩ x y := Iff.rfl

theorem LocalExtends.refl {p : Model.Public} {L : Family.Local ep p} (x : Node) :
    LocalExtends L x x :=
  Relation.ReflTransGen.refl

theorem LocalExtends.of_tree {p : Model.Public} {L : Family.Local ep p} {Φ : Frame p.n}
    (h : Φ.tree ⊆ L.node.fg.tree) {x y : Node} (hx : Extends Φ x y) : LocalExtends L x y :=
  extends_mono (Ψ := ⟨L.node.fg.tree, L.node.fg.F, ∅⟩) h hx

/-- A path of a node's erased frame is a path of its store. -/
theorem LocalExtends.of_erase {p : Model.Public} {L : Family.Local ep p} {x y : Node}
    (hx : Extends (eraseFrame (Goldilocks.Node.frame L.node)) x y) : LocalExtends L x y :=
  extends_of_erase (Ψ := Goldilocks.Node.frame L.node) (Φ := ⟨L.node.fg.tree, L.node.fg.F, ∅⟩)
    (fun _ h => h.1) hx

/-- Two node states with the same store have the same paths. -/
theorem LocalExtends.congr {p : Model.Public} {L U : Family.Local ep p}
    (h : U.node.fg = L.node.fg) {x y : Node} (hx : LocalExtends L x y) : LocalExtends U x y := by
  rw [localExtends_iff] at hx ⊢
  rw [h]; exact hx

theorem LocalExtends.mono {p : Model.Public} {L U : Family.Local ep p}
    (h : L.node.fg.tree ⊆ U.node.fg.tree) {x y : Node} (hx : LocalExtends L x y) :
    LocalExtends U x y :=
  extends_mono h hx

theorem LocalExtends.trans {p : Model.Public} {L : Family.Local ep p} {x y z : Node}
    (h₁ : LocalExtends L x y) (h₂ : LocalExtends L y z) : LocalExtends L x z :=
  Relation.ReflTransGen.trans h₁ h₂

end Consensus.EpbsGoldilocks

end
