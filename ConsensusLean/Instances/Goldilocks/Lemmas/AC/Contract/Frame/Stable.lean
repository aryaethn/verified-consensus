module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.Order
import Mathlib.Order.Preorder.Finite

public section

/-! # Frame contract: viability and fork-choice ancestry -/

namespace Consensus.Goldilocks.Frame

variable {n : Nat} {FGP ACP : Type} {Φ : Frame n FGP ACP}
  {S : Set (Block n FGP ACP)} {A B : Block n FGP ACP}

/-- Projection notation for the root from which the frame permits a viable walk. -/
abbrev forkRoot (Φ : Frame n FGP ACP) : Block n FGP ACP := Φ.F

theorem finalized_anc_forkRoot (hΦ : FrameOK Φ) (hr : Φ.forkRoot ∈ Φ.tree) :
    Φ.Anc Φ.F Φ.forkRoot := hΦ.rooted.2 _ hr

theorem mem_viableTree_iff : B ∈ Φ.viableTree S ↔
    B ∈ S ∧ Φ.Anc Φ.forkRoot B ∧ ∃ W ∈ S, W ∈ Φ.viableHeads ∧ Φ.Anc B W := Iff.rfl

theorem viableTree_subset : Φ.viableTree S ⊆ S := fun _ h => (mem_viableTree_iff.mp h).1

theorem forkRoot_anc_of_viableTree (hB : B ∈ Φ.viableTree S) : Φ.Anc Φ.forkRoot B :=
  (mem_viableTree_iff.mp hB).2.1

theorem viableTree_witness (hB : B ∈ Φ.viableTree S) :
    ∃ W ∈ S, W ∈ Φ.viableHeads ∧ Φ.Anc B W := (mem_viableTree_iff.mp hB).2.2

theorem ancestorCandidate_iff : Φ.AncestorCandidate B ↔
    Φ.Anc B Φ.forkRoot ∨ B ∈ Φ.viableTree Φ.tree := Iff.rfl

theorem ancestorCandidate_of_anc_finalized (hΦ : FrameOK Φ) (hr : Φ.forkRoot ∈ Φ.tree)
    (hB : Φ.Anc B Φ.F) :
    Φ.AncestorCandidate B := ancestorCandidate_iff.mpr (Or.inl (hB.trans
      (finalized_anc_forkRoot hΦ hr)))

theorem ancestorCandidate_of_anc (hΦ : FrameOK Φ) (hAB : Φ.Anc A B)
    (hB : Φ.AncestorCandidate B) : Φ.AncestorCandidate A := by
  apply ancestorCandidate_iff.mpr
  rcases ancestorCandidate_iff.mp hB with h | h
  · exact Or.inl (hAB.trans h)
  · obtain ⟨hBt, hrB, W, hWt, hW, hBW⟩ := mem_viableTree_iff.mp h
    rcases hAB.total hΦ.coherent hrB with h | h
    · exact Or.inl h
    · have hAt : A ∈ Φ.tree := by
        by_cases he : A = B
        · exact he ▸ hBt
        · exact (Goldilocks.Anc.mem hAB he).1
      exact Or.inr (mem_viableTree_iff.mpr ⟨hAt, h, W, hWt, hW, hAB.trans hBW⟩)

theorem isViableAncestor_iff : Φ.IsViableAncestor B A ↔
    Φ.Anc A B ∧ Φ.AncestorCandidate A ∧
      ∀ X, Φ.Anc X B → Φ.AncestorCandidate X → Φ.Anc X A := Iff.rfl

theorem viableAncestor_spec_of_forkRoot_mem (hΦ : FrameOK Φ) (hr : Φ.forkRoot ∈ Φ.tree)
    (hB : B ∈ Φ.tree) : Φ.IsViableAncestor B (Φ.viableAncestor B) := by
  classical
  have hfin : {X | Φ.Anc X B ∧ Φ.AncestorCandidate X}.Finite := hΦ.finite.subset (by
    rintro X ⟨hXB, -⟩
    by_cases he : X = B
    · exact he ▸ hB
    · exact (Goldilocks.Anc.mem hXB he).1)
  obtain ⟨X, ⟨hXB, hX⟩, hmax⟩ :=
    hfin.exists_maximalFor (fun X : Block n FGP ACP => X.slot) _
      ⟨Φ.F, hΦ.rooted.2 B hB, ancestorCandidate_of_anc_finalized hΦ hr .refl⟩
  have hex : ∃ X, Φ.IsViableAncestor B X := by
    refine ⟨X, isViableAncestor_iff.mpr ⟨hXB, hX, fun Y hYB hY => ?_⟩⟩
    rcases hYB.total hΦ.coherent hXB with h | h
    · exact h
    · by_cases he : X = Y
      · exact he ▸ .refl
      · have hlt := (h.slot_le hΦ.coherent).2 he
        exact absurd (hmax ⟨hYB, hY⟩ hlt.le) (Nat.not_le.mpr hlt)
  unfold viableAncestor
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- A candidate is its own viable ancestor, including if the choice falls back. -/
theorem viableAncestor_self_of_candidate (hΦ : FrameOK Φ) (hB : Φ.AncestorCandidate B) :
    Φ.viableAncestor B = B := by
  classical
  unfold viableAncestor
  split_ifs with h
  · obtain ⟨ha, -, hmax⟩ := isViableAncestor_iff.mp h.choose_spec
    exact Goldilocks.Anc.antisymm hΦ.coherent ha (hmax B .refl hB)
  · rfl

end Consensus.Goldilocks.Frame

namespace Consensus.Goldilocks.AC

variable {n : Nat} {FGP ACP : Type}

/-- An ancestor inside the tree of a block of the tree is in the tree. -/
theorem mem_of_anc {Φ : Frame n FGP ACP} {A B : Block n FGP ACP} (h : Φ.Anc A B)
    (hB : B ∈ Φ.tree) :
    A ∈ Φ.tree := by
  by_cases hAB : A = B
  · exact hAB ▸ hB
  · exact (Anc.mem h hAB).1

end Consensus.Goldilocks.AC

end
