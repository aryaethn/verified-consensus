module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine

/-! # A voter walk's views

The views a voter walk reads at slot `s + 1` are the slot-`s` pool frozen at `ts(s) + 3Δ`,
merged with the declared names of the slot's unique proposals. A pooled ballot stamped before the
freeze whose target block is too is held and resolved there (`views_mem_of_pool`); every held
name counts in the pool, as an entry or as one of an equivocating pair (`views_held_counts`). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {n : Nat}

/-- A merge keeps its base. -/
theorem merge_base {α : Type} (base : Declaration n α) (s : Nat) (ds : List (Declaration n α))
    (va res : Ballot n α → Prop) :
    base.held ⊆ (base.merge s ds va res).held ∧
      base.support ⊆ (base.merge s ds va res).support := by
  classical
  unfold Declaration.merge
  induction ds generalizing base with
  | nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | cons d ds ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih _
    exact ⟨fun x hx => h1 (Finset.mem_union_left _ hx),
      fun x hx => h2 (Finset.mem_union_left _ hx)⟩

/-- A merged held name is a base name or a backed name of the slot. -/
theorem merge_held {α : Type} (base : Declaration n α) (s : Nat) (ds : List (Declaration n α))
    (va res : Ballot n α → Prop) {v : Ballot n α} (hv : v ∈ (base.merge s ds va res).held) :
    v ∈ base.held ∨ (v.slot = s ∧ va v) := by
  classical
  unfold Declaration.merge at hv
  induction ds generalizing base with
  | nil => exact Or.inl hv
  | cons d ds ih =>
    simp only [List.foldl_cons] at hv
    rcases ih _ hv with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_filter.mp h).2
    · exact Or.inr h

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **A pooled ballot stamped before the freeze is held and resolved in the voter views.** -/
theorem views_mem_of_pool {c : HeadVote sp.n} (hs0 : sp.slot t ≠ 0)
    (hs : c.slot = sp.slot t - 1)
    (hVote : ∃ u < Goldilocks.AC.freeze sp (sp.slot t), (c, u) ∈ A.heads)
    (hRoot : ∃ B ∈ Φ.tree, B.root = c.target.root ∧ B.slot ≤ c.slot ∧
      (B.slot = c.slot → c.target.status = .pending))
    (hBlock : ∃ B u, (B, u) ∈ A.blocks ∧ B.root = c.target.root ∧
      u < Goldilocks.AC.freeze sp (sp.slot t))
    (hFull : c.target.status = .full → ∃ P p B u, (P, p) ∈ A.envelopes ∧
      p < Goldilocks.AC.freeze sp (sp.slot t) ∧ (B, u) ∈ A.blocks ∧ B.root = c.target.root ∧
      P.Binds B id) :
    c ∈ (views sp A Φ t false).held ∧ c ∈ (views sp A Φ t false).support := by
  classical
  have hsup := honest_votes_in_early_view (A := A) (Φ := Φ) hs hVote hRoot hBlock hFull
  have hheld : c ∈ (A.headView Φ (sp.slot t - 1)
      (ETime.of (Goldilocks.AC.freeze sp (sp.slot t)))).held := by
    unfold State.headView Pool.read at hsup ⊢
    exact (Finset.mem_filter.mp hsup).1
  unfold views
  simp only [hs0, ↓reduceIte, Bool.false_eq_true]
  exact ⟨(merge_base _ _ _ _ _).1 hheld, (merge_base _ _ _ _ _).2 hsup⟩

/-- **Every held name of the voter views counts in the pool.** -/
theorem views_held_counts {c : HeadVote sp.n} (hc : c ∈ (views sp A Φ t false).held) :
    c.slot = sp.slot t - 1 ∧ A.heads.counts c := by
  classical
  unfold views at hc
  by_cases h0 : sp.slot t = 0
  · simp [h0] at hc
  simp only [h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hc
  rcases merge_held _ _ _ _ _ hc with h | h
  · obtain ⟨u, hu, hsl⟩ := mem_headView_held h
    exact ⟨hsl, Or.inl (List.mem_map.mpr ⟨(c, u), hu, rfl⟩)⟩
  · exact h

end Consensus.EpbsGoldilocks.AC

end
