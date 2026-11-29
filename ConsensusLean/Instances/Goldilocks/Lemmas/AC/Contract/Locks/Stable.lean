module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Frame.Stable
public import ConsensusLean.Instances.Goldilocks.Spec.AC.ForkChoice
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.Order
import Mathlib.Order.Preorder.Finite

public section

/-! # Locks contract: anchor, head and unlocking geometry -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type} {Φ : Frm sp.n FGP}

open Classical in
theorem deepest_mem {n : Nat} {FGP : Type} {Φ : Frm n FGP} {S : Set (Blk n FGP)}
    {D : Blk n FGP} (h : deepest Φ S = some D) : IsDeepest Φ S D := by
  unfold deepest at h
  split_ifs at h with hS
  cases h
  exact hS.choose_spec

/-- In a well-formed frame, depth strictly increases along strict ancestry. -/
theorem depth_lt_of_anc {n : Nat} {FGP : Type} {Φ : Frm n FGP} (hΦ : FrameOK Φ)
    {A B : Blk n FGP} (h : Φ.Anc A B) (hne : A ≠ B) (hB : B ∈ Φ.tree) :
    depth Φ A < depth Φ B := by
  refine Set.ncard_lt_ncard ⟨fun X hX => hX.trans h, fun hsub => hne ?_⟩
    (hΦ.finite.subset fun X hX => mem_of_anc hX hB)
  exact Anc.antisymm hΦ.coherent h (hsub (Relation.ReflTransGen.refl : Φ.Anc B B))

/-- A nonempty set of blocks of a well-formed frame's tree has a deepest block. -/
theorem exists_deepest {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {S : Set (Blk sp.n FGP)}
    (hS : S ⊆ Φ.tree) (hne : S.Nonempty) : ∃ D, deepest Φ S = some D := by
  have hfin : S.Finite := hΦ.finite.subset hS
  obtain ⟨D, hD, hmax⟩ := hfin.exists_maximalFor (depth Φ) S hne
  obtain ⟨D', ⟨hD'S, hD'd⟩, hmin⟩ :=
    (hfin.subset (Set.sep_subset S fun C => depth Φ C = depth Φ D)).exists_minimalFor
      Block.root _ ⟨D, hD, rfl⟩
  have h : ∃ D, IsDeepest Φ S D := by
    refine ⟨D', hD'S, fun C hC hne => ?_⟩
    rcases lt_or_ge (depth Φ C) (depth Φ D') with h | h
    · exact Or.inl h
    have hCd : depth Φ C = depth Φ D' := le_antisymm (hD'd ▸ hmax hC (hD'd ▸ h)) h
    refine Or.inr ⟨hCd, lt_of_le_of_ne ?_ fun hr => hne (hΦ.coherent.1 (hS hC) (hS hD'S) hr.symm)⟩
    exact le_of_not_gt fun hlt => (hmin ⟨hC, hCd.trans hD'd⟩ hlt.le).not_gt hlt
  unfold deepest
  split_ifs
  exact ⟨_, rfl⟩

private theorem deepest_eq_of_isDeepest {S : Set (Blk sp.n FGP)} {B : Blk sp.n FGP}
    (hB : IsDeepest Φ S B) : deepest Φ S = some B := by
  classical
  unfold deepest
  have he : ∃ D, IsDeepest Φ S D := ⟨B, hB⟩
  rw [dite_eq_left he]
  congr 1
  by_contra hn
  have hd := he.choose_spec
  rcases hd.2 B hB.1 (Ne.symm hn) with h | ⟨h, hr⟩ <;>
    rcases hB.2 he.choose hd.1 hn with h' | ⟨h', hr'⟩ <;> omega

/-- The walk only descends: it ends at a descendant (inside `S ⊇ tree`) of its start. -/
theorem anc_ghost {FGP : Type} {sp : ACParams} {S tree : Set (Blk sp.n FGP)} (hT : tree ⊆ S)
    {score : Blk sp.n FGP → Nat} {eligible : Blk sp.n FGP → Prop} (fuel : Nat)
    {a : Blk sp.n FGP} (ha : a ∈ S) :
    Anc S a (ghost sp tree score eligible fuel a) := by
  induction fuel generalizing a with
  | zero => exact Relation.ReflTransGen.refl
  | succ f ih =>
    rw [ghost]
    split
    · rename_i h
      have hc := h.choose_spec.1
      exact Relation.ReflTransGen.head ⟨ha, hT hc.1, hc.2.1⟩ (ih (hT hc.1))
    · exact Relation.ReflTransGen.refl

theorem getAnchor_eq_highest (A : ACState sp.n) (t : Time) :
    getAnchor sp A Φ t = match highestLiveLock sp A.locks Φ t with
      | some H => if depth Φ Φ.forkRoot < depth Φ H then H else Φ.forkRoot
      | none => Φ.forkRoot := by
  unfold getAnchor Frame.forkRoot
  cases highestLiveLock sp A.locks Φ t <;> rfl

theorem getAnchor_mem_union (A : ACState sp.n) (t : Time) :
    getAnchor sp A Φ t ∈ liveLockBlocks sp A.locks Φ t ∪ {Φ.forkRoot} := by
  rw [getAnchor_eq_highest]
  cases hh : highestLiveLock sp A.locks Φ t with
  | none => exact Or.inr rfl
  | some H =>
    dsimp only
    split_ifs
    · exact Or.inl (deepest_mem hh).1
    · exact Or.inr rfl

theorem getAnchor_mem (hr : Φ.forkRoot ∈ Φ.tree) (A : ACState sp.n) (t : Time) :
    getAnchor sp A Φ t ∈ Φ.tree := by
  rcases getAnchor_mem_union (Φ := Φ) A t with h | h
  · exact h.1
  · exact (Set.mem_singleton_iff.mp h) ▸ hr

theorem finalized_anc_getAnchor (hΦ : FrameOK Φ) (hr : Φ.forkRoot ∈ Φ.tree)
    (A : ACState sp.n) (t : Time) : Φ.Anc Φ.F (getAnchor sp A Φ t) :=
  hΦ.rooted.2 _ (getAnchor_mem hr A t)

theorem viableAncestor_candidate_of_forkRoot_mem {B : Blk sp.n FGP} (hΦ : FrameOK Φ)
    (hr : Φ.forkRoot ∈ Φ.tree) (hB : B ∈ Φ.tree) :
    Φ.AncestorCandidate (Φ.viableAncestor B) := (Frame.isViableAncestor_iff.mp
      (Frame.viableAncestor_spec_of_forkRoot_mem hΦ hr hB)).2.1

theorem liveLockBlock_ancestorCandidate_of_forkRoot_mem (hΦ : FrameOK Φ)
    (hr : Φ.forkRoot ∈ Φ.tree) {L : Set Lock} {t : Time}
    {B : Blk sp.n FGP} (hB : B ∈ liveLockBlocks sp L Φ t) : Φ.AncestorCandidate B := by
  obtain ⟨hBt, _, ⟨_, _, B₀, hB₀, _, _, rfl⟩, hroot⟩ := hB
  have ha := (Frame.isViableAncestor_iff.mp
    (Frame.viableAncestor_spec_of_forkRoot_mem hΦ hr hB₀)).1
  obtain rfl : B = Φ.viableAncestor B₀ :=
    hΦ.coherent.1 hBt (mem_of_anc ha hB₀) hroot.symm
  exact viableAncestor_candidate_of_forkRoot_mem hΦ hr hB₀

theorem forkRoot_anc_getAnchor (hΦ : FrameOK Φ) (hr : Φ.forkRoot ∈ Φ.tree)
    (A : ACState sp.n) (t : Time) : Φ.Anc Φ.forkRoot (getAnchor sp A Φ t) := by
  rw [getAnchor_eq_highest]
  cases hh : highestLiveLock sp A.locks Φ t with
  | none => exact .refl
  | some H =>
    dsimp only
    split_ifs with hlt
    · have hH := (deepest_mem hh).1
      rcases Frame.ancestorCandidate_iff.mp
        (liveLockBlock_ancestorCandidate_of_forkRoot_mem hΦ hr hH) with h | h
      · have hne : H ≠ Φ.forkRoot := fun he => (Nat.ne_of_lt hlt) (congrArg (depth Φ) he.symm)
        exact False.elim ((Nat.not_lt_of_ge (depth_lt_of_anc hΦ h hne hr).le) hlt)
      · exact Frame.forkRoot_anc_of_viableTree h
    · exact .refl

/-- The anchor is the deepest live lock block or the fork-choice root. -/
theorem getAnchor_eq_deepest_union_of_forkRoot_mem (hΦ : FrameOK Φ) (hr : Φ.forkRoot ∈ Φ.tree)
    (A : ACState sp.n) (t : Time) : getAnchor sp A Φ t =
      (deepest Φ (liveLockBlocks sp A.locks Φ t ∪ {Φ.forkRoot})).getD Φ.forkRoot := by
  classical
  rw [getAnchor_eq_highest]
  cases hh : highestLiveLock sp A.locks Φ t with
  | none =>
    have hempty : liveLockBlocks sp A.locks Φ t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨D, hd⟩ := exists_deepest hΦ (fun _ h => h.1) ⟨B, hB⟩
      rw [show deepest Φ (liveLockBlocks sp A.locks Φ t) = none from hh] at hd
      cases hd
    rw [deepest_eq_of_isDeepest (Φ := Φ)
      (S := liveLockBlocks sp A.locks Φ t ∪ {Φ.forkRoot})
      (B := Φ.forkRoot) ⟨Or.inr rfl, by simp [hempty]⟩]
    rfl
  | some H =>
    have hH := deepest_mem hh
    dsimp only
    split_ifs with hlt
    · have hd : IsDeepest Φ (liveLockBlocks sp A.locks Φ t ∪ {Φ.forkRoot}) H := by
        refine ⟨Or.inl hH.1, ?_⟩
        rintro B (hB | hB) hn
        · exact hH.2 B hB hn
        · obtain rfl := Set.mem_singleton_iff.mp hB
          exact Or.inl hlt
      rw [deepest_eq_of_isDeepest hd]; rfl
    · have hd : IsDeepest Φ (liveLockBlocks sp A.locks Φ t ∪ {Φ.forkRoot}) Φ.forkRoot := by
        refine ⟨Or.inr rfl, ?_⟩
        rintro B (hB | hB) hn
        · have hdep : depth Φ B ≤ depth Φ H := by
            by_cases he : B = H
            · exact he ▸ le_rfl
            · rcases hH.2 B hB he with h | ⟨h, -⟩ <;> omega
          rcases Frame.ancestorCandidate_iff.mp
            (liveLockBlock_ancestorCandidate_of_forkRoot_mem hΦ hr hB) with h | h
          · exact Or.inl (depth_lt_of_anc hΦ h hn hr)
          · have := depth_lt_of_anc hΦ (Frame.forkRoot_anc_of_viableTree h) hn.symm hB.1
            omega
        · exact False.elim (hn (Set.mem_singleton_iff.mp hB))
      rw [deepest_eq_of_isDeepest hd]; rfl

theorem getHead_eq_ghost (A : ACState sp.n) (t : Time) (T : Set (Blk sp.n FGP))
    (V : View sp.n) (s : Int) :
    getHead sp A Φ t T V s = ghost sp T (headScore sp Φ V s) (headEligible sp Φ t V s)
      Φ.tree.ncard (getAnchor sp A Φ t) := by rfl

theorem getAnchor_anc_getHead (hr : Φ.forkRoot ∈ Φ.tree) {T : Set (Blk sp.n FGP)}
    (hT : T ⊆ Φ.tree) (A : ACState sp.n) (t : Time) (V : View sp.n) (s : Int) :
    Φ.Anc (getAnchor sp A Φ t) (getHead sp A Φ t T V s) := by
  rw [getHead_eq_ghost]
  exact anc_ghost hT _ (getAnchor_mem hr A t)

theorem getHead_mem_of_forkRoot_mem (hr : Φ.forkRoot ∈ Φ.tree) {T : Set (Blk sp.n FGP)}
    (hT : T ⊆ Φ.tree) (A : ACState sp.n) (t : Time) (V : View sp.n) (s : Int) :
    getHead sp A Φ t T V s ∈ Φ.tree := by
  by_cases he : getAnchor sp A Φ t = getHead sp A Φ t T V s
  · exact he ▸ getAnchor_mem hr A t
  · exact (Anc.mem (getAnchor_anc_getHead hr hT A t V s) he).2

theorem anc_viableAncestor_of_ancestorCandidate_of_forkRoot_mem (hΦ : FrameOK Φ)
    (hr : Φ.forkRoot ∈ Φ.tree) {B₀ B : Blk sp.n FGP} (hc : Φ.AncestorCandidate B₀)
    (hB : B ∈ Φ.tree) (h : Φ.Anc B₀ B) : Φ.Anc B₀ (Φ.viableAncestor B) :=
  (Frame.isViableAncestor_iff.mp (Frame.viableAncestor_spec_of_forkRoot_mem hΦ hr hB)).2.2 B₀ h hc

/-- `unlock` returns a live lock, optionally moved to its target for the queried slot. -/
theorem mem_unlock_iff {L : Set Lock} {t : Time} {s : Int} {V : View sp.n} {l' : Lock} :
    l' ∈ unlock sp L Φ t s V ↔
      ∃ l ∈ liveLocks sp L Φ t, ∃ B ∈ Φ.tree, B.root = l.block ∧
        l' = if (l.slot : Int) < s then
          { l with block := (unlockTarget sp Φ V s B).root } else l := Iff.rfl

end Consensus.Goldilocks.AC

end
