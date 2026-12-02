module
public import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
public import ConsensusLean.Instances.Goldilocks.Spec.AC.ForkChoice
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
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

theorem getAnchor_mem_union (A : ACState sp.n) (t : Time) :
    getAnchor sp A Φ t ∈ liveLockBlocks sp A.locks Φ t ∪ {Φ.F} := by
  unfold getAnchor
  cases hh : highestLiveLock sp A.locks Φ t with
  | none => exact Or.inr rfl
  | some H => exact Or.inl (deepest_mem hh).1

theorem getAnchor_mem (hr : Φ.F ∈ Φ.tree) (A : ACState sp.n) (t : Time) :
    getAnchor sp A Φ t ∈ Φ.tree := by
  rcases getAnchor_mem_union (Φ := Φ) A t with h | h
  · exact h.1
  · exact (Set.mem_singleton_iff.mp h) ▸ hr

theorem finalized_anc_getAnchor (hΦ : FrameOK Φ)
    (A : ACState sp.n) (t : Time) : Φ.Anc Φ.F (getAnchor sp A Φ t) :=
  hΦ.rooted.2 _ (getAnchor_mem hΦ.rooted.1 A t)

theorem liveLockBlock_ancestorCandidate (hΦ : FrameOK Φ)
    {L : Set Lock} {t : Time}
    {B : Blk sp.n FGP} (hB : B ∈ liveLockBlocks sp L Φ t) : Φ.AncestorCandidate B := by
  obtain ⟨hBt, _, ⟨_, _, B₀, hB₀, _, _, rfl⟩, hroot⟩ := hB
  have ha := (Frame.isViableAncestor_iff.mp
    (viableAncestor_spec hΦ hB₀)).1
  obtain rfl : B = Φ.viableAncestor B₀ :=
    hΦ.coherent.1 hBt (mem_of_anc ha hB₀) hroot.symm
  exact (Frame.isViableAncestor_iff.mp (viableAncestor_spec hΦ hB₀)).2.1

/-- In a nonempty full viable tree, every in-frame ancestor of a viable block is viable. -/
theorem viable_of_anc (hΦ : FrameOK Φ) {B X : Blk sp.n FGP}
    (hX : X ∈ Φ.tree) (ha : Φ.Anc X B) (hB : B ∈ Φ.viableTree Φ.tree) :
    X ∈ Φ.viableTree Φ.tree := by
  obtain ⟨W, hW, hv, hBW⟩ := hB.2.2
  exact ⟨hX, hΦ.rooted.2 X hX, W, hW, hv, ha.trans hBW⟩

/-- When the full viable tree is nonempty, its finalized tip is viable. -/
theorem finalized_viable (hΦ : FrameOK Φ) (hne : (Φ.viableTree Φ.tree).Nonempty) :
    Φ.F ∈ Φ.viableTree Φ.tree := by
  obtain ⟨B, hB⟩ := hne
  exact viable_of_anc hΦ hΦ.rooted.1 (hΦ.rooted.2 B hB.1) hB

/-- A projected lock endpoint in the frame is viable whenever the full viable tree is nonempty.
Root uniqueness in `FrameOK` identifies the endpoint; root equality alone outside the frame
would not suffice. -/
theorem liveLockBlock_viable (hΦ : FrameOK Φ)
    (hne : (Φ.viableTree Φ.tree).Nonempty) {L : Set Lock} {t : Time}
    {B : Blk sp.n FGP} (hB : B ∈ liveLockBlocks sp L Φ t) :
    B ∈ Φ.viableTree Φ.tree := by
  rcases liveLockBlock_ancestorCandidate hΦ hB with h | h
  · exact viable_of_anc hΦ hB.1 h (finalized_viable hΦ hne)
  · exact h

/-- The actual anchor is viable when the full viable tree is nonempty. This does not hold
for an arbitrary in-frame block used as an anchor. -/
theorem getAnchor_viable (hΦ : FrameOK Φ) (hne : (Φ.viableTree Φ.tree).Nonempty)
    (A : ACState sp.n) (t : Time) : getAnchor sp A Φ t ∈ Φ.viableTree Φ.tree := by
  rcases getAnchor_mem_union (Φ := Φ) A t with h | h
  · exact liveLockBlock_viable hΦ hne h
  · exact (Set.mem_singleton_iff.mp h) ▸ finalized_viable hΦ hne

/-- The anchor is the deepest live lock block or finalised root, on a well-formed frame. -/
theorem getAnchor_eq_deepest_union (hΦ : FrameOK Φ)
    (A : ACState sp.n) (t : Time) : getAnchor sp A Φ t =
      (deepest Φ (liveLockBlocks sp A.locks Φ t ∪ {Φ.F})).getD Φ.F := by
  classical
  unfold getAnchor
  cases hh : highestLiveLock sp A.locks Φ t with
  | none =>
    have hempty : liveLockBlocks sp A.locks Φ t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨D, hd⟩ := exists_deepest hΦ (fun _ h => h.1) ⟨B, hB⟩
      rw [show deepest Φ (liveLockBlocks sp A.locks Φ t) = none from hh] at hd
      cases hd
    rw [deepest_eq_of_isDeepest (Φ := Φ)
      (S := liveLockBlocks sp A.locks Φ t ∪ {Φ.F})
      (B := Φ.F) ⟨Or.inr rfl, by simp [hempty]⟩]
    rfl
  | some H =>
    have hH := deepest_mem hh
    have hd : IsDeepest Φ (liveLockBlocks sp A.locks Φ t ∪ {Φ.F}) H := by
      refine ⟨Or.inl hH.1, ?_⟩
      rintro B (hB | hB) hn
      · exact hH.2 B hB hn
      · obtain rfl := Set.mem_singleton_iff.mp hB
        exact Or.inl (depth_lt_of_anc hΦ (hΦ.rooted.2 _ hH.1.1) hn hH.1.1)
    rw [deepest_eq_of_isDeepest hd]

theorem getHead_eq_ghost (A : ACState sp.n) (t : Time) (T : Set (Blk sp.n FGP))
    (V : View sp.n) (s : Int) :
    getHead sp A Φ t T V s = ghost sp T (headScore sp Φ V s) (headEligible sp Φ t V s)
      Φ.tree.ncard (getAnchor sp A Φ t) := by rfl

theorem getHead_mem_of_finalized_mem (hr : Φ.F ∈ Φ.tree) {T : Set (Blk sp.n FGP)}
    (hT : T ⊆ Φ.tree) (A : ACState sp.n) (t : Time) (V : View sp.n) (s : Int) :
    getHead sp A Φ t T V s ∈ Φ.tree := by
  by_cases he : getAnchor sp A Φ t = getHead sp A Φ t T V s
  · exact he ▸ getAnchor_mem hr A t
  · have ha : Φ.Anc (getAnchor sp A Φ t) (getHead sp A Φ t T V s) := by
      rw [getHead_eq_ghost]
      exact anc_ghost hT _ (getAnchor_mem hr A t)
    exact (Anc.mem ha he).2

theorem anc_viableAncestor_of_ancestorCandidate (hΦ : FrameOK Φ)
    {B₀ B : Blk sp.n FGP} (hc : Φ.AncestorCandidate B₀)
    (hB : B ∈ Φ.tree) (h : Φ.Anc B₀ B) : Φ.Anc B₀ (Φ.viableAncestor B) :=
  (Frame.isViableAncestor_iff.mp (viableAncestor_spec hΦ hB)).2.2 B₀ h hc

theorem getAnchor_mem_liveLockBlocks_union_finalized {sp : ACParams} {FGP : Type}
    {Φ : Frm sp.n FGP} (A : ACState sp.n) (t : Time) :
    getAnchor sp A Φ t ∈ liveLockBlocks sp A.locks Φ t ∪ {Φ.F} :=
  getAnchor_mem_union A t

/-- A live lock block is viable or at or below `F`. -/
theorem liveLockBlock_candidate {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {L : Set Lock} {t : Time}
    {B : Blk sp.n FGP} (hB : B ∈ liveLockBlocks sp L Φ t) :
    B ∈ Φ.viableTree Φ.tree ∨ Φ.Anc B Φ.F :=
  (Frame.ancestorCandidate_iff.mp (liveLockBlock_ancestorCandidate hΦ hB)).symm

/-- `unlock` returns a live lock, optionally moved to its target for the queried slot. -/
theorem mem_unlock_iff {L : Set Lock} {t : Time} {s : Int} {V : View sp.n} {l' : Lock} :
    l' ∈ unlock sp L Φ t s V ↔
      ∃ l ∈ liveLocks sp L Φ t, ∃ B ∈ Φ.tree, B.root = l.block ∧
        l' = if (l.slot : Int) < s then
          { l with block := (unlockTarget sp Φ V s B).root } else l := Iff.rfl

end Consensus.Goldilocks.AC

end
