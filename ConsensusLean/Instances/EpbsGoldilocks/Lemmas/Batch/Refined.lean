module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Confirmation
import Mathlib.Data.Finset.Max

/-! # Order facts of the refined tree: roots, slots, rank and linear ancestry -/

public section

namespace Consensus.EpbsGoldilocks

theorem root_of_extends {n : Nat} {Φ : Frame n} {a b : Node}
    (ha : ∃ B ∈ Φ.tree, B.root = a.root) (h : Extends Φ a b) :
    ∃ B ∈ Φ.tree, B.root = b.root := by
  induction h with
  | refl => exact ha
  | tail _ he _ =>
    obtain ⟨B, hB, _, h | ⟨_, C, hC, hr, _⟩⟩ := he
    · exact ⟨B, hB, h.2.1.symm⟩
    · exact ⟨C, hC, hr⟩

theorem slot_le_of_extends {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a b : Node} (h : Extends Φ a b)
    {A : Beacon n} (hA : A ∈ Φ.tree) (ha : A.root = a.root) :
    ∃ B ∈ Φ.tree, B.root = b.root ∧ A.slot ≤ B.slot := by
  induction h with
  | refl => exact ⟨A, hA, ha, le_rfl⟩
  | @tail x y _ he ih =>
    obtain ⟨B, hB, hBx, hAB⟩ := ih
    obtain ⟨C, hC, hCx, he | he⟩ := he
    · obtain rfl := hRoot hC hB (hCx.trans hBx.symm)
      exact ⟨C, hC, he.2.1.symm, hAB⟩
    · obtain ⟨_, D, hD, hDy, hCD⟩ := he
      obtain rfl := hRoot hC hB (hCx.trans hBx.symm)
      exact ⟨D, hD, hDy, hAB.trans hCD.2.1.le⟩

theorem rank_lt_of_extends {n : Nat} {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a b : Node}
    (h : Extends Φ a b) (hne : a ≠ b) : Confirmation.rank Φ a < Confirmation.rank Φ b := by
  have edge {a b} (hab : RefinedEdge Φ a b) : Confirmation.rank Φ a < Confirmation.rank Φ b := by
    let ancestors (x : Node) := {B ∈ Φ.tree | Extends Φ ⟨B.root, .pending⟩ x}
    have hFin : (ancestors b).Finite := hTree.subset Set.inter_subset_left
    have hsub : ancestors a ⊆ ancestors b := fun _ h => ⟨h.1, h.2.tail hab⟩
    change 2 * (ancestors a).ncard + _ < 2 * (ancestors b).ncard + _
    obtain ⟨A, hA, hAa, he | he⟩ := hab
    · have h := Set.ncard_le_ncard hsub hFin
      simp only [he.1, he.2.2, ite_true, ite_false]
      omega
    · obtain ⟨hb, B, hB, hBb, hAB⟩ := he
      have hStrict : ancestors a ⊂ ancestors b := by
        refine Set.ssubset_iff_exists.mpr ⟨hsub, B, ⟨hB, ?_⟩, ?_⟩
        · have e := (Node.mk.injEq ..).mpr ⟨hBb, hb.symm⟩
          rw [e]
        · intro h
          obtain ⟨D, hD, hDa, hBD⟩ := slot_le_of_extends hRoot h.2 hB rfl
          obtain rfl := hRoot hD hA (hDa.trans hAa.symm)
          exact (not_lt_of_ge hBD) hAB.2.1
      have hlt := Set.ncard_lt_ncard hStrict hFin
      simp only [hb, ite_true]
      split <;> omega
  induction h with
  | refl => contradiction
  | @tail x _ _ he ih =>
    have hstep := edge he
    by_cases h : a = x
    · rwa [h]
    · exact (ih h).trans hstep

theorem extends_total {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {a b tip : Node} (ha : Extends Φ a tip) (hb : Extends Φ b tip) :
    Extends Φ a b ∨ Extends Φ b a := by
  have unique : Relator.RightUnique (Function.swap (RefinedEdge Φ)) := by
    intro x a b ha hb
    obtain ⟨A, hA, hAr, ha | ha⟩ := ha
    · obtain ⟨B, _, hBr, hb | hb⟩ := hb
      · exact (Node.mk.injEq ..).mpr ⟨hAr.symm.trans (ha.2.1.symm.trans (hb.2.1.trans hBr)),
          ha.1.trans hb.1.symm⟩
      · exact (ha.2.2 hb.1).elim
    · obtain ⟨B, hB, hBr, hb | hb⟩ := hb
      · exact (hb.2.2 ha.1).elim
      · obtain ⟨_, X, hX, hXr, hAX⟩ := ha
        obtain ⟨_, Y, hY, hYr, hBY⟩ := hb
        obtain rfl := hRoot hX hY (hXr.trans hYr.symm)
        obtain rfl := hRoot hA hB (Option.some.inj (hAX.1.symm.trans hBY.1))
        have hs : a.status = b.status := by
          cases hsa : a.status <;> cases hsb : b.status <;> simp_all [ChildBinds]
        cases a; cases b
        exact (Node.mk.injEq ..).mpr ⟨hAr.symm.trans hBr, hs⟩
  have h := (Relation.reflTransGen_swap.mpr ha).total_of_right_unique unique
    (Relation.reflTransGen_swap.mpr hb)
  exact h.elim (fun h => Or.inr (Relation.reflTransGen_swap.mp h))
    (fun h => Or.inl (Relation.reflTransGen_swap.mp h))


/-- **Refined ancestry moves to a later frame.** The later tree holds the start, shares roots
with the earlier tree only on equal blocks, and contains every earlier child of its blocks. -/
theorem extends_transport {n : Nat} {Φ Ψ : Frame n}
    (hSame : ∀ B ∈ Φ.tree, ∀ C ∈ Ψ.tree, B.root = C.root → B = C)
    (hClosed : ∀ B ∈ Ψ.tree, ∀ C ∈ Φ.tree, C.parent = some B.root → C ∈ Ψ.tree)
    {x y : Node} (hx : ∃ X ∈ Ψ.tree, X.root = x.root) (h : Extends Φ x y) :
    Extends Ψ x y ∧ ∃ Y ∈ Ψ.tree, Y.root = y.root := by
  induction h with
  | refl => exact ⟨.refl, hx⟩
  | tail _ he ih =>
    obtain ⟨ih, A, hA, hAr⟩ := ih
    obtain ⟨B, hB, hBr, he⟩ := he
    obtain rfl := hSame B hB A hA (hBr.trans hAr.symm)
    rcases he with he | ⟨hp, C, hC, hCr, hbind⟩
    · exact ⟨ih.tail ⟨B, hA, hBr, Or.inl he⟩, B, hA, he.2.1.symm⟩
    · have hC' := hClosed B hA C hC hbind.1
      exact ⟨ih.tail ⟨B, hA, hBr, Or.inr ⟨hp, C, hC', hCr, hbind⟩⟩, C, hC', hCr⟩

theorem split_extends {n : Nat} {Φ : Frame n} {B : Beacon n} (hB : B ∈ Φ.tree)
    (initial selected : Status) (hSelected : initial ≠ .pending → selected = initial) :
    Extends Φ ⟨B.root, initial⟩ ⟨B.root, selected⟩ := by
  by_cases h : selected = initial
  · rw [h]
  have hi : initial = .pending := by by_contra hn; exact h (hSelected hn)
  exact .single ⟨B, hB, rfl, Or.inl ⟨hi, rfl, hi ▸ h⟩⟩

theorem headWalk_extends {n : Nat} {Φ : Frame n} (a : Node) (s : Nat)
    (H V : Declaration n Node) (P : (Beacon n → PtcCount n)) (dom : Node → Prop)
    (held : Envelope n → Prop) (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree) :
    Extends Φ ⟨B.root, i⟩ (headWalk Φ a s H P V dom held id fuel B i) := by
  classical
  induction fuel generalizing B i with
  | zero =>
    rw [headWalk]
    exact split_extends hB _ _ (fun h => ite_eq_right h)
  | succ k ih =>
    let status := if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i
    have hs : Extends Φ ⟨B.root, i⟩ ⟨B.root, status⟩ :=
      split_extends hB _ _ (fun h => ite_eq_right h)
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let eligible (C : Beacon n) := C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
      ChildBinds B C status ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C)
    rw [headWalk]
    change Extends Φ ⟨B.root, i⟩
      (if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ a s H P V dom held id k h.choose .pending else ⟨B.root, status⟩)
    split
    · rename_i h
      have hC := h.choose_spec.1
      exact (hs.tail ⟨B, hB, rfl, Or.inr ⟨rfl, h.choose, hC.1, rfl, hC.2.2.1⟩⟩).trans
        (ih _ _ hC.1)
    · exact hs

/-- The lower end of a refined path to a rooted node is rooted. -/
theorem root_of_extends_left {n : Nat} {Φ : Frame n} {a b : Node}
    (hb : ∃ B ∈ Φ.tree, B.root = b.root) (h : Extends Φ a b) :
    ∃ B ∈ Φ.tree, B.root = a.root := by
  rcases h.cases_head with h | ⟨c, hc, -⟩
  · exact h ▸ hb
  · obtain ⟨B, hB, hr, -⟩ := hc
    exact ⟨B, hB, hr⟩

/-- **Refined ancestry moves to a frame holding the path.** Every block on the path from `x` to
`y` is in the other frame. -/
theorem extends_transport_between {n : Nat} {Φ Ψ : Frame n} {x y : Node}
    (hBetween : ∀ Z ∈ Φ.tree, ∀ i, Extends Φ x ⟨Z.root, i⟩ → Extends Φ ⟨Z.root, i⟩ y → Z ∈ Ψ.tree)
    (h : Extends Φ x y) : Extends Ψ x y := by
  suffices ∀ z, Extends Φ x z → Extends Φ z y → Extends Ψ x z from this y h .refl
  intro z hxz hzy
  induction hxz with
  | refl => exact .refl
  | @tail w z hxw he ih =>
    have hwy : Extends Φ w y := Relation.ReflTransGen.head he hzy
    refine (ih hwy).tail ?_
    obtain ⟨A, hA, hAr, he⟩ := he
    have hA' : A ∈ Ψ.tree := hBetween A hA w.status (by rw [hAr]; exact hxw)
      (by rw [hAr]; exact hwy)
    rcases he with he | ⟨hp, C, hC, hCr, hbind⟩
    · exact ⟨A, hA', hAr, Or.inl he⟩
    · have hC' : C ∈ Ψ.tree := hBetween C hC z.status
        (by rw [hCr]; exact hxw.tail ⟨A, hA, hAr, Or.inr ⟨hp, C, hC, hCr, hbind⟩⟩)
        (by rw [hCr]; exact hzy)
      exact ⟨A, hA', hAr, Or.inr ⟨hp, C, hC', hCr, hbind⟩⟩

namespace Confirmation

variable {n : Nat} {Φ : Frame n}

theorem deepest_spec {p : Node → Prop} {x : Node} (h : deepest Φ p = some x) :
    p x ∧ ∀ y, p y → rank Φ y ≤ rank Φ x := by
  classical
  simp only [deepest] at h
  split at h
  · rename_i hex
    cases h
    refine ⟨hex.choose_spec.1, fun y hy => ?_⟩
    rcases hex.choose_spec.2 y hy with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  · contradiction

/-- A node comparable with the deepest node of a property that it has lies below it. -/
theorem extends_deepest (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {p : Node → Prop} {x m : Node}
    (h : deepest Φ p = some m) (hx : p x) (hc : Extends Φ x m ∨ Extends Φ m x) :
    Extends Φ x m := by
  rcases hc with hc | hc
  · exact hc
  by_cases eq : m = x
  · rw [eq]
  · exact ((rank_lt_of_extends hTree hRoot hc eq).not_ge ((deepest_spec h).2 x hx)).elim

private def statusKey (x : Node) : Nat := if x.status = .empty then 0 else 1

/-- A property satisfied by some node, and only by nodes with a root in a finite frame,
has a deepest node. -/
theorem deepest_exists (hTree : Φ.tree.Finite) {p : Node → Prop} {x : Node} (hx : p x)
    (hp : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root) : ∃ m, deepest Φ p = some m := by
  classical
  let ns := ((hTree.toFinset.image (fun B => B.root)).product
    ({.pending, .empty, .full} : Finset Status)).image (fun q => Node.mk q.1 q.2)
  let S := ns.filter p
  have mem {y} : y ∈ S ↔ p y := by
    refine ⟨fun hy => (Finset.mem_filter.mp hy).2, fun hy => ?_⟩
    obtain ⟨B, hB, hr⟩ := hp y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(y.root, y.status), ?_, ?_⟩, hy⟩
    swap
    · cases y; rfl
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨B, by simpa using hB, hr⟩,
      by cases y.status <;> simp⟩
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image S (rank Φ) ⟨x, mem.mpr hx⟩
  let T := S.filter fun y => rank Φ y = rank Φ m₀
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image T (fun y => 2 * y.root + statusKey y)
    ⟨m₀, Finset.mem_filter.mpr ⟨hm₀, rfl⟩⟩
  obtain ⟨hmS, hmr⟩ := Finset.mem_filter.mp hm
  have hExists : ∃ z, p z ∧ ∀ y, p y → rank Φ y < rank Φ z ∨
      (rank Φ y = rank Φ z ∧ (z.root < y.root ∨
        (z.root = y.root ∧ (z.status = y.status ∨ z.status = .empty)))) := by
    refine ⟨m, mem.mp hmS, fun y hy => ?_⟩
    have hle := hmax y (mem.mpr hy)
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl (hmr ▸ hlt)
    refine Or.inr ⟨heq.trans hmr.symm, ?_⟩
    have hk := hmin y (Finset.mem_filter.mpr ⟨mem.mpr hy, heq⟩)
    have hkm : statusKey m ≤ 1 := by unfold statusKey; split <;> omega
    have hky : statusKey y ≤ 1 := by unfold statusKey; split <;> omega
    rcases Nat.lt_or_ge m.root y.root with h | h
    · exact Or.inl h
    have hr : m.root = y.root := by omega
    refine Or.inr ⟨hr, ?_⟩
    by_cases hme : m.status = .empty
    · exact Or.inr hme
    have hye : y.status ≠ .empty := by
      intro hye
      simp only [statusKey, hme, hye, ite_true, ite_false] at hk
      omega
    left
    have hrk : rank Φ y = rank Φ m := heq.trans hmr.symm
    simp only [rank] at hrk
    cases hm' : m.status <;> cases hy' : y.status <;> simp_all <;> omega
  exact ⟨hExists.choose, by simp only [deepest, dite_eq_left_of_eq_true (eq_true hExists)]⟩

/-- A property that holds at `b` and only below `b` has deepest node `b`. -/
theorem deepest_eq_of_top (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {p : Node → Prop} {b : Node}
    (hb : p b) (hbelow : ∀ y, p y → Extends Φ y b)
    (hp : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root) : deepest Φ p = some b := by
  obtain ⟨m, hm⟩ := deepest_exists hTree hb hp
  have hmb := hbelow m (deepest_spec hm).1
  have hbm := extends_deepest hTree hRoot hm hb (Or.inr hmb)
  rw [hm]
  by_contra hne
  exact (rank_lt_of_extends hTree hRoot hmb (fun h => hne (congrArg some h))).not_ge
    ((deepest_spec hm).2 b hb)

end Confirmation

end Consensus.EpbsGoldilocks

end
