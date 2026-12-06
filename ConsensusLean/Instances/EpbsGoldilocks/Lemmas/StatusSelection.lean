module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Confirmation
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Optimistic

/-! # Transfer through the old status split

As in the beacon cover argument, a carried signature can count as a wildcard on both
sides; only a non-equivocating signer can give the winning side a strict edge. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

private theorem node_eq {a b : Node} (hr : a.root = b.root) (hs : a.status = b.status) :
    a = b := by
  cases a; cases b; congr

private theorem refinedEdge_unique_parent {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) :
    Relator.RightUnique (Function.swap (RefinedEdge Φ)) := by
  intro x a b ha hb
  obtain ⟨A, hA, hAr, ha | ha⟩ := ha
  · obtain ⟨B, hB, hBr, hb | hb⟩ := hb
    · exact node_eq (hAr.symm.trans (ha.2.1.symm.trans (hb.2.1.trans hBr)))
        (ha.1.trans hb.1.symm)
    · exact (ha.2.2 hb.1).elim
  · obtain ⟨B, hB, hBr, hb | hb⟩ := hb
    · exact (hb.2.2 ha.1).elim
    · obtain ⟨_, X, hX, hXr, hAX⟩ := ha
      obtain ⟨_, Y, hY, hYr, hBY⟩ := hb
      have hXY := hRoot hX hY (hXr.trans hYr.symm)
      subst Y
      have hAB : A.root = B.root := Option.some.inj (hAX.1.symm.trans hBY.1)
      obtain rfl := hRoot hA hB hAB
      refine node_eq (hAr.symm.trans hBr) ?_
      cases hsa : a.status <;> cases hsb : b.status <;>
        simp_all [ChildBinds]

/-- Compatibility of two optimistic origins in a common refined frame. `sameTarget`
is the trace obligation: a non-faulty signer in this batch cannot have two targets. -/
theorem optimistic_origins_compatible {Φ : Frame n} (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree)
    {a b : Node} {V W : Declaration n Node} {C F : Set (Fin n)} {N : Nat}
    (hN : C.ncard = N)
    (hV : (Confirmation.actual Φ V a : Set (Fin n)) ⊆ C)
    (hW : (Confirmation.actual Φ W b : Set (Fin n)) ⊆ C)
    (hqV : 3 * N ≤ 4 * (Confirmation.actual Φ V a).card)
    (hqW : 3 * N ≤ 4 * (Confirmation.actual Φ W b).card)
    (hf : 2 * (C ∩ F).ncard < C.ncard)
    (sameTarget : ∀ v ∈ V.held, ∀ w ∈ W.held, v.signer = w.signer → v.signer ∉ F →
      v.target = w.target) : Extends Φ a b ∨ Extends Φ b a := by
  classical
  refine ProtocolBlocks.AC.optimistic_origins_compatible (below := Extends Φ)
    (fun ha hb => ?_) hN hV hW (by simpa) (by simpa) hf ?_
  · have h := (Relation.reflTransGen_swap.mpr ha).total_of_right_unique
      (refinedEdge_unique_parent hRoot) (Relation.reflTransGen_swap.mpr hb)
    exact h.elim (fun h => Or.inr (Relation.reflTransGen_swap.mp h))
      (fun h => Or.inl (Relation.reflTransGen_swap.mp h))
  · rintro k ⟨hv, hw⟩ hk
    obtain ⟨v, hv', hvk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    obtain ⟨w, hw', hwk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    obtain ⟨hv, hva, -⟩ := Finset.mem_filter.mp hv'
    obtain ⟨hw, hwb, -⟩ := Finset.mem_filter.mp hw'
    exact ⟨v.target, hva, (sameTarget v hv w hw (hvk.trans hwk.symm) (hvk ▸ hk)).symm ▸ hwb⟩

private theorem slot_le_of_extends {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a b : Node} (h : Extends Φ a b)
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

private theorem rank_lt_of_edge {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a b : Node} (hab : RefinedEdge Φ a b) :
    Confirmation.rank Φ a < Confirmation.rank Φ b := by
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
      · suffices (⟨B.root, .pending⟩ : Node) = b from this ▸ Relation.ReflTransGen.refl
        exact node_eq hBb hb.symm
      · intro h
        obtain ⟨D, hD, hDa, hBD⟩ := slot_le_of_extends hRoot h.2 hB rfl
        obtain rfl := hRoot hD hA (hDa.trans hAa.symm)
        exact (not_lt_of_ge hBD) hAB.2.1
    have hlt := Set.ncard_lt_ncard hStrict hFin
    simp only [hb, ite_true]
    split <;> omega

private theorem rank_lt_of_extends {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a b : Node} (h : Extends Φ a b)
    (hne : a ≠ b) : Confirmation.rank Φ a < Confirmation.rank Φ b := by
  induction h with
  | refl => contradiction
  | @tail x _ _ he ih =>
    have hstep := rank_lt_of_edge hTree hRoot he
    by_cases h : a = x
    · rwa [h]
    · exact (ih h).trans hstep

open Classical in
private theorem score_of_cover (V : Declaration n Node) (p q : Node → Prop)
    (S K : Finset (Fin n)) (hSK : S ⊆ K) (hVK : V.participants ⊆ K)
    (hCarry : ∀ i ∈ S, ∃ v ∈ V.held, v.signer = i ∧ v ∈ V.support ∧ p v.target)
    (hExclusive : ∀ x, p x → ¬ q x)
    (hMargin : K.card + (S.filter fun i => 1 < (V.held.filter fun v => v.signer = i).card).card <
      2 * S.card) :
    V.participants.card < 2 * V.score p true ∧ V.score q true < V.score p true := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  let own (i : Fin n) := V.held.filter fun v => v.signer = i
  let equiv := S.filter fun i => 1 < (own i).card
  have hLower : S.card ≤ V.score p true := by
    unfold Declaration.score
    apply Finset.card_le_card
    intro i hi
    obtain ⟨v, hv, hSign, hSup, hp⟩ := hCarry i hi
    rw [@Finset.mem_filter _ _ _ _ _]
    refine ⟨Finset.mem_image.mpr ⟨v, hv, hSign⟩, ?_⟩
    change (if 1 < (own i).card then true = true
      else ∃ w ∈ own i, w ∈ V.support ∧ p w.target)
    split
    · rfl
    · exact ⟨v, Finset.mem_filter.mpr ⟨hv, hSign⟩, hSup, hp⟩
  have hUpper : V.score q true ≤ ((K \ S) ∪ equiv).card := by
    unfold Declaration.score
    apply Finset.card_le_card
    intro i hi
    rw [@Finset.mem_filter _ _ _ _ _] at hi
    obtain ⟨hiV, hq⟩ := hi
    change (if 1 < (own i).card then true = true
      else ∃ w ∈ own i, w ∈ V.support ∧ q w.target) at hq
    by_cases hiS : i ∈ S
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiS, by_contra fun h => ?_⟩)
      simp only [ite_eq_right h] at hq
      obtain ⟨w, hw, -, hqw⟩ := hq
      obtain ⟨v, hv, hSign, -, hpv⟩ := hCarry i hiS
      have hEq := Finset.card_le_one.mp (Nat.le_of_not_gt h) v
        (Finset.mem_filter.mpr ⟨hv, hSign⟩) w hw
      exact hExclusive w.target (hEq ▸ hpv) hqw
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hVK hiV, hiS⟩)
  have hV := Finset.card_le_card hVK
  have hUnion := hUpper.trans (Finset.card_union_le _ _)
  have hDiff := Finset.card_sdiff_add_card_eq_card hSK
  have hMargin' : K.card + equiv.card < 2 * S.card := hMargin
  omega

open Classical in
/-- At a fresh older split, a carried cover elects its in-domain status in the selected
batch. `hExclusive` is the frame geometry:
one target cannot extend both siblings. An equivocation inside the cover is charged to both
scores; outside the cover it has already been charged to the opponent. -/
theorem selectsFull_of_carried_cover (Φ : Frame n) (B : Beacon n) (V : Declaration n Node)
    (viable : Node → Prop) (full : Bool) (S K : Finset (Fin n))
    (hSK : S ⊆ K) (hVK : V.participants ⊆ K)
    (hCarry : ∀ i ∈ S, ∃ v ∈ V.held, v.signer = i ∧ v ∈ V.support ∧
      Extends Φ ⟨B.root, if full then .full else .empty⟩ v.target)
    (hExclusive : ∀ x, Extends Φ ⟨B.root, .full⟩ x → ¬ Extends Φ ⟨B.root, .empty⟩ x)
    (hViable : viable ⟨B.root, if full then .full else .empty⟩)
    (hMargin : K.card + (S.filter fun i => 1 < (V.held.filter fun v => v.signer = i).card).card <
      2 * S.card) :
    ForkChoice.olderStatus Φ V B viable = (if full then .full else .empty) := by
  cases full with
  | true =>
    have h := score_of_cover V _ _ S K hSK hVK hCarry hExclusive hMargin
    simp only [↓reduceIte] at hViable h
    simp [ForkChoice.olderStatus, hViable, h.1, Nat.le_of_lt h.2]
  | false =>
    have h := score_of_cover V _ _ S K hSK hVK hCarry (fun x he hf => hExclusive x hf he) hMargin
    simp only [Bool.false_eq_true, ite_false] at hViable h
    simp [ForkChoice.olderStatus, hViable, Nat.not_le_of_lt h.2]

/-- The stock optimistic count pays the cover margin when equivocal signers are strictly
below half the assigned committee. At equality the arithmetic permits a score tie, which
does not guarantee transfer of EMPTY. -/
theorem optimistic_cover_margin (S K E : Finset (Fin n)) (hOpt : 3 * K.card ≤ 4 * S.card)
    (hFault : 2 * E.card < K.card) : K.card + E.card < 2 * S.card := by
  omega

private theorem filter_eq_of_mem_iff {α : Type} {p q : α → Prop} {s : Finset α}
    (dp : DecidablePred p) (dq : DecidablePred q) (h : ∀ a ∈ s, p a ↔ q a) :
    @Finset.filter α p dp s = @Finset.filter α q dq s := Finset.filter_congr h

end Consensus.EpbsGoldilocks

end
