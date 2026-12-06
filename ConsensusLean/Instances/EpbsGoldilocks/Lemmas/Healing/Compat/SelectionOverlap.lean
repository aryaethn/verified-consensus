module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead

/-! # Optimistic selections meeting a three-quarter reference set

An optimistic selection counts three quarters of the committee among actual signers. Against a
reference set `A₀` of three quarters of the seats, at least half of the seats count for both; with
fewer than half of the seats bad, a good signer counts for both. When every good reference signer's
support extends `x`, the selection is comparable with `x`; with `x` itself permitted, the
selection is at or above `x` (`select_above`), and a selection exists (`select_exists_above`). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {Φ : Frame sp.n} {t : Time}

open Classical in
/-- **A selection meets a three-quarter reference set in a good signer.** -/
theorem select_meets_reference {joined : Prop} {veto : Node → Prop} {V : Declaration sp.n Node}
    {y : Node} (hy : Confirmation.optimisticSelect sp Φ t joined veto V = some y)
    (seats Bad A₀ : Finset (Fin sp.n)) (hseats : seats.card = sp.committeeSize)
    (hBad : 2 * (seats ∩ Bad).card < seats.card) (hA₀ : A₀ ⊆ seats)
    (hq₀ : 3 * sp.committeeSize ≤ 4 * A₀.card)
    (hAssigned : ∀ a ∈ V.support, a.signer ∈ seats) :
    ∃ a ∈ V.support, a.signer ∈ A₀ ∧ a.signer ∉ Bad ∧ Extends Φ y a.target := by
  have hq := Confirmation.actual_quorum_of_optimisticSelect hy .refl
  let Ay := Confirmation.actual Φ { V with held := V.support } y
  have hAy : Ay ⊆ seats := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact hAssigned a (Finset.mem_filter.mp ha).1
  have hunion := Finset.card_le_card (Finset.union_subset hAy hA₀)
  have hui := Finset.card_union_add_card_inter Ay A₀
  have hgood : ((Ay ∩ A₀) \ (seats ∩ Bad)).Nonempty := by
    rw [← Finset.card_pos]
    have hsd := Finset.le_card_sdiff (seats ∩ Bad) (Ay ∩ A₀)
    change 3 * sp.committeeSize ≤ 4 * Ay.card at hq
    omega
  obtain ⟨k, hk⟩ := hgood
  obtain ⟨hkI, hkB⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨hkA, hk0⟩ := Finset.mem_inter.mp hkI
  obtain ⟨a, ha, rfl, hya, -⟩ := Compat.mem_actual hkA
  refine ⟨a, ha, hk0, fun hb => hkB (Finset.mem_inter.mpr ⟨hAy hkA, hb⟩), hya⟩

/-- **A selection is at or above a permitted node supported by the good reference signers.**
With `x` a permitted three-quarter candidate, and the support of every good reference signer
extending `x`, the selection `y` extends `x`. -/
theorem select_above (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {joined : Prop} {veto : Node → Prop} {V : Declaration sp.n Node} {x y : Node}
    (hy : Confirmation.optimisticSelect sp Φ t joined veto V = some y)
    (hx : Confirmation.Candidate Φ (sp.slot t) x ∧ ¬ veto x ∧
      3 * sp.committeeSize ≤ 4 * (Confirmation.actual Φ { V with held := V.support } x).card)
    (seats Bad A₀ : Finset (Fin sp.n)) (hseats : seats.card = sp.committeeSize)
    (hBad : 2 * (seats ∩ Bad).card < seats.card) (hA₀ : A₀ ⊆ seats)
    (hq₀ : 3 * sp.committeeSize ≤ 4 * A₀.card)
    (hAssigned : ∀ a ∈ V.support, a.signer ∈ seats)
    (hGood : ∀ a ∈ V.support, a.signer ∈ A₀ → a.signer ∉ Bad → Extends Φ x a.target) :
    Extends Φ x y := by
  obtain ⟨a, ha, h0, hb, hya⟩ :=
    select_meets_reference hy seats Bad A₀ hseats hBad hA₀ hq₀ hAssigned
  have hxa := hGood a ha h0 hb
  have hd : Confirmation.deepest Φ (fun z => Confirmation.Candidate Φ (sp.slot t) z ∧ ¬ veto z ∧
      3 * sp.committeeSize ≤ 4 * (Confirmation.actual Φ { V with held := V.support } z).card) =
      some y := by
    unfold Confirmation.optimisticSelect at hy
    dsimp only at hy
    split at hy
    · exact hy
    · cases hy
  exact Confirmation.extends_deepest hTree hRoot hd hx (Compat.comparable_of_common hRoot hxa hya)

/-- **A selection at or above `x` exists** when the gate is open and `x` is a permitted
three-quarter candidate supported by the good reference signers. -/
theorem select_exists_above (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {joined : Prop} {veto : Node → Prop} {V : Declaration sp.n Node} {x : Node}
    (hgate : joined ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ)
    (hx : Confirmation.Candidate Φ (sp.slot t) x ∧ ¬ veto x ∧
      3 * sp.committeeSize ≤ 4 * (Confirmation.actual Φ { V with held := V.support } x).card)
    (seats Bad A₀ : Finset (Fin sp.n)) (hseats : seats.card = sp.committeeSize)
    (hBad : 2 * (seats ∩ Bad).card < seats.card) (hA₀ : A₀ ⊆ seats)
    (hq₀ : 3 * sp.committeeSize ≤ 4 * A₀.card)
    (hAssigned : ∀ a ∈ V.support, a.signer ∈ seats)
    (hGood : ∀ a ∈ V.support, a.signer ∈ A₀ → a.signer ∉ Bad → Extends Φ x a.target) :
    ∃ y, Confirmation.optimisticSelect sp Φ t joined veto V = some y ∧ Extends Φ x y := by
  have hroots : ∀ z, (Confirmation.Candidate Φ (sp.slot t) z ∧ ¬ veto z ∧
      3 * sp.committeeSize ≤ 4 * (Confirmation.actual Φ { V with held := V.support } z).card) →
      ∃ B ∈ Φ.tree, B.root = z.root := by
    rintro z ⟨⟨B, hB, -, hr, -⟩, -⟩
    exact ⟨B, hB, hr⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hx hroots
  have hsel : Confirmation.optimisticSelect sp Φ t joined veto V = some m := by
    unfold Confirmation.optimisticSelect
    rw [ite_eq_left_of_eq_true _ _ (eq_true hgate)]
    exact hm
  exact ⟨m, hsel, select_above hTree hRoot hsel hx seats Bad A₀ hseats hBad hA₀ hq₀ hAssigned
    hGood⟩

/-! ### Locks on a node's line -/

/-- Every stored lock is rooted in the frame and comparable with `x`. -/
def LocksOn (Φ : Frame sp.n) (A : State sp.n) (x : Node) : Prop :=
  ∀ l ∈ A.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) ∧
    (Extends Φ x l.target ∨ Extends Φ l.target x)

theorem locksOn_iff {A : State sp.n} {x : Node} : LocksOn Φ A x ↔
    ∀ l ∈ A.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) ∧
      (Extends Φ x l.target ∨ Extends Φ l.target x) := Iff.rfl

theorem LocksOn.of_locks {A B : State sp.n} {x : Node} (h : LocksOn Φ A x)
    (hl : B.locks = A.locks) : LocksOn Φ B x := fun l hlB => h l (hl ▸ hlB)

/-- The locks survive frame growth. -/
theorem LocksOn.mono {Ψ : Frame sp.n} {A : State sp.n} {x : Node} (h : LocksOn Φ A x)
    (ht : Φ.tree ⊆ Ψ.tree) : LocksOn Ψ A x := by
  intro l hl
  obtain ⟨⟨B, hB, hr⟩, hc⟩ := h l hl
  refine ⟨⟨B, ht hB, hr⟩, ?_⟩
  rcases hc with hc | hc
  · exact Or.inl (extends_mono ht hc)
  · exact Or.inr (extends_mono ht hc)

/-- The source of a refined path is rooted when the path is nontrivial or its end is rooted. -/
theorem rooted_of_extends {a b : Node} (h : Extends Φ a b) (hb : ∃ B ∈ Φ.tree, B.root = b.root) :
    ∃ B ∈ Φ.tree, B.root = a.root := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, hac, -⟩
  · exact hb
  · obtain ⟨B, hB, hr, -⟩ := hac
    exact ⟨B, hB, hr⟩

/-- A permitted node is not vetoed when every lock is on its line. -/
theorem not_veto_of_locksOn (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {A : State sp.n} {x : Node} (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x) (h : LocksOn Φ A x) :
    ¬ veto sp A Φ t x := by
  have hc := anchor_comparable (sp := sp) (A := A) (t := t) hFx fun l hl => by
    obtain ⟨l₀, h₀, -, -, -, -, -, -, hx⟩ := mem_live hl
    exact comparable_of_extends hRoot (h l₀ h₀).2 hx
  intro hv
  rcases hc with hc | hc
  · exact hv.1 hc
  · exact hv.2 hc

/-! ### Support grows with the pool, the receipts and the frame -/

/-- A stamp is finite exactly when some entry matches. -/
theorem stamp_lt_top_iff {α : Type} (entries : List (α × Time)) (p : α → Prop) :
    State.stamp entries p < ⊤ ↔ ∃ e ∈ entries, p e.1 := by
  classical
  unfold State.stamp
  suffices ∀ (u : Goldilocks.AC.ETime),
      entries.foldl (fun u e => if p e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u < ⊤ ↔
        u < ⊤ ∨ ∃ e ∈ entries, p e.1 by
    rw [this ⊤]; simp
  induction entries with
  | nil => intro u; simp
  | cons e es ih =>
    intro u
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [ih]
    split
    · rename_i hp
      have : min u (Goldilocks.AC.ETime.of e.2) < ⊤ :=
        lt_of_le_of_lt (min_le_right _ _) (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
      simp only [this, true_or, hp, true_or, or_true]
    · rename_i hp
      simp only [hp, false_or]

/-- A target's stamp stays finite as the block and envelope receipts grow. -/
theorem targetStamp_lt_top_mono {n : Nat} {A B : State n} {x : Node}
    (hb : ∀ e ∈ A.blocks, e ∈ B.blocks) (he : ∀ e ∈ A.envelopes, e ∈ B.envelopes)
    (h : A.targetStamp x < ⊤) : B.targetStamp x < ⊤ := by
  unfold State.targetStamp at h ⊢
  dsimp only at h ⊢
  split
  · rename_i hf
    simp only [hf, ite_true] at h
    obtain ⟨h1, h2⟩ := max_lt_iff.mp h
    refine max_lt ?_ ?_
    · obtain ⟨e, hm, hp⟩ := (stamp_lt_top_iff _ _).mp h1
      exact (stamp_lt_top_iff _ _).mpr ⟨e, hb e hm, hp⟩
    · obtain ⟨e, hm, D, u, hD, hDr, hbind⟩ := (stamp_lt_top_iff _ _).mp h2
      exact (stamp_lt_top_iff _ _).mpr ⟨e, he e hm, D, u, hb _ hD, hDr, hbind⟩
  · rename_i hf
    simp only [hf, ite_false] at h
    obtain ⟨e, hm, hp⟩ := (stamp_lt_top_iff _ _).mp h
    exact (stamp_lt_top_iff _ _).mpr ⟨e, hb e hm, hp⟩

/-- **The slot's supported ballots grow** with the pool, the receipts and the frame. -/
theorem headView_support_mono {n : Nat} {A B : State n} {Φ Ψ : Frame n} {s : Nat}
    (hh : ∀ e ∈ A.heads, e ∈ B.heads) (hb : ∀ e ∈ A.blocks, e ∈ B.blocks)
    (he : ∀ e ∈ A.envelopes, e ∈ B.envelopes) (ht : Φ.tree ⊆ Ψ.tree) :
    (A.headView Φ s ⊤).support ⊆ (B.headView Ψ s ⊤).support := by
  classical
  intro a ha
  obtain ⟨⟨u, hu, hs⟩, hst⟩ := mem_headView_top_support.mp ha
  refine mem_headView_top_support.mpr ⟨⟨u, hh _ hu, hs⟩, ?_⟩
  unfold State.headStamp at hst ⊢
  split at hst
  · rename_i hc
    obtain ⟨C, hC, hrest⟩ := hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨C, ht hC, hrest⟩)]
    exact targetStamp_lt_top_mono hb he hst
  · exact absurd hst (lt_irrefl _)

/-- **Actual signers grow** with the support and the frame, and pass to an ancestor. -/
theorem actual_mono {n : Nat} {Φ Ψ : Frame n} {V W : Declaration n Node} {x x' : Node}
    (hs : V.support ⊆ W.support) (ht : Φ.tree ⊆ Ψ.tree) (hx : Extends Ψ x' x) :
    Confirmation.actual Φ { V with held := V.support } x ⊆
      Confirmation.actual Ψ { W with held := W.support } x' := by
  classical
  intro k hk
  obtain ⟨b, hb, rfl, hxb, B, hB, hBr⟩ := Compat.mem_actual hk
  exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hs hb,
    hx.trans (extends_mono ht hxb), B, ht hB, hBr⟩, rfl⟩

end Consensus.EpbsGoldilocks.AC

end
