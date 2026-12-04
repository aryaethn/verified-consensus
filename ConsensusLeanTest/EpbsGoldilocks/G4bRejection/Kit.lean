module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

@[expose] public section

/-! # Kit for the G4(b) lock-veto regressions

Frame-level facts used by `G4bRejection.Beacon` and `G4bRejection.Full`: the deepest node of a
predicate with a greatest element (`deepest_eq_top`), root closure of refined ancestry
(`root_of_extends`, `root_of_extended`), the wildcard score of an equivocating signer
(`score_pair`), and the head walk at a childless beacon (`headWalk_leaf`). -/

namespace Consensus.EpbsGoldilocks.Test.G4bRejection

variable {n : Nat}

theorem node_eq {a b : Node} (hr : a.root = b.root) (hs : a.status = b.status) : a = b := by
  cases a; cases b; congr

/-! ## The deepest node -/

theorem slot_le_of_extends {Φ : Frame n}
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

theorem rank_lt_of_edge {Φ : Frame n} (hTree : Φ.tree.Finite)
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

theorem rank_lt_of_extends {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a b : Node} (h : Extends Φ a b)
    (hne : a ≠ b) : Confirmation.rank Φ a < Confirmation.rank Φ b := by
  induction h with
  | refl => contradiction
  | @tail x _ _ he ih =>
    have hstep := rank_lt_of_edge hTree hRoot he
    by_cases h : a = x
    · rwa [h]
    · exact (ih h).trans hstep

/-- A predicate whose members all lie below one of them selects that member. -/
theorem deepest_eq_top {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {p : Node → Prop} {x : Node} (hx : p x)
    (hall : ∀ y, p y → Extends Φ y x) : Confirmation.deepest Φ p = some x := by
  classical
  have below (y : Node) (hy : p y) : Confirmation.rank Φ y < Confirmation.rank Φ x ∨
      (Confirmation.rank Φ y = Confirmation.rank Φ x ∧ (x.root < y.root ∨
        (x.root = y.root ∧ (x.status = y.status ∨ x.status = .empty)))) := by
    by_cases h : y = x
    · subst h; exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    · exact Or.inl (rank_lt_of_extends hTree hRoot (hall y hy) h)
  have hex : ∃ x, p x ∧ ∀ y, p y → Confirmation.rank Φ y < Confirmation.rank Φ x ∨
      (Confirmation.rank Φ y = Confirmation.rank Φ x ∧ (x.root < y.root ∨
        (x.root = y.root ∧ (x.status = y.status ∨ x.status = .empty)))) := ⟨x, hx, below⟩
  unfold Confirmation.deepest
  rw [dite_eq_left hex]
  obtain ⟨hc, hmax⟩ := hex.choose_spec
  by_contra hne
  have hne : hex.choose ≠ x := fun h => hne (congrArg some h)
  have hlt := rank_lt_of_extends hTree hRoot (hall _ hc) hne
  rcases hmax x hx with h | ⟨h, -⟩ <;> omega

/-- The deepest node of a singleton predicate. -/
theorem deepest_eq_single {Φ : Frame n} {p : Node → Prop} {x : Node} (hx : p x)
    (hall : ∀ y, p y → y = x) : Confirmation.deepest Φ p = some x := by
  classical
  have hex : ∃ x, p x ∧ ∀ y, p y → Confirmation.rank Φ y < Confirmation.rank Φ x ∨
      (Confirmation.rank Φ y = Confirmation.rank Φ x ∧ (x.root < y.root ∨
        (x.root = y.root ∧ (x.status = y.status ∨ x.status = .empty)))) :=
    ⟨x, hx, fun y hy => by rw [hall y hy]; exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩⟩
  unfold Confirmation.deepest
  rw [dite_eq_left hex, hall _ hex.choose_spec.1]

theorem deepest_spec {Φ : Frame n} {p : Node → Prop} {x : Node}
    (h : Confirmation.deepest Φ p = some x) : p x := by
  classical
  unfold Confirmation.deepest at h
  split_ifs at h with hx
  cases h
  exact hx.choose_spec.1

/-! ## Root closure of refined ancestry -/

/-- Ancestors stay in a root set closed under tree parents. -/
theorem root_of_extends {Φ : Frame n} {R : Set Nat}
    (hR : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root ∈ R → C.parent = some B.root → B.root ∈ R)
    {x y : Node} (h : Extends Φ x y) (hy : y.root ∈ R) : x.root ∈ R := by
  induction h with
  | refl => exact hy
  | @tail b c _ he ih =>
    apply ih
    obtain ⟨B, hB, hBb, he | ⟨-, C, hC, hCc, hBC⟩⟩ := he
    · rw [← hBb, ← he.2.1]; exact hy
    · rw [← hBb]; exact hR B hB C hC (hCc ▸ hy) hBC.1

/-- Descendants stay in a root set closed under tree children. -/
theorem root_of_extended {Φ : Frame n} {R : Set Nat}
    (hR : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root ∈ R → C.parent = some B.root → C.root ∈ R)
    {x y : Node} (h : Extends Φ x y) (hx : x.root ∈ R) : y.root ∈ R := by
  induction h with
  | refl => exact hx
  | @tail b c _ he ih =>
    obtain ⟨B, hB, hBb, he | ⟨-, C, hC, hCc, hBC⟩⟩ := he
    · rw [he.2.1, hBb]; exact ih
    · rw [← hCc]; exact hR B hB C hC (hBb ▸ ih) hBC.1

/-- Ancestors stay in a node set closed under refined predecessors. -/
theorem of_extends_closed {Φ : Frame n} {Q : Node → Prop}
    (hQ : ∀ a b, RefinedEdge Φ a b → Q b → Q a) {x y : Node} (h : Extends Φ x y) (hy : Q y) :
    Q x := by
  induction h with
  | refl => exact hy
  | tail _ he ih => exact ih (hQ _ _ he hy)

/-- Descendants stay in a node set closed under refined successors. -/
theorem of_extended_closed {Φ : Frame n} {Q : Node → Prop}
    (hQ : ∀ a b, RefinedEdge Φ a b → Q a → Q b) {x y : Node} (h : Extends Φ x y) (hx : Q x) :
    Q y := by
  induction h with
  | refl => exact hx
  | tail _ he ih => exact hQ _ _ he ih

theorem of_lt_top (t : Time) : Goldilocks.AC.ETime.of t < ⊤ :=
  WithBot.coe_lt_coe.2 (WithTop.coe_lt_top t)

open Classical in
/-- At cut `⊤` every held ballot of the slot is read. -/
theorem read_top_held {α : Type} (pool : Pool n α) (s : Nat)
    (st : Ballot n α → Goldilocks.AC.ETime) :
    (pool.read s ⊤ st).held = ((pool.filter fun e => e.1.slot = s).map Prod.fst).toFinset := by
  simp [Pool.read, of_lt_top]

theorem singleton_support {A : State n} {Φ : Frame n} {s : Nat} {v : HeadVote n}
    (h : (A.headView Φ s ⊤).held = {v}) (hr : A.headStamp Φ v < ⊤) :
    (A.headView Φ s ⊤).support = {v} := by
  classical
  change ((A.headView Φ s ⊤).held.filter fun w => A.headStamp Φ w < ⊤) = _
  simp [h, hr]

/-! ## Scores and walks -/

/-- An equivocating signer counts on every side of a wildcard score. -/
theorem score_pair {d : Declaration n Node} {a b : HeadVote n} (hd : d.held = {a, b})
    (hab : a ≠ b) (hs : a.signer = b.signer) (pos : Node → Prop) : d.score pos true = 1 := by
  classical
  have hp : d.participants = {a.signer} := by
    simp [Declaration.participants, hd, hs]
  have hown : (d.held.filter fun v => v.signer = a.signer) = {a, b} := by
    rw [hd]; ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr rfl, hs.symm⟩
  unfold Declaration.score
  rw [hp, Finset.filter_singleton]
  simp only [hown, Finset.card_pair hab]
  simp

/-- A single resolved ballot counts exactly where its target is positive. -/
theorem score_single {d : Declaration n Node} {a : HeadVote n} (hd : d.held = {a})
    (ha : a ∈ d.support) (pos : Node → Prop) (w : Bool) [Decidable (pos a.target)] :
    d.score pos w = if pos a.target then 1 else 0 := by
  classical
  have hp : d.participants = {a.signer} := by simp [Declaration.participants, hd]
  unfold Declaration.score
  rw [hp, Finset.filter_singleton]
  have hown : (d.held.filter fun v => v.signer = a.signer) = {a} := by
    rw [hd]; simp
  simp only [hown, Finset.card_singleton, lt_irrefl, ↓reduceIte, Finset.mem_singleton,
    exists_eq_left]
  by_cases h : pos a.target <;> simp [h, ha]

/-- At a beacon without children in the frame the walk stays on its root. -/
theorem headWalk_leaf {Φ : Frame n} {B : Beacon n} (hB : ∀ C ∈ Φ.tree, C.parent ≠ some B.root)
    (a : Node) (s : Nat) (heads votes : Declaration n Node) (ptc : Beacon n → PtcCount n)
    (dom : Node → Prop) (signed : Envelope n → Prop) (fuel : Nat) (st : Status) :
    (headWalk Φ a s heads ptc votes dom signed id fuel B st).root = B.root := by
  cases fuel with
  | zero => rw [headWalk]
  | succ k =>
    rw [headWalk]
    dsimp only
    rw [dite_eq_right fun ⟨C, ⟨hC, _, hb, _⟩, _⟩ => hB C hC hb.1]

end Consensus.EpbsGoldilocks.Test.G4bRejection

end
