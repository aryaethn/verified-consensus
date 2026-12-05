module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain

/-! # Live locks are stable under re-application

Moving stored locks to their deepest domain ancestors (`AC.live`) is idempotent: a live target is
already in the domain and is the deepest domain node below itself. The anchor reads only the set
of live targets. So re-running an AC step that rewrites the locks as `x :: live` leaves the set of
live locks, and hence the anchor, unchanged. Used for the final own-record suffix of an event. -/

public section

namespace Consensus.EpbsGoldilocks.Confirmation

variable {n : Nat} {Φ : Frame n}

/-- The order `deepest` maximises: `x` is at least `y`. -/
private abbrev Above (Φ : Frame n) (x y : Node) : Prop :=
  rank Φ y < rank Φ x ∨ (rank Φ y = rank Φ x ∧ (x.root < y.root ∨
    (x.root = y.root ∧ (x.status = y.status ∨ x.status = .empty))))

private theorem above_antisymm {x y : Node} (h₁ : Above Φ x y) (h₂ : Above Φ y x) : x = y := by
  rcases h₁ with h₁ | ⟨hr₁, h₁⟩
  · rcases h₂ with h₂ | ⟨hr₂, -⟩ <;> omega
  rcases h₂ with h₂ | ⟨-, h₂⟩
  · omega
  rcases h₁ with h₁ | ⟨hroot, hs₁⟩
  · rcases h₂ with h₂ | ⟨hroot', -⟩ <;> omega
  rcases h₂ with h₂ | ⟨-, hs₂⟩
  · omega
  obtain ⟨xr, xs⟩ := x
  obtain ⟨yr, ys⟩ := y
  dsimp only at hroot hs₁ hs₂
  subst hroot
  rcases hs₁ with rfl | hx
  · rfl
  rcases hs₂ with rfl | hy
  · rfl
  rw [hx, hy]

/-- **The deepest node of a larger property, when it has the smaller one, is the deepest node of
the smaller one.** -/
theorem deepest_of_subset {p q : Node → Prop} {x : Node} (hp : deepest Φ p = some x)
    (hqp : ∀ y, q y → p y) (hq : q x) : deepest Φ q = some x := by
  classical
  have hx : p x ∧ ∀ y, p y → Above Φ x y := by
    unfold deepest at hp
    split at hp
    · rename_i h
      cases hp
      exact h.choose_spec
    · contradiction
  have hex : ∃ z, q z ∧ ∀ y, q y → Above Φ z y := ⟨x, hq, fun y hy => hx.2 y (hqp y hy)⟩
  unfold deepest
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (above_antisymm (hex.choose_spec.2 x hq) (hx.2 _ (hqp _ hex.choose_spec.1)))

end Consensus.EpbsGoldilocks.Confirmation

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {Φ : Frame sp.n} {t : Time}

/-- The anchor reads only which nodes are live targets. -/
theorem anchor_congr {A B : State sp.n}
    (h : ∀ x, (∃ l ∈ live sp A Φ t, l.target = x) ↔ (∃ l ∈ live sp B Φ t, l.target = x)) :
    anchor sp A Φ t = anchor sp B Φ t := by
  unfold anchor
  congr 2
  funext x
  exact propext (h x)

/-- Live locks read the stored locks and the held envelopes and samples, but nothing else. -/
theorem live_congr {A B : State sp.n} (hl : B.locks = A.locks) (hh : B.holds = A.holds)
    (hs : B.sampled = A.sampled) : live sp B Φ t = live sp A Φ t := by
  have hd : domain sp B Φ Φ.tree = domain sp A Φ Φ.tree := by
    funext x
    unfold domain
    rw [hh, hs]
  unfold live
  rw [hl, hd]

/-- **Live locks ignore a domain change at a node no stored target extends.** -/
theorem live_congr_dom {A B : State sp.n} (hl : B.locks = A.locks) {z : Node}
    (hd : ∀ x, x ≠ z → (domain sp B Φ Φ.tree x ↔ domain sp A Φ Φ.tree x))
    (hz : ∀ l ∈ A.locks, ¬ Extends Φ z l.target) : live sp B Φ t = live sp A Φ t := by
  classical
  unfold live
  rw [hl]
  apply List.filterMap_congr
  intro l hl'
  have hp : (fun x => domain sp B Φ Φ.tree x ∧ Extends Φ x l.target) =
      (fun x => domain sp A Φ Φ.tree x ∧ Extends Φ x l.target) := by
    funext x
    by_cases hx : x = z
    · subst hx
      exact propext ⟨fun h => (hz l hl' h.2).elim, fun h => (hz l hl' h.2).elim⟩
    · exact propext (and_congr_left fun _ => hd x hx)
  rw [hp]

variable (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
include hTree hRoot

/-- **Live locks are fixed by `live`.** Re-moving the live locks of a state (with the same held
envelopes and samples) gives the same locks. -/
theorem live_of_live {A B : State sp.n} (hl : B.locks = live sp A Φ t) (hh : B.holds = A.holds)
    (hs : B.sampled = A.sampled) : live sp B Φ t = live sp A Φ t := by
  classical
  have hd : domain sp B Φ Φ.tree = domain sp A Φ Φ.tree := by
    funext x
    unfold domain
    rw [hh, hs]
  have hfix : ∀ l ∈ live sp A Φ t,
      Confirmation.deepest Φ (fun x => domain sp A Φ Φ.tree x ∧ Extends Φ x l.target) =
        some l.target := by
    intro l hl'
    obtain ⟨-, -, -, -, -, -, -, hdom, -⟩ := mem_live hl'
    refine Confirmation.deepest_eq_of_top hTree hRoot ⟨hdom, .refl⟩ (fun y hy => hy.2) ?_
    rintro y ⟨⟨C, hC, hr, -⟩, -⟩
    exact ⟨C, hC.1, hr⟩
  have hmem : ∀ l ∈ live sp A Φ t, sp.slot t ≤ l.expiry ∧ ∃ C ∈ Φ.tree, C.root = l.target.root :=
    fun l hl' => ⟨by obtain ⟨l₀, -, he, -, -, -, hx, -⟩ := mem_live hl'; rw [hx]; exact he,
      live_root hl'⟩
  have key : ∀ (F : Lock → Option Lock) (L : List Lock), (∀ l ∈ L, F l = some l) →
      L.filterMap F = L := by
    intro F L hF
    induction L with
    | nil => rfl
    | cons l ls ih =>
      rw [List.filterMap_cons, hF l List.mem_cons_self]
      exact congrArg _ (ih fun l h => hF l (List.mem_cons_of_mem _ h))
  conv_lhs => unfold live; rw [hl, hd]
  apply key
  intro l hl'
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hmem l hl')), hfix l hl']
  rfl

omit hTree hRoot in
/-- The locks an optimistic step writes, read off its selection. Tallies are not read by the
selection, the veto or the expiry. -/
theorem optimistic_locks_eq (A : State sp.n) :
    (optimistic sp A Φ t).locks =
      match Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
          (A.headView Φ (sp.slot t) ⊤) with
      | none => A.locks
      | some x => ⟨x, sp.slot t, true, fastExpiry sp A Φ t (sp.slot t)⟩ :: live sp A Φ t := by
  classical
  unfold optimistic record
  dsimp only
  split_ifs <;> split <;> rename_i h <;> erw [h] <;> rfl

omit hTree hRoot in
/-- An optimistic step keeps the held envelopes and samples. -/
theorem optimistic_holds (A : State sp.n) :
    (optimistic sp A Φ t).holds = A.holds ∧ (optimistic sp A Φ t).sampled = A.sampled := by
  classical
  unfold optimistic record
  dsimp only
  split_ifs <;> split <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

omit hTree hRoot in
/-- The live locks over a cons: the moved head, then the live tail. -/
theorem live_cons (A : State sp.n) (l : Lock) (L : List Lock) (hl : A.locks = l :: L) :
    live sp A Φ t = (live sp {A with locks := [l]} Φ t) ++ live sp {A with locks := L} Φ t := by
  classical
  unfold live
  rw [hl, show l :: L = [l] ++ L from rfl, List.filterMap_append]
  rfl

omit hTree in
/-- The anchor of a state whose live locks contain those of another state, all pairwise
comparable, extends the other anchor. -/
theorem anchor_mono (hTree : Φ.tree.Finite) (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ y) {A B : State sp.n}
    (hsub : ∀ l ∈ live sp A Φ t, l ∈ live sp B Φ t) (hB : LocksComparable Φ (live sp B Φ t)) :
    Extends Φ (anchor sp A Φ t) (anchor sp B Φ t) := by
  rcases anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with ha | ⟨l, hl, ha⟩
  · rw [ha]
    rcases anchor_cases (sp := sp) (A := B) (Φ := Φ) (t := t) with hb | ⟨m, hm, hb⟩
    · rw [hb]
    · rw [← hb]; exact hAnch _ (live_root hm)
  · rw [← ha]
    exact live_le_anchor hTree hRoot hB (hsub l hl)

end Consensus.EpbsGoldilocks.AC

end
