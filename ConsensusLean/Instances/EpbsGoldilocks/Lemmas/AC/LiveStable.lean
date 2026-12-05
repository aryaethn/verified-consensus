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
  split_ifs <;> split <;> rename_i h <;> (erw [h]; try rfl)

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

/-- **An optimistic step re-run on its own output keeps the live locks.** Let `B` carry the locks
the step wrote from `A`, with the same restart time and slot HEAD view, and a domain that differs
from `A`'s only at a node `z` from which no written target is reachable. Re-running optimism on
`B` selects the same node, so its live locks are those of the first output. -/
theorem optimistic_rerun (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ y) {A B : State sp.n} (hA : LockChain Φ A)
    (hl : B.locks = (optimistic sp A Φ t).locks) {z : Node}
    (hd : ∀ x, x ≠ z → (domain sp B Φ Φ.tree x ↔ domain sp A Φ Φ.tree x))
    (hz : ∀ l ∈ (optimistic sp A Φ t).locks, ¬ Extends Φ z l.target)
    (hj : B.restartTime = A.restartTime)
    (hV : B.headView Φ (sp.slot t) ⊤ = A.headView Φ (sp.slot t) ⊤) :
    ∀ l, l ∈ live sp (optimistic sp B Φ t) Φ t ↔ l ∈ live sp (optimistic sp A Φ t) Φ t := by
  classical
  set O := optimistic sp A Φ t with hOdef
  have hOh := optimistic_holds (Φ := Φ) (t := t) A
  have hBh := optimistic_holds (Φ := Φ) (t := t) B
  have hdomO : domain sp O Φ Φ.tree = domain sp A Φ Φ.tree := by
    funext x; unfold domain; rw [hOh.1, hOh.2]
  have hdO : ∀ x, x ≠ z → (domain sp B Φ Φ.tree x ↔ domain sp O Φ Φ.tree x) := by
    intro x hx; rw [hdomO]; exact hd x hx
  have hLB : live sp B Φ t = live sp O Φ t := live_congr_dom hl hdO hz
  have hjo : joined sp B t = joined sp A t := by unfold joined; rw [hj]
  have haB : anchor sp B Φ t = anchor sp O Φ t := anchor_congr fun x => by rw [hLB]
  have hvB : veto sp B Φ t = veto sp O Φ t := by funext x; unfold veto; rw [haB]
  have hoptB : live sp (optimistic sp B Φ t) Φ t =
      live sp {B with locks := (optimistic sp B Φ t).locks} Φ t := live_congr rfl hBh.1 hBh.2
  rw [hoptB, optimistic_locks_eq (A := B), hjo, hV, hvB]
  have hOl := optimistic_locks_eq (Φ := Φ) (t := t) A
  rw [← hOdef] at hOl
  cases hsA : Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) with
  | none =>
    rw [hsA] at hOl
    have hLO : live sp O Φ t = live sp A Φ t := live_congr hOl hOh.1 hOh.2
    have haO : anchor sp O Φ t = anchor sp A Φ t := anchor_congr fun x => by rw [hLO]
    have hvO : veto sp O Φ t = veto sp A Φ t := by funext x; unfold veto; rw [haO]
    rw [hvO, hsA]
    intro l
    rw [live_congr (B := {B with locks := B.locks}) (A := B) rfl rfl rfl, hLB]
  | some x =>
    rw [hsA] at hOl
    let x' : Lock := ⟨x, sp.slot t, true, fastExpiry sp A Φ t (sp.slot t)⟩
    have hLO : live sp O Φ t = live sp {O with locks := [x']} Φ t ++ live sp A Φ t := by
      rw [live_cons O x' (live sp A Φ t) hOl]
      congr 1
      exact live_of_live hTree hRoot rfl hOh.1 hOh.2
    have hcomp : LocksComparable Φ (live sp O Φ t) :=
      live_comparable_of_chain hRoot (lockChain_optimistic hTree hRoot hA)
    have hsub : ∀ l ∈ live sp A Φ t, l ∈ live sp O Φ t := fun l hl' => by
      rw [hLO]; exact List.mem_append_right _ hl'
    have haAO : Extends Φ (anchor sp A Φ t) (anchor sp O Φ t) :=
      anchor_mono hRoot hTree hAnch hsub hcomp
    have hspec : ∃ c, (joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ) ∧
        Confirmation.deepest Φ (fun y => Confirmation.Candidate Φ (sp.slot t) y ∧
          ¬ veto sp A Φ t y ∧ 3 * sp.committeeSize ≤
            4 * (Confirmation.actual Φ ⟨(A.headView Φ (sp.slot t) ⊤).support,
              (A.headView Φ (sp.slot t) ⊤).support⟩ y).card) = some x ∧ c = () := by
      unfold Confirmation.optimisticSelect at hsA
      dsimp only at hsA
      split at hsA
      · exact ⟨(), by assumption, hsA, rfl⟩
      · contradiction
    obtain ⟨-, hcond, hdeep, -⟩ := hspec
    have hxA := (Confirmation.deepest_spec hdeep).1
    have rooted : ∀ y, Confirmation.Candidate Φ (sp.slot t) y → ∃ C ∈ Φ.tree, C.root = y.root := by
      rintro y ⟨C, hC, -, hr, -⟩; exact ⟨C, hC, hr⟩
    have vetoIncl : ∀ y, Confirmation.Candidate Φ (sp.slot t) y → ¬ veto sp O Φ t y →
        ¬ veto sp A Φ t y := by
      intro y _ hv ⟨h1, h2⟩
      by_cases h : Extends Φ y (anchor sp O Φ t)
      · exact (extends_total hRoot h haAO).elim h1 h2
      · exact hv ⟨h, fun h' => h2 (haAO.trans h')⟩
    have xO : ¬ veto sp O Φ t x := by
      rintro ⟨h1, hn⟩
      rcases anchor_cases (sp := sp) (A := O) (Φ := Φ) (t := t) with ha | ⟨l, hl', ha⟩
      · rw [ha] at hn; exact hn (hAnch x (rooted x hxA.1))
      · rw [hLO] at hl'
        rcases List.mem_append.mp hl' with hl' | hl'
        · obtain ⟨l₀, hl₀, -, -, -, -, -, -, hx⟩ := mem_live hl'
          obtain rfl := List.mem_singleton.mp hl₀
          exact hn (ha ▸ hx)
        · have hp : ∃ m, Confirmation.deepest Φ
              (fun y => ∃ l ∈ live sp O Φ t, l.target = y) = some m :=
            Confirmation.deepest_exists hTree ⟨l, hsub l hl', rfl⟩
              fun y ⟨l, hl, he⟩ => he ▸ live_root hl
          obtain ⟨m, hm⟩ := hp
          have hmO : anchor sp O Φ t = m := by unfold anchor; rw [hm]; rfl
          have hq : Confirmation.deepest Φ (fun y => ∃ l ∈ live sp A Φ t, l.target = y) =
              some m := Confirmation.deepest_of_subset hm (fun y ⟨l, hl, he⟩ => ⟨l, hsub l hl, he⟩)
                ⟨l, hl', ha.trans hmO⟩
          have haA : anchor sp A Φ t = anchor sp O Φ t := by
            rw [hmO]; unfold anchor; rw [hq]; rfl
          rw [← haA] at h1 hn
          exact hxA.2.1 ⟨h1, hn⟩
    have hsB : Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp O Φ t)
        (A.headView Φ (sp.slot t) ⊤) = some x := by
      unfold Confirmation.optimisticSelect
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      exact Confirmation.deepest_of_subset hdeep
        (fun y ⟨h1, h2, h3⟩ => ⟨h1, vetoIncl y h1 h2, h3⟩) ⟨hxA.1, xO, hxA.2.2⟩
    rw [hsB]
    have hslotH : ∀ l ∈ live sp {O with locks := [x']} Φ t, l.slot = sp.slot t := by
      intro l hl'
      obtain ⟨l₀, hl₀, -, -, hs, -⟩ := mem_live hl'
      obtain rfl := List.mem_singleton.mp hl₀
      exact hs
    have hfe : fastExpiry sp B Φ t (sp.slot t) = fastExpiry sp A Φ t (sp.slot t) := by
      unfold fastExpiry
      rw [hLB, hLO, List.filter_append]
      have hnil : (live sp {O with locks := [x']} Φ t).filter
          (fun l => l.fast && decide (l.slot < sp.slot t)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun l hl' => ?_
        simp [hslotH l hl']
      rw [hnil, List.nil_append]
    have hHB : live sp {B with locks := [x']} Φ t = live sp {O with locks := [x']} Φ t :=
      live_congr_dom rfl hdO (fun l hl' => hz l (by
        rw [List.mem_singleton.mp hl', hOl]; exact List.mem_cons_self))
    let S : State sp.n := {B with locks := x' :: live sp B Φ t}
    have e1 : live sp S Φ t = live sp {O with locks := [x']} Φ t ++ live sp O Φ t := by
      rw [live_cons S x' (live sp B Φ t) rfl]
      have h2 : live sp {S with locks := live sp B Φ t} Φ t = live sp B Φ t :=
        live_of_live hTree hRoot rfl rfl rfl
      have h3 : live sp {S with locks := [x']} Φ t = live sp {B with locks := [x']} Φ t := rfl
      rw [h2, h3, hHB, hLB]
    intro l
    dsimp only
    rw [hfe]
    change l ∈ live sp S Φ t ↔ l ∈ live sp O Φ t
    rw [e1, hLO]
    simp only [List.mem_append]
    tauto

end Consensus.EpbsGoldilocks.AC

end
