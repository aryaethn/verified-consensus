module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # The lock chain across frames

Frame facts for the per-node lock chain: a frame whose parent edges all bind a status is anchored
at its root's PENDING node, and the chain moves along an FG frame step when no stored target
names the new block. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- Every parent edge of the tree binds a status. -/
def BoundTree (T : Set (Beacon n)) : Prop :=
  ∀ C ∈ T, ∀ P ∈ T, C.parent = some P.root → ∃ st, ChildBinds P C st

theorem boundTree_iff {T : Set (Beacon n)} :
    BoundTree T ↔ ∀ C ∈ T, ∀ P ∈ T, C.parent = some P.root → ∃ st, ChildBinds P C st := Iff.rfl

/-- **A bound rooted frame is anchored**: every rooted node extends the root's PENDING node. -/
theorem anchored_of_bound {Φ : Frame n} (hRooted : ∀ C ∈ Φ.tree, Φ.Anc Φ.F C)
    (hBound : BoundTree Φ.tree) {y : Node} (hy : ∃ B ∈ Φ.tree, B.root = y.root) :
    Extends Φ ⟨Φ.F.root, .pending⟩ y := by
  obtain ⟨B, hB, hBy⟩ := hy
  have hpend : ∀ {C}, Φ.Anc Φ.F C → Extends Φ ⟨Φ.F.root, .pending⟩ ⟨C.root, .pending⟩ := by
    intro C h
    induction h with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨hP, hC, hpar⟩ := he
      obtain ⟨st, hbind⟩ := hBound _ hC _ hP hpar
      have hst : st ≠ .pending := by intro h; subst h; exact hbind.2.2
      have e₁ : RefinedEdge Φ ⟨_, .pending⟩ ⟨_, st⟩ := ⟨_, hP, rfl, Or.inl ⟨rfl, rfl, hst⟩⟩
      have e₂ : RefinedEdge Φ ⟨_, st⟩ ⟨_, .pending⟩ := ⟨_, hP, rfl, Or.inr ⟨rfl, _, hC, rfl, hbind⟩⟩
      exact (ih.tail e₁).tail e₂
  have hy : y = ⟨B.root, y.status⟩ := by rw [hBy]
  rw [hy]
  exact (hpend (hRooted B hB)).trans (split_extends hB .pending y.status (fun h => (h rfl).elim))

/-- Erasure keeps the root. -/
theorem root_of_erase {X Y : Beacon n} (h : eraseBlock X = eraseBlock Y) :
    X.root = Y.root := by
  have := congrArg (fun B : Beacon n => B.root) h
  exact this

/-- Ancestry moves to the erased frame. -/
theorem anc_erase {Φ : Frame n} {A B : Beacon n} (h : Φ.Anc A B) :
    (eraseFrame Φ).Anc (eraseBlock A) (eraseBlock B) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail ⟨⟨_, he.1, rfl⟩, ⟨_, he.2.1, rfl⟩, he.2.2⟩

/-- Ancestry in the erased frame comes from ancestry in the frame, when roots are injective. -/
theorem anc_of_anc_erase {Φ : Frame n} (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {A₀ : Beacon n} (hA : A₀ ∈ Φ.tree) {B : Beacon n}
    (h : (eraseFrame Φ).Anc (eraseBlock A₀) B) :
    ∃ B₀ ∈ Φ.tree, eraseBlock B₀ = B ∧ Φ.Anc A₀ B₀ := by
  induction h with
  | refl => exact ⟨A₀, hA, rfl, .refl⟩
  | tail _ he ih =>
    obtain ⟨B₀, hB₀, rfl, hAB⟩ := ih
    obtain ⟨⟨X, hX, hXe⟩, ⟨C₀, hC₀, rfl⟩, hpar⟩ := he
    have hXB : X = B₀ := hRoot hX hB₀ (root_of_erase hXe)
    subst hXB
    exact ⟨C₀, hC₀, rfl, hAB.tail ⟨hX, hC₀, hpar⟩⟩

/-- Binding survives erasure. -/
theorem boundTree_erase {T : Set (Beacon n)} (h : BoundTree T) : BoundTree (eraseBlock '' T) := by
  rw [boundTree_iff] at h ⊢
  rintro _ ⟨C, hC, rfl⟩ _ ⟨P, hP, rfl⟩ hpar
  obtain ⟨st, hb⟩ := h C hC P hP hpar
  exact ⟨st, hb⟩

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n}

/-- **The chain transports between frames** that agree on shared roots, keep the children of
retained blocks, and in which every later root of a stored target was already present. -/
theorem lockChain_transport {Φ Ψ : Frame sp.n}
    (hSame : ∀ B ∈ Φ.tree, ∀ C ∈ Ψ.tree, B.root = C.root → B = C)
    (hClosed : ∀ B ∈ Ψ.tree, ∀ C ∈ Φ.tree, C.parent = some B.root → C ∈ Ψ.tree)
    (hBack : ∀ l ∈ A.locks, ∀ X ∈ Ψ.tree, X.root = l.target.root → X ∈ Φ.tree)
    (hA : LockChain Φ A) : LockChain Ψ A := by
  rw [lockChain_iff, locksComparable_iff] at hA ⊢
  intro l₁ h₁ l₂ h₂ ⟨X₁, hX₁, hr₁⟩ ⟨X₂, hX₂, hr₂⟩
  have hc := hA l₁ h₁ l₂ h₂ ⟨X₁, hBack l₁ h₁ X₁ hX₁ hr₁, hr₁⟩ ⟨X₂, hBack l₂ h₂ X₂ hX₂ hr₂, hr₂⟩
  rcases hc with h | h
  · exact Or.inl (extends_transport hSame hClosed ⟨X₁, hX₁, hr₁⟩ h).1
  · exact Or.inr (extends_transport hSame hClosed ⟨X₂, hX₂, hr₂⟩ h).1

/-- **The chain moves along an FG frame step** in the erased frames, when the roots of the
step's blocks are injective and no stored target names the new block. -/
theorem lockChain_frameStep {Φ Ψ : Frame sp.n} {B : Beacon sp.n}
    (hs : Goldilocks.FrameStep Φ B Ψ)
    (hinj : Set.InjOn (fun X : Beacon sp.n => X.root) (insert B Φ.tree))
    (hnew : ∀ l ∈ A.locks, l.target.root ≠ B.root)
    (hA : LockChain (eraseFrame Φ) A) : LockChain (eraseFrame Ψ) A := by
  have hΨ : ∀ {X}, X ∈ Ψ.tree → X ∈ insert B Φ.tree ∧ Goldilocks.Anc (insert B Φ.tree) Ψ.F X :=
    fun h => by rw [hs.tree_eq] at h; exact h
  have hroot (X Y : Beacon sp.n) (h : eraseBlock X = eraseBlock Y) : X.root = Y.root := by
    have := congrArg (fun B : Beacon sp.n => B.root) h
    exact this
  refine lockChain_transport ?_ ?_ ?_ hA
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hXY
    rw [hinj (Set.mem_insert_of_mem _ hX) (hΨ hY).1 hXY]
  · rintro _ ⟨Y, hY, rfl⟩ _ ⟨C, hC, rfl⟩ hpar
    refine ⟨C, ?_, rfl⟩
    rw [hs.tree_eq]
    exact ⟨Set.mem_insert_of_mem _ hC,
      (hΨ hY).2.tail ⟨(hΨ hY).1, Set.mem_insert_of_mem _ hC, hpar⟩⟩
  · rintro l hl _ ⟨X, hX, rfl⟩ hXr
    refine ⟨X, ?_, rfl⟩
    rcases (hΨ hX).1 with rfl | h
    · exact (hnew l hl hXr.symm).elim
    · exact h

section Targets

variable {Φ : Frame sp.n} {t : Time} {R : Nat → Prop}
  (hR : ∀ X ∈ Φ.tree, R X.root) (hFt : Φ.F ∈ Φ.tree)
include hR

/-- A root in the frame satisfies a property of the frame's roots. -/
private theorem rooted_R {x : Node} (h : ∃ X ∈ Φ.tree, X.root = x.root) : R x.root := by
  obtain ⟨X, hX, hr⟩ := h
  exact hr ▸ hR X hX

include hFt in
/-- An unlocked target is rooted in the frame. -/
theorem unlock_targets {V : Declaration sp.n Node} {batch : Nat} {l : Lock}
    (hl : l ∈ (unlock sp A Φ t V batch).locks) : R l.target.root := by
  obtain ⟨l₀, hl₀, -, -, -, hk, hd⟩ := unlock_locks hl
  by_cases hs : l₀.slot < batch
  · rcases hd hs with h | ⟨x, hx, hFx, -⟩
    · rw [h]; exact hR _ hFt
    · rw [hx]; exact rooted_R hR (root_of_extends ⟨Φ.F, hFt, rfl⟩ hFx)
  · rw [hk (Nat.le_of_not_lt hs)]; exact rooted_R hR (live_root hl₀)

/-- An optimistic selection is rooted. -/
private theorem select_targets {joined : Prop} {veto : Node → Prop} {V : Declaration sp.n Node}
    {x : Node} (hx : Confirmation.optimisticSelect sp Φ t joined veto V = some x) : R x.root := by
  unfold Confirmation.optimisticSelect at hx
  dsimp only at hx
  split at hx
  · obtain ⟨⟨X, hX, -, hr, -⟩, -⟩ := (Confirmation.deepest_spec hx).1
    exact hr ▸ hR X hX
  · contradiction

/-- An optimistic step adds only rooted targets. -/
theorem optimistic_targets (hA : ∀ l ∈ A.locks, R l.target.root) {l : Lock}
    (hl : l ∈ (optimistic sp A Φ t).locks) : R l.target.root := by
  rcases optimistic_locks hl with h | h | ⟨-, h⟩
  · exact hA l h
  · exact rooted_R hR (live_root h)
  · exact select_targets hR h

/-- A regular confirmation adds only rooted targets. -/
theorem regular_targets (hA : ∀ l ∈ A.locks, R l.target.root) (s : Nat) {l : Lock}
    (hl : l ∈ (regular sp A Φ t s).locks) : R l.target.root := by
  classical
  unfold regular at hl
  dsimp only at hl
  split at hl
  · exact hA l hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl <;>
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
        obtain ⟨y, hy, rfl⟩ := hl
        obtain ⟨⟨⟨X, hX, -, hr, -⟩, -⟩, -⟩ := (Confirmation.deepest_spec hy).1
        exact hr ▸ hR X hX
    · exact rooted_R hR (live_root hl)

include hFt in
/-- A HEAD attempt adds only rooted targets. -/
theorem tryHead_targets (hA : ∀ l ∈ A.locks, R l.target.root) (self : Fin sp.n) {l : Lock}
    (hl : l ∈ (tryHead sp A Φ t self).1.locks) : R l.target.root := by
  rcases tryHead_locks self hl with h | ⟨U, hU, h | h | ⟨-, h⟩⟩
  · exact hA l h
  · exact unlock_targets hR hFt (hU ▸ h)
  · exact rooted_R hR (live_root h)
  · exact select_targets hR h

include hFt in
/-- A tick adds only rooted targets. -/
theorem tick_targets (hA : ∀ l ∈ A.locks, R l.target.root) (self : Fin sp.n) {l : Lock}
    (hl : l ∈ (tick sp A Φ t self).1.locks) : R l.target.root := by
  rcases tick_locks self hl with h | h | ⟨-, -, h⟩
  · exact hA l h
  · exact tryHead_targets hR hFt hA self h
  · exact regular_targets hR hA _ h

end Targets

/-- **Every AC call adds only targets rooted in its erased frame.** -/
theorem step_targets {Φ : Frame sp.n} {t : Time} {R : Nat → Prop}
    (hR : ∀ X ∈ (eraseFrame Φ).tree, R X.root) (hFt : (eraseFrame Φ).F ∈ (eraseFrame Φ).tree)
    (hA : ∀ l ∈ A.locks, R l.target.root) (self : Fin sp.n) (c : (epbsAC sp).Call) :
    ∀ l ∈ ((epbsAC sp).step self A Φ t c).1.locks, R l.target.root := by
  have hE : ∀ l ∈ (eraseState A).locks, R l.target.root := hA
  cases c with
  | tick => exact fun l hl => tick_targets hR hFt hE self hl
  | proposal => exact fun l hl => hE l (proposal_locks ▸ hl)
  | toFG => exact hE
  | message m =>
    exact fun l hl => tryHead_targets hR hFt
      (fun l hl => optimistic_targets hR (fun l hl => hE l ((receive_locks m).1 ▸ hl)) hl) self hl
  | block B =>
    refine fun l hl => tryHead_targets hR hFt (fun l hl => optimistic_targets hR ?_ hl) self hl
    intro l hl
    split at hl
    · exact hE l hl
    · exact hE l hl
  | restart => exact hE

end AC

end Consensus.EpbsGoldilocks

end
