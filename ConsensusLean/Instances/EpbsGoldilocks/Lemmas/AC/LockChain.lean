module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # Per-node lock comparability in one frame

The rooted stored lock targets of a node are pairwise comparable, and every AC call keeps them
so in a fixed frame: `live` and `unlock` only move targets to ancestors or to the root, and a new
lock is not vetoed, so it is comparable with the anchor, the deepest live target. Consequently
the FG source handed to `fg_attest` is below the anchor before the call.

The frame is well formed: finite, roots injective, and every rooted node extends the root's
PENDING node. Transport across frames and the lift through node events are separate. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- The rooted targets of a lock list are pairwise comparable. -/
def LocksComparable (Φ : Frame sp.n) (L : List Lock) : Prop :=
  ∀ l₁ ∈ L, ∀ l₂ ∈ L, (∃ B ∈ Φ.tree, B.root = l₁.target.root) →
    (∃ B ∈ Φ.tree, B.root = l₂.target.root) →
      Extends Φ l₁.target l₂.target ∨ Extends Φ l₂.target l₁.target

theorem locksComparable_iff {L : List Lock} :
    LocksComparable Φ L ↔ ∀ l₁ ∈ L, ∀ l₂ ∈ L, (∃ B ∈ Φ.tree, B.root = l₁.target.root) →
      (∃ B ∈ Φ.tree, B.root = l₂.target.root) →
        Extends Φ l₁.target l₂.target ∨ Extends Φ l₂.target l₁.target := Iff.rfl

/-- **The lock chain** of a state in a frame: its rooted stored targets are pairwise
comparable. -/
def LockChain (Φ : Frame sp.n) (A : State sp.n) : Prop := LocksComparable Φ A.locks

theorem lockChain_iff : LockChain Φ A ↔ LocksComparable Φ A.locks := Iff.rfl

/-- The chain reads only the locks. -/
theorem lockChain_of_locks_eq {B : State sp.n} (h : B.locks = A.locks) (hA : LockChain Φ A) :
    LockChain Φ B := by
  rw [lockChain_iff, h]; exact hA

section Frame

variable (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
  (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
include hRoot

/-- Ancestors of comparable nodes are comparable. -/
theorem comparable_ancestors {a c a' c' : Node}
    (hc : Extends Φ a c ∨ Extends Φ c a) (ha : Extends Φ a' a) (hc' : Extends Φ c' c) :
    Extends Φ a' c' ∨ Extends Φ c' a' := by
  rcases hc with h | h
  · exact extends_total hRoot (ha.trans h) hc'
  · exact extends_total hRoot ha (hc'.trans h)

omit hRoot in
/-- A target with a root in the frame. -/
private theorem rooted_of_live {l : Lock} (hl : l ∈ live sp A Φ t) :
    ∃ B ∈ Φ.tree, B.root = l.target.root := live_root hl

/-- Live targets of a chained state are pairwise comparable. -/
theorem live_comparable_of_chain (hA : LockChain Φ A) :
    LocksComparable Φ (live sp A Φ t) := by
  intro l₁ h₁ l₂ h₂ _ _
  obtain ⟨m₁, hm₁, -, hr₁, -, -, -, -, hx₁⟩ := mem_live h₁
  obtain ⟨m₂, hm₂, -, hr₂, -, -, -, -, hx₂⟩ := mem_live h₂
  exact comparable_ancestors hRoot (hA m₁ hm₁ m₂ hm₂ hr₁ hr₂) hx₁ hx₂

include hTree in
/-- With comparable live targets, every live target is below the anchor. -/
theorem live_le_anchor (hL : LocksComparable Φ (live sp A Φ t)) {l : Lock}
    (hl : l ∈ live sp A Φ t) : Extends Φ l.target (anchor sp A Φ t) := by
  classical
  let p := fun x => ∃ l ∈ live sp A Φ t, l.target = x
  have hroots : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    rintro y ⟨l, hl, rfl⟩
    exact live_root hl
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree (p := p) ⟨l, hl, rfl⟩ hroots
  have ha : anchor sp A Φ t = m := by
    change (Confirmation.deepest Φ p).getD _ = m
    rw [hm]; rfl
  rw [ha]
  obtain ⟨l', hl', hl'm⟩ := (Confirmation.deepest_spec hm).1
  refine Confirmation.extends_deepest hTree hRoot hm ⟨l, hl, rfl⟩ ?_
  rw [← hl'm]
  exact hL l hl l' hl' (live_root hl) (live_root hl')

omit hRoot in
/-- A node is vetoed exactly when it is incomparable with the anchor. -/
theorem comparable_of_not_veto {x : Node} (h : ¬ veto sp A Φ t x) :
    Extends Φ x (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) x := by
  unfold veto at h
  by_contra hc
  push Not at hc
  exact h hc

include hTree in
/-- A node comparable with the anchor is comparable with every live target. -/
theorem comparable_live_of_anchor (hL : LocksComparable Φ (live sp A Φ t)) {x : Node}
    (hx : Extends Φ x (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) x)
    {l : Lock} (hl : l ∈ live sp A Φ t) :
    Extends Φ x l.target ∨ Extends Φ l.target x := by
  have hla := live_le_anchor hTree hRoot hL hl
  rcases hx with h | h
  · exact extends_total hRoot h hla
  · exact Or.inr (hla.trans h)

omit hRoot in
/-- New targets pairwise comparable, each comparable with every live target, prepended to the
live locks. -/
theorem locksComparable_append {news : List Lock} (hL : LocksComparable Φ (live sp A Φ t))
    (hnew : ∀ l₁ ∈ news, ∀ l₂ ∈ news, Extends Φ l₁.target l₂.target ∨
      Extends Φ l₂.target l₁.target)
    (hcross : ∀ l ∈ news, ∀ l' ∈ live sp A Φ t,
      Extends Φ l.target l'.target ∨ Extends Φ l'.target l.target) :
    LocksComparable Φ (news ++ live sp A Φ t) := by
  intro l₁ h₁ l₂ h₂ r₁ r₂
  rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂
  · exact hnew l₁ h₁ l₂ h₂
  · exact hcross l₁ h₁ l₂ h₂
  · exact (hcross l₂ h₂ l₁ h₁).symm
  · exact hL l₁ h₁ l₂ h₂ r₁ r₂

omit hRoot in
/-- An unlocked target is the root node or an ancestor of a live target. -/
theorem unlock_target {V : Declaration sp.n Node} {batch : Nat} {l : Lock}
    (hl : l ∈ (unlock sp A Φ t V batch).locks) :
    ∃ l₀ ∈ live sp A Φ t, l.target = ⟨Φ.F.root, .pending⟩ ∨ Extends Φ l.target l₀.target := by
  obtain ⟨l₀, hl₀, -, -, -, hk, hd⟩ := unlock_locks hl
  refine ⟨l₀, hl₀, ?_⟩
  by_cases hs : l₀.slot < batch
  · rcases hd hs with h | ⟨x, rfl, -, hx, -⟩
    · exact Or.inl h
    · exact Or.inr hx
  · rw [hk (Nat.le_of_not_lt hs)]; exact Or.inr .refl

include hAnch in
/-- Targets that are the root node or ancestors of pairwise comparable targets are pairwise
comparable. -/
theorem locksComparable_of_below {L M : List Lock} (hM : LocksComparable Φ M)
    (hMr : ∀ m ∈ M, ∃ B ∈ Φ.tree, B.root = m.target.root)
    (h : ∀ l ∈ L, ∃ m ∈ M, l.target = ⟨Φ.F.root, .pending⟩ ∨ Extends Φ l.target m.target) :
    LocksComparable Φ L := by
  intro l₁ h₁ l₂ h₂ r₁ r₂
  obtain ⟨m₁, hm₁, e₁ | e₁⟩ := h l₁ h₁
  · rw [e₁]; exact Or.inl (hAnch _ r₂)
  obtain ⟨m₂, hm₂, e₂ | e₂⟩ := h l₂ h₂
  · rw [e₂]; exact Or.inr (hAnch _ r₁)
  exact comparable_ancestors hRoot (hM m₁ hm₁ m₂ hm₂ (hMr m₁ hm₁) (hMr m₂ hm₂)) e₁ e₂

include hAnch in
/-- **Unlock keeps the chain.** -/
theorem lockChain_unlock (hA : LockChain Φ A) (V : Declaration sp.n Node) (batch : Nat) :
    LockChain Φ (unlock sp A Φ t V batch) :=
  locksComparable_of_below hRoot hAnch (live_comparable_of_chain hRoot hA)
    (fun _ h => live_root h) (fun _ hl => unlock_target hl)

include hTree in
/-- The locks of an optimistic confirmation: its unvetoed selection before the live locks. -/
theorem lockChain_select {B : State sp.n} (hB : LockChain Φ B) {V : Declaration sp.n Node}
    {x : Node} (hx : Confirmation.optimisticSelect sp Φ t (joined sp B t) (veto sp B Φ t) V =
      some x) :
    LockChain Φ {record sp B Φ x with
      locks := ⟨x, sp.slot t, true, fastExpiry sp B Φ t (sp.slot t)⟩ :: live sp B Φ t} := by
  have hL := live_comparable_of_chain hRoot hB (t := t)
  have hnv : ¬ veto sp B Φ t x := by
    unfold Confirmation.optimisticSelect at hx
    dsimp only at hx
    split at hx
    · exact (Confirmation.deepest_spec hx).1.2.1
    · contradiction
  have hxa := comparable_of_not_veto hnv
  change LocksComparable Φ ([⟨x, sp.slot t, true, fastExpiry sp B Φ t (sp.slot t)⟩] ++
    live sp B Φ t)
  refine locksComparable_append hL ?_ ?_
  · intro l₁ h₁ l₂ h₂
    rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂]
    exact Or.inl .refl
  · intro l hl l' hl'
    rw [List.mem_singleton.mp hl]
    exact comparable_live_of_anchor hTree hRoot hL hxa hl'

include hTree in
/-- **An optimistic step keeps the chain.** -/
theorem lockChain_optimistic (hA : LockChain Φ A) : LockChain Φ (optimistic sp A Φ t) := by
  classical
  unfold optimistic
  dsimp only
  split_ifs
  · split
    · exact lockChain_of_locks_eq rfl hA
    · rename_i x hx
      exact lockChain_select hTree hRoot (lockChain_of_locks_eq rfl hA) hx
  · split
    · exact hA
    · rename_i x hx
      exact lockChain_select hTree hRoot hA hx

include hTree in
/-- New locks below a confirmation `x`, unvetoed, before the live locks. -/
theorem lockChain_below_confirmation (hA : LockChain Φ A) {R : State sp.n} {x : Node}
    {f z : Option Node} {gf gz : Node → Lock} (hgf : ∀ y, (gf y).target = y)
    (hgz : ∀ y, (gz y).target = y)
    (hf : ∀ y, f = some y → ¬ veto sp A Φ t y ∧ Extends Φ y x)
    (hz : ∀ y, z = some y → ¬ veto sp A Φ t y ∧ Extends Φ y x) :
    LockChain Φ {R with locks := (f.map gf).toList ++ (z.map gz).toList ++ live sp A Φ t} := by
  have hL := live_comparable_of_chain hRoot hA (t := t)
  have hnews : ∀ l ∈ (f.map gf).toList ++ (z.map gz).toList,
      ¬ veto sp A Φ t l.target ∧ Extends Φ l.target x := by
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · cases hfy : f with
      | none => simp [hfy] at hl
      | some y =>
        simp only [hfy, Option.map_some, Option.toList_some, List.mem_singleton] at hl
        rw [hl, hgf]; exact hf y hfy
    · cases hzy : z with
      | none => simp [hzy] at hl
      | some y =>
        simp only [hzy, Option.map_some, Option.toList_some, List.mem_singleton] at hl
        rw [hl, hgz]; exact hz y hzy
  change LocksComparable Φ (((f.map gf).toList ++ (z.map gz).toList) ++ live sp A Φ t)
  refine locksComparable_append hL ?_ ?_
  · intro l₁ h₁ l₂ h₂
    exact extends_total hRoot (hnews l₁ h₁).2 (hnews l₂ h₂).2
  · intro l hl l' hl'
    exact comparable_live_of_anchor hTree hRoot hL (comparable_of_not_veto (hnews l hl).1) hl'

include hTree in
/-- **A regular confirmation keeps the chain.** -/
theorem lockChain_regular (hA : LockChain Φ A) (s : Nat) : LockChain Φ (regular sp A Φ t s) := by
  classical
  unfold regular
  dsimp only
  split
  · exact lockChain_of_locks_eq rfl hA
  · rename_i x hx
    exact lockChain_below_confirmation hTree hRoot hA (fun _ => rfl) (fun _ => rfl)
      (fun y hy => ⟨(Confirmation.deepest_spec hy).1.1.2.2.2,
        (Confirmation.deepest_spec hy).1.1.2.2.1⟩)
      (fun y hy => ⟨(Confirmation.deepest_spec hy).1.1.2.2.2,
        (Confirmation.deepest_spec hy).1.1.2.2.1⟩)

omit hRoot in
/-- A received message keeps the chain. -/
theorem lockChain_receive (hA : LockChain Φ A) (m : Message sp.n) :
    LockChain Φ (receive sp A t m) :=
  lockChain_of_locks_eq (receive_locks m).1 hA

include hTree hAnch in
/-- **A HEAD attempt keeps the chain.** -/
theorem lockChain_tryHead (hA : LockChain Φ A) (self : Fin sp.n) :
    LockChain Φ (tryHead sp A Φ t self).1 := by
  unfold tryHead
  dsimp only
  split
  · exact hA
  have hw : LockChain Φ (walk sp A Φ t false).1 :=
    lockChain_of_locks_eq (walk_locks false false) (lockChain_unlock hRoot hAnch hA _ _)
  generalize walk sp A Φ t false = w at hw ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw ⊢
  split
  · exact hA
  split
  · exact lockChain_of_locks_eq rfl hw
  · exact lockChain_optimistic hTree hRoot
      (lockChain_of_locks_eq (receive_locks _).1 (lockChain_of_locks_eq rfl hw))

include hTree hAnch in
/-- **A tick keeps the chain.** -/
theorem lockChain_tick (hA : LockChain Φ A) (self : Fin sp.n) :
    LockChain Φ (tick sp A Φ t self).1 := by
  classical
  unfold tick
  dsimp only
  split
  · exact hA
  split
  · exact lockChain_tryHead hTree hRoot hAnch hA self
  split
  · generalize hU : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U
    have hUc : LockChain Φ U := by
      rw [← hU]
      split
      · exact hA
      · exact lockChain_regular hTree hRoot hA _
    split
    · exact lockChain_of_locks_eq (receive_locks _).1 (lockChain_of_locks_eq rfl hUc)
    · exact hUc
  · exact hA

omit hRoot in
/-- A proposal keeps the locks. -/
theorem proposal_locks : (proposal sp A Φ t).1.locks = A.locks := by
  unfold proposal
  dsimp only
  split
  · rfl
  · rfl

include hTree in
/-- **The FG source is below the anchor.** The block handed to `fg_attest` is the beacon of a
domain node below a live fast lock, so below the deepest live target. -/
theorem toFG_source_le_anchor (hA : LockChain Φ A) {x : Node}
    (hx : Confirmation.deepest Φ (fun x => domain sp A Φ Φ.tree x ∧
      ∃ l ∈ live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ x l.target) = some x) :
    Extends Φ x (anchor sp A Φ t) := by
  obtain ⟨-, l, hl, -, -, hxl⟩ := (Confirmation.deepest_spec hx).1
  exact hxl.trans (live_le_anchor hTree hRoot (live_comparable_of_chain hRoot hA) hl)

end Frame

section Node

variable (hTree : (eraseFrame Φ).tree.Finite)
  (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Φ).tree)
  (hAnch : ∀ y : Node, (∃ B ∈ (eraseFrame Φ).tree, B.root = y.root) →
    Extends (eraseFrame Φ) ⟨(eraseFrame Φ).F.root, .pending⟩ y)
include hTree hRoot hAnch

/-- **Every AC call keeps the chain** in the erased frame it is given. -/
theorem lockChain_step (hA : LockChain (eraseFrame Φ) A) (self : Fin sp.n)
    (c : (epbsAC sp).Call) : LockChain (eraseFrame Φ) ((epbsAC sp).step self A Φ t c).1 := by
  have hE : LockChain (eraseFrame Φ) (eraseState A) := lockChain_of_locks_eq rfl hA
  cases c with
  | tick => exact lockChain_tick hTree hRoot hAnch hE self
  | proposal => exact lockChain_of_locks_eq proposal_locks hE
  | toFG => exact hE
  | message m =>
    exact lockChain_tryHead hTree hRoot hAnch
      (lockChain_optimistic hTree hRoot (lockChain_receive hE m)) self
  | block B =>
    refine lockChain_tryHead hTree hRoot hAnch (lockChain_optimistic hTree hRoot ?_) self
    split
    · exact hE
    · exact lockChain_of_locks_eq rfl hE
  | restart => exact lockChain_of_locks_eq rfl hE

omit hAnch in
/-- **The block handed to `fg_attest` is the beacon of a node below the pre-call anchor.** -/
theorem toFG_le_anchor (hA : LockChain (eraseFrame Φ) A) {B : Beacon sp.n}
    (h : ((epbsAC sp).toFG A Φ t).2 = some B) :
    ∃ x, beacon sp (eraseFrame Φ) x = B ∧
      Extends (eraseFrame Φ) x (anchor sp (eraseState A) (eraseFrame Φ) t) := by
  classical
  change (if joined sp (eraseState A) t then _ else none) = some B at h
  split at h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨x, rfl, toFG_source_le_anchor hTree hRoot (lockChain_of_locks_eq rfl hA) hx⟩
  · contradiction

end Node

end Consensus.EpbsGoldilocks.AC

end
