module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex

/-! # The fast lock of an optimistic record write, through the rest of its event

An optimistic write of `x` pushes the fast lock `⟨x, slot, fast⟩` unclipped. Later AC calls of
the same event keep a lock with target exactly `x`: a selection that re-selects `x` pushes it
again, a call without a selection leaves the locks alone, and a HEAD attempt that votes ends with
a selection. The only clip without a re-push is a HEAD attempt of a node outside the slot's
committee, which returns the walk's unlocked locks; there the lock survives when `x` is in the
call's domain. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- A fast lock of slot `σ` with target exactly `x`, unexpired at `σ`. -/
def LockX (x : Node) (σ : Nat) (L : List Lock) : Prop :=
  ∃ l ∈ L, l.fast = true ∧ l.slot = σ ∧ σ ≤ l.expiry ∧ l.target = x

theorem lockX_iff {x : Node} {σ : Nat} {L : List Lock} :
    LockX x σ L ↔ ∃ l ∈ L, l.fast = true ∧ l.slot = σ ∧ σ ≤ l.expiry ∧ l.target = x := Iff.rfl

/-- An optimistic step that selects nothing or `x` keeps a fast lock on `x` of its slot. -/
theorem lockX_optimistic {x : Node} (h : LockX x (sp.slot t) A.locks)
    (hsel : ∀ y, Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = some y → y = x) :
    LockX x (sp.slot t) (optimistic sp A Φ t).locks := by
  rw [optimistic_locks_eq]
  split
  · exact h
  · rename_i y hy
    exact ⟨_, List.mem_cons_self .., rfl, rfl, slot_le_fastExpiry (by omega), hsel y hy⟩

/-- An optimistic step that selects `x` installs a fast lock on `x` of its slot. -/
theorem lockX_optimistic_of_select {x : Node}
    (hsel : Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = some x) :
    LockX x (sp.slot t) (optimistic sp A Φ t).locks := by
  rw [optimistic_locks_eq, hsel]
  exact ⟨_, List.mem_cons_self .., rfl, rfl, slot_le_fastExpiry (by omega), rfl⟩

/-- A lock on `x` stays live with target exactly `x` when `x` is in the domain. -/
theorem lockX_live {x : Node} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hdom : domain sp A Φ Φ.tree x) (h : LockX x (sp.slot t) A.locks) :
    LockX x (sp.slot t) (live sp A Φ t) := by
  classical
  obtain ⟨l₀, h₀, hf, hs, he, rfl⟩ := h
  have hr : ∃ B ∈ Φ.tree, B.root = l₀.target.root := by
    obtain ⟨B, hB, hBr, -⟩ := hdom
    exact ⟨B, hB.1, hBr⟩
  let p := fun y => domain sp A Φ Φ.tree y ∧ Extends Φ y l₀.target
  have hroots : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    rintro y ⟨⟨B, hB, hr, _⟩, _⟩
    exact ⟨B, hB.1, hr⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree (p := p) ⟨hdom, .refl⟩ hroots
  have hmx : m = l₀.target := extends_antisymm hTree hRoot (Confirmation.deepest_spec hm).1.2
    (Confirmation.extends_deepest hTree hRoot hm ⟨hdom, .refl⟩
      (Or.inr (Confirmation.deepest_spec hm).1.2))
  have he' : sp.slot t ≤ l₀.expiry := hs ▸ he
  refine ⟨{l₀ with target := m}, ?_, hf, hs, he, hmx⟩
  unfold live
  refine List.mem_filterMap.mpr ⟨l₀, h₀, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨he', hr⟩)]
  exact Option.map_eq_some_iff.mpr ⟨m, hm, rfl⟩

/-- Unlocking keeps the live locks of the current slot. -/
theorem lockX_unlock {x : Node} (h : LockX x (sp.slot t) (live sp A Φ t))
    (V : Declaration sp.n Node) :
    LockX x (sp.slot t) (unlock sp A Φ t V (sp.slot t - 1)).locks := by
  classical
  obtain ⟨l, hl, hrest⟩ := h
  refine ⟨l, ?_, hrest⟩
  unfold unlock
  refine List.mem_map.mpr ⟨l, hl, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- **The three outcomes of a HEAD attempt for the locks**: unchanged; the walk's unlocked
locks, for a node outside the slot's committee; or an optimistic step on the state with the
emitted HEAD. -/
theorem tryHead_lock_cases (self : Fin sp.n) :
    (tryHead sp A Φ t self).1.locks = A.locks ∨
      (¬ A.mayHead (sp.slot t) ∧ t ≤ sp.ts (sp.slot t) + sp.Δ ∧ A.voted ≠ sp.slot t ∧
        (tryHead sp A Φ t self).1.locks =
          (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks) ∨
      ∃ h ∈ (tryHead sp A Φ t self).2, ∃ b, h.msg = .head b ∧
        (tryHead sp A Φ t self).1 = optimistic sp (receive sp h.readPoint t h.msg) Φ t := by
  unfold tryHead
  dsimp only
  split
  · exact Or.inl rfl
  rename_i hpre
  have hdl : t ≤ sp.ts (sp.slot t) + sp.Δ := by
    by_contra h; exact hpre (Or.inr (Or.inr (lt_of_not_ge h)))
  have hvo : A.voted ≠ sp.slot t := fun h => hpre (Or.inr (Or.inl h))
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  generalize walk sp A Φ t false = w at hw
  obtain ⟨U, H, d⟩ := w
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  dsimp only
  split
  · exact Or.inl rfl
  split
  · rename_i hm
    exact Or.inr (Or.inl ⟨hm, hdl, hvo, hw⟩)
  · exact Or.inr (Or.inr ⟨_, List.mem_singleton_self _, _, rfl, rfl⟩)

/-- **A HEAD attempt keeps a fast lock on `x`** when its emitted HEAD re-selects `x` and, for a
node outside the slot's committee, `x` is in the domain. -/
theorem lockX_tryHead {x : Node} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (self : Fin sp.n)
    (h : LockX x (sp.slot t) A.locks)
    (hsel : ∀ e ∈ (tryHead sp A Φ t self).2, ∀ b, e.msg = .head b →
      let U := receive sp e.readPoint t e.msg
      Confirmation.optimisticSelect sp Φ t (joined sp U t) (veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x)
    (hdom : ¬ A.mayHead (sp.slot t) → t ≤ sp.ts (sp.slot t) + sp.Δ → A.voted ≠ sp.slot t →
      domain sp A Φ Φ.tree x) :
    LockX x (sp.slot t) (tryHead sp A Φ t self).1.locks := by
  rcases tryHead_lock_cases (A := A) (Φ := Φ) (t := t) self with hl | ⟨hm, hdl, hvo, hl⟩ |
      ⟨e, he, b, hb, hR⟩
  · exact hl ▸ h
  · exact hl ▸ lockX_unlock (lockX_live hTree hRoot (hdom hm hdl hvo) h) _
  · rw [hR]
    exact lockX_optimistic_of_select (hsel e he b hb)

theorem optimistic_mayHead (U : State sp.n) : (optimistic sp U Φ t).mayHead = U.mayHead := by
  classical
  unfold optimistic record
  dsimp only
  split_ifs <;> split <;> (try split_ifs) <;> rfl

theorem receive_mayHead (U : State sp.n) (m : Message sp.n) :
    (receive sp U t m).mayHead = U.mayHead := by
  cases m <;> simp only [receive] <;> (try split_ifs) <;> rfl

theorem optimistic_voted (U : State sp.n) : (optimistic sp U Φ t).voted = U.voted := by
  classical
  unfold optimistic record
  dsimp only
  split_ifs <;> split <;> (try split_ifs) <;> rfl

theorem receive_voted (U : State sp.n) (m : Message sp.n) :
    (receive sp U t m).voted = U.voted := by
  cases m <;> simp only [receive] <;> (try split_ifs) <;> rfl

theorem tick_eq_tryHead (self : Fin sp.n) (hj : joined sp A t)
    (hh : t = sp.ts (sp.slot t) + sp.Δ) : tick sp A Φ t self = tryHead sp A Φ t self := by
  unfold tick
  simp only [hj, not_true_eq_false, ↓reduceIte, eq_true hh]

theorem tick_eq_self (self : Fin sp.n)
    (h : ¬ joined sp A t ∨ (t ≠ sp.ts (sp.slot t) + sp.Δ ∧ t ≠ sp.ts (sp.slot t) + 2 * sp.Δ)) :
    tick sp A Φ t self = (A, []) := by
  unfold tick
  rcases h with h | ⟨h1, h2⟩
  · simp only [h, not_false_eq_true, ↓reduceIte]
  · by_cases hj : joined sp A t
    · simp only [hj, not_true_eq_false, ↓reduceIte, eq_false h1, eq_false h2]
    · simp only [hj, not_false_eq_true, ↓reduceIte]

open Classical in
/-- **One AC call before the regular phase keeps a fast lock on `x` of its slot**, when every
selection on the call's inbound input is `x` (or nothing), every emitted HEAD re-selects `x`, and,
for a node outside the slot's committee, `x` is in the domain of every state growing the call's
payload. -/
theorem lockX_step {Ψ : Frame sp.n} {x : Node} (hTree : (eraseFrame Ψ).tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree) (self : Fin sp.n)
    (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) (c : (epbsAC sp).Call)
    (h : LockX x (sp.slot t) A.locks)
    (hsel1 : ∀ U, ((∃ m, c = .message m ∧ U = receive sp (eraseState A) t m) ∨
        (∃ B, c = .block B ∧
          U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
            eraseState A else
            {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}))) →
      ∀ y, Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
        (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some y → y = x)
    (hsel2 : ∀ e ∈ ((epbsAC sp).step self A Ψ t c).2, ∀ b, e.msg = .head b →
      let U := receive sp e.readPoint t e.msg
      Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
        (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some x)
    (hdom : ¬ A.mayHead (sp.slot t) → t ≤ sp.ts (sp.slot t) + sp.Δ → A.voted ≠ sp.slot t →
      ∀ A' : State sp.n, GrowsPayload (eraseState A) A' →
        domain sp A' (eraseFrame Ψ) (eraseFrame Ψ).tree x) :
    LockX x (sp.slot t) ((epbsAC sp).step self A Ψ t c).1.locks := by
  classical
  have hE : LockX x (sp.slot t) (eraseState A).locks := h
  have hne : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ := ne_of_lt ht
  cases c with
  | tick =>
    change LockX x (sp.slot t) (tick sp (eraseState A) (eraseFrame Ψ) t self).1.locks
    change ∀ e ∈ (tick sp (eraseState A) (eraseFrame Ψ) t self).2, _ at hsel2
    by_cases hj : joined sp (eraseState A) t
    · by_cases hh : t = sp.ts (sp.slot t) + sp.Δ
      · rw [tick_eq_tryHead self hj hh] at hsel2 ⊢
        exact lockX_tryHead hTree hRoot self hE hsel2
          fun hm hdl hvo => hdom hm hdl hvo _ (GrowsPayload.refl _)
      · rw [tick_eq_self self (Or.inr ⟨hh, hne⟩)]
        exact hE
    · rw [tick_eq_self self (Or.inl hj)]
      exact hE
  | proposal =>
    obtain ⟨l, hl, hrest⟩ := hE
    exact ⟨l, by
      change l ∈ (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.locks
      rw [proposal_locks]; exact hl, hrest⟩
  | toFG => exact hE
  | message m =>
    have hg := receive_growsPayload (sp := sp) (A := eraseState A) (t := t) m
    have hO : LockX x (sp.slot t)
        (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t).locks :=
      lockX_optimistic (by rw [(receive_locks m).1]; exact hE)
        (hsel1 _ (Or.inl ⟨m, rfl, rfl⟩))
    have hmA : (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t).mayHead =
        A.mayHead := (optimistic_mayHead _).trans (receive_mayHead _ m)
    have hvA : (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t).voted =
        A.voted := (optimistic_voted _).trans (receive_voted _ m)
    exact lockX_tryHead hTree hRoot self hO hsel2
      fun hm hdl hvo => hdom (hmA ▸ hm) hdl (hvA ▸ hvo) _ (hg.trans optimistic_growsPayload)
  | block B =>
    have hg : GrowsPayload (eraseState A) (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) := by
      split <;> exact growsPayload_iff.mpr ⟨fun _ h => h, fun _ h => h⟩
    have hO := lockX_optimistic (Φ := eraseFrame Ψ) (t := t) (x := x)
      (A := if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then
        eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (by split <;> exact hE) (hsel1 _ (Or.inr ⟨B, rfl, rfl⟩))
    have hmA : (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
        (eraseFrame Ψ) t).mayHead = A.mayHead :=
      (optimistic_mayHead _).trans (by split <;> rfl)
    have hvA : (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
        (eraseFrame Ψ) t).voted = A.voted :=
      (optimistic_voted _).trans (by split <;> rfl)
    exact lockX_tryHead hTree hRoot self hO hsel2
      fun hm hdl hvo => hdom (hmA ▸ hm) hdl (hvA ▸ hvo) _ (hg.trans optimistic_growsPayload)
  | restart => exact hE

/-- A HEAD attempt that emits ends with the optimistic step on its emission's state. -/
theorem tryHead_emit (self : Fin sp.n) :
    ∀ h ∈ (tryHead sp A Φ t self).2,
      (tryHead sp A Φ t self).1 = optimistic sp (receive sp h.readPoint t h.msg) Φ t := by
  unfold tryHead
  dsimp only
  split
  · intro h hh; cases hh
  generalize walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  dsimp only
  split
  · intro h hh; cases hh
  split
  · intro h hh; cases hh
  · intro h hh
    obtain rfl := List.mem_singleton.mp hh
    rfl

/-- **An AC call before the regular phase that emits a HEAD ends with the optimistic step on
that emission's state.** -/
theorem step_head_emit {Ψ : Frame sp.n} (self : Fin sp.n)
    (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) (c : (epbsAC sp).Call) :
    ∀ h ∈ ((epbsAC sp).step self A Ψ t c).2, ((epbsAC sp).step self A Ψ t c).1 =
      optimistic sp (receive sp h.readPoint t h.msg) (eraseFrame Ψ) t := by
  have hne : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ := ne_of_lt ht
  cases c with
  | tick =>
    change ∀ h ∈ (tick sp (eraseState A) (eraseFrame Ψ) t self).2,
      (tick sp (eraseState A) (eraseFrame Ψ) t self).1 = _
    by_cases hj : joined sp (eraseState A) t
    · by_cases hh : t = sp.ts (sp.slot t) + sp.Δ
      · rw [tick_eq_tryHead self hj hh]
        exact tryHead_emit self
      · rw [tick_eq_self self (Or.inr ⟨hh, hne⟩)]
        intro h hh; cases hh
    · rw [tick_eq_self self (Or.inl hj)]
      intro h hh; cases hh
  | proposal => intro h hh; cases hh
  | toFG => intro h hh; cases hh
  | message m => exact tryHead_emit self
  | block B => exact tryHead_emit self
  | restart => intro h hh; cases hh

open Classical in
/-- **An AC call whose inbound optimistic step selects `x` keeps a fast lock on `x`** through
its HEAD attempt, as in `lockX_step`. -/
theorem lockX_step_inbound {Ψ : Frame sp.n} {x : Node} (hTree : (eraseFrame Ψ).tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (U : State sp.n)
    (hU : (∃ m, c = .message m ∧ U = receive sp (eraseState A) t m) ∨
      (∃ B, c = .block B ∧
        U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
          eraseState A else
          {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})))
    (hsel : Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
      (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some x)
    (hsel2 : ∀ e ∈ ((epbsAC sp).step self A Ψ t c).2, ∀ b, e.msg = .head b →
      let U := receive sp e.readPoint t e.msg
      Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
        (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some x)
    (hdom : ¬ A.mayHead (sp.slot t) → t ≤ sp.ts (sp.slot t) + sp.Δ → A.voted ≠ sp.slot t →
      ∀ A' : State sp.n, GrowsPayload (eraseState A) A' →
        domain sp A' (eraseFrame Ψ) (eraseFrame Ψ).tree x) :
    LockX x (sp.slot t) ((epbsAC sp).step self A Ψ t c).1.locks := by
  rcases hU with ⟨m, rfl, rfl⟩ | ⟨B, rfl, rfl⟩
  · have hg := receive_growsPayload (sp := sp) (A := eraseState A) (t := t) m
    have hmA : (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t).mayHead =
        A.mayHead := (optimistic_mayHead _).trans (receive_mayHead _ m)
    have hvA : (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t).voted =
        A.voted := (optimistic_voted _).trans (receive_voted _ m)
    exact lockX_tryHead hTree hRoot self (lockX_optimistic_of_select hsel) hsel2
      fun hm hdl hvo => hdom (hmA ▸ hm) hdl (hvA ▸ hvo) _ (hg.trans optimistic_growsPayload)
  · have hg : GrowsPayload (eraseState A) (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) := by
      split <;> exact growsPayload_iff.mpr ⟨fun _ h => h, fun _ h => h⟩
    have hmA : (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
        (eraseFrame Ψ) t).mayHead = A.mayHead :=
      (optimistic_mayHead _).trans (by split <;> rfl)
    have hvA : (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
        (eraseFrame Ψ) t).voted = A.voted :=
      (optimistic_voted _).trans (by split <;> rfl)
    exact lockX_tryHead hTree hRoot self (lockX_optimistic_of_select hsel) hsel2
      fun hm hdl hvo => hdom (hmA ▸ hm) hdl (hvA ▸ hvo) _ (hg.trans optimistic_growsPayload)

/-! ### A lock with any property kept by one AC call

The same three outcomes, for a lock with a property `P`: a re-pushed selection must have `P` for
every unexpired expiry, and the off-committee clip must leave a live lock with `P` of the slot. -/

/-- An optimistic step keeps a lock with `P` when every selection's pushed lock has `P`. -/
theorem lockP_optimistic {P : Lock → Prop} (h : ∃ l ∈ A.locks, P l)
    (hsel : ∀ y, Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = some y → ∀ e, sp.slot t ≤ e → P ⟨y, sp.slot t, true, e⟩) :
    ∃ l ∈ (optimistic sp A Φ t).locks, P l := by
  rw [optimistic_locks_eq]
  split
  · exact h
  · rename_i y hy
    exact ⟨_, List.mem_cons_self .., hsel y hy _ (slot_le_fastExpiry (by omega))⟩

/-- An optimistic step that selects `y` pushes a lock with `P` when `P` holds of `y`'s lock. -/
theorem lockP_optimistic_of_select {P : Lock → Prop} {y : Node}
    (hsel : Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = some y) (hP : ∀ e, sp.slot t ≤ e → P ⟨y, sp.slot t, true, e⟩) :
    ∃ l ∈ (optimistic sp A Φ t).locks, P l := by
  rw [optimistic_locks_eq, hsel]
  exact ⟨_, List.mem_cons_self .., hP _ (slot_le_fastExpiry (by omega))⟩

/-- Unlocking keeps a live lock of the current slot. -/
theorem lockP_unlock {P : Lock → Prop} (h : ∃ l ∈ live sp A Φ t, P l ∧ l.slot = sp.slot t)
    (V : Declaration sp.n Node) : ∃ l ∈ (unlock sp A Φ t V (sp.slot t - 1)).locks, P l := by
  classical
  obtain ⟨l, hl, hP, hs⟩ := h
  refine ⟨l, ?_, hP⟩
  unfold unlock
  refine List.mem_map.mpr ⟨l, hl, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- **A HEAD attempt keeps a lock with `P`** when its emitted HEAD selects a node whose pushed lock
has `P` and, for a node outside the slot's committee before the deadline and its vote, a live lock
with `P` of the slot remains. -/
theorem lockP_tryHead {P : Lock → Prop} (self : Fin sp.n) (h : ∃ l ∈ A.locks, P l)
    (hsel : ∀ e ∈ (tryHead sp A Φ t self).2, ∀ b, e.msg = .head b →
      let U := receive sp e.readPoint t e.msg
      ∃ y, Confirmation.optimisticSelect sp Φ t (joined sp U t) (veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some y ∧ ∀ ex, sp.slot t ≤ ex → P ⟨y, sp.slot t, true, ex⟩)
    (hclip : ¬ A.mayHead (sp.slot t) → t ≤ sp.ts (sp.slot t) + sp.Δ → A.voted ≠ sp.slot t →
      ∃ l ∈ live sp A Φ t, P l ∧ l.slot = sp.slot t) :
    ∃ l ∈ (tryHead sp A Φ t self).1.locks, P l := by
  rcases tryHead_lock_cases (A := A) (Φ := Φ) (t := t) self with hl | ⟨hm, hdl, hvo, hl⟩ |
      ⟨e, he, b, hb, hR⟩
  · exact hl ▸ h
  · exact hl ▸ lockP_unlock (hclip hm hdl hvo) _
  · rw [hR]
    obtain ⟨y, hy, hP⟩ := hsel e he b hb
    exact lockP_optimistic_of_select hy hP

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: later selections of the write's event re-select `x`.** In `v`'s event `a`,
from the AC entry `p` on: every optimistic selection of a later entry is `x` or nothing, and
every emitted HEAD's selection is `x`. -/
def SelectionStable (r : (epbsSystem ep V).Run) (v : V) (a p : Nat) (x : Node) : Prop :=
  ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
    (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
    let sp := Family.params (Reads.atCut r v a)
    let t := evtTime r a
    let Φ := eraseFrame ℓ'.frame
    (p < p' → ∀ U, OptimisticInput e' ℓ' t U → ∀ y, Confirmation.optimisticSelect sp Φ t
      (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some y → y = x) ∧
    ∀ h ∈ ℓ'.emits, ∀ b, h.msg = .head b →
      let U := AC.receive sp h.readPoint t h.msg
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x

theorem selectionStable_iff {v : V} {a p : Nat} {x : Node} : SelectionStable r v a p x ↔
    ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
      (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
      let sp := Family.params (Reads.atCut r v a)
      let t := evtTime r a
      let Φ := eraseFrame ℓ'.frame
      (p < p' → ∀ U, OptimisticInput e' ℓ' t U → ∀ y, Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some y → y = x) ∧
      ∀ h ∈ ℓ'.emits, ∀ b, h.msg = .head b →
        let U := AC.receive sp h.readPoint t h.msg
        Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some x :=
  Iff.rfl

/-- **Named input (P2): the write's node outside the slot's committee keeps `x` in its domain.**
In `v`'s event `a`, from the AC entry `p` on, an entry strictly before the slot's HEAD deadline,
whose node may not HEAD in the slot and has not voted in it, has `x` in the domain of its frame
for every state growing its payload. -/
def WriteDomain (r : (epbsSystem ep V).Run) (v : V) (a p : Nat) (x : Node) : Prop :=
  ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
    (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
    ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
    evtTime r a < (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
      (Family.params (Reads.atCut r v a)).Δ →
    e'.acPre.voted ≠ (Family.params (Reads.atCut r v a)).slot (evtTime r a) →
    ∀ A', AC.GrowsPayload (eraseState e'.acPre) A' →
      AC.domain (Family.params (Reads.atCut r v a)) A' (eraseFrame ℓ'.frame)
        (eraseFrame ℓ'.frame).tree x

theorem writeDomain_iff {v : V} {a p : Nat} {x : Node} : WriteDomain r v a p x ↔
    ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
      (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
      ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
      evtTime r a < (Family.params (Reads.atCut r v a)).ts
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
        (Family.params (Reads.atCut r v a)).Δ →
      e'.acPre.voted ≠ (Family.params (Reads.atCut r v a)).slot (evtTime r a) →
      ∀ A', AC.GrowsPayload (eraseState e'.acPre) A' →
        AC.domain (Family.params (Reads.atCut r v a)) A' (eraseFrame ℓ'.frame)
          (eraseFrame ℓ'.frame).tree x :=
  Iff.rfl

/-- **Named residual: the write's node outside the slot's committee at the HEAD deadline instant
keeps `x` in its domain.** As `WriteDomain`, at an event at exactly the slot's HEAD deadline
`ts(slot) + Δ`, where the HEAD attempt of a node that has not voted still runs and returns the
walk's unlocked locks. No claim is made about it here. -/
def DeadlineClip (r : (epbsSystem ep V).Run) (v : V) (a p : Nat) (x : Node) : Prop :=
  ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
    (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
    ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
    evtTime r a = (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
      (Family.params (Reads.atCut r v a)).Δ →
    e'.acPre.voted ≠ (Family.params (Reads.atCut r v a)).slot (evtTime r a) →
    ∀ A', AC.GrowsPayload (eraseState e'.acPre) A' →
      AC.domain (Family.params (Reads.atCut r v a)) A' (eraseFrame ℓ'.frame)
        (eraseFrame ℓ'.frame).tree x

theorem deadlineClip_iff {v : V} {a p : Nat} {x : Node} : DeadlineClip r v a p x ↔
    ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
      (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
      ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
      evtTime r a = (Family.params (Reads.atCut r v a)).ts
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
        (Family.params (Reads.atCut r v a)).Δ →
      e'.acPre.voted ≠ (Family.params (Reads.atCut r v a)).slot (evtTime r a) →
      ∀ A', AC.GrowsPayload (eraseState e'.acPre) A' →
        AC.domain (Family.params (Reads.atCut r v a)) A' (eraseFrame ℓ'.frame)
          (eraseFrame ℓ'.frame).tree x :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- **An optimistic selection of `x` leaves a fast lock on `x` at the end of its event.** An
optimistic selection of `x` on an input of `v`'s AC entry `p` of event `a` (`OptimisticInput`)
leaves `⟨x, slot, fast⟩` among `v`'s locks at cut `a + 1`, given `SelectionStable`,
`WriteDomain` and `DeadlineClip` from `p` on. -/
theorem optimistic_select_held (hv : (epbsSystem ep V).Valid r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x : Node}
    {U : State (Fintype.card V)} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a) (AC.joined (Family.params (Reads.atCut r v a)) U
        (evtTime r a)) (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame)
        (evtTime r a)) (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some x)
    (hS : SelectionStable r v a p x) (hD : WriteDomain r v a p x)
    (hDC : DeadlineClip r v a p x) :
    AC.LockX x ((Family.params (Reads.atCut r v a)).slot (evtTime r a))
      (Reads.atCut r v (a + 1)).node.ac.locks := by
  classical
  let sp := Family.params (Reads.atCut r v a)
  let t := evtTime r a
  have ht : t < sp.ts (sp.slot t) + 2 * sp.Δ := by
    unfold Confirmation.optimisticSelect at hsel
    dsimp only at hsel
    split at hsel
    · rename_i hcnd
      exact hcnd.2.2
    · cases hsel
  have hp : p < (eventLog r v a).length := (List.getElem?_eq_some_iff.mp he).1
  -- the frame of every logged AC call is a reachable store's
  have frame {q : Nat} {e : LogEntry sp} {ℓ' : Goldilocks.ACLabel (epbsAC sp)}
      (he' : (eventLog r v a)[q]? = some e) (hc' : e.cut = .ac ℓ') :
      (eraseFrame ℓ'.frame).tree.Finite ∧
        Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame ℓ'.frame).tree := by
    have hr := reachable_fgBeforeCall (r := r) v a q
    rw [acCall_frame_eq_replay he' hc']
    exact ⟨AC.erase_finite hr, AC.erase_injOn hr⟩
  obtain ⟨hend, -⟩ := eventLog_locks_forward (r := r) (y := v) (j := a)
    (P := fun q L => p < q → AC.LockX x (sp.slot t) L) (fun h => absurd h (Nat.not_lt_zero _))
    (fun q e he' hP hq => by
      have hmem := List.mem_of_getElem? he'
      rcases Nat.lt_or_ge p q with hpq | hqp
      · -- a later entry keeps the lock
        have hpre := hP hpq
        cases hce : e.cut with
        | fg f => rw [eventLog_fg_locks hmem hce]; exact hpre
        | ac ℓ' =>
          obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hce
          obtain ⟨hT, hR⟩ := frame he' hce
          obtain ⟨hS1, hS2⟩ := hS q e ℓ' hpq.le he' hce
          have hpost := AC.lockX_step (A := e.acPre) (t := t) hT hR self ht ℓ'.call hpre
            (fun U' hU' y hy => hS1 hpq U' (by
              rcases hU' with ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩
              · exact Or.inr (Or.inl ⟨m, hm, rfl⟩)
              · exact Or.inr (Or.inr ⟨B, hB, rfl⟩)) y hy)
            (by rw [hstep]; exact hS2)
            (fun hm hdl hvo => (lt_or_eq_of_le hdl).elim (hD q e ℓ' hpq.le he' hce hm · hvo)
              (hDC q e ℓ' hpq.le he' hce hm · hvo))
          rw [hstep] at hpost
          exact hpost
      · -- the selecting entry
        have hqp' : q = p := by omega
        subst q
        obtain rfl : e = en := Option.some.inj (he'.symm.trans he)
        obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hc
        obtain ⟨hT, hR⟩ := frame he hc
        obtain ⟨-, hS2⟩ := hS p e ℓ le_rfl he hc
        rcases hU with ⟨h, hh, b, hb, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩
        · have hfin := AC.step_head_emit (A := e.acPre) (Ψ := ℓ.frame) self ht ℓ.call h
            (by rw [hstep]; exact hh)
          rw [hstep] at hfin
          rw [show e.acPost = _ from hfin]
          exact AC.lockX_optimistic_of_select hsel
        · have hpost := AC.lockX_step_inbound (A := e.acPre) (t := t) hT hR self ℓ.call _
            (Or.inl ⟨m, hm, rfl⟩) hsel (by rw [hstep]; exact hS2)
            (fun hm' hdl hvo => (lt_or_eq_of_le hdl).elim (hD p e ℓ le_rfl he hc hm' · hvo)
              (hDC p e ℓ le_rfl he hc hm' · hvo))
          rw [hstep] at hpost
          exact hpost
        · have hpost := AC.lockX_step_inbound (A := e.acPre) (t := t) hT hR self ℓ.call _
            (Or.inr ⟨B, hB, rfl⟩) hsel (by rw [hstep]; exact hS2)
            (fun hm' hdl hvo => (lt_or_eq_of_le hdl).elim (hD p e ℓ le_rfl he hc hm' · hvo)
              (hDC p e ℓ le_rfl he hc hm' · hvo))
          rw [hstep] at hpost
          exact hpost)
  exact hend hp

end Consensus.EpbsGoldilocks

end
