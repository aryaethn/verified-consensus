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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

/-! # The fast lock of an optimistic selection, through the rest of its event

An optimistic selection of `x` pushes the fast lock `⟨x, slot, fast⟩` unclipped. Later AC calls of
the same event keep a fast lock whose target extends `x`: a later selection extending `x` pushes
its own lock, a call without a selection leaves the locks alone, and a HEAD attempt that votes
ends with a selection. The only clip without a re-push is a HEAD attempt of a node outside the
slot's committee, before its vote and the HEAD deadline, which returns the walk's unlocked locks;
there a lock above `x` stays live when `x` is in the call's domain. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **The three outcomes of a HEAD attempt for the locks**: unchanged; the walk's unlocked
locks, for a node outside the slot's committee; or an optimistic step on the state with the
emitted HEAD. -/
theorem tryHead_lock_cases (self : Fin sp.n) :
    (tryHead sp A Φ t self).1.locks = A.locks ∨
      (¬ A.mayHead (sp.slot t) ∧ joined sp A t ∧ t ≤ sp.ts (sp.slot t) + sp.Δ ∧
        A.voted ≠ sp.slot t ∧
        (tryHead sp A Φ t self).1.locks =
          (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks) ∨
      ∃ h ∈ (tryHead sp A Φ t self).2, ∃ b, h.msg = .head b ∧
        (tryHead sp A Φ t self).1 = optimistic sp (receive sp h.readPoint t h.msg) Φ t := by
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  unfold tryHead
  dsimp -zeta only
  generalize walk sp A Φ t false = w at hw
  obtain ⟨U, H, d⟩ := w
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  extract_lets
  split
  · exact Or.inl rfl
  rename_i hpre
  have hdl : t ≤ sp.ts (sp.slot t) + sp.Δ := by
    by_contra h; exact hpre (Or.inr (Or.inr (lt_of_not_ge h)))
  have hvo : A.voted ≠ sp.slot t := fun h => hpre (Or.inr (Or.inl h))
  have hjo : joined sp A t := by
    by_contra h; exact hpre (Or.inl h)
  split
  · exact Or.inl rfl
  split
  · rename_i hm
    exact Or.inr (Or.inl ⟨hm, hjo, hdl, hvo, hw⟩)
  · exact Or.inr (Or.inr ⟨_, List.mem_singleton_self _, _, rfl, rfl⟩)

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

theorem optimistic_restartTime (U : State sp.n) :
    (optimistic sp U Φ t).restartTime = U.restartTime := by
  classical
  unfold optimistic record
  dsimp only
  split_ifs <;> split <;> (try split_ifs) <;> rfl

theorem receive_restartTime (U : State sp.n) (m : Message sp.n) :
    (receive sp U t m).restartTime = U.restartTime := by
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

/-! ### A lock with any property kept by one AC call

The same three outcomes, for a lock with a property `P`: a re-pushed selection must have `P` for
every unexpired expiry, and the off-committee clip must leave a live lock with `P` of the slot. -/

/-- A fast lock written in the current slot expires at least two slots later. -/
theorem slot_add_two_le_fastExpiry (A : State sp.n) :
    sp.slot t + 2 ≤ fastExpiry sp A Φ t (sp.slot t) := by
  unfold fastExpiry
  dsimp only
  have hk := sp.two_le_k
  have hc := sp.two_le_c
  apply le_min (by omega)
  cases hm : (((live sp A Φ t).filter fun l => l.fast && l.slot < sp.slot t).map
      Lock.expiry).max? with
  | none => exact Nat.add_le_add_left hc _
  | some m =>
    simp only [Option.elim_some]
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.max?_mem hm)
    obtain ⟨l₀, -, he, -, -, -, hx, -⟩ := mem_live (List.mem_filter.mp hl).1
    rw [hx]
    omega

/-- An optimistic step keeps a lock with `P` when every selection's pushed lock has `P`. -/
theorem lockP_optimistic {P : Lock → Prop} (h : ∃ l ∈ A.locks, P l)
    (hsel : ∀ y, Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = some y → ∀ e, sp.slot t + 2 ≤ e → P ⟨y, sp.slot t, true, e⟩) :
    ∃ l ∈ (optimistic sp A Φ t).locks, P l := by
  rw [optimistic_locks_eq]
  split
  · exact h
  · rename_i y hy
    exact ⟨_, List.mem_cons_self .., hsel y hy _ (slot_add_two_le_fastExpiry (A := _))⟩

/-- An optimistic step that selects `y` pushes a lock with `P` when `P` holds of `y`'s lock. -/
theorem lockP_optimistic_of_select {P : Lock → Prop} {y : Node}
    (hsel : Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = some y)
    (hP : ∀ e, sp.slot t + 2 ≤ e → P ⟨y, sp.slot t, true, e⟩) :
    ∃ l ∈ (optimistic sp A Φ t).locks, P l := by
  rw [optimistic_locks_eq, hsel]
  exact ⟨_, List.mem_cons_self .., hP _ (slot_add_two_le_fastExpiry (A := _))⟩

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
        (U.headView Φ (sp.slot t) ⊤) = some y ∧
        ∀ ex, sp.slot t + 2 ≤ ex → P ⟨y, sp.slot t, true, ex⟩)
    (hclip : ¬ A.mayHead (sp.slot t) → joined sp A t → t ≤ sp.ts (sp.slot t) + sp.Δ →
      A.voted ≠ sp.slot t → ∃ l ∈ live sp A Φ t, P l ∧ l.slot = sp.slot t) :
    ∃ l ∈ (tryHead sp A Φ t self).1.locks, P l := by
  rcases tryHead_lock_cases (A := A) (Φ := Φ) (t := t) self with hl | ⟨hm, hjo, hdl, hvo, hl⟩ |
      ⟨e, he, b, hb, hR⟩
  · exact hl ▸ h
  · exact hl ▸ lockP_unlock (hclip hm hjo hdl hvo) _
  · rw [hR]
    obtain ⟨y, hy, hP⟩ := hsel e he b hb
    exact lockP_optimistic_of_select hy hP

open Classical in
/-- **One AC call before the regular phase keeps a lock with `P`**: every inbound selection's
pushed lock has `P`, every emitted HEAD selects a node whose
pushed lock has `P`, and the off-committee clip leaves a live lock with `P` of the slot. -/
theorem lockP_step {Ψ : Frame sp.n} {P : Lock → Prop} (self : Fin sp.n)
    (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) (c : (epbsAC sp).Call) (h : ∃ l ∈ A.locks, P l)
    (hsel1 : ∀ U, ((∃ m, c = .message m ∧ U = receive sp (eraseState A) t m) ∨
        (∃ B, c = .block B ∧
          U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
            eraseState A else
            { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks }))) →
      ∀ y, Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
        (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some y →
      ∀ e, sp.slot t + 2 ≤ e → P ⟨y, sp.slot t, true, e⟩)
    (hsel2 : ∀ e ∈ ((epbsAC sp).step self A Ψ t c).2, ∀ b, e.msg = .head b →
      let U := receive sp e.readPoint t e.msg
      ∃ y, Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
        (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some y ∧
        ∀ ex, sp.slot t + 2 ≤ ex → P ⟨y, sp.slot t, true, ex⟩)
    (hclip : ¬ A.mayHead (sp.slot t) → joined sp (eraseState A) t →
      t ≤ sp.ts (sp.slot t) + sp.Δ → A.voted ≠ sp.slot t →
      ∀ A' : State sp.n, GrowsPayload (eraseState A) A' → (∃ l ∈ A'.locks, P l) →
        ∃ l ∈ live sp A' (eraseFrame Ψ) t, P l ∧ l.slot = sp.slot t) :
    ∃ l ∈ ((epbsAC sp).step self A Ψ t c).1.locks, P l := by
  classical
  have hE : ∃ l ∈ (eraseState A).locks, P l := h
  have hne : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ := ne_of_lt ht
  cases c with
  | tick =>
    change ∃ l ∈ (tick sp (eraseState A) (eraseFrame Ψ) t self).1.locks, P l
    change ∀ e ∈ (tick sp (eraseState A) (eraseFrame Ψ) t self).2, _ at hsel2
    by_cases hj : joined sp (eraseState A) t
    · by_cases hh : t = sp.ts (sp.slot t) + sp.Δ
      · rw [tick_eq_tryHead self hj hh] at hsel2 ⊢
        exact lockP_tryHead self hE hsel2
          fun hm hjo hdl hvo => hclip hm hjo hdl hvo _ (GrowsPayload.refl _) hE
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
    have hO : ∃ l ∈ (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t).locks, P l :=
      lockP_optimistic (by rw [(receive_locks m).1]; exact hE)
        (hsel1 _ (Or.inl ⟨m, rfl, rfl⟩))
    have hmA : (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t).mayHead =
        A.mayHead := (optimistic_mayHead _).trans (receive_mayHead _ m)
    have hvA : (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t).voted =
        A.voted := (optimistic_voted _).trans (receive_voted _ m)
    have hjA : joined sp (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t) t =
        joined sp (eraseState A) t := by
      unfold joined; rw [optimistic_restartTime]
      exact congrArg (· ≤ _) (receive_restartTime _ m)
    exact lockP_tryHead self hO hsel2 fun hm hjo hdl hvo =>
      hclip (hmA ▸ hm) (hjA ▸ hjo) hdl (hvA ▸ hvo) _ (hg.trans optimistic_growsPayload) hO
  | block B =>
    have hg : GrowsPayload (eraseState A) (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks }) := by
      split <;> exact growsPayload_iff.mpr ⟨fun _ h => h, fun _ h => h⟩
    have hO := lockP_optimistic (Φ := eraseFrame Ψ) (t := t) (P := P)
      (A := if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then
        eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks })
      (by split <;> exact hE) (hsel1 _ (Or.inr ⟨B, rfl, rfl⟩))
    have hmA : (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks })
        (eraseFrame Ψ) t).mayHead = A.mayHead :=
      (optimistic_mayHead _).trans (by split <;> rfl)
    have hvA : (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks })
        (eraseFrame Ψ) t).voted = A.voted :=
      (optimistic_voted _).trans (by split <;> rfl)
    have hjA : joined sp (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks })
        (eraseFrame Ψ) t) t = joined sp (eraseState A) t := by
      unfold joined; rw [optimistic_restartTime]; split <;> rfl
    exact lockP_tryHead self hO hsel2 fun hm hjo hdl hvo =>
      hclip (hmA ▸ hm) (hjA ▸ hjo) hdl (hvA ▸ hvo) _ (hg.trans optimistic_growsPayload) hO
  | restart => exact hE

open Classical in
/-- **An AC call whose inbound optimistic step selects `y` keeps a lock with `P`** through its
HEAD attempt, when `y`'s pushed lock has `P` (as `lockP_step`). -/
theorem lockP_step_inbound {Ψ : Frame sp.n} {P : Lock → Prop} (self : Fin sp.n)
    (c : (epbsAC sp).Call) (U : State sp.n) {y : Node}
    (hU : (∃ m, c = .message m ∧ U = receive sp (eraseState A) t m) ∨
      (∃ B, c = .block B ∧
        U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
          eraseState A else
          { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks })))
    (hsel : Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
      (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some y)
    (hP : ∀ e, sp.slot t + 2 ≤ e → P ⟨y, sp.slot t, true, e⟩)
    (hsel2 : ∀ e ∈ ((epbsAC sp).step self A Ψ t c).2, ∀ b, e.msg = .head b →
      let U := receive sp e.readPoint t e.msg
      ∃ y, Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
        (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some y ∧
        ∀ ex, sp.slot t + 2 ≤ ex → P ⟨y, sp.slot t, true, ex⟩)
    (hclip : ¬ A.mayHead (sp.slot t) → joined sp (eraseState A) t →
      t ≤ sp.ts (sp.slot t) + sp.Δ → A.voted ≠ sp.slot t →
      ∀ A' : State sp.n, GrowsPayload (eraseState A) A' → (∃ l ∈ A'.locks, P l) →
        ∃ l ∈ live sp A' (eraseFrame Ψ) t, P l ∧ l.slot = sp.slot t) :
    ∃ l ∈ ((epbsAC sp).step self A Ψ t c).1.locks, P l := by
  rcases hU with ⟨m, rfl, rfl⟩ | ⟨B, rfl, rfl⟩
  · have hg := receive_growsPayload (sp := sp) (A := eraseState A) (t := t) m
    have hmA : (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t).mayHead =
        A.mayHead := (optimistic_mayHead _).trans (receive_mayHead _ m)
    have hvA : (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t).voted =
        A.voted := (optimistic_voted _).trans (receive_voted _ m)
    have hjA : joined sp (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t) t =
        joined sp (eraseState A) t := by
      unfold joined; rw [optimistic_restartTime]
      exact congrArg (· ≤ _) (receive_restartTime _ m)
    have hO := lockP_optimistic_of_select hsel hP
    exact lockP_tryHead self hO hsel2 fun hm hjo hdl hvo =>
      hclip (hmA ▸ hm) (hjA ▸ hjo) hdl (hvA ▸ hvo) _ (hg.trans optimistic_growsPayload) hO
  · have hg : GrowsPayload (eraseState A) (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks }) := by
      split <;> exact growsPayload_iff.mpr ⟨fun _ h => h, fun _ h => h⟩
    have hmA : (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks })
        (eraseFrame Ψ) t).mayHead = A.mayHead :=
      (optimistic_mayHead _).trans (by split <;> rfl)
    have hvA : (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks })
        (eraseFrame Ψ) t).voted = A.voted :=
      (optimistic_voted _).trans (by split <;> rfl)
    have hjA : joined sp (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks })
        (eraseFrame Ψ) t) t = joined sp (eraseState A) t := by
      unfold joined; rw [optimistic_restartTime]; split <;> rfl
    have hO := lockP_optimistic_of_select hsel hP
    exact lockP_tryHead self hO hsel2 fun hm hjo hdl hvo =>
      hclip (hmA ▸ hm) (hjA ▸ hjo) hdl (hvA ▸ hvo) _ (hg.trans optimistic_growsPayload) hO

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: later selections of the write's event extend `x`.** In `v`'s event `a`, from
the AC entry `p` on: every optimistic selection of a later entry extends `x` in the call's frame,
and every emitted HEAD's selection exists and extends `x`, each unless the call's frame no longer
holds `x`'s block (its finalized block moved past it or off its line). -/
def SelectionStable (r : (epbsSystem ep V).Run) (v : V) (a p : Nat) (x : Node) : Prop :=
  ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
    (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
    let sp := Family.params (Reads.atCut r v a)
    let t := evtTime r a
    let Φ := eraseFrame ℓ'.frame
    (p < p' → ∀ U, OptimisticInput e' ℓ' t U → ∀ y, Confirmation.optimisticSelect sp Φ t
      (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some y →
      Extends Φ x y ∨ ¬ ∃ X ∈ Φ.tree, Φ.Anc Φ.F X ∧ X.root = x.root) ∧
    ∀ h ∈ ℓ'.emits, ∀ b, h.msg = .head b →
      let U := AC.receive sp h.readPoint t h.msg
      (∃ y, Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some y ∧ Extends Φ x y) ∨
      ¬ ∃ X ∈ Φ.tree, Φ.Anc Φ.F X ∧ X.root = x.root

theorem selectionStable_iff {v : V} {a p : Nat} {x : Node} : SelectionStable r v a p x ↔
    ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
      (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
      let sp := Family.params (Reads.atCut r v a)
      let t := evtTime r a
      let Φ := eraseFrame ℓ'.frame
      (p < p' → ∀ U, OptimisticInput e' ℓ' t U → ∀ y, Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some y →
        Extends Φ x y ∨ ¬ ∃ X ∈ Φ.tree, Φ.Anc Φ.F X ∧ X.root = x.root) ∧
      ∀ h ∈ ℓ'.emits, ∀ b, h.msg = .head b →
        let U := AC.receive sp h.readPoint t h.msg
        (∃ y, Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some y ∧ Extends Φ x y) ∨
        ¬ ∃ X ∈ Φ.tree, Φ.Anc Φ.F X ∧ X.root = x.root :=
  Iff.rfl

/-- **Named input (P2): the write's node outside the slot's committee keeps `x` in its domain.**
In `v`'s event `a`, from the AC entry `p` on, an entry whose frame still holds `x`'s block,
strictly before the slot's HEAD deadline, whose node may not HEAD in the slot and has not voted in
it, has `x` in the domain of its frame for every state growing its payload. -/
def WriteDomain (r : (epbsSystem ep V).Run) (v : V) (a p : Nat) (x : Node) : Prop :=
  ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
    (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
    (∃ X ∈ (eraseFrame ℓ'.frame).tree,
      (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root) →
    ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
    AC.joined (Family.params (Reads.atCut r v a)) (eraseState e'.acPre) (evtTime r a) →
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
      (∃ X ∈ (eraseFrame ℓ'.frame).tree,
        (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root) →
      ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
      AC.joined (Family.params (Reads.atCut r v a)) (eraseState e'.acPre) (evtTime r a) →
      evtTime r a < (Family.params (Reads.atCut r v a)).ts
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
        (Family.params (Reads.atCut r v a)).Δ →
      e'.acPre.voted ≠ (Family.params (Reads.atCut r v a)).slot (evtTime r a) →
      ∀ A', AC.GrowsPayload (eraseState e'.acPre) A' →
        AC.domain (Family.params (Reads.atCut r v a)) A' (eraseFrame ℓ'.frame)
          (eraseFrame ℓ'.frame).tree x :=
  Iff.rfl

/-- **Named input: `x`'s block leaves the write's frames only below the finalized block.** In
`v`'s event `a`, at each AC entry from `p` on whose call frame no longer holds `x`'s block, that
block is at or below the finalized block of the call's store (finality moved past `x` on its
line, not off it). -/
def WriteFinalLine (r : (epbsSystem ep V).Run) (v : V) (a p : Nat) (x : Node) : Prop :=
  ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
    (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
    (¬ ∃ X ∈ (eraseFrame ℓ'.frame).tree,
      (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root) →
    ∃ X ∈ (fgBeforeCall r v a p').tree, X.root = x.root ∧
      (fgBeforeCall r v a p').Anc X (fgBeforeCall r v a p').F

theorem writeFinalLine_iff {v : V} {a p : Nat} {x : Node} : WriteFinalLine r v a p x ↔
    ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
      (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
      (¬ ∃ X ∈ (eraseFrame ℓ'.frame).tree,
        (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root) →
      ∃ X ∈ (fgBeforeCall r v a p').tree, X.root = x.root ∧
        (fgBeforeCall r v a p').Anc X (fgBeforeCall r v a p').F :=
  Iff.rfl

/-- **Named residual: the write's node outside the slot's committee at the HEAD deadline instant
keeps `x` in its domain.** As `WriteDomain`, at an event at exactly the slot's HEAD deadline
`ts(slot) + Δ`, where the HEAD attempt of a node that has not voted still runs and returns the
walk's unlocked locks. No claim is made about it here. -/
def DeadlineClip (r : (epbsSystem ep V).Run) (v : V) (a p : Nat) (x : Node) : Prop :=
  ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
    (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
    ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
    AC.joined (Family.params (Reads.atCut r v a)) (eraseState e'.acPre) (evtTime r a) →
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
      AC.joined (Family.params (Reads.atCut r v a)) (eraseState e'.acPre) (evtTime r a) →
      evtTime r a = (Family.params (Reads.atCut r v a)).ts
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
        (Family.params (Reads.atCut r v a)).Δ →
      e'.acPre.voted ≠ (Family.params (Reads.atCut r v a)).slot (evtTime r a) →
      ∀ A', AC.GrowsPayload (eraseState e'.acPre) A' →
        AC.domain (Family.params (Reads.atCut r v a)) A' (eraseFrame ℓ'.frame)
          (eraseFrame ℓ'.frame).tree x :=
  Iff.rfl

/-- A path of a store's erased frame is a path of the honest tree, for a store of honest blocks. -/
private theorem runExtends_of_store {L : Family.Local ep (Model.pubOf r.1)}
    {st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))}
    (hsub : st.tree ⊆ HonestBlocks r)
    (hne : (HonestBlocks r).Nonempty) {a b : Node}
    (h : Extends (eraseFrame st.toFrame) a b) : RunExtends r a b := by
  obtain ⟨F, hF⟩ := hne
  refine ⟨F, hF, Relation.ReflTransGen.mono ?_ a b h⟩
  rintro u v ⟨_, ⟨B, hB, rfl⟩, hBu, he | ⟨hp, _, ⟨C, hC, rfl⟩, hCv, hb⟩⟩
  · exact ⟨B, hsub hB.1, hBu, Or.inl he⟩
  · exact ⟨B, hsub hB.1, hBu, Or.inr ⟨hp, C, hsub hC.1, hCv, hb.1, hb.2.1, hb.2.2⟩⟩

/-- A selected node is rooted in the call's store. -/
private theorem select_rooted {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (Header sp.n)} {t : Time} {j : Prop} {veto : Node → Prop}
    {D : Declaration sp.n Node} {y : Node}
    (h : Confirmation.optimisticSelect sp (eraseFrame st.toFrame) t j veto D = some y) :
    ∃ Y ∈ st.tree, Y.root = y.root := by
  unfold Confirmation.optimisticSelect at h
  dsimp only at h
  split at h
  · obtain ⟨C, hC, -, hCr, -⟩ := (Confirmation.deepest_spec h).1.1
    obtain ⟨C0, hC0, rfl⟩ := hC
    exact ⟨C0, hC0.1, hCr⟩
  · cases h

set_option backward.isDefEq.respectTransparency false in
/-- **An optimistic selection of `c` leaves a fast lock above a prefix `x` of `c`, or a frame of
the event leaves `x`'s block.** An optimistic selection of `c` on an input of `v`'s AC entry `p`
of event `a` (`OptimisticInput`), by a node honest then, with `x` below `c` in the call's frame,
given `SelectionStable`, `WriteDomain`, `DeadlineClip` and `WriteFinalLine` at `x` from `p` on:
either `v`'s locks at cut `a + 1` hold a fast lock of the event's slot, expiring at least two
slots later, whose target extends `x` and is rooted in `v`'s store; or some AC entry from `p` on
has a frame without `x`'s block, and `x`'s block is at or below `v`'s finalized block at cut
`a + 1`. -/
private theorem optimistic_select_held_core (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x c : Node}
    {U : State (Fintype.card V)} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a))
    (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a) (AC.joined (Family.params (Reads.atCut r v a)) U
        (evtTime r a)) (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame)
        (evtTime r a)) (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some c)
    (hxc : Extends (eraseFrame ℓ.frame) x c)
    (hS : SelectionStable r v a p x) (hD : WriteDomain r v a p x)
    (hDC : DeadlineClip r v a p x) (hW : WriteFinalLine r v a p x) :
    (∃ l ∈ (Reads.atCut r v (a + 1)).node.ac.locks, l.fast = true ∧
      l.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a) ∧
      (Family.params (Reads.atCut r v a)).slot (evtTime r a) + 2 ≤ l.expiry ∧
      RunExtends r x l.target ∧
      ∃ Y ∈ (Reads.atCut r v (a + 1)).node.fg.tree, Y.root = l.target.root) ∨
    ((∃ X ∈ (Reads.atCut r v (a + 1)).node.fg.tree, X.root = x.root ∧
      (Reads.atCut r v (a + 1)).node.fg.Anc X (Reads.atCut r v (a + 1)).node.fg.F) ∧
      ∃ p', ∃ e' : LogEntry (Family.params (Reads.atCut r v a)), ∃ ℓ', p ≤ p' ∧
        (eventLog r v a)[p']? = some e' ∧ e'.cut = .ac ℓ' ∧
        ¬ ∃ X ∈ (eraseFrame ℓ'.frame).tree,
          (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root) := by
  classical
  let sp := Family.params (Reads.atCut r v a)
  let t := evtTime r a
  let σ := sp.slot t
  have ht : t < sp.ts (sp.slot t) + 2 * sp.Δ := by
    unfold Confirmation.optimisticSelect at hsel
    dsimp only at hsel
    split at hsel
    · rename_i hcnd
      exact hcnd.2.2
    · cases hsel
  have hp : p < (eventLog r v a).length := (List.getElem?_eq_some_iff.mp he).1
  have hal : a < r.2.events.length := by
    by_contra h
    have hn : r.2.events[a]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [eventLog, hn] at he
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hsub (q : Nat) : (fgBeforeCall r v a q).tree ⊆ HonestBlocks r :=
    fgBeforeCall_honestBlocks hv hal hva
  -- the property carried from entry to entry
  let Inv (q : Nat) (l : Lock) : Prop := l.fast = true ∧ l.slot = σ ∧ σ + 2 ≤ l.expiry ∧
    RunExtends r x l.target ∧ ∃ Y ∈ (fgBeforeCall r v a q).tree, Y.root = l.target.root
  have mono {q q' : Nat} (hq : q ≤ q') {l : Lock} (h : Inv q l) : Inv q' l := by
    obtain ⟨h1, h2, h3, h4, Y, hY, hYr⟩ := h
    exact ⟨h1, h2, h3, h4, Y, (fgBeforeCall_mono (r := r) v a hq).1 hY, hYr⟩
  -- `x`'s block at or below the store's finalized block, after an entry whose frame left it
  let Above (ℓ' : Goldilocks.ACLabel (epbsAC sp)) : Prop := ∃ X ∈ (eraseFrame ℓ'.frame).tree,
    (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root
  let Below (q : Nat) : Prop := ∃ X ∈ (fgBeforeCall r v a q).tree, X.root = x.root ∧
    (fgBeforeCall r v a q).Anc X (fgBeforeCall r v a q).F
  let Left (q : Nat) : Prop := ∃ p', ∃ e' : LogEntry sp, ∃ ℓ', p ≤ p' ∧ p' < q ∧
    (eventLog r v a)[p']? = some e' ∧ e'.cut = .ac ℓ' ∧ ¬ Above ℓ'
  have belowMono {q q' : Nat} (hq : q ≤ q') (h : Below q) : Below q' := by
    obtain ⟨X, hX, hXr, hXF⟩ := h
    have hm := fgBeforeCall_mono (r := r) v a hq
    exact ⟨X, hm.1 hX, hXr, (Goldilocks.Anc.mono hm.1 hXF).trans hm.2⟩
  have leftMono {q q' : Nat} (hq : q ≤ q') (h : Left q) : Left q' := by
    obtain ⟨p', e', ℓ', h1, h2, h3, h4, h5⟩ := h
    exact ⟨p', e', ℓ', h1, by omega, h3, h4, h5⟩
  have leave {q : Nat} {e : LogEntry sp} {ℓ' : Goldilocks.ACLabel (epbsAC sp)} (hpq : p ≤ q)
      (he' : (eventLog r v a)[q]? = some e) (hc' : e.cut = .ac ℓ') (hA : ¬ Above ℓ') :
      Below (q + 1) ∧ Left (q + 1) :=
    ⟨belowMono (Nat.le_succ q) (hW q e ℓ' hpq he' hc' hA), q, e, ℓ', hpq, Nat.lt_succ_self q,
      he', hc', hA⟩
  -- a selection extending `x` in a call's frame pushes a lock with the property
  have push {q : Nat} {e : LogEntry sp} {ℓ' : Goldilocks.ACLabel (epbsAC sp)}
      (he' : (eventLog r v a)[q]? = some e) (hc' : e.cut = .ac ℓ') {U' : State sp.n} {y : Node}
      (hy : Confirmation.optimisticSelect sp (eraseFrame ℓ'.frame) t (AC.joined sp U' t)
        (AC.veto sp U' (eraseFrame ℓ'.frame) t) (U'.headView (eraseFrame ℓ'.frame) σ ⊤) = some y)
      (hxy : Extends (eraseFrame ℓ'.frame) x y) :
      ∀ ex, σ + 2 ≤ ex → Inv q ⟨y, σ, true, ex⟩ := by
    have hΦ := acCall_frame_eq_replay he' hc'
    rw [hΦ] at hy hxy
    intro ex hex
    exact ⟨rfl, rfl, hex, runExtends_of_store (hsub q) ⟨_, hsub q (Goldilocks.Store.cache_invariants
      _ _ _ _ (reachable_fgBeforeCall (r := r) v a q)).1⟩ hxy, select_rooted hy⟩
  -- the off-committee clip keeps a live lock with the property, given `x` in the domain
  have clip {q : Nat} {e : LogEntry sp} {ℓ' : Goldilocks.ACLabel (epbsAC sp)}
      (he' : (eventLog r v a)[q]? = some e) (hc' : e.cut = .ac ℓ')
      (dom : ∀ A', AC.GrowsPayload (eraseState e.acPre) A' →
        AC.domain sp A' (eraseFrame ℓ'.frame) (eraseFrame ℓ'.frame).tree x) :
      ∀ A' : State sp.n, AC.GrowsPayload (eraseState e.acPre) A' →
        (∃ l ∈ A'.locks, Inv q l) →
        ∃ l ∈ AC.live sp A' (eraseFrame ℓ'.frame) t, Inv q l ∧ l.slot = sp.slot t := by
    intro A' hg ⟨l, hl, hf, hs, hex, hxl, Y, hY, hYr⟩
    have hΦ := acCall_frame_eq_replay he' hc'
    have hr := reachable_fgBeforeCall (r := r) v a q
    have hd := dom A' hg
    rw [hΦ] at hd ⊢
    let st := fgBeforeCall r v a q
    have hTree := AC.erase_finite hr
    have hRoot := AC.erase_injOn hr
    obtain ⟨_, ⟨⟨X0, hX0, rfl⟩, -⟩, hX0r, -⟩ := hd
    -- the lock's target is above the frame's finalized block
    have hX0H : X0 ∈ HonestBlocks r := hsub q hX0.1
    have hYH : Y ∈ HonestBlocks r := hsub q hY
    obtain ⟨F0, -, hext⟩ := runExtends_iff.mp hxl
    obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj hX0H
      (i := x.status) (y := l.target) (by rw [show X0.root = x.root from hX0r]; exact hext)
    obtain rfl : C = Y := hinj hC hYH (hCr.trans hYr.symm)
    have hXY : st.Anc X0 C := storeAnc_of_held_anc hcoh hr
      (fun B hB => honestBlocks_subset_held (hsub q hB))
      (Goldilocks.Anc.mono honestBlocks_subset_held hXC) hY
    have hFY : st.Anc st.F C := hX0.2.trans hXY
    have hxl' : Extends (eraseFrame st.toFrame) x l.target :=
      frame_extends_of_runExtends hinj hr (hsub q) ⟨_, ⟨X0, hX0, rfl⟩, hX0r⟩
        ⟨_, ⟨C, ⟨hY, hFY⟩, rfl⟩, hYr⟩ hxl
    have hd2 := dom A' hg
    rw [hΦ] at hd2
    obtain ⟨l', hl', hls, hlf, hle, hxl''⟩ := AC.exists_live (t := t) hTree hRoot hl
      (le_trans (Nat.le_add_right _ 2) hex) ⟨_, ⟨C, ⟨hY, hFY⟩, rfl⟩, hYr⟩ hd2 hxl'
    obtain ⟨_, ⟨B0, hB0, rfl⟩, hB0r⟩ := AC.live_root hl'
    refine ⟨l', hl', ⟨hlf.trans hf, hls.trans hs, hle ▸ hex,
      runExtends_of_store (hsub q) ⟨_, hYH⟩ hxl'', B0, hB0.1, hB0r⟩, hls.trans hs⟩
  obtain ⟨hend, -⟩ := eventLog_locks_forward (r := r) (y := v) (j := a)
    (P := fun q L => p < q → (∃ l ∈ L, Inv q l) ∨ (Below q ∧ Left q))
    (fun h => absurd h (Nat.not_lt_zero _))
    (fun q e he' hP hq => by
      have hmem := List.mem_of_getElem? he'
      rcases Nat.lt_or_ge p q with hpq | hqp
      · rcases hP hpq with ⟨l0, hl0, hI0⟩ | ⟨hB, hL⟩
        swap
        · exact Or.inr ⟨belowMono (Nat.le_succ q) hB, leftMono (Nat.le_succ q) hL⟩
        cases hce : e.cut with
        | fg f =>
          rw [eventLog_fg_locks hmem hce]
          exact Or.inl ⟨l0, hl0, mono (Nat.le_succ q) hI0⟩
        | ac ℓ' =>
          by_cases hA : Above ℓ'
          swap
          · exact Or.inr (leave hpq.le he' hce hA)
          obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hce
          obtain ⟨hS1, hS2⟩ := hS q e ℓ' hpq.le he' hce
          have hpost := AC.lockP_step (A := e.acPre) (Ψ := ℓ'.frame) (t := t) (P := Inv q)
            self ht ℓ'.call ⟨l0, hl0, hI0⟩
            (fun U' hU' y hy => push he' hce hy ((hS1 hpq U' (by
              rcases hU' with ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩
              · exact Or.inr (Or.inl ⟨m, hm, rfl⟩)
              · exact Or.inr (Or.inr ⟨B, hB, rfl⟩)) y hy).resolve_right (not_not.mpr hA)))
            (by
              rw [hstep]
              intro h hh b hb
              obtain ⟨y, hy, hxy⟩ := (hS2 h hh b hb).resolve_right (not_not.mpr hA)
              exact ⟨y, hy, push he' hce hy hxy⟩)
            (fun hm hjo hdl hvo => clip he' hce fun A' hg =>
              (lt_or_eq_of_le hdl).elim
                (fun hlt => hD q e ℓ' hpq.le he' hce hA hm hjo hlt hvo A' hg)
                (fun heq => hDC q e ℓ' hpq.le he' hce hm hjo heq hvo A' hg))
          rw [hstep] at hpost
          obtain ⟨l, hl, hI⟩ := hpost
          exact Or.inl ⟨l, hl, mono (Nat.le_succ q) hI⟩
      · have hqp' : q = p := by omega
        subst q
        obtain rfl : e = en := Option.some.inj (he'.symm.trans he)
        by_cases hA : Above ℓ
        swap
        · exact Or.inr (leave le_rfl he hc hA)
        refine Or.inl ?_
        obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hc
        obtain ⟨-, hS2⟩ := hS p e ℓ le_rfl he hc
        have hsel2 : ∀ h ∈ ((epbsAC sp).step self e.acPre ℓ.frame t ℓ.call).2, ∀ b,
            h.msg = .head b →
            let U := AC.receive sp h.readPoint t h.msg
            ∃ y, Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
              (AC.veto sp U (eraseFrame ℓ.frame) t) (U.headView (eraseFrame ℓ.frame) σ ⊤) =
                some y ∧ ∀ ex, σ + 2 ≤ ex → Inv p ⟨y, σ, true, ex⟩ := by
          rw [hstep]
          intro h hh b hb
          obtain ⟨y, hy, hxy⟩ := (hS2 h hh b hb).resolve_right (not_not.mpr hA)
          exact ⟨y, hy, push he hc hy hxy⟩
        have hclip : ¬ e.acPre.mayHead (sp.slot t) → AC.joined sp (eraseState e.acPre) t →
            t ≤ sp.ts (sp.slot t) + sp.Δ →
            e.acPre.voted ≠ sp.slot t → ∀ A' : State sp.n,
              AC.GrowsPayload (eraseState e.acPre) A' → (∃ l ∈ A'.locks, Inv p l) →
              ∃ l ∈ AC.live sp A' (eraseFrame ℓ.frame) t, Inv p l ∧ l.slot = sp.slot t :=
          fun hm hjo hdl hvo => clip he hc fun A' hg =>
            (lt_or_eq_of_le hdl).elim (fun hlt => hD p e ℓ le_rfl he hc hA hm hjo hlt hvo A' hg)
              (fun heq => hDC p e ℓ le_rfl he hc hm hjo heq hvo A' hg)
        rcases hU with ⟨h, hh, b, hb, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩
        · have hfin := AC.step_head_emit (A := e.acPre) (Ψ := ℓ.frame) self ht ℓ.call h
            (by rw [hstep]; exact hh)
          rw [hstep] at hfin
          rw [show e.acPost = _ from hfin]
          obtain ⟨l, hl, hI⟩ := AC.lockP_optimistic_of_select hsel (push he hc hsel hxc)
          exact ⟨l, hl, mono (Nat.le_succ p) hI⟩
        · have hpost := AC.lockP_step_inbound (A := e.acPre) (t := t) (P := Inv p) self ℓ.call _
            (Or.inl ⟨m, hm, rfl⟩) hsel (push he hc hsel hxc) hsel2 hclip
          rw [hstep] at hpost
          obtain ⟨l, hl, hI⟩ := hpost
          exact ⟨l, hl, mono (Nat.le_succ p) hI⟩
        · have hpost := AC.lockP_step_inbound (A := e.acPre) (t := t) (P := Inv p) self ℓ.call _
            (Or.inr ⟨B, hB, rfl⟩) hsel (push he hc hsel hxc) hsel2 hclip
          rw [hstep] at hpost
          obtain ⟨l, hl, hI⟩ := hpost
          exact ⟨l, hl, mono (Nat.le_succ p) hI⟩)
  rcases hend hp with ⟨l, hl, hf, hs, hex, hxl, Y, hY, hYr⟩ | ⟨⟨X, hX, hXr, hXF⟩, hL⟩
  · exact Or.inl ⟨l, hl, hf, hs, hex, hxl, Y, (fgBeforeCall_tree_bounds (r := r) v a _).2 hY, hYr⟩
  · have hm := fgBeforeCall_F_anc (r := r) v (eventLog r v a).length (Nat.lt_succ_self a)
    obtain ⟨p', e', ℓ', h1, -, h3, h4, h5⟩ := hL
    exact Or.inr ⟨⟨X, hm.1 hX, hXr, (Goldilocks.Anc.mono hm.1 hXF).trans hm.2⟩,
      p', e', ℓ', h1, h3, h4, h5⟩

/-- **An optimistic selection of `c` leaves a fast lock above a prefix `x`, or finality passes
`x` on its line.** Given `SelectionStable`, `WriteDomain`, `DeadlineClip` and `WriteFinalLine` at
`x` below the selection `c`: either a fast lock of the event's slot, expiring at least two slots
later, extends `x` and is rooted in `v`'s store at cut `a + 1`, or `x`'s block is at or below
`v`'s finalized block there. -/
theorem optimistic_select_held_prefix (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x c : Node}
    {U : State (Fintype.card V)} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a))
    (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a) (AC.joined (Family.params (Reads.atCut r v a)) U
        (evtTime r a)) (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame)
        (evtTime r a)) (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some c)
    (hxc : Extends (eraseFrame ℓ.frame) x c)
    (hS : SelectionStable r v a p x) (hD : WriteDomain r v a p x)
    (hDC : DeadlineClip r v a p x) (hW : WriteFinalLine r v a p x) :
    (∃ l ∈ (Reads.atCut r v (a + 1)).node.ac.locks, l.fast = true ∧
      l.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a) ∧
      (Family.params (Reads.atCut r v a)).slot (evtTime r a) + 2 ≤ l.expiry ∧
      RunExtends r x l.target ∧
      ∃ Y ∈ (Reads.atCut r v (a + 1)).node.fg.tree, Y.root = l.target.root) ∨
    ∃ X ∈ (Reads.atCut r v (a + 1)).node.fg.tree, X.root = x.root ∧
      (Reads.atCut r v (a + 1)).node.fg.Anc X (Reads.atCut r v (a + 1)).node.fg.F :=
  (optimistic_select_held_core hv hnc he hc hva hU hsel hxc hS hD hDC hW).imp_right And.left

/-- **A fast lock above a prefix `x` of the selection, when every later frame of the event holds
`x`'s block.** -/
theorem optimistic_select_held_prefix_of_frames (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x c : Node}
    {U : State (Fintype.card V)} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a))
    (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a) (AC.joined (Family.params (Reads.atCut r v a)) U
        (evtTime r a)) (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame)
        (evtTime r a)) (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some c)
    (hxc : Extends (eraseFrame ℓ.frame) x c)
    (hS : SelectionStable r v a p x) (hD : WriteDomain r v a p x)
    (hDC : DeadlineClip r v a p x)
    (hA : ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
      (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
      ∃ X ∈ (eraseFrame ℓ'.frame).tree,
        (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root) :
    ∃ l ∈ (Reads.atCut r v (a + 1)).node.ac.locks, l.fast = true ∧
      l.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a) ∧
      (Family.params (Reads.atCut r v a)).slot (evtTime r a) + 2 ≤ l.expiry ∧
      RunExtends r x l.target ∧
      ∃ Y ∈ (Reads.atCut r v (a + 1)).node.fg.tree, Y.root = l.target.root := by
  rcases optimistic_select_held_core hv hnc he hc hva hU hsel hxc hS hD hDC
      (fun p' e' ℓ' h1 h2 h3 hn => absurd (hA p' e' ℓ' h1 h2 h3) hn) with h |
      ⟨-, p', e', ℓ', h1, h2, h3, hn⟩
  · exact h
  · exact absurd (hA p' e' ℓ' h1 h2 h3) hn

/-- **The selection's own fast lock, when every later frame of the event holds `x`'s block.** -/
theorem optimistic_select_held_expiry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x : Node}
    {U : State (Fintype.card V)} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a))
    (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a) (AC.joined (Family.params (Reads.atCut r v a)) U
        (evtTime r a)) (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame)
        (evtTime r a)) (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some x)
    (hS : SelectionStable r v a p x) (hD : WriteDomain r v a p x)
    (hDC : DeadlineClip r v a p x)
    (hA : ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
      (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
      ∃ X ∈ (eraseFrame ℓ'.frame).tree,
        (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root) :
    ∃ l ∈ (Reads.atCut r v (a + 1)).node.ac.locks, l.fast = true ∧
      l.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a) ∧
      (Family.params (Reads.atCut r v a)).slot (evtTime r a) + 2 ≤ l.expiry ∧
      RunExtends r x l.target ∧
      ∃ Y ∈ (Reads.atCut r v (a + 1)).node.fg.tree, Y.root = l.target.root := by
  rcases optimistic_select_held_core hv hnc he hc hva hU hsel .refl hS hD hDC
      (fun p' e' ℓ' h1 h2 h3 hn => absurd (hA p' e' ℓ' h1 h2 h3) hn) with h |
      ⟨-, p', e', ℓ', h1, h2, h3, hn⟩
  · exact h
  · exact absurd (hA p' e' ℓ' h1 h2 h3) hn

/-- **`optimistic_select_held_expiry` without the expiry.** -/
theorem optimistic_select_held (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x : Node}
    {U : State (Fintype.card V)} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a))
    (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a) (AC.joined (Family.params (Reads.atCut r v a)) U
        (evtTime r a)) (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame)
        (evtTime r a)) (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some x)
    (hS : SelectionStable r v a p x) (hD : WriteDomain r v a p x)
    (hDC : DeadlineClip r v a p x)
    (hA : ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
      (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
      ∃ X ∈ (eraseFrame ℓ'.frame).tree,
        (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root) :
    ∃ l ∈ (Reads.atCut r v (a + 1)).node.ac.locks, l.fast = true ∧
      l.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a) ∧
      RunExtends r x l.target ∧
      ∃ Y ∈ (Reads.atCut r v (a + 1)).node.fg.tree, Y.root = l.target.root := by
  obtain ⟨l, hl, hf, hs, -, hxl, hY⟩ :=
    optimistic_select_held_expiry hv hnc he hc hva hU hsel hS hD hDC hA
  exact ⟨l, hl, hf, hs, hxl, hY⟩

end Consensus.EpbsGoldilocks

end
