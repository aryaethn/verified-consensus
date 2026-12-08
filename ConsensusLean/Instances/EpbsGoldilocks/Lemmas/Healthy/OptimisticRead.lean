module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes

/-! # The optimistic beacon read: a HEAD vote stays in the reader's support

G4(b) conjunct 2 reads the candidate at the latest arrival of the honest votes of its batch. A
vote in a reader's slot-`s` support at cut `i` is still there at a later cut `k` of the same reader
with no restart in between, while the block its (PENDING or EMPTY) target names stays above the
finalized tip: the pool keeps the vote (`heads_persist`), the AC block entries keep the target's
stamp finite (`blocks_persist`), and the store keeps the block (`store_tree_mono_atCut`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A finite stamp comes from an entry satisfying the predicate. -/
private theorem exists_of_stamp_lt_top {α : Type} {entries : List (α × Time)} {ok : α → Prop} :
    State.stamp entries ok < ⊤ → ∃ e ∈ entries, ok e.1 := by
  classical
  unfold State.stamp
  suffices h : ∀ (l : List (α × Time)) (u : Goldilocks.AC.ETime),
      l.foldl (fun u e => if ok e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u < ⊤ →
      u < ⊤ ∨ ∃ e ∈ l, ok e.1 by
    intro hs
    rcases h entries ⊤ hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  intro l
  induction l with
  | nil => exact fun u h => Or.inl h
  | cons e l ih =>
    intro u h
    rcases ih _ h with h' | ⟨e', he', hok⟩
    · by_cases hok : ok e.1
      · exact Or.inr ⟨e, List.mem_cons_self, hok⟩
      · simp only [hok, ↓reduceIte] at h'
        exact Or.inl h'
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hok⟩

/-- An entry satisfying the predicate makes the stamp finite. -/
private theorem stamp_lt_top_of_mem {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {e : α × Time} (he : e ∈ entries) (hok : ok e.1) : State.stamp entries ok < ⊤ := by
  classical
  unfold State.stamp
  suffices h : ∀ (l : List (α × Time)) (u : Goldilocks.AC.ETime), (u < ⊤ ∨ e ∈ l) →
      l.foldl (fun u e => if ok e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u < ⊤ from
    h entries ⊤ (Or.inr he)
  intro l
  induction l with
  | nil =>
    intro u h
    rcases h with h | h
    · exact h
    · cases h
  | cons x l ih =>
    intro u h
    refine ih _ ?_
    rcases h with h | h
    · left
      dsimp only
      split
      · exact lt_of_le_of_lt (min_le_left _ _) h
      · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · left
        simp only [hok, ↓reduceIte]
        exact lt_of_le_of_lt (min_le_right _ _) (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
      · exact Or.inr h

/-- Support of the full slot view: a held vote of the slot whose stamp is finite. -/
theorem mem_headView_top_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {a : HeadVote n} : a ∈ (A.headView Φ s ⊤).support ↔
      (∃ u, (a, u) ∈ A.heads ∧ a.slot = s) ∧ A.headStamp Φ a < ⊤ := by
  classical
  unfold State.headView Pool.read
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, ⟨hx, hs, -⟩, rfl⟩, h⟩
    exact ⟨⟨x.2, hx, hs⟩, h⟩
  · rintro ⟨⟨u, hu, hs⟩, h⟩
    exact ⟨⟨(a, u), ⟨hu, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u)⟩, rfl⟩, h⟩

/-- **A vote stays in the reader's support.** -/
theorem headSupport_persist (hv : (epbsSystem ep V).Valid r) (y : V) {i k : Nat} (hik : i ≤ k)
    (hk : k ≤ r.2.events.length)
    (hno : ∀ j, i ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w)) {s : Nat}
    {a : HeadVote (Fintype.card V)}
    (ha : a ∈ ((Reads.atCut r y i).node.ac.headView
      (Goldilocks.Node.frame (Reads.atCut r y i).node) s ⊤).support)
    (hpend : a.target.status ≠ .full)
    (hFB : ∀ B ∈ (Reads.atCut r y k).node.fg.tree, B.root = a.target.root →
      (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F B) :
    a ∈ ((Reads.atCut r y k).node.ac.headView
      (Goldilocks.Node.frame (Reads.atCut r y k).node) s ⊤).support := by
  classical
  have htree : (Reads.atCut r y i).node.fg.tree ⊆ (Reads.atCut r y k).node.fg.tree := by
    clear ha hFB hno
    induction k, hik using Nat.le_induction with
    | base => exact fun _ h => h
    | succ m _ ih => exact fun _ h => store_tree_mono_atCut r y (by omega) (ih (by omega) h)
  obtain ⟨⟨u, hu, hs⟩, hst⟩ := mem_headView_top_support.mp ha
  refine mem_headView_top_support.mpr ⟨⟨u, Family.heads_persist hv y hik hno _ hu, hs⟩, ?_⟩
  unfold State.headStamp at hst ⊢
  split at hst
  · rename_i hB
    obtain ⟨B, hB, hBr, hBs, hBp⟩ := hB
    have hBk := htree hB.1
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨B, ⟨hBk, hFB B hBk hBr⟩, hBr, hBs, hBp⟩)]
    unfold State.targetStamp at hst ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false hpend)] at hst ⊢
    obtain ⟨e, he, hok⟩ := exists_of_stamp_lt_top hst
    exact stamp_lt_top_of_mem (Family.blocks_persist hv y hik he) hok
  · exact absurd hst (lt_irrefl _)

/-- **A vote of any target status stays in the reader's support** (`headSupport_persist` with a
FULL target too): a FULL target's stamp also reads a binding envelope over a stored block, and
envelopes persist (`envelope_mono`). -/
theorem headSupport_persist_full (hv : (epbsSystem ep V).Valid r) (y : V) {i k : Nat}
    (hik : i ≤ k) (hk : k ≤ r.2.events.length)
    (hno : ∀ j, i ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w)) {s : Nat}
    {a : HeadVote (Fintype.card V)}
    (ha : a ∈ ((Reads.atCut r y i).node.ac.headView
      (Goldilocks.Node.frame (Reads.atCut r y i).node) s ⊤).support)
    (hFB : ∀ B ∈ (Reads.atCut r y k).node.fg.tree, B.root = a.target.root →
      (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F B) :
    a ∈ ((Reads.atCut r y k).node.ac.headView
      (Goldilocks.Node.frame (Reads.atCut r y k).node) s ⊤).support := by
  classical
  have htree : (Reads.atCut r y i).node.fg.tree ⊆ (Reads.atCut r y k).node.fg.tree := by
    clear ha hFB hno
    induction k, hik using Nat.le_induction with
    | base => exact fun _ h => h
    | succ m _ ih => exact fun _ h => store_tree_mono_atCut r y (by omega) (ih (by omega) h)
  have hbl := fun {e} (he : e ∈ (Reads.atCut r y i).node.ac.blocks) =>
    Family.blocks_persist hv y hik he
  obtain ⟨⟨u, hu, hs⟩, hst⟩ := mem_headView_top_support.mp ha
  refine mem_headView_top_support.mpr ⟨⟨u, Family.heads_persist hv y hik hno _ hu, hs⟩, ?_⟩
  unfold State.headStamp at hst ⊢
  split at hst
  · rename_i hB
    obtain ⟨B, hB, hBr, hBs, hBp⟩ := hB
    have hBk := htree hB.1
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨B, ⟨hBk, hFB B hBk hBr⟩, hBr, hBs, hBp⟩)]
    unfold State.targetStamp at hst ⊢
    split at hst
    · rename_i hf
      rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
      obtain ⟨h1, h2⟩ := max_lt_iff.mp hst
      obtain ⟨e, he, hok⟩ := exists_of_stamp_lt_top h1
      obtain ⟨e', he', C, w, hC, hok'⟩ := exists_of_stamp_lt_top h2
      exact max_lt (stamp_lt_top_of_mem (hbl he) hok)
        (stamp_lt_top_of_mem (envelope_mono r.2 hv y hik hk he') ⟨C, w, hbl hC, hok'⟩)
    · rename_i hf
      rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
      obtain ⟨e, he, hok⟩ := exists_of_stamp_lt_top hst
      exact stamp_lt_top_of_mem (hbl he) hok
  · exact absurd hst (lt_irrefl _)

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **A recorded confirmation stays at or above `b`** when the recorded node is on `b`'s line. -/
theorem record_latest_onLine {b x : Node} (hA : Extends Φ b A.latestConfirmed)
    (hx : Extends Φ b x ∨ Extends Φ x b) : Extends Φ b (record sp A Φ x).latestConfirmed := by
  classical
  unfold record
  split
  · exact hA
  · rename_i hn
    rcases hx with hx | hx
    · exact hx
    · exact absurd (hx.trans hA) hn

/-- **An optimistic step keeps the confirmation at or above `b`** when its pool is on `b`'s
line, with fewer than three quarters of the seats faulty. -/
theorem optimistic_latest_onLine (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {b : Node} (hA : Extends Φ b A.latestConfirmed) (seats F : Finset (Fin sp.n))
    (hseats : seats.card = sp.committeeSize) (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (hPool : PoolOnLine Φ b (sp.slot t) seats F A.heads) :
    Extends Φ b (optimistic sp A Φ t).latestConfirmed := by
  classical
  unfold optimistic
  dsimp only
  have hA' : Extends Φ b (if joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ
      then {A with tallies := ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none,
        none, none⟩ :: A.tallies} else A).latestConfirmed := by
    split <;> exact hA
  split
  · exact hA'
  · rename_i x hx
    refine record_latest_onLine hA' (optimisticSelect_comparable hRoot seats F hseats hFault
      ?_ ?_ hx)
    · intro a ha
      obtain ⟨u, hu, has⟩ := mem_headView_held (A := A) (Φ := Φ) (cut := ⊤)
        (s := sp.slot t) (Finset.mem_filter.mp ha).1
      exact (poolOnLine_iff.mp hPool (a, u) hu has).1
    · intro a ha hF
      obtain ⟨u, hu, has⟩ := mem_headView_held (A := A) (Φ := Φ) (cut := ⊤)
        (s := sp.slot t) (Finset.mem_filter.mp ha).1
      exact (poolOnLine_iff.mp hPool (a, u) hu has).2 hF

/-- **A HEAD attempt keeps the confirmation at or above `b`**, when the pool it ends with is on
`b`'s line: the walk keeps the confirmation, and the final optimistic step reads that pool. -/
theorem tryHead_latest_onLine (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {b : Node} (hA : Extends Φ b A.latestConfirmed) (seats F : Finset (Fin sp.n))
    (hseats : seats.card = sp.committeeSize) (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (self : Fin sp.n)
    (hPool : PoolOnLine Φ b (sp.slot t) seats F (tryHead sp A Φ t self).1.heads) :
    Extends Φ b (tryHead sp A Φ t self).1.latestConfirmed := by
  revert hPool
  unfold tryHead
  dsimp only
  split
  · exact fun _ => hA
  have hw : (walk sp A Φ t false).1.latestConfirmed = A.latestConfirmed := rfl
  generalize walk sp A Φ t false = w at hw
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw ⊢
  split
  · exact fun _ => hA
  split
  · exact fun _ => hw ▸ hA
  intro hPool
  refine optimistic_latest_onLine hRoot ?_ seats F hseats hFault ?_
  · rw [(receive_locks _).2]; exact hw ▸ hA
  · rw [optimistic_pool] at hPool; exact hPool

/-- **A tick keeps the confirmation at or above `b`** before the regular confirmation time. -/
theorem tick_latest_onLine (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {b : Node} (hA : Extends Φ b A.latestConfirmed) (seats F : Finset (Fin sp.n))
    (hseats : seats.card = sp.committeeSize) (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (self : Fin sp.n) (ht : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ)
    (hPool : PoolOnLine Φ b (sp.slot t) seats F (tick sp A Φ t self).1.heads) :
    Extends Φ b (tick sp A Φ t self).1.latestConfirmed := by
  revert hPool
  unfold tick
  dsimp only
  split_ifs <;>
    first
    | exact fun _ => hA
    | exact tryHead_latest_onLine hRoot hA seats F hseats hFault self

/-- A HEAD attempt only adds to the pool. -/
theorem tryHead_heads_sub (self : Fin sp.n) :
    ∀ e ∈ A.heads, e ∈ (tryHead sp A Φ t self).1.heads := by
  intro e he
  unfold tryHead
  dsimp only
  split
  · exact he
  have hw : (walk sp A Φ t false).1.heads = A.heads := rfl
  generalize walk sp A Φ t false = w at hw
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw ⊢
  split
  · exact he
  split
  · exact hw ▸ he
  have hrec : ∀ (pool : Pool sp.n Node) τ (ok : HeadVote sp.n → Prop) v, ∀ e ∈ pool,
      e ∈ pool.receive sp τ ok v := by
    intro pool τ ok v e he
    unfold Pool.receive
    dsimp only
    split
    · exact List.mem_cons_of_mem _ he
    · exact he
  rw [optimistic_pool]
  unfold receive
  dsimp only
  exact hrec _ _ _ _ e (hw ▸ he)

/-- **One AC call keeps the confirmation at or above `x`** before the regular confirmation time,
when the pool the call ends with is on `x`'s line. -/
theorem step_latest_onLine {Ψ : Frame sp.n}
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree) {x : Node}
    (hA : Extends (eraseFrame Ψ) x A.latestConfirmed) (seats F : Finset (Fin sp.n))
    (hseats : seats.card = sp.committeeSize) (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (self : Fin sp.n) (ht : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ) (c : (epbsAC sp).Call)
    (hPool : PoolOnLine (eraseFrame Ψ) x (sp.slot t) seats F
      ((epbsAC sp).step self A Ψ t c).1.heads) :
    Extends (eraseFrame Ψ) x ((epbsAC sp).step self A Ψ t c).1.latestConfirmed := by
  have hsub : ∀ {B : State sp.n}
      (hBC : ∀ e ∈ B.heads, e ∈ ((epbsAC sp).step self A Ψ t c).1.heads),
      PoolOnLine (eraseFrame Ψ) x (sp.slot t) seats F B.heads := fun hBC =>
    poolOnLine_iff.mpr fun e he => poolOnLine_iff.mp hPool e (hBC e he)
  have hE : Extends (eraseFrame Ψ) x (eraseState A).latestConfirmed := hA
  cases c with
  | tick => exact tick_latest_onLine hRoot hE seats F hseats hFault self ht hPool
  | proposal =>
    change Extends _ x (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.latestConfirmed
    unfold AC.proposal
    dsimp only
    split <;> exact hE
  | toFG => exact hE
  | message m =>
    refine tryHead_latest_onLine hRoot (optimistic_latest_onLine hRoot ?_ seats F hseats hFault
      (hsub fun e he => ?_)) seats F hseats hFault self hPool
    · rw [(receive_locks m).2]; exact hE
    · exact tryHead_heads_sub self e (by rw [optimistic_pool]; exact he)
  | block B =>
    refine tryHead_latest_onLine hRoot (optimistic_latest_onLine hRoot ?_ seats F hseats hFault
      (hsub fun e he => ?_)) seats F hseats hFault self hPool
    · split <;> exact hE
    · exact tryHead_heads_sub self e (by rw [optimistic_pool]; exact he)
  | restart => exact hE

/-- A fast lock of slot `σ`, unexpired at `σ`, at or above `x`. -/
def LockAbove (Φ : Frame sp.n) (x : Node) (σ : Nat) (A : State sp.n) : Prop :=
  ∃ l ∈ A.locks, l.fast = true ∧ l.slot = σ ∧ σ ≤ l.expiry ∧ Extends Φ x l.target

theorem lockAbove_iff {x : Node} {σ : Nat} : LockAbove Φ x σ A ↔
    ∃ l ∈ A.locks, l.fast = true ∧ l.slot = σ ∧ σ ≤ l.expiry ∧ Extends Φ x l.target := Iff.rfl

/-- An AC state grows another's envelopes and observations. -/
def GrowsPayload (A A' : State sp.n) : Prop :=
  (∀ e ∈ A.envelopes, e ∈ A'.envelopes) ∧ ∀ o ∈ A.observations, o ∈ A'.observations

theorem growsPayload_iff {A A' : State sp.n} : GrowsPayload A A' ↔
    (∀ e ∈ A.envelopes, e ∈ A'.envelopes) ∧ ∀ o ∈ A.observations, o ∈ A'.observations := Iff.rfl

theorem GrowsPayload.refl (A : State sp.n) : GrowsPayload A A := ⟨fun _ h => h, fun _ h => h⟩

theorem GrowsPayload.trans {A B C : State sp.n} (h₁ : GrowsPayload A B) (h₂ : GrowsPayload B C) :
    GrowsPayload A C := ⟨fun e h => h₂.1 e (h₁.1 e h), fun o h => h₂.2 o (h₁.2 o h)⟩

theorem receive_growsPayload (m : Message sp.n) : GrowsPayload A (receive sp A t m) := by
  classical
  cases m <;> simp only [receive] <;> (try split_ifs) <;>
    exact ⟨fun e he => by simp [he], fun o ho => by simp [ho]⟩

theorem optimistic_growsPayload : GrowsPayload A (optimistic sp A Φ t) := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> exact ⟨fun e he => he, fun o ho => ho⟩

section LockAbove

variable (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
  {x : Node} (hx : ∃ B ∈ Φ.tree, B.root = x.root)
include hTree hRoot hx

/-- The lock stays live, at or above `x`. -/
theorem live_lockAbove (hDom : domain sp A Φ Φ.tree x) (h : LockAbove Φ x (sp.slot t) A) :
    ∃ l ∈ live sp A Φ t, l.fast = true ∧ l.slot = sp.slot t ∧ sp.slot t ≤ l.expiry ∧
      Extends Φ x l.target := by
  obtain ⟨l₀, h₀, hf, hs, he, hxl⟩ := h
  obtain ⟨l, hl, hls, hlf, hle, hxl'⟩ :=
    exists_live (t := t) hTree hRoot h₀ he (root_of_extends hx hxl) hDom hxl
  exact ⟨l, hl, hlf ▸ hf, hls.trans hs, hle ▸ he, hxl'⟩

theorem optimistic_lockAbove (hDom : domain sp A Φ Φ.tree x) (h : LockAbove Φ x (sp.slot t) A) :
    LockAbove Φ x (sp.slot t) (optimistic sp A Φ t) := by
  classical
  unfold optimistic
  dsimp only
  have h' : LockAbove Φ x (sp.slot t) (if joined sp A t ∧ 0 < sp.slot t ∧
      t < sp.ts (sp.slot t) + 2 * sp.Δ then {A with tallies := ⟨.optimistic, Φ, t, sp.slot t,
        A.headView Φ (sp.slot t) ⊤, none, none, none⟩ :: A.tallies} else A) := by
    split <;> exact h
  have hD' : domain sp (if joined sp A t ∧ 0 < sp.slot t ∧
      t < sp.ts (sp.slot t) + 2 * sp.Δ then {A with tallies := ⟨.optimistic, Φ, t, sp.slot t,
        A.headView Φ (sp.slot t) ⊤, none, none, none⟩ :: A.tallies} else A) Φ Φ.tree x := by
    split <;> exact hDom
  split
  · exact h'
  · obtain ⟨l, hl, hrest⟩ := live_lockAbove hTree hRoot hx hD' h'
    exact ⟨l, List.mem_cons_of_mem _ hl, hrest⟩

theorem unlock_lockAbove (hDom : domain sp A Φ Φ.tree x) (h : LockAbove Φ x (sp.slot t) A)
    (V : Declaration sp.n Node) :
    LockAbove Φ x (sp.slot t) (unlock sp A Φ t V (sp.slot t - 1)) := by
  classical
  obtain ⟨l, hl, hf, hs, he, hxl⟩ := live_lockAbove hTree hRoot hx hDom h
  refine ⟨l, ?_, hf, hs, he, hxl⟩
  unfold unlock
  refine List.mem_map.mpr ⟨l, hl, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem tryHead_lockAbove
    (hDom : ∀ A' : State sp.n, GrowsPayload A A' → domain sp A' Φ Φ.tree x)
    (h : LockAbove Φ x (sp.slot t) A) (self : Fin sp.n) :
    LockAbove Φ x (sp.slot t) (tryHead sp A Φ t self).1 := by
  unfold tryHead
  dsimp only
  split
  · exact h
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  have hwe : GrowsPayload A (walk sp A Φ t false).1 := GrowsPayload.refl A
  generalize walk sp A Φ t false = w at hw hwe
  obtain ⟨U, H, d⟩ := w
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  have hU : LockAbove Φ x (sp.slot t) U := by
    obtain ⟨l, hl, hrest⟩ :=
      unlock_lockAbove hTree hRoot hx (hDom A (.refl A)) h (views sp A Φ t false)
    exact ⟨l, hw ▸ hl, hrest⟩
  dsimp only
  split
  · exact h
  split
  · exact hU
  refine optimistic_lockAbove hTree hRoot hx (hDom _ ⟨fun e he => hwe.1 e he,
    fun o ho => hwe.2 o ho⟩) ?_
  obtain ⟨l, hl, hrest⟩ := hU
  exact ⟨l, by rw [(receive_locks _).1]; exact hl, hrest⟩

theorem tick_lockAbove (hDom : ∀ A' : State sp.n, GrowsPayload A A' → domain sp A' Φ Φ.tree x)
    (h : LockAbove Φ x (sp.slot t) A) (self : Fin sp.n)
    (ht : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ) : LockAbove Φ x (sp.slot t) (tick sp A Φ t self).1 := by
  unfold tick
  dsimp only
  split_ifs <;>
    first
    | exact h
    | exact tryHead_lockAbove hTree hRoot hx hDom h self

end LockAbove

/-- **One AC call keeps a fast lock of its slot at or above `x`** before the regular
confirmation time, when `x` is rooted and in the domain of the call's erased frame. -/
theorem step_lockAbove {Ψ : Frame sp.n} (hTree : (eraseFrame Ψ).tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree) {x : Node}
    (hx : ∃ B ∈ (eraseFrame Ψ).tree, B.root = x.root)
    (hDom : ∀ A' : State sp.n, GrowsPayload A A' →
      domain sp A' (eraseFrame Ψ) (eraseFrame Ψ).tree x)
    (h : LockAbove (eraseFrame Ψ) x (sp.slot t) A) (self : Fin sp.n)
    (ht : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ) (c : (epbsAC sp).Call) :
    LockAbove (eraseFrame Ψ) x (sp.slot t) ((epbsAC sp).step self A Ψ t c).1 := by
  classical
  have hE : LockAbove (eraseFrame Ψ) x (sp.slot t) (eraseState A) := h
  have hDE : ∀ A' : State sp.n, GrowsPayload (eraseState A) A' →
      domain sp A' (eraseFrame Ψ) (eraseFrame Ψ).tree x := hDom
  cases c with
  | tick => exact tick_lockAbove hTree hRoot hx hDE hE self ht
  | proposal =>
    obtain ⟨l, hl, hrest⟩ := hE
    exact ⟨l, by
      change l ∈ (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.locks
      rw [proposal_locks]; exact hl, hrest⟩
  | toFG => exact hE
  | message m =>
    have hg := receive_growsPayload (sp := sp) (A := eraseState A) (t := t) m
    refine tryHead_lockAbove hTree hRoot hx
      (fun A' h' => hDE A' ((hg.trans optimistic_growsPayload).trans h'))
      (optimistic_lockAbove hTree hRoot hx (hDE _ hg) ?_) self
    obtain ⟨l, hl, hrest⟩ := hE
    exact ⟨l, by rw [(receive_locks m).1]; exact hl, hrest⟩
  | block B =>
    have hg : GrowsPayload (eraseState A) (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) := by
      split <;> exact GrowsPayload.refl _
    refine tryHead_lockAbove hTree hRoot hx
      (fun A' h' => hDE A' ((hg.trans optimistic_growsPayload).trans h'))
      (optimistic_lockAbove hTree hRoot hx (hDE _ hg) ?_) self
    split <;> exact hE
  | restart => exact hE

open Classical in
/-- **An optimistic step on a full batch confirms and fast-locks at or above `x`.** With more
than three quarters of the seats honest, every honest seat holding a resolved vote at or above
`x` in the slot's view, `x` a candidate of the slot not vetoed, the confirmation and a fresh fast
lock of the slot are at or above `x`. -/
theorem optimistic_establish (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {x : Node}
    (hgate : joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ)
    (hx : Confirmation.Candidate Φ (sp.slot t) x) (hveto : ¬ veto sp A Φ t x)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hseats : seats.card = sp.committeeSize)
    (hFault : 4 * (seats \ Hn).card < seats.card)
    (hAssigned : ∀ a ∈ (A.headView Φ (sp.slot t) ⊤).support, a.signer ∈ seats)
    (hHonest : ∀ a ∈ (A.headView Φ (sp.slot t) ⊤).support, a.signer ∈ Hn → Extends Φ x a.target)
    (hCast : ∀ k ∈ Hn, ∃ a ∈ (A.headView Φ (sp.slot t) ⊤).support, a.signer = k ∧
      ∃ B ∈ Φ.tree, B.root = a.target.root) :
    Extends Φ x (optimistic sp A Φ t).latestConfirmed ∧
      LockAbove Φ x (sp.slot t) (optimistic sp A Φ t) := by
  obtain ⟨y, hy, hxy⟩ := optimisticSelect_extends hTree hRoot hgate hx hveto seats Hn hHs hseats
    hFault hAssigned hHonest hCast
  obtain ⟨hlat, hlock⟩ := optimistic_confirms hgate hy
  exact ⟨hxy.trans hlat, _, hlock, rfl, rfl, slot_le_fastExpiry (by omega), hxy⟩

section OnLine

variable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {x : Node}
  (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ x) (seats F : Finset (Fin sp.n))
  (hseats : seats.card = sp.committeeSize) (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
include hRoot hFb hseats hFault

/-- **A HEAD attempt keeps every lock on `x`'s line**, when the pool it ends with is on the
line. -/
theorem tryHead_onLine (hA : LocksOnLine Φ x 0 A) (self : Fin sp.n)
    (hPool : PoolOnLine Φ x (sp.slot t) seats F (tryHead sp A Φ t self).1.heads) :
    LocksOnLine Φ x 0 (tryHead sp A Φ t self).1 := by
  revert hPool
  unfold tryHead
  dsimp only
  split
  · exact fun _ => hA
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  generalize walk sp A Φ t false = w at hw
  obtain ⟨U, H, d⟩ := w
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  have hU : LocksOnLine Φ x 0 U :=
    locksOnLine_of_locks_eq hw (onLine_unlock hRoot hFb hA _ _)
  dsimp only
  split
  · exact fun _ => hA
  split
  · exact fun _ => locksOnLine_of_locks_eq (A := U) rfl hU
  intro hPool
  refine onLine_optimistic hRoot ?_ seats F hseats hFault fun _ => ?_
  · exact locksOnLine_of_locks_eq ((receive_locks _).1.trans rfl)
      (locksOnLine_of_locks_eq (A := U) rfl hU)
  · rw [optimistic_pool] at hPool; exact hPool

/-- **One AC call keeps every lock on `x`'s line** before the regular confirmation time. -/
theorem step_onLine_eq {Ψ : Frame sp.n} (hΦ : Φ = eraseFrame Ψ) (hA : LocksOnLine Φ x 0 A)
    (self : Fin sp.n) (ht : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ) (c : (epbsAC sp).Call)
    (hPool : PoolOnLine Φ x (sp.slot t) seats F ((epbsAC sp).step self A Ψ t c).1.heads) :
    LocksOnLine Φ x 0 ((epbsAC sp).step self A Ψ t c).1 := by
  subst hΦ
  have hsub : ∀ {B : State sp.n}
      (hBC : ∀ e ∈ B.heads, e ∈ ((epbsAC sp).step self A Ψ t c).1.heads),
      PoolOnLine (eraseFrame Ψ) x (sp.slot t) seats F B.heads := fun hBC =>
    poolOnLine_iff.mpr fun e he => poolOnLine_iff.mp hPool e (hBC e he)
  have hE : LocksOnLine (eraseFrame Ψ) x 0 (eraseState A) :=
    locksOnLine_of_locks_eq (A := A) rfl hA
  cases c with
  | tick =>
    revert hPool
    change PoolOnLine _ x _ seats F (tick sp (eraseState A) (eraseFrame Ψ) t self).1.heads →
      LocksOnLine _ x 0 (tick sp (eraseState A) (eraseFrame Ψ) t self).1
    unfold tick
    dsimp only
    split_ifs <;>
      first
      | exact fun _ => hE
      | exact tryHead_onLine hRoot hFb seats F hseats hFault hE self
  | proposal =>
    exact locksOnLine_of_locks_eq (proposal_locks (sp := sp) (A := eraseState A)) hE
  | toFG => exact hE
  | message m =>
    refine tryHead_onLine hRoot hFb seats F hseats hFault
      (onLine_optimistic hRoot ?_ seats F hseats hFault fun _ => hsub fun e he => ?_) self hPool
    · exact locksOnLine_of_locks_eq (receive_locks m).1 hE
    · exact tryHead_heads_sub self e (by rw [optimistic_pool]; exact he)
  | block B =>
    refine tryHead_onLine hRoot hFb seats F hseats hFault
      (onLine_optimistic hRoot ?_ seats F hseats hFault fun _ => hsub fun e he => ?_) self hPool
    · split
      · exact hE
      · exact locksOnLine_of_locks_eq (A := eraseState A) rfl hE
    · exact tryHead_heads_sub self e (by rw [optimistic_pool]; exact he)
  | restart => exact locksOnLine_of_locks_eq (A := eraseState A) rfl hE

end OnLine

end AC

end Consensus.EpbsGoldilocks

end
