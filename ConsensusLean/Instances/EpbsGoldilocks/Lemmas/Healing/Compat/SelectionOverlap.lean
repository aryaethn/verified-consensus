module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable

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

/-- A selection is rooted in the frame. -/
theorem select_rooted {joined : Prop} {veto : Node → Prop} {V : Declaration sp.n Node} {y : Node}
    (hy : Confirmation.optimisticSelect sp Φ t joined veto V = some y) :
    ∃ B ∈ Φ.tree, B.root = y.root := by
  unfold Confirmation.optimisticSelect at hy
  dsimp only at hy
  split at hy
  · obtain ⟨B, hB, -, hr, -⟩ := (Confirmation.deepest_spec hy).1.1
    exact ⟨B, hB, hr⟩
  · cases hy

/-- Live locks stay on the line. -/
theorem locksOn_live (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {A : State sp.n} {x : Node} (h : LocksOn Φ A x) :
    ∀ l ∈ live sp A Φ t, (∃ B ∈ Φ.tree, B.root = l.target.root) ∧
      (Extends Φ x l.target ∨ Extends Φ l.target x) := by
  intro l hl
  obtain ⟨l₀, h₀, -, -, -, -, -, -, hx⟩ := mem_live hl
  exact ⟨live_root hl, comparable_of_extends hRoot (h l₀ h₀).2 hx⟩

/-- **An optimistic step keeps the locks on the line** when its selection is above `x`. -/
theorem locksOn_optimistic (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {A : State sp.n} {x : Node} (h : LocksOn Φ A x)
    (hsel : ∀ y, Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = some y → Extends Φ x y) :
    LocksOn Φ (optimistic sp A Φ t) x := by
  intro l hl
  rw [optimistic_locks_eq] at hl
  split at hl
  · exact h l hl
  · rename_i y hy
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨select_rooted hy, Or.inl (hsel y hy)⟩
    · exact locksOn_live hRoot h l hl

/-- **Unlocking keeps the locks on the line** of a node above the finalized root. -/
theorem locksOn_unlock (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {A : State sp.n} {x : Node} (hF : ∃ B ∈ Φ.tree, B.root = Φ.F.root)
    (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x) (h : LocksOn Φ A x)
    (V : Declaration sp.n Node) (batch : Nat) : LocksOn Φ (unlock sp A Φ t V batch) x := by
  intro l hl
  obtain ⟨l₀, h₀, -, -, -, hkeep, hmove⟩ := unlock_locks hl
  have hl₀ := locksOn_live hRoot h l₀ h₀
  by_cases hb : batch ≤ l₀.slot
  · rw [hkeep hb]; exact hl₀
  rcases hmove (not_le.mp hb) with ht | ⟨y, rfl, -, hy, -⟩
  · rw [ht]; exact ⟨hF, Or.inr hFx⟩
  · exact ⟨rooted_of_extends hy hl₀.1, comparable_of_extends hRoot hl₀.2 hy⟩

/-- The state a HEAD attempt emits from carries the walk's unlocked locks. -/
theorem tryHead_readPoint_locks (self : Fin sp.n) {A : State sp.n} :
    ∀ e ∈ (tryHead sp A Φ t self).2,
      e.readPoint.locks = (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks := by
  unfold tryHead
  dsimp only
  split
  · intro e he; cases he
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  generalize walk sp A Φ t false = w at hw
  obtain ⟨U, H, d⟩ := w
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  dsimp only
  split
  · intro e he; cases he
  split
  · intro e he; cases he
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact hw

/-- **A HEAD attempt keeps the locks on the line** when every emitted HEAD's selection, read with
the locks on the line, is above `x`. -/
theorem locksOn_tryHead (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (self : Fin sp.n) {A : State sp.n} {x : Node} (hF : ∃ B ∈ Φ.tree, B.root = Φ.F.root)
    (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x) (h : LocksOn Φ A x)
    (hsel : ∀ e ∈ (tryHead sp A Φ t self).2, ∀ b, e.msg = .head b →
      LocksOn Φ (receive sp e.readPoint t e.msg) x →
      ∀ y, Confirmation.optimisticSelect sp Φ t (joined sp (receive sp e.readPoint t e.msg) t)
        (veto sp (receive sp e.readPoint t e.msg) Φ t)
        ((receive sp e.readPoint t e.msg).headView Φ (sp.slot t) ⊤) = some y → Extends Φ x y) :
    LocksOn Φ (tryHead sp A Φ t self).1 x ∧
      ∀ e ∈ (tryHead sp A Φ t self).2, LocksOn Φ (receive sp e.readPoint t e.msg) x := by
  have hR : ∀ e ∈ (tryHead sp A Φ t self).2, LocksOn Φ (receive sp e.readPoint t e.msg) x :=
    fun e he => ((locksOn_unlock hRoot hF hFx h _ _).of_locks
      (tryHead_readPoint_locks self e he)).of_locks (receive_locks e.msg).1
  refine ⟨?_, hR⟩
  rcases tryHead_lock_cases (A := A) (Φ := Φ) (t := t) self with hl | ⟨-, -, -, -, hl⟩ |
      ⟨e, he, b, hb, hE⟩
  · exact h.of_locks hl
  · exact (locksOn_unlock hRoot hF hFx h _ _).of_locks hl
  · rw [hE]
    exact locksOn_optimistic hRoot (hR e he) (hsel e he b hb (hR e he))

open Classical in
/-- **One AC call before the regular phase keeps the locks on the line** of a node above the
finalized root, when every inbound selection and every emitted HEAD's selection, read with the
locks on the line, is above `x`. It also keeps them at every emitted HEAD's state. -/
theorem locksOn_step {Ψ : Frame sp.n} (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root)
      (eraseFrame Ψ).tree) (self : Fin sp.n) {A : State sp.n} {x : Node}
    (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) (c : (epbsAC sp).Call)
    (hF : ∃ B ∈ (eraseFrame Ψ).tree, B.root = (eraseFrame Ψ).F.root)
    (hFx : Extends (eraseFrame Ψ) ⟨(eraseFrame Ψ).F.root, .pending⟩ x)
    (h : LocksOn (eraseFrame Ψ) A x)
    (hsel1 : ∀ U, ((∃ m, c = .message m ∧ U = receive sp (eraseState A) t m) ∨
        (∃ B, c = .block B ∧
          U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
            eraseState A else
            { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks }))) →
      LocksOn (eraseFrame Ψ) U x →
      ∀ y, Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
        (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some y →
      Extends (eraseFrame Ψ) x y)
    (hsel2 : ∀ e ∈ ((epbsAC sp).step self A Ψ t c).2, ∀ b, e.msg = .head b →
      LocksOn (eraseFrame Ψ) (receive sp e.readPoint t e.msg) x →
      ∀ y, Confirmation.optimisticSelect sp (eraseFrame Ψ) t
        (joined sp (receive sp e.readPoint t e.msg) t)
        (veto sp (receive sp e.readPoint t e.msg) (eraseFrame Ψ) t)
        ((receive sp e.readPoint t e.msg).headView (eraseFrame Ψ) (sp.slot t) ⊤) = some y →
      Extends (eraseFrame Ψ) x y) :
    LocksOn (eraseFrame Ψ) ((epbsAC sp).step self A Ψ t c).1 x ∧
      ∀ e ∈ ((epbsAC sp).step self A Ψ t c).2,
        LocksOn (eraseFrame Ψ) (receive sp e.readPoint t e.msg) x := by
  classical
  have hE : LocksOn (eraseFrame Ψ) (eraseState A) x := h.of_locks rfl
  have hne : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ := ne_of_lt ht
  cases c with
  | tick =>
    change LocksOn _ (tick sp (eraseState A) (eraseFrame Ψ) t self).1 x ∧
      ∀ e ∈ (tick sp (eraseState A) (eraseFrame Ψ) t self).2, _
    change ∀ e ∈ (tick sp (eraseState A) (eraseFrame Ψ) t self).2, _ at hsel2
    by_cases hj : joined sp (eraseState A) t
    · by_cases hh : t = sp.ts (sp.slot t) + sp.Δ
      · rw [tick_eq_tryHead self hj hh] at hsel2 ⊢
        exact locksOn_tryHead hRoot self hF hFx hE hsel2
      · rw [tick_eq_self self (Or.inr ⟨hh, hne⟩)]
        exact ⟨hE, fun e he => by cases he⟩
    · rw [tick_eq_self self (Or.inl hj)]
      exact ⟨hE, fun e he => by cases he⟩
  | proposal =>
    refine ⟨hE.of_locks ?_, fun e he => by cases he⟩
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.locks = _
    rw [proposal_locks]
  | toFG => exact ⟨hE, fun e he => by cases he⟩
  | message m =>
    have hU : LocksOn (eraseFrame Ψ) (receive sp (eraseState A) t m) x :=
      hE.of_locks (receive_locks m).1
    exact locksOn_tryHead hRoot self hF hFx
      (locksOn_optimistic hRoot hU (hsel1 _ (Or.inl ⟨m, rfl, rfl⟩) hU)) hsel2
  | block B =>
    have hU : LocksOn (eraseFrame Ψ) (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks }) x := by
      split <;> exact hE.of_locks rfl
    exact locksOn_tryHead hRoot self hF hFx
      (locksOn_optimistic hRoot hU (hsel1 _ (Or.inr ⟨B, rfl, rfl⟩) hU)) hsel2
  | restart => exact ⟨hE.of_locks rfl, fun e he => by cases he⟩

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
