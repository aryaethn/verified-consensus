module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockStep

/-! # Each new fast lock is written by a recorded read

`Compat.LockStep` (LockStep.lean) traces a new fast lock to its counted ballots. For comparing
locks of one slot the kind of the write matters: a regular write lies below its regular
confirmation (`Confirmation.getConfirmation` over the read's frame and view), an optimistic write
is the optimistic selection itself. Both reads record a tally with that frame, slot and view in
the same call. `WriteStep Φ t A A'`: the tallies grow by a prefix, and every fast lock of `A'` is
a fast lock of `A` of the same slot moved to a refined ancestor, or is written by a new tally of
the prefix (`Writes`). Every AC call but a restart has it (`writeStep_step`), with the same case
analysis as `lockStep_step`. -/

public section

namespace Consensus.EpbsGoldilocks.Compat

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- **The tally `q` confirmed `x`**: its regular confirmation, or its optimistic selection. -/
def Confirms (sp : ACParams) (q : Tally sp.n) (x : Node) : Prop :=
  (q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
  (q.kind = .optimistic ∧ ∃ (jn : Prop) (ve : Node → Prop),
    Confirmation.optimisticSelect sp q.frame q.time jn ve q.heads = some x)

theorem confirms_iff {q : Tally sp.n} {x : Node} : Confirms sp q x ↔
    (q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
    (q.kind = .optimistic ∧ ∃ (jn : Prop) (ve : Node → Prop),
      Confirmation.optimisticSelect sp q.frame q.time jn ve q.heads = some x) := Iff.rfl

/-- **`q` writes a fast lock on `y`**: `y` refines, in `q`'s frame, a node that `q` confirmed. -/
def Writes (sp : ACParams) (q : Tally sp.n) (y : Node) : Prop :=
  ∃ x, Extends q.frame y x ∧ Confirms sp q x

theorem writes_iff {q : Tally sp.n} {y : Node} :
    Writes sp q y ↔ ∃ x, Extends q.frame y x ∧ Confirms sp q x := Iff.rfl

theorem Writes.down {q : Tally sp.n} {y z : Node} (h : Writes sp q y) (hz : Extends q.frame z y) :
    Writes sp q z :=
  let ⟨x, hx, hc⟩ := h
  ⟨x, hz.trans hx, hc⟩

/-- **`q` writes a fast lock on `y` past the fast threshold** (stock's `FastLockAt` with its
counted supporters, Goldilocks/Lemmas/Growing/AC/Transfer.lean:154-158): `y` refines, in `q`'s
frame, a node `f` below a node `x` that `q` confirmed, and at least half the committee is in
`q`'s score at `f`. A regular read writes its fast lock at such an `f` (`AC.regular`'s fast
path). -/
def FastWrites (sp : ACParams) (q : Tally sp.n) (y : Node) : Prop :=
  ∃ f x, Extends q.frame y f ∧ Extends q.frame f x ∧ Confirms sp q x ∧
    sp.committeeSize ≤ 2 * q.heads.score (Extends q.frame f) ∧
    (∃ B ∈ q.frame.tree, B.root = f.root) ∧ f ≠ ⟨sp.genesisRoot, .pending⟩

theorem fastWrites_iff {q : Tally sp.n} {y : Node} : FastWrites sp q y ↔
    ∃ f x, Extends q.frame y f ∧ Extends q.frame f x ∧ Confirms sp q x ∧
      sp.committeeSize ≤ 2 * q.heads.score (Extends q.frame f) ∧
      (∃ B ∈ q.frame.tree, B.root = f.root) ∧ f ≠ ⟨sp.genesisRoot, .pending⟩ := Iff.rfl

theorem FastWrites.down {q : Tally sp.n} {y z : Node} (h : FastWrites sp q y)
    (hz : Extends q.frame z y) : FastWrites sp q z :=
  let ⟨f, x, hf, hx, hc, hs, hB, hg⟩ := h
  ⟨f, x, hz.trans hf, hx, hc, hs, hB, hg⟩

/-- One AC call's fast locks: moved down, or written by a new tally. -/
def WriteStep (Φ : Frame sp.n) (A A' : State sp.n) : Prop :=
  A.heads ⊆ A'.heads ∧ ∃ qs, A'.tallies = qs ++ A.tallies ∧ ∀ l' ∈ A'.locks,
    (∃ l ∈ A.locks, l.fast = l'.fast ∧ l.slot = l'.slot ∧ Extends Φ l'.target l.target ∧
      l.expiry = l'.expiry) ∨
    ∃ q ∈ qs, q.frame = Φ ∧ q.slot = l'.slot ∧ (q.kind = .optimistic → l'.fast = true) ∧
      Writes sp q l'.target ∧ (q.kind = .regular → l'.fast = true → FastWrites sp q l'.target) ∧
      ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧ ∃ u, (b, u) ∈ A'.heads

theorem writeStep_iff {Φ : Frame sp.n} {A A' : State sp.n} : WriteStep Φ A A' ↔
    A.heads ⊆ A'.heads ∧ ∃ qs, A'.tallies = qs ++ A.tallies ∧ ∀ l' ∈ A'.locks,
      (∃ l ∈ A.locks, l.fast = l'.fast ∧ l.slot = l'.slot ∧ Extends Φ l'.target l.target ∧
      l.expiry = l'.expiry) ∨
      ∃ q ∈ qs, q.frame = Φ ∧ q.slot = l'.slot ∧ (q.kind = .optimistic → l'.fast = true) ∧
        Writes sp q l'.target ∧
        (q.kind = .regular → l'.fast = true → FastWrites sp q l'.target) ∧
        ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧ ∃ u, (b, u) ∈ A'.heads := Iff.rfl

variable {Φ : Frame sp.n} {t : Time}

/-- Same locks, tallies grown by a prefix. -/
theorem WriteStep.of_eq {A A' : State sp.n} (hh : A.heads ⊆ A'.heads)
    (ht : ∃ qs, A'.tallies = qs ++ A.tallies) (hl : A'.locks = A.locks) : WriteStep Φ A A' := by
  obtain ⟨qs, hqs⟩ := ht
  exact ⟨hh, qs, hqs, fun l hl' => Or.inl ⟨l, hl ▸ hl', rfl, rfl, .refl, rfl⟩⟩

theorem WriteStep.refl (A : State sp.n) : WriteStep Φ A A := .of_eq (fun _ h => h) ⟨[], rfl⟩ rfl

theorem WriteStep.trans {A B C : State sp.n} (h₁ : WriteStep Φ A B) (h₂ : WriteStep Φ B C) :
    WriteStep Φ A C := by
  obtain ⟨hh₁, qs₁, h₁t, h₁l⟩ := h₁
  obtain ⟨hh₂, qs₂, h₂t, h₂l⟩ := h₂
  refine ⟨List.Subset.trans hh₁ hh₂, qs₂ ++ qs₁, by rw [h₂t, h₁t, List.append_assoc],
    fun l hl => ?_⟩
  rcases h₂l l hl with ⟨l₁, h₁, hf₁, hs₁, hx₁, he₁⟩ | ⟨q, hq, h⟩
  · rcases h₁l l₁ h₁ with ⟨l₀, h₀, hf₀, hs₀, hx₀, he₀⟩ | ⟨q, hq, hqΦ, hqs, hko, hw, hfw, hheld⟩
    · exact Or.inl ⟨l₀, h₀, hf₀.trans hf₁, hs₀.trans hs₁, hx₁.trans hx₀, he₀.trans he₁⟩
    · refine Or.inr ⟨q, List.mem_append_right _ hq, hqΦ, hqs.trans hs₁,
        fun hk => hf₁ ▸ hko hk, hw.down (hqΦ ▸ hx₁),
        fun hk hf => (hfw hk (hf₁.trans hf)).down (hqΦ ▸ hx₁), fun b hb => ?_⟩
      obtain ⟨hbs, u, hu⟩ := hheld b hb
      exact ⟨hbs, u, hh₂ hu⟩
  · exact Or.inr ⟨q, List.mem_append_left _ hq, h⟩

theorem WriteStep.congr {A U U' : State sp.n} (h : WriteStep Φ A U)
    (hh : U'.heads = U.heads) (ht : U'.tallies = U.tallies) (hl : U'.locks = U.locks) :
    WriteStep Φ A U' := by
  obtain ⟨hh', qs, hqs, hS⟩ := h
  refine ⟨hh ▸ hh', qs, ht.trans hqs, fun l h' => ?_⟩
  rcases hS l (hl ▸ h') with h | ⟨q, hq, h1, h2, h5, h3, h6, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, hq, h1, h2, h5, h3, h6, hh ▸ h4⟩

/-- A step whose locks all move down and whose tallies gain one entry. -/
def DownStep (Φ : Frame sp.n) (A U : State sp.n) : Prop :=
  U.heads = A.heads ∧ (∃ q, U.tallies = q :: A.tallies) ∧ ∀ l' ∈ U.locks,
    ∃ l ∈ A.locks, l.fast = l'.fast ∧ l.slot = l'.slot ∧ Extends Φ l'.target l.target ∧
      l.expiry = l'.expiry

theorem DownStep.toWrite {A U : State sp.n} (h : DownStep Φ A U) : WriteStep Φ A U := by
  obtain ⟨hh, ⟨q, hq⟩, hl⟩ := h
  exact ⟨hh ▸ fun _ h => h, [q], hq, fun l h' => Or.inl (hl l h')⟩

/-- A head view's resolved support is held. -/
private theorem headView_support_held (A : State sp.n) (Φ : Frame sp.n) (s : Nat)
    (cut : Goldilocks.AC.ETime) {b : HeadVote sp.n} (hb : b ∈ (A.headView Φ s cut).support) :
    b ∈ (A.headView Φ s cut).held := by
  classical
  unfold State.headView Pool.read at hb ⊢
  exact (Finset.mem_filter.mp hb).1

private theorem receive_tallies' (A : State sp.n) (u : Time) (m : Message sp.n) :
    (AC.receive sp A u m).tallies = A.tallies := by
  cases m <;> simp only [AC.receive] <;> try (split <;> rfl)

theorem writeStep_receive (A : State sp.n) (u : Time) (m : Message sp.n) :
    WriteStep Φ A (AC.receive sp A u m) :=
  .of_eq (lockStep_iff.mp (lockStep_receive (Φ := Φ) (t := 0) A u m)).1
    ⟨[], by rw [receive_tallies']; rfl⟩ (AC.receive_locks m).1

private theorem down_of_live' {A : State sp.n} {l : Lock} (hl : l ∈ AC.live sp A Φ t) :
    ∃ l₀ ∈ A.locks, l₀.fast = l.fast ∧ l₀.slot = l.slot ∧ Extends Φ l.target l₀.target ∧
      l₀.expiry = l.expiry := by
  obtain ⟨l₀, h₀, -, -, hs, hfa, he, -, hx⟩ := AC.mem_live hl
  exact ⟨l₀, h₀, hfa.symm, hs.symm, hx, he.symm⟩

open Classical in
private theorem optimistic_tallies' (A : State sp.n) :
    (AC.optimistic sp A Φ t).tallies =
      (if AC.joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
        [(⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩ :
          Tally sp.n)] else []) ++ A.tallies := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split_ifs <;> split <;> (try split_ifs) <;> rfl

private theorem cond_of_optimisticSelect {jn : Prop} {ve : Node → Prop} {V : Declaration sp.n Node}
    {x : Node} (h : Confirmation.optimisticSelect sp Φ t jn ve V = some x) :
    jn ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ := by
  unfold Confirmation.optimisticSelect at h
  dsimp only at h
  split at h
  · assumption
  · cases h

private theorem optimistic_locks_fast {A : State sp.n} {l : Lock}
    (hl : l ∈ (AC.optimistic sp A Φ t).locks) :
    l ∈ A.locks ∨ l ∈ AC.live sp A Φ t ∨ (l.slot = sp.slot t ∧ l.fast = true ∧
      Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t)
        (A.headView Φ (sp.slot t) ⊤) = some l.target) := by
  classical
  unfold AC.optimistic at hl
  dsimp only at hl
  by_cases hc : AC.joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hl
    split at hl
    · exact Or.inl hl
    · rename_i x hx
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inr (Or.inr ⟨rfl, rfl, hx⟩)
      · exact Or.inr (Or.inl hl)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hl
    split at hl
    · exact Or.inl hl
    · rename_i x hx
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inr (Or.inr ⟨rfl, rfl, hx⟩)
      · exact Or.inr (Or.inl hl)

/-- **The optimistic step** writes its new lock by its optimistic tally. -/
theorem writeStep_optimistic (A : State sp.n) : WriteStep Φ A (AC.optimistic sp A Φ t) := by
  classical
  have hh : (AC.optimistic sp A Φ t).heads = A.heads := AC.optimistic_pool
  refine ⟨hh ▸ fun _ h => h, _, optimistic_tallies' A, fun l hl => ?_⟩
  rcases optimistic_locks_fast hl with h | h | ⟨hs, hfa, hx⟩
  · exact Or.inl ⟨l, h, rfl, rfl, .refl, rfl⟩
  · exact Or.inl (down_of_live' h)
  · refine Or.inr ⟨⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩,
      ?_, rfl, hs.symm, fun _ => hfa, ⟨l.target, .refl, Or.inr ⟨rfl, _, _, hx⟩⟩,
      fun hk => (nomatch hk), fun b hb => ?_⟩
    · rw [ite_eq_left_iff.mpr (fun h => absurd (cond_of_optimisticSelect hx) h)]
      exact List.mem_singleton_self _
    · have hb' : b ∈ (A.headView Φ (sp.slot t) ⊤).held := by
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hb
        · exact headView_support_held A Φ _ _ hb
      obtain ⟨u, hu, hbs⟩ := AC.mem_headView_held hb'
      exact ⟨hbs, u, hh ▸ hu⟩

/-- **The regular step** writes its fast lock by its regular tally: the lock lies below the
regular confirmation. -/
private theorem regular_heads' (A : State sp.n) (s : Nat) :
    (AC.regular sp A Φ t s).heads = A.heads := by
  unfold AC.regular
  dsimp only
  split
  · rfl
  · simp only [AC.record]
    split_ifs <;> rfl

theorem writeStep_regular (A : State sp.n) :
    WriteStep Φ A (AC.regular sp A Φ t (sp.slot t - 1)) := by
  classical
  have hh := regular_heads' (Φ := Φ) (t := t) A (sp.slot t - 1)
  refine ⟨hh ▸ fun _ h => h, ?_⟩
  revert hh
  unfold AC.regular
  dsimp only
  split
  · exact fun _ => ⟨[_], rfl, fun l hl => Or.inl ⟨l, hl, rfl, rfl, .refl, rfl⟩⟩
  · rename_i x hx
    intro hh
    have held : ∀ b, b ∈ (A.headView Φ (sp.slot t - 1) ⊤).held ∪
        (A.headView Φ (sp.slot t - 1) (Goldilocks.AC.ETime.of (sp.ts ↑(sp.slot t - 1) +
          2 * sp.Δ))).support → b.slot = sp.slot t - 1 ∧ ∃ u, (b, u) ∈ A.heads := by
      intro b hb
      rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨u, hu, hbs⟩ := AC.mem_headView_held (Φ := Φ) hb
        exact ⟨hbs, u, hu⟩
      · obtain ⟨u, hu, hbs⟩ := AC.mem_headView_held (Φ := Φ) (headView_support_held A Φ _ _ hb)
        exact ⟨hbs, u, hu⟩
    refine ⟨[_], by simp only [AC.record]; split_ifs <;> rfl, fun l hl => ?_⟩
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
        obtain ⟨y, hy, rfl⟩ := hl
        have hp := (Confirmation.deepest_spec hy).1
        refine Or.inr ⟨_, List.mem_singleton_self _, rfl, rfl, fun _ => rfl, ⟨x, hp.1.2.2.1,
          Or.inl ⟨rfl, hx⟩⟩, fun _ _ => ⟨y, x, .refl, hp.1.2.2.1, Or.inl ⟨rfl, hx⟩, hp.2,
          let ⟨B, hB, _, hBr, _⟩ := hp.1.1; ⟨B, hB, hBr⟩, hp.1.2.1⟩, ?_⟩
        intro b hb
        obtain ⟨hbs, u, hu⟩ := held b hb
        exact ⟨hbs, u, by simp only [AC.record]; split_ifs <;> exact hu⟩
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
        obtain ⟨y, hy, rfl⟩ := hl
        have hp := (Confirmation.deepest_spec hy).1
        refine Or.inr ⟨_, List.mem_singleton_self _, rfl, rfl, ?_,
          ⟨x, hp.1.2.2.1, Or.inl ⟨rfl, hx⟩⟩, fun _ hf => (nomatch hf), ?_⟩
        · intro h; cases h
        · intro b hb
          obtain ⟨hbs, u, hu⟩ := held b hb
          exact ⟨hbs, u, by simp only [AC.record]; split_ifs <;> exact hu⟩
    · exact Or.inl (down_of_live' hl)

variable (hanch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
  Extends Φ ⟨Φ.F.root, .pending⟩ y)
include hanch

private theorem unlock_down (A : State sp.n) (V : Declaration sp.n Node) (batch : Nat) :
    ∀ l ∈ (AC.unlock sp A Φ t V batch).locks,
      ∃ l₀ ∈ A.locks, l₀.fast = l.fast ∧ l₀.slot = l.slot ∧ Extends Φ l.target l₀.target ∧
        l₀.expiry = l.expiry := by
  intro l hl
  obtain ⟨l₀, h₀, hs, hfa, hex, heq, hmove⟩ := AC.unlock_locks hl
  obtain ⟨l₁, h₁, hf₁, hs₁, hx₁, he₁⟩ := down_of_live' h₀
  have hdown : Extends Φ l.target l₀.target := by
    by_cases hb : batch ≤ l₀.slot
    · rw [heq hb]
    · rcases hmove (not_le.mp hb) with h | ⟨x, hxe, -, hx, -⟩
      · rw [h]; exact hanch _ (AC.live_root h₀)
      · rw [hxe]; exact hx
  exact ⟨l₁, h₁, hf₁.trans hfa.symm, hs₁.trans hs.symm, hdown.trans hx₁, he₁.trans hex.symm⟩

theorem downStep_walk (A : State sp.n) (proposer atPtc : Bool) :
    DownStep Φ A (AC.walk sp A Φ t proposer atPtc).1 :=
  ⟨rfl, ⟨_, rfl⟩, fun l hl => unlock_down hanch A _ _ l (by rw [← AC.walk_locks]; exact hl)⟩

/-- **A HEAD attempt**: the walk's unlock moves every lock down; the optimistic step after the
cast writes by its tally. -/
theorem writeStep_tryHead (A : State sp.n) (self : Fin sp.n) :
    WriteStep Φ A (AC.tryHead sp A Φ t self).1 := by
  have hW := downStep_walk hanch A false false (t := t)
  unfold AC.tryHead
  dsimp only
  split
  · exact .refl _
  generalize AC.walk sp A Φ t false = w at hW
  obtain ⟨U, H, d⟩ := w
  dsimp only at hW ⊢
  obtain ⟨hhW, ⟨q, hq⟩, hl⟩ := hW
  split
  · exact .refl _
  split
  · exact ⟨hhW ▸ fun _ h => h, [q], hq, fun l h => Or.inl (hl l h)⟩
  · refine (WriteStep.trans ?_ (writeStep_receive _ _ _)).trans (writeStep_optimistic _)
    refine ⟨hhW ▸ fun _ h => h, [?q'], ?_, fun l h => Or.inl (hl l h)⟩
    rotate_left
    · change U.tallies.modifyHead _ = _
      rw [hq]
      rfl

/-- **A tick**: a HEAD attempt, or the regular step and a PTC ballot. -/
theorem writeStep_tick (A : State sp.n) (self : Fin sp.n) :
    WriteStep Φ A (AC.tick sp A Φ t self).1 := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact .refl _
  split
  · exact writeStep_tryHead hanch A self
  split
  · have hU : WriteStep Φ A (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) :=
      by
        split
        · exact .refl _
        · exact writeStep_regular A
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · refine hU.trans (.of_eq (fun _ h => h) ⟨[?q'], ?_⟩ rfl)
      rotate_left
      · change (AC.receive sp _ t _).tallies = _
        rw [receive_tallies']
        rfl
    · exact hU
  · exact .refl _

/-- **Every AC call but a restart** has the write step, in the erased frame it is given. -/
theorem writeStep_step {Ψ : Frame sp.n} (hΨ : Φ = eraseFrame Ψ) (A : State sp.n)
    (self : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    WriteStep Φ A ((epbsAC sp).step self A Ψ t c).1 := by
  subst hΨ
  have hE : WriteStep (eraseFrame Ψ) A (eraseState A) := .of_eq (fun _ h => h) ⟨[], rfl⟩ rfl
  cases c with
  | tick => exact hE.trans (writeStep_tick hanch _ self)
  | proposal =>
    change WriteStep _ A (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact hE
    · exact hE.trans (.of_eq (fun _ h => h) ⟨[_], rfl⟩ rfl)
  | toFG => exact hE
  | message m =>
    exact hE.trans (((writeStep_receive _ _ m).trans (writeStep_optimistic _)).trans
      (writeStep_tryHead hanch _ self))
  | block B =>
    refine hE.trans (WriteStep.trans ?_ (writeStep_tryHead hanch _ self))
    refine WriteStep.trans ?_ (writeStep_optimistic _)
    split
    · exact .refl _
    · exact .of_eq (fun _ h => h) ⟨[], rfl⟩ rfl
  | restart => exact absurd rfl hc

end Consensus.EpbsGoldilocks.Compat

end
