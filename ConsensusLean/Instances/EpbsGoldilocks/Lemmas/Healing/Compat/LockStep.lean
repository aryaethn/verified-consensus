module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # One AC call's fast locks (one frame)

`LockStep Φ t A A'`: the HEAD pool only grows from `A` to `A'`, and every fast lock of `A'` is a
fast lock of `A` of the same slot moved down to a refined ancestor in `Φ` (`live`, `unlock`, the
fallback `⟨F, PENDING⟩` included), or a new write at slot `slot t` or `slot t - 1`: a set of at
least half of the committee whose members each hold, in `A'`'s pool, a ballot of the lock's slot
whose target extends the lock's. The optimistic step writes with its actual signers (three
quarters), the regular step with the direct supporters behind its score (half). Every AC call
except a restart has this step (`lockStep_step`). -/

public section

namespace Consensus.EpbsGoldilocks.Compat

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- **A fast lock newly written by an AC call at time `t`** from `A` to `A'`, in the frame `Φ`.
Its counted set is half of the committee, each member with a ballot of the lock's slot in
`A'`'s pool whose target extends the lock's. It is optimistic (the lock's slot is the current
one, before `ts + 2Δ`), or regular (at `ts + 2Δ` of the next slot) with a confirmed `W` at or
above the lock's target, the participants `P` of the view (signers of `A'`'s ballots of the
slot, covering every ballot of the slot in `A`'s pool), and the supporters `M ⊆ P` of `W`
(ballots extending `W`), a strict majority of `P`. -/
def NewWrite (Φ : Frame sp.n) (t : Time) (A A' : State sp.n) (l : Lock) : Prop :=
  (∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
    ∀ k ∈ S, ∃ a : HeadVote sp.n, ∃ u, a.signer = k ∧ a.slot = l.slot ∧
      (a, u) ∈ A'.heads ∧ Extends Φ l.target a.target) ∧
  ((l.slot = sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ) ∨
    (t = sp.ts (sp.slot t) + 2 * sp.Δ ∧ l.slot + 1 = sp.slot t ∧ ∃ W, Extends Φ l.target W ∧
      ∃ P M : Finset (Fin sp.n), M ⊆ P ∧ P.card < 2 * M.card ∧
        (∀ e ∈ A.heads, e.1.slot = l.slot → e.1.signer ∈ P) ∧
        (∀ k ∈ P, ∃ c : HeadVote sp.n, ∃ u, (c, u) ∈ A'.heads ∧ c.signer = k ∧ c.slot = l.slot) ∧
        ∀ k ∈ M, ∃ c : HeadVote sp.n, ∃ u, (c, u) ∈ A'.heads ∧ c.signer = k ∧ c.slot = l.slot ∧
          Extends Φ W c.target))

theorem newWrite_iff {Φ : Frame sp.n} {t : Time} {A A' : State sp.n} {l : Lock} :
    NewWrite Φ t A A' l ↔
    (∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      ∀ k ∈ S, ∃ a : HeadVote sp.n, ∃ u, a.signer = k ∧ a.slot = l.slot ∧
        (a, u) ∈ A'.heads ∧ Extends Φ l.target a.target) ∧
    ((l.slot = sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ) ∨
      (t = sp.ts (sp.slot t) + 2 * sp.Δ ∧ l.slot + 1 = sp.slot t ∧ ∃ W, Extends Φ l.target W ∧
        ∃ P M : Finset (Fin sp.n), M ⊆ P ∧ P.card < 2 * M.card ∧
          (∀ e ∈ A.heads, e.1.slot = l.slot → e.1.signer ∈ P) ∧
          (∀ k ∈ P, ∃ c : HeadVote sp.n, ∃ u, (c, u) ∈ A'.heads ∧ c.signer = k ∧
            c.slot = l.slot) ∧
          ∀ k ∈ M, ∃ c : HeadVote sp.n, ∃ u, (c, u) ∈ A'.heads ∧ c.signer = k ∧
            c.slot = l.slot ∧ Extends Φ W c.target)) := Iff.rfl

/-- A write stays a write of a lock moved down to an ancestor of the same slot, from a smaller
pool to a larger one. -/
theorem NewWrite.mono {Φ : Frame sp.n} {t : Time} {A₀ A A' A'' : State sp.n} {l l' : Lock}
    (h : NewWrite Φ t A A' l) (h₀ : A₀.heads ⊆ A.heads) (h₁ : A'.heads ⊆ A''.heads)
    (hs : l'.slot = l.slot) (hx : Extends Φ l'.target l.target) : NewWrite Φ t A₀ A'' l' := by
  obtain ⟨⟨S, hc, hS⟩, hk⟩ := h
  refine ⟨⟨S, hc, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨a, u, h1, h2, h3, h4⟩ := hS k hk
    exact ⟨a, u, h1, h2.trans hs.symm, h₁ h3, hx.trans h4⟩
  · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2, W, hW, P, M, hMP, hc, hcov, hP, hM⟩
    · exact Or.inl ⟨hs.trans h1, h2⟩
    · refine Or.inr ⟨h1, hs ▸ h2, W, hx.trans hW, P, M, hMP, hc,
        fun e he hes => hcov e (h₀ he) (hes.trans hs), fun k hk => ?_, fun k hk => ?_⟩
      · obtain ⟨c, u, h3, h4, h5⟩ := hP k hk
        exact ⟨c, u, h₁ h3, h4, h5.trans hs.symm⟩
      · obtain ⟨c, u, h3, h4, h5, h6⟩ := hM k hk
        exact ⟨c, u, h₁ h3, h4, h5.trans hs.symm, h6⟩

/-- One AC call's pool growth and fast-lock provenance, in the frame `Φ`, at time `t`. -/
def LockStep (Φ : Frame sp.n) (t : Time) (A A' : State sp.n) : Prop :=
  A.heads ⊆ A'.heads ∧ ∀ l' ∈ A'.locks, l'.fast = true →
    (∃ l ∈ A.locks, l.fast = true ∧ l.slot = l'.slot ∧ Extends Φ l'.target l.target) ∨
    NewWrite Φ t A A' l'

theorem lockStep_iff {Φ : Frame sp.n} {t : Time} {A A' : State sp.n} :
    LockStep Φ t A A' ↔ A.heads ⊆ A'.heads ∧ ∀ l' ∈ A'.locks, l'.fast = true →
      (∃ l ∈ A.locks, l.fast = true ∧ l.slot = l'.slot ∧ Extends Φ l'.target l.target) ∨
      NewWrite Φ t A A' l' := Iff.rfl

variable {Φ : Frame sp.n} {t : Time}

theorem LockStep.of_eq {A A' : State sp.n} (hh : A.heads ⊆ A'.heads) (hl : A'.locks = A.locks) :
    LockStep Φ t A A' :=
  ⟨hh, fun l hl' hf => Or.inl ⟨l, hl ▸ hl', hf, rfl, .refl⟩⟩

theorem LockStep.refl (A : State sp.n) : LockStep Φ t A A := .of_eq (fun _ h => h) rfl

/-- The step reads only the pool and the locks of its target. -/
theorem LockStep.congr {A A' B : State sp.n} (h : LockStep Φ t A A') (hh : B.heads = A'.heads)
    (hl : B.locks = A'.locks) : LockStep Φ t A B := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨hh ▸ h₁, fun l hl' hf => ?_⟩
  rcases h₂ l (hl ▸ hl') hf with h | h
  · exact Or.inl h
  · exact Or.inr (h.mono (fun _ h => h) (hh ▸ fun _ h => h) rfl .refl)

theorem LockStep.trans {A B C : State sp.n} (h₁ : LockStep Φ t A B) (h₂ : LockStep Φ t B C) :
    LockStep Φ t A C := by
  obtain ⟨hAB, hB⟩ := h₁
  obtain ⟨hBC, hC⟩ := h₂
  refine ⟨List.Subset.trans hAB hBC, fun l hl hf => ?_⟩
  rcases hC l hl hf with ⟨l₁, h₁, hf₁, hs₁, hx₁⟩ | h
  · rcases hB l₁ h₁ hf₁ with ⟨l₀, h₀, hf₀, hs₀, hx₀⟩ | h
    · exact Or.inl ⟨l₀, h₀, hf₀, hs₀.trans hs₁, hx₁.trans hx₀⟩
    · exact Or.inr (h.mono (fun _ h => h) hBC hs₁.symm hx₁)
  · exact Or.inr (h.mono hAB (fun _ h => h) rfl .refl)

/-- A received message keeps the locks and grows the pool. -/
theorem lockStep_receive (A : State sp.n) (u : Time) (m : Message sp.n) :
    LockStep Φ t A (AC.receive sp A u m) := by
  classical
  refine .of_eq ?_ (AC.receive_locks m).1
  cases m with
  | head v =>
    intro e he
    simp only [AC.receive]
    unfold Pool.receive
    dsimp only
    split
    · exact List.mem_cons_of_mem _ he
    · exact he
  | ptc _ => exact fun _ h => h
  | bid _ => simp only [AC.receive]; split <;> exact fun _ h => h
  | envelope _ => simp only [AC.receive]; split <;> exact fun _ h => h
  | observation _ => simp only [AC.receive]; split <;> exact fun _ h => h

/-- A live fast lock is a stored fast lock moved down. -/
private theorem down_of_live {A : State sp.n} {l : Lock} (hl : l ∈ AC.live sp A Φ t)
    (hf : l.fast = true) :
    ∃ l₀ ∈ A.locks, l₀.fast = true ∧ l₀.slot = l.slot ∧ Extends Φ l.target l₀.target := by
  obtain ⟨l₀, h₀, -, -, hs, hfa, -, -, hx⟩ := AC.mem_live hl
  exact ⟨l₀, h₀, hfa.symm.trans hf, hs.symm, hx⟩

/-- **The optimistic step.** Its new lock counts the actual signers of its selection, three
quarters of the committee, each with a held ballot of the slot extending the selection. -/
theorem lockStep_optimistic (A : State sp.n) : LockStep Φ t A (AC.optimistic sp A Φ t) := by
  have hh : (AC.optimistic sp A Φ t).heads = A.heads := AC.optimistic_pool
  refine ⟨hh ▸ fun _ h => h, fun l hl hf => ?_⟩
  rcases AC.optimistic_locks hl with h | h | ⟨hs, hx⟩
  · exact Or.inl ⟨l, h, hf, rfl, .refl⟩
  · exact Or.inl (down_of_live h hf)
  · have hgate : t < sp.ts (sp.slot t) + 2 * sp.Δ := by
      unfold Confirmation.optimisticSelect at hx
      dsimp only at hx
      split at hx
      · rename_i hg
        exact hg.2.2
      · cases hx
    refine Or.inr ⟨⟨Confirmation.actual Φ ⟨(A.headView Φ (sp.slot t) ⊤).support,
      (A.headView Φ (sp.slot t) ⊤).support⟩ l.target, ?_,
      fun k hk => ?_⟩, Or.inl ⟨hs, hgate⟩⟩
    · have h := Confirmation.actual_quorum_of_optimisticSelect hx .refl
      change 3 * sp.committeeSize ≤ 4 * (Confirmation.actual Φ
        ⟨(A.headView Φ (sp.slot t) ⊤).support, (A.headView Φ (sp.slot t) ⊤).support⟩
        l.target).card at h
      omega
    · obtain ⟨b, hb, rfl, hext, -⟩ := mem_actual hk
      have hb' : b ∈ (A.headView Φ (sp.slot t) ⊤).held := by
        classical
        unfold State.headView Pool.read at hb ⊢
        exact (Finset.mem_filter.mp hb).1
      obtain ⟨u, hu, hbs⟩ := AC.mem_headView_held hb'
      exact ⟨b, u, rfl, hbs.trans hs.symm, hh ▸ hu, hext⟩

/-- A state with the pool and locks of `U`, a received message, then the optimistic step. -/
theorem LockStep.receive_optimistic {A U : State sp.n} (h : LockStep Φ t A U) (U' : State sp.n)
    (hh : U'.heads = U.heads) (hl : U'.locks = U.locks) (u : Time) (m : Message sp.n) :
    LockStep Φ t A (AC.optimistic sp (AC.receive sp U' u m) Φ t) :=
  ((h.congr hh hl).trans (lockStep_receive _ _ _)).trans (lockStep_optimistic _)

variable (hanch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
  Extends Φ ⟨Φ.F.root, .pending⟩ y)
include hanch

/-- **Unlock** moves every live lock down: to the live target, a refined ancestor of it, or the
root `⟨F, PENDING⟩`, an ancestor of every rooted node. -/
theorem lockStep_unlock (A : State sp.n) (V : Declaration sp.n Node) (batch : Nat) :
    LockStep Φ t A (AC.unlock sp A Φ t V batch) := by
  refine ⟨fun _ h => h, fun l hl hf => Or.inl ?_⟩
  obtain ⟨l₀, h₀, hs, hfa, -, heq, hmove⟩ := AC.unlock_locks hl
  obtain ⟨l₁, h₁, hf₁, hs₁, hx₁⟩ := down_of_live h₀ (hfa.symm.trans hf)
  have hdown : Extends Φ l.target l₀.target := by
    by_cases hb : batch ≤ l₀.slot
    · rw [heq hb]
    · rcases hmove (not_le.mp hb) with h | ⟨x, hxe, -, hx, -⟩
      · rw [h]; exact hanch _ (AC.live_root h₀)
      · rw [hxe]; exact hx
  exact ⟨l₁, h₁, hf₁, hs₁.trans hs.symm, hdown.trans hx₁⟩

/-- **A HEAD attempt**: the slot's unlock, then the optimistic step on the pool with the new
ballot. -/
theorem lockStep_tryHead (A : State sp.n) (self : Fin sp.n) :
    LockStep Φ t A (AC.tryHead sp A Φ t self).1 := by
  have hW : LockStep Φ t A (AC.walk sp A Φ t false).1 :=
    (lockStep_unlock hanch A _ _).congr rfl (AC.walk_locks false false)
  unfold AC.tryHead
  dsimp only
  split
  · exact .refl _
  generalize AC.walk sp A Φ t false = w at hW
  obtain ⟨U, H, d⟩ := w
  dsimp only at hW ⊢
  split
  · exact .refl _
  split
  · exact hW.congr rfl rfl
  · apply hW.receive_optimistic <;> rfl

omit hanch in
/-- Every pool ballot of slot `s` is held in the slot's unbounded view. -/
private theorem mem_headView_top {A : State sp.n} {s : Nat} {a : HeadVote sp.n} {u : Time}
    (h : (a, u) ∈ A.heads) (hs : a.slot = s) : a ∈ (A.headView Φ s ⊤).held := by
  classical
  unfold State.headView Pool.read
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨(a, u), ⟨h, decide_eq_true ⟨hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u)⟩⟩, rfl⟩

omit hanch in
/-- **The regular step.** Its fast lock counts the direct supporters behind its score, half of
the committee, each with its one held ballot of the slot, extending the lock's target; the
confirmation `W` above it has a strict majority of the view's participants as supporters. -/
theorem lockStep_regular (A : State sp.n) (hs : 0 < sp.slot t)
    (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    LockStep Φ t A (AC.regular sp A Φ t (sp.slot t - 1)) := by
  classical
  have hh : (AC.regular sp A Φ t (sp.slot t - 1)).heads = A.heads := by
    unfold AC.regular
    dsimp only
    split
    · rfl
    · simp only [AC.record]
      split_ifs <;> rfl
  refine ⟨hh ▸ fun _ h => h, fun l hl hf => ?_⟩
  unfold AC.regular at hl hh
  dsimp only at hl hh
  split at hl
  · exact Or.inl ⟨l, hl, hf, rfl, .refl⟩
  · rename_i x hx
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
        obtain ⟨y, hy, rfl⟩ := hl
        have hp := (Confirmation.deepest_spec hy).1
        unfold Confirmation.getConfirmation at hx
        have hxs := (Confirmation.deepest_spec hx).1
        have key : ∀ D : Declaration sp.n Node,
            sp.committeeSize ≤ 2 * D.score (Extends Φ y) →
            D.participants.card < 2 * D.score (Extends Φ x) →
            (∀ b ∈ D.held, ∃ u, (b, u) ∈ A.heads ∧ b.slot = sp.slot t - 1) →
            (∀ e ∈ A.heads, e.1.slot = sp.slot t - 1 → e.1 ∈ D.held) →
            NewWrite Φ t A A ⟨y, sp.slot t - 1, true, AC.fastExpiry sp A Φ t (sp.slot t - 1)⟩ := by
          intro D hD hmaj hheld hcov
          obtain ⟨T, hTc, -, hTP⟩ := exists_score_set (D := D) (P := Extends Φ y)
          obtain ⟨M, hMc, hMP, hMS⟩ := exists_score_set (D := D) (P := Extends Φ x)
          refine ⟨⟨T, hTc ▸ hD, fun k hk => ?_⟩, Or.inr ⟨ht, by dsimp only; omega, x,
            hp.1.2.2.1, D.participants, M, hMP, hMc ▸ hmaj, fun e he hes => ?_, fun k hk => ?_,
            fun k hk => ?_⟩⟩
          · obtain ⟨b, hb, rfl, -, hext, -⟩ := hTP k hk
            obtain ⟨u, hu, hbs⟩ := hheld b hb
            exact ⟨b, u, rfl, hbs, hu, hext⟩
          · exact Finset.mem_image_of_mem _ (hcov e he hes)
          · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
            obtain ⟨u, hu, hbs⟩ := hheld b hb
            exact ⟨b, u, hu, rfl, hbs⟩
          · obtain ⟨b, hb, rfl, -, hext, -⟩ := hMS k hk
            obtain ⟨u, hu, hbs⟩ := hheld b hb
            exact ⟨b, u, hu, rfl, hbs, hext⟩
        refine Or.inr ((key _ hp.2 hxs.2 (fun b hb => AC.mem_headView_held (Φ := Φ) hb)
          (fun e he hes => mem_headView_top (Φ := Φ) he hes)).mono (fun _ h => h)
          (hh ▸ fun _ h => h) rfl .refl)
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
        obtain ⟨y, -, rfl⟩ := hl
        cases hf
    · exact Or.inl (down_of_live hl hf)

/-- **A tick**: a HEAD attempt, or the regular step and a PTC ballot. -/
theorem lockStep_tick (A : State sp.n) (self : Fin sp.n) :
    LockStep Φ t A (AC.tick sp A Φ t self).1 := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact .refl _
  split
  · exact lockStep_tryHead hanch A self
  split
  · have hU : LockStep Φ t A (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) :=
      by
        split
        · exact .refl _
        · exact lockStep_regular A (Nat.pos_of_ne_zero (by assumption)) (by assumption)
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · exact hU.trans (.of_eq (fun _ h => h) rfl)
    · exact hU
  · exact .refl _

/-- **Every AC call but a restart** has the lock step, in the erased frame it is given. -/
theorem lockStep_step {Ψ : Frame sp.n} (hΨ : Φ = eraseFrame Ψ) (A : State sp.n)
    (self : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    LockStep Φ t A ((epbsAC sp).step self A Ψ t c).1 := by
  subst hΨ
  have hE : LockStep (eraseFrame Ψ) t A (eraseState A) := .of_eq (fun _ h => h) rfl
  cases c with
  | tick => exact hE.trans (lockStep_tick hanch _ self)
  | proposal =>
    change LockStep _ t A (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split <;> exact .of_eq (fun _ h => h) rfl
  | toFG => exact hE
  | message m =>
    exact hE.trans (((lockStep_receive _ _ m).trans (lockStep_optimistic _)).trans
      (lockStep_tryHead hanch _ self))
  | block B =>
    refine hE.trans (LockStep.trans ?_ (lockStep_tryHead hanch _ self))
    refine LockStep.trans ?_ (lockStep_optimistic _)
    split
    · exact .refl _
    · exact .of_eq (fun _ h => h) rfl
  | restart => exact absurd rfl hc

/-! ### Pool stamps -/

omit hanch in
/-- One AC call at time `t` adds only pool entries stamped `t`. -/
theorem step_heads_stamp (A : State sp.n) (Ψ : Frame sp.n) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ∀ e ∈ ((epbsAC sp).step self A Ψ t c).1.heads, e ∈ A.heads ∨ e.2 = t := by
  classical
  have recv : ∀ (U : State sp.n) (m : Message sp.n), ∀ e ∈ (AC.receive sp U t m).heads,
      e ∈ U.heads ∨ e.2 = t := by
    intro U m e he
    cases m with
    | head b =>
      change e ∈ U.heads.receive sp t (fun _ => True) b at he
      unfold Pool.receive at he
      dsimp only at he
      split at he
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr rfl
        · exact Or.inl he
      · exact Or.inl he
    | ptc _ => exact Or.inl he
    | bid _ => simp only [AC.receive] at he; split at he <;> exact Or.inl he
    | envelope _ => simp only [AC.receive] at he; split at he <;> exact Or.inl he
    | observation _ => simp only [AC.receive] at he; split at he <;> exact Or.inl he
  have tryH : ∀ U : State sp.n, ∀ e ∈ (AC.tryHead sp U (eraseFrame Ψ) t self).1.heads,
      e ∈ U.heads ∨ e.2 = t := by
    intro U e he
    unfold AC.tryHead at he
    dsimp only at he
    split at he
    · exact Or.inl he
    have hH : (AC.walk sp U (eraseFrame Ψ) t false).1.heads = U.heads := rfl
    generalize AC.walk sp U (eraseFrame Ψ) t false = w at hH he
    obtain ⟨W, H, d⟩ := w
    dsimp only at hH he
    split at he
    · exact Or.inl he
    split at he
    · exact Or.inl (hH ▸ he)
    · rw [AC.optimistic_pool] at he
      rcases recv _ _ e he with h | h
      · exact Or.inl (hH ▸ h)
      · exact Or.inr h
  cases c with
  | tick =>
    intro e he
    change e ∈ (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.heads at he
    unfold AC.tick at he
    dsimp only at he
    split at he
    · exact Or.inl he
    split at he
    · exact tryH (eraseState A) e he
    split at he
    · have hU : (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).heads = A.heads := by
        split
        · rfl
        · unfold AC.regular
          dsimp only
          split
          · rfl
          · simp only [AC.record]
            split_ifs <;> rfl
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hU he
      split at he
      · exact Or.inl (hU ▸ he)
      · exact Or.inl (hU ▸ he)
    · exact Or.inl he
  | proposal =>
    intro e he
    change e ∈ (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.heads at he
    unfold AC.proposal at he
    dsimp only at he
    split at he <;> exact Or.inl he
  | toFG => exact fun e he => Or.inl he
  | restart => exact absurd rfl hc
  | message m =>
    intro e he
    rcases tryH (AC.optimistic sp (AC.receive sp (eraseState A) t m) (eraseFrame Ψ) t) e he
      with h | h
    · rw [AC.optimistic_pool] at h
      exact recv _ _ e h |>.imp (fun h => h) id
    · exact Or.inr h
  | block B =>
    intro e he
    have key : ∀ U : State sp.n, U.heads = A.heads →
        ∀ e ∈ (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1.heads,
          e ∈ A.heads ∨ e.2 = t := by
      intro U hU e he
      rcases tryH _ e he with h | h
      · rw [AC.optimistic_pool, hU] at h
        exact Or.inl h
      · exact Or.inr h
    exact key _ (by split <;> rfl) e he

end Consensus.EpbsGoldilocks.Compat

end
