module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Proposal.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ToFG.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.OnTick.Specific
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks AC: pools and stamps at reachable states (A0.1, A0.7, A0.9)

The ACBase statements that ACSteps does not use: admission slots, stable stamps and carried votes
(A0.1), what a joined node kept at its restarts (A0.7) and the proposal payload (A0.9); and the
properties every call other than the restart keeps (`VoteClosed`). Stable resolution (A0.2) and
the merged view's opponents (A0.3) are in `Resolution`. -/

namespace Consensus.Goldilocks.AC

variable (sp : ACParams)

/-! ### Admission at a time

`Admits A A' t`: every vote of the pools of `A'` is in the same pool of `A`, or is of slot
`slot(t) − 1` or `slot(t)` (admission at `t` takes only those). -/

section Admission

variable {sp} {FGP : Type}

/-- The pools of `A'` are those of `A` plus votes of slot `slot(t) − 1` or `slot(t)`. -/
def Admits (A A' : ACState sp.n) (t : Time) : Prop :=
  ∀ σ, ∀ x ∈ A'.pool σ, x ∈ A.pool σ ∨ x.slot + 1 = sp.slot t ∨ x.slot = sp.slot t

theorem Admits.refl (A : ACState sp.n) (t : Time) : Admits A A t :=
  fun _ _ => Or.inl

theorem Admits.of_pool_eq {A A' : ACState sp.n} {t : Time} (h : A'.pool = A.pool) :
    Admits A A' t := fun _ _ hx => Or.inl (h ▸ hx)

theorem Admits.trans {A B C : ACState sp.n} {t : Time} (h₁ : Admits A B t) (h₂ : Admits B C t) :
    Admits A C t := fun σ x hx => (h₂ σ x hx).elim (fun h => h₁ σ x h) Or.inr

private theorem admits_admitVote (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    Admits A (admitVote sp A t v) t := by
  intro σ x hx
  unfold admitVote at hx
  split_ifs at hx with h₁ h₂
  · exact Or.inl hx
  · exact Or.inl hx
  · simp only [Function.update_apply] at hx
    split_ifs at hx with hσ
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl (hσ ▸ hx)
      · rw [List.mem_singleton.mp hx]
        right; omega
    · exact Or.inl hx

private theorem updateLatestConfirmed_pool_eq (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (C : Blk sp.n FGP) : (updateLatestConfirmed sp A Φ C).pool = A.pool := by
  rw [updateLatestConfirmed_state]

theorem optimistic_pool_eq (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).pool = A.pool := by
  unfold optimisticConfirmation
  split
  · rfl
  · exact updateLatestConfirmed_pool_eq _ _ _

theorem updateConfirmation_pool_eq (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (s : Nat) : (updateConfirmation sp A Φ t s).pool = A.pool := by
  rw [updateConfirmation_state]

private theorem admits_tryVote (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    Admits A (tryVote sp self A Φ t).1 t := by
  unfold tryVote
  lift_lets
  extract_lets s V A₁ dom H A₂ vote A₃
  have hp : A₂.pool = A.pool := by simp only [A₂, A₁]; split <;> rfl
  split_ifs with h₁ h₂ h₃
  · exact Admits.refl _ _
  · exact Admits.refl _ _
  · simp only [A₃, h₃, ↓reduceIte]
    exact Admits.trans (Admits.trans (Admits.of_pool_eq hp) (admits_admitVote _ _ _))
      (Admits.of_pool_eq (optimistic_pool_eq _ _ _))
  · simp only [A₃, h₃, Bool.false_eq_true, ↓reduceIte]
    exact Admits.of_pool_eq hp

private theorem admits_blockReceipt (A : ACState sp.n) (t : Time) (B : Blk sp.n FGP) :
    Admits A (blockReceipt sp A t B) t :=
  Admits.of_pool_eq rfl

private theorem admits_acOnBlock (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (B : Blk sp.n FGP) : Admits A (acOnBlock sp self A Φ t B).1 t := by
  unfold acOnBlock
  exact (admits_blockReceipt A t B).trans
    ((Admits.of_pool_eq (optimistic_pool_eq _ _ _)).trans (admits_tryVote _ _ _ _))

private theorem admits_acOnMessage (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time)
    (v : Vote sp.n) : Admits A (acOnMessage sp self A Φ t v).1 t := by
  unfold acOnMessage
  exact (admits_admitVote A t v).trans
    ((Admits.of_pool_eq (optimistic_pool_eq _ _ _)).trans (admits_tryVote _ _ _ _))

private theorem admits_acOnTick (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    Admits A (acOnTick sp self A Φ t).1 t := by
  rw [acOnTick_state_eq_phases]
  dsimp only
  split_ifs
  all_goals first
    | exact Admits.refl _ _
    | exact admits_tryVote _ _ _ _
    | exact Admits.of_pool_eq (updateConfirmation_pool_eq _ _ _ _)
    | exact (admits_tryVote _ _ _ _).trans (Admits.of_pool_eq (updateConfirmation_pool_eq _ _ _ _))

/-- A restart's pools hold only votes of slot `slot(t) − 1` or `slot(t)`. -/
private theorem restart_admits (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) :
    ∀ σ, ∀ x ∈ (acRestart sp self A Φ t).1.pool σ,
      x.slot + 1 = sp.slot t ∨ x.slot = sp.slot t := by
  exact fun _ _ hx => False.elim (List.not_mem_nil hx)

end Admission

/-! ### Pools only grow outside a restart; carried votes -/

section Grows

variable {sp} {FGP : Type}

/-- Every pool of `A` is contained in the same pool of `A'`. -/
def Grows (A A' : ACState sp.n) : Prop := ∀ σ, ∀ x ∈ A.pool σ, x ∈ A'.pool σ

theorem Grows.refl (A : ACState sp.n) : Grows A A := fun _ _ h => h

theorem Grows.trans {A B C : ACState sp.n} (h₁ : Grows A B) (h₂ : Grows B C) : Grows A C :=
  fun σ x hx => h₂ σ x (h₁ σ x hx)

theorem Grows.of_pool_eq {A A' : ACState sp.n} (h : A'.pool = A.pool) : Grows A A' :=
  fun _ _ hx => h ▸ hx

/-- Membership form of `Grows`, for other modules. -/
theorem Grows.mem {A A' : ACState sp.n} (h : Grows A A') {σ : Nat} {x : Vote sp.n}
    (hx : x ∈ A.pool σ) : x ∈ A'.pool σ :=
  h σ x hx

private theorem grows_admitVote (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    Grows A (admitVote sp A t v) := by
  intro σ x hx
  unfold admitVote
  split_ifs
  · exact hx
  · exact hx
  · simp only [Function.update_apply]
    split_ifs with hσ
    · subst hσ; exact List.mem_append_left _ hx
    · exact hx

theorem grows_tryVote (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    Grows A (tryVote sp self A Φ t).1 := by
  unfold tryVote
  lift_lets
  extract_lets s V A₁ dom H A₂ vote A₃
  have hp : A₂.pool = A.pool := by simp only [A₂, A₁]; split <;> rfl
  split_ifs with h₁ h₂ h₃
  · exact fun _ _ h => h
  · exact fun _ _ h => h
  · simp only [A₃, h₃, ↓reduceIte]
    exact Grows.trans (Grows.trans (Grows.of_pool_eq hp) (grows_admitVote _ _ _))
      (Grows.of_pool_eq (optimistic_pool_eq _ _ _))
  · simp only [A₃, h₃, Bool.false_eq_true, ↓reduceIte]
    exact Grows.of_pool_eq hp

/-- A vote of slot `slot(t) − 1` or `slot(t)` offered to admission at `t` ends up in its pool, or
its validator then has two distinct votes there. -/
theorem admitVote_held (A : ACState sp.n) (t : Time) (v : Vote sp.n)
    (h₁ : (sp.slot t : Int) - 1 ≤ v.slot) (h₂ : v.slot ≤ sp.slot t) :
    v ∈ (admitVote sp A t v).pool v.slot ∨
      v.val ∈ equivocators {x | x ∈ (admitVote sp A t v).pool v.slot} := by
  unfold admitVote
  split_ifs with ha hb
  · rcases ha with ha | ha | ha
    · omega
    · omega
    · exact Or.inl ha
  · right
    generalize hl : ((A.pool v.slot).filter (fun x => x.val = v.val)).dedup = l at hb
    have hnd : l.Nodup := hl ▸ List.nodup_dedup _
    have hmem : ∀ x ∈ l, x ∈ A.pool v.slot ∧ x.val = v.val := fun x hx => by
      rw [← hl, List.mem_dedup, List.mem_filter, decide_eq_true_eq] at hx
      exact hx
    match l, hnd, hmem, hb with
    | a :: b :: _, hnd, hmem, _ =>
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      obtain ⟨ha, hav⟩ := hmem a List.mem_cons_self
      obtain ⟨hb', hbv⟩ := hmem b (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨a, ha, b, hb', hab, hav, hbv⟩
  · left
    simp only [Function.update_apply, ite_true]
    exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Equivocators of a larger vote set include those of a smaller one. -/
theorem equivocators_mono {S T : Set (Vote sp.n)} (h : S ⊆ T) : equivocators S ⊆ equivocators T :=
  fun _ ⟨x, hx, y, hy, hxy, hxi, hyi⟩ => ⟨x, h hx, y, h hy, hxy, hxi, hyi⟩

end Grows

/-! ### Stamps between restarts

`VOK A`: a vote with a stamp is in its pool. `Keep A A'`: the pools grow and the stamps of held
votes stay. Every call other than a restart keeps `VOK` and satisfies `Keep`; a restart keeps
`VOK`. -/

section Stamps

variable {sp} {FGP : Type}

/-- A vote with a stamp (not `+∞`) is held in the pool of its slot. -/
private def VOK (A : ACState sp.n) : Prop := ∀ x, A.voteStamp x ≠ ⊤ → x ∈ A.pool x.slot

/-- The pools grow and the stamps of the votes held in `A` stay. -/
private def Keep (A A' : ACState sp.n) : Prop :=
  Grows A A' ∧ ∀ x ∈ A.pool x.slot, A'.voteStamp x = A.voteStamp x

private theorem Keep.trans {A B C : ACState sp.n} (h₁ : Keep A B) (h₂ : Keep B C) : Keep A C :=
  ⟨h₁.1.trans h₂.1, fun x hx => (h₂.2 x (h₁.1 _ x hx)).trans (h₁.2 x hx)⟩

private theorem Keep.refl (A : ACState sp.n) : Keep A A := ⟨fun _ _ h => h, fun _ _ => rfl⟩

private theorem Keep.of_eq {A A' : ACState sp.n} (hp : A'.pool = A.pool)
    (hv : A'.voteStamp = A.voteStamp) : Keep A A' :=
  ⟨Grows.of_pool_eq hp, fun x _ => by rw [hv]⟩

private theorem VOK.of_eq {A A' : ACState sp.n} (h : VOK A) (hp : A'.pool = A.pool)
    (hv : A'.voteStamp = A.voteStamp) : VOK A' := fun x hx => by
  rw [hp]; exact h x (by rwa [hv] at hx)

private theorem admitVote_vok_keep {A : ACState sp.n} (h : VOK A) (t : Time) (v : Vote sp.n) :
    VOK (admitVote sp A t v) ∧ Keep A (admitVote sp A t v) := by
  refine ⟨fun x hx => ?_, grows_admitVote A t v, fun x hx => ?_⟩
  · by_cases hxv : x = v
    · subst hxv
      unfold admitVote at hx ⊢
      split_ifs at hx ⊢ with h₁
      · exact h x hx
      · exact h x hx
      · simp only [Function.update_apply, ite_true]
        exact List.mem_append_right _ (List.mem_singleton_self _)
    · have hx' : A.voteStamp x ≠ ⊤ := by
        unfold admitVote at hx
        split_ifs at hx
        · exact hx
        · exact hx
        · simpa only [Function.update_apply, hxv, ite_false] using hx
      exact grows_admitVote A t v _ x (h x hx')
  · unfold admitVote
    split_ifs with h₁
    · rfl
    · rfl
    · simp only [Function.update_apply]
      split_ifs with hxv
      · subst hxv; exact absurd hx (by tauto)
      · rfl

private theorem updateLatestConfirmed_vs (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (C : Blk sp.n FGP) : (updateLatestConfirmed sp A Φ C).voteStamp = A.voteStamp := by
  rw [updateLatestConfirmed_state]

private theorem optimistic_vs (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).voteStamp = A.voteStamp := by
  unfold optimisticConfirmation
  split
  · rfl
  · exact updateLatestConfirmed_vs _ _ _

private theorem updateConfirmation_vs (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (s : Nat) : (updateConfirmation sp A Φ t s).voteStamp = A.voteStamp := by
  rw [updateConfirmation_state]

private theorem optimistic_vok_keep {A : ACState sp.n} (h : VOK A) (Φ : Frm sp.n FGP) (t : Time) :
    VOK (optimisticConfirmation sp A Φ t) ∧ Keep A (optimisticConfirmation sp A Φ t) :=
  ⟨h.of_eq (optimistic_pool_eq _ _ _) (optimistic_vs _ _ _),
    Keep.of_eq (optimistic_pool_eq _ _ _) (optimistic_vs _ _ _)⟩

private theorem tryVote_vok_keep (self : Fin sp.n) {A : ACState sp.n} (h : VOK A) (Φ : Frm sp.n FGP)
    (t : Time) : VOK (tryVote sp self A Φ t).1 ∧ Keep A (tryVote sp self A Φ t).1 := by
  unfold tryVote
  have key : ∀ {A₂ : ACState sp.n} (v : Vote sp.n), A₂.pool = A.pool →
      A₂.voteStamp = A.voteStamp → VOK (optimisticConfirmation sp (admitVote sp A₂ t v) Φ t) ∧
        Keep A (optimisticConfirmation sp (admitVote sp A₂ t v) Φ t) := fun v hp hv =>
    ⟨(optimistic_vok_keep (admitVote_vok_keep (h.of_eq hp hv) t v).1 Φ t).1,
      (Keep.of_eq hp hv).trans ((admitVote_vok_keep (h.of_eq hp hv) t v).2.trans
        (optimistic_vok_keep (admitVote_vok_keep (h.of_eq hp hv) t v).1 Φ t).2)⟩
  have keyNoVote : ∀ (A₂ : ACState sp.n), A₂.pool = A.pool → A₂.voteStamp = A.voteStamp →
      VOK A₂ ∧ Keep A A₂ := by
    intro A₂ hp hv
    exact ⟨h.of_eq hp hv, Keep.of_eq hp hv⟩
  lift_lets
  extract_lets s V A₁ dom H A₂ vote A₃
  have hp : A₂.pool = A.pool := by simp only [A₂, A₁]; split <;> rfl
  have hv : A₂.voteStamp = A.voteStamp := by simp only [A₂, A₁]; split <;> rfl
  split_ifs with h₁ h₂ h₃
  · exact ⟨h, Keep.refl _⟩
  · exact ⟨h, Keep.refl _⟩
  · simp only [A₃, h₃, ↓reduceIte]
    exact key _ hp hv
  · simp only [A₃, h₃, Bool.false_eq_true, ↓reduceIte]
    exact keyNoVote _ hp hv

private theorem acOnBlock_vok_keep (self : Fin sp.n) {A : ACState sp.n} (h : VOK A)
    (Φ : Frm sp.n FGP) (t : Time) (B : Blk sp.n FGP) :
    VOK (acOnBlock sp self A Φ t B).1 ∧ Keep A (acOnBlock sp self A Φ t B).1 := by
  unfold acOnBlock blockReceipt
  obtain ⟨h₂, k₂⟩ := optimistic_vok_keep
    (A := { A with blockStamp := Function.update A.blockStamp B.root (ETime.of t) })
    (h.of_eq rfl rfl) Φ t
  obtain ⟨h₃, k₃⟩ := tryVote_vok_keep self h₂ Φ t
  exact ⟨h₃, (Keep.of_eq rfl rfl).trans (k₂.trans k₃)⟩

private theorem acOnMessage_vok_keep (self : Fin sp.n) {A : ACState sp.n} (h : VOK A)
    (Φ : Frm sp.n FGP) (t : Time) (v : Vote sp.n) :
    VOK (acOnMessage sp self A Φ t v).1 ∧ Keep A (acOnMessage sp self A Φ t v).1 := by
  unfold acOnMessage
  obtain ⟨h₁, k₁⟩ := admitVote_vok_keep h t v
  obtain ⟨h₂, k₂⟩ := optimistic_vok_keep h₁ Φ t
  obtain ⟨h₃, k₃⟩ := tryVote_vok_keep self h₂ Φ t
  exact ⟨h₃, k₁.trans (k₂.trans k₃)⟩

private theorem acOnTick_vok_keep (self : Fin sp.n) {A : ACState sp.n} (h : VOK A)
    (Φ : Frm sp.n FGP) (t : Time) :
    VOK (acOnTick sp self A Φ t).1 ∧ Keep A (acOnTick sp self A Φ t).1 := by
  rw [acOnTick_state_eq_phases]
  dsimp only
  have hu : ∀ {B : ACState sp.n} (s : Nat), VOK B →
      VOK (updateConfirmation sp B Φ t s) ∧ Keep B (updateConfirmation sp B Φ t s) :=
    fun s hB => ⟨hB.of_eq (updateConfirmation_pool_eq _ _ _ _) (updateConfirmation_vs _ _ _ _),
      Keep.of_eq (updateConfirmation_pool_eq _ _ _ _) (updateConfirmation_vs _ _ _ _)⟩
  have hv := tryVote_vok_keep self h Φ t
  split_ifs
  all_goals first
    | with_reducible exact ⟨h, Keep.refl _⟩
    | with_reducible exact hv
    | with_reducible exact hu _ h
    | with_reducible exact ⟨(hu _ hv.1).1, hv.2.trans (hu _ hv.1).2⟩

private theorem acRestart_vok (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) : VOK (acRestart sp self A Φ t).1 := by
  exact fun _ hx => absurd rfl hx

/-- The stamp invariant at a reachable state with frame `Φ`, inside `U`: held stamps, and every
stamped root names a block of `U` that is in the tree or does not extend `Φ.F`. -/
private structure SInv (U : Set (Blk sp.n FGP)) (A : ACState sp.n) (Φ : Frm sp.n FGP) : Prop where
  vok : VOK A
  block : ∀ r, A.blockStamp r ≠ ⊤ → ∃ X ∈ U, X.root = r ∧ (X ∈ Φ.tree ∨ ¬ Anc U Φ.F X)
  frame : FrameOK Φ ∧ Φ.tree ⊆ U
  genesis : ∃ G ∈ U, G.root = sp.genesisRoot ∧ G.parent = none

private theorem acToFG_pv (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acToFG sp A Φ t).1.pool = A.pool ∧ (acToFG sp A Φ t).1.voteStamp = A.voteStamp := by
  rw [acToFG_state]
  exact ⟨rfl, rfl⟩

/-- Every call other than the restart keeps the held stamps and grows the pools. -/
private theorem step_vok_keep (self : Fin sp.n) {A : ACState sp.n}
    (h : VOK A) (Φ : Frm sp.n FGP) (t : Time) {c : (goldilocksAC sp FGP).Call}
    (hc : c ≠ .restart) :
    VOK ((goldilocksAC sp FGP).step self A Φ t c).1 ∧
      Keep A ((goldilocksAC sp FGP).step self A Φ t c).1 := by
  cases c with
  | tick => exact acOnTick_vok_keep self h Φ t
  | message m => exact acOnMessage_vok_keep self h Φ t m
  | block B => exact acOnBlock_vok_keep self h Φ t B
  | restart => exact absurd rfl hc
  | proposal =>
    change VOK (acProposal sp A Φ t).1 ∧ Keep A (acProposal sp A Φ t).1
    have hp := acProposal_pool sp A Φ t
    have hv := acProposal_voteStamp sp A Φ t
    exact ⟨h.of_eq hp hv, Keep.of_eq hp hv⟩
  | toFG =>
    exact ⟨h.of_eq (acToFG_pv A Φ t).1 (acToFG_pv A Φ t).2,
      Keep.of_eq (acToFG_pv A Φ t).1 (acToFG_pv A Φ t).2⟩

/-- `P` is closed under admission and under every change that keeps the pools and the vote
stamps: then every call other than the restart keeps it (`VoteClosed.step`). -/
structure VoteClosed (P : ACState sp.n → Prop) : Prop where
  admit : ∀ A t v, P A → P (admitVote sp A t v)
  congr : ∀ A A' : ACState sp.n, A'.pool = A.pool → A'.voteStamp = A.voteStamp → P A → P A'

theorem VoteClosed.tryVote {P : ACState sp.n → Prop} (hP : VoteClosed P) (self : Fin sp.n)
    {A : ACState sp.n} (Φ : Frm sp.n FGP) (t : Time) (h : P A) : P (tryVote sp self A Φ t).1 := by
  have key : ∀ {A₂ : ACState sp.n} (v : Vote sp.n), A₂.pool = A.pool →
      A₂.voteStamp = A.voteStamp → P (optimisticConfirmation sp (admitVote sp A₂ t v) Φ t) :=
    fun v hp hv => hP.congr _ _ (optimistic_pool_eq _ _ _) (optimistic_vs _ _ _)
      (hP.admit _ _ _ (hP.congr _ _ hp hv h))
  unfold AC.tryVote
  lift_lets
  extract_lets s V A₁ dom H A₂ vote A₃
  have hp : A₂.pool = A.pool := by simp only [A₂, A₁]; split <;> rfl
  have hv : A₂.voteStamp = A.voteStamp := by simp only [A₂, A₁]; split <;> rfl
  split_ifs with h₁ h₂ h₃
  · exact h
  · exact h
  · simp only [A₃, h₃, ↓reduceIte]
    exact key _ hp hv
  · simp only [A₃, h₃, Bool.false_eq_true, ↓reduceIte]
    exact hP.congr A _ hp hv h

theorem VoteClosed.acOnBlock {P : ACState sp.n → Prop} (hP : VoteClosed P) (self : Fin sp.n)
    {A : ACState sp.n} (Φ : Frm sp.n FGP) (t : Time) (B : Blk sp.n FGP) (h : P A) :
    P (AC.acOnBlock sp self A Φ t B).1 := by
  unfold AC.acOnBlock blockReceipt
  exact hP.tryVote self Φ t (hP.congr _ _ (optimistic_pool_eq _ _ _) (optimistic_vs _ _ _)
    (hP.congr A _ rfl rfl h))

theorem VoteClosed.step {P : ACState sp.n → Prop} (hP : VoteClosed P)
    (self : Fin sp.n) {A : ACState sp.n} (Φ : Frm sp.n FGP) (t : Time)
    {c : (goldilocksAC sp FGP).Call} (hc : c ≠ .restart) (h : P A) :
    P ((goldilocksAC sp FGP).step self A Φ t c).1 := by
  cases c with
  | block B => exact hP.acOnBlock self Φ t B h
  | message m =>
    exact hP.tryVote self Φ t (hP.congr _ _ (optimistic_pool_eq _ _ _) (optimistic_vs _ _ _)
      (hP.admit _ _ _ h))
  | restart => exact absurd rfl hc
  | proposal => exact hP.congr _ _ (acProposal_pool sp A Φ t) (acProposal_voteStamp sp A Φ t) h
  | toFG => exact hP.congr _ _ (acToFG_pv A Φ t).1 (acToFG_pv A Φ t).2 h
  | tick =>
    have hu : ∀ {B : ACState sp.n} (s : Nat), P B → P (updateConfirmation sp B Φ t s) :=
      fun s hB =>
        hP.congr _ _ (updateConfirmation_pool_eq _ _ _ _) (updateConfirmation_vs _ _ _ _) hB
    have hv := hP.tryVote self Φ t h
    change P (acOnTick sp self A Φ t).1
    rw [acOnTick_state_eq_phases]
    dsimp only
    split_ifs
    all_goals first
      | with_reducible exact h
      | with_reducible exact hv
      | with_reducible exact hu _ h
      | with_reducible exact hu _ hv

end Stamps

/-- **A0.1, admission slots.** -/
theorem admission_slots : AdmissionSlots sp := by
  intro FGP self A Φ' t c
  dsimp only
  intro σ x hx
  cases c with
  | restart => exact Or.inr (restart_admits self A Φ' t σ x hx)
  | tick => exact (admits_acOnTick self A Φ' t σ x hx).imp_left fun h => ⟨h, by simp⟩
  | message m => exact (admits_acOnMessage self A Φ' t m σ x hx).imp_left fun h => ⟨h, by simp⟩
  | block B => exact (admits_acOnBlock self A Φ' t B σ x hx).imp_left fun h => ⟨h, by simp⟩
  | proposal =>
    refine Or.inl ⟨?_, by simp⟩
    change x ∈ (acProposal sp A Φ' t).1.pool σ at hx
    simpa only [acProposal_pool] using hx
  | toFG =>
    refine Or.inl ⟨?_, by simp⟩
    change x ∈ (acToFG sp A Φ' t).1.pool σ at hx
    simpa only [acToFG_state] using hx

/-- `try_vote` adds to the pools only the node's own vote of the slot of `t`. -/
private theorem tryVote_adds_only_own {FGP : Type} (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) :
    ∀ σ, ∀ x ∈ (tryVote sp self A Φ t).1.pool σ, x ∈ A.pool σ ∨
      (x.val = self ∧ x.slot = sp.slot t) := by
  intro σ x
  unfold tryVote
  lift_lets
  extract_lets s V A₁ dom H A₂ vote A₃
  have hp : A₂.pool = A.pool := by simp only [A₂, A₁]; split <;> rfl
  split_ifs with h₁ h₂ h₃ <;> intro hx
  · exact Or.inl hx
  · exact Or.inl hx
  · simp only [A₃, h₃, ↓reduceIte, optimistic_pool_eq] at hx
    unfold admitVote at hx
    rw [← hp]
    split_ifs at hx
    · exact Or.inl hx
    · exact Or.inl hx
    · simp only [Function.update_apply] at hx
      split_ifs at hx with hσ
      · rcases List.mem_append.mp hx with hx | hx
        · exact Or.inl (hσ ▸ hx)
        · rw [List.mem_singleton] at hx
          subst hx
          exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl hx
  · simp only [A₃, h₃, Bool.false_eq_true, ↓reduceIte] at hx
    exact Or.inl (hp ▸ hx)

/-- **A0.1, a block adds no vote but the node's own.** -/
theorem block_adds_only_own_vote : BlockAddsOnlyOwnVote sp := by
  intro FGP self A Φ' t B
  dsimp only
  intro σ x hx
  unfold acOnBlock at hx
  rcases tryVote_adds_only_own sp self _ Φ' t σ x hx with h | h
  · rw [optimistic_pool_eq] at h
    exact Or.inl h
  · exact Or.inr h

/-- Admission keeps every pool free of duplicates (it appends only a vote the pool lacks). -/
private theorem admitVote_nodup {A : ACState sp.n} (h : ∀ σ, (A.pool σ).Nodup) (t : Time)
    (v : Vote sp.n) : ∀ σ, ((admitVote sp A t v).pool σ).Nodup := by
  intro σ
  unfold admitVote
  split_ifs with h₁
  · exact h σ
  · exact h σ
  · simp only [Function.update_apply]
    split_ifs with hσ
    · subst hσ
      rw [List.nodup_append_comm]
      exact List.nodup_cons.2 ⟨fun hv => h₁ (Or.inr (Or.inr hv)), h _⟩
    · exact h σ

/-- Every pool is free of duplicates at a state reachable from one with empty pools (and the
time of the last call is not negative). -/
private theorem pool_nodup_from {FGP : Type}
    {s₀ : (goldilocksAC sp FGP).State} (h₀ : ∀ σ, (s₀ : ACState sp.n).pool σ = [])
    {self : Fin sp.n} {U : Set (Blk sp.n FGP)} {A : (goldilocksAC sp FGP).State}
    {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (hr : (goldilocksAC sp FGP).ReachableAtFrom s₀ self U A Φ t₀) :
    0 ≤ t₀ ∧ ∀ σ, ((A : ACState sp.n).pool σ).Nodup := by
  have hP : VoteClosed (fun A : ACState sp.n => ∀ σ, (A.pool σ).Nodup) :=
    ⟨fun A t v h => admitVote_nodup sp h t v, fun A A' hp _ h σ => hp ▸ h σ⟩
  induction hr with
  | init => exact ⟨le_rfl, fun σ => by simp [h₀]⟩
  | @step A Φ Φ' t t' c hr ht hok ih =>
    have h0 : 0 ≤ t' := ih.1.trans ht
    refine ⟨h0, ?_⟩
    by_cases hc : c = .restart
    · subst hc
      intro σ
      change ((acRestart sp self A Φ' t').1.pool σ).Nodup
      rw [acRestart_eq_stamp sp self A Φ' t' hok.1.1 h0, restartStamp_eq]
      exact List.nodup_nil
    · exact hP.step self Φ' t' hc ih.2

/-- **A0.9 from a start `s₀` with empty pools** (the initial state, or a start that differs from
it only in `mayVote`). The payload of a proposal at `t_σ` is the slot-`(σ−1)` vote view of the
pool, whose votes are of slot `σ − 1` (the pool form, kept by every call) and whose support is
among its votes. -/
theorem proposal_payload_valid_from {FGP : Type}
    {s₀ : (goldilocksAC sp FGP).State} (h₀ : ∀ σ, (s₀ : ACState sp.n).pool σ = [])
    (self : Fin sp.n) (U : Set (Blk sp.n FGP)) (A : (goldilocksAC sp FGP).State)
    (Φ : (goldilocksAC sp FGP).Frm) (t₀ : Time)
    (hr : (goldilocksAC sp FGP).ReachableAtFrom s₀ self U A Φ t₀) :
    ∀ σ : Nat, t₀ ≤ sp.toParams.slotTime σ → ∀ d p,
      ((goldilocksAC sp FGP).proposal A Φ (sp.toParams.slotTime σ)).2 = some (d, p) →
      ∀ B : Blk sp.n FGP, B.slot = σ → B.acPayload = p → validPayload B := by
  have hpool : ∀ σ, (∀ m ∈ (A : ACState sp.n).pool σ, m.slot = σ) ∧
      ∀ x : Fin sp.n,
        (((A : ACState sp.n).pool σ).filter (fun m => m.val = x)).dedup.length ≤ 2 := by
    induction hr with
    | init => intro σ; simp [h₀]
    | step c _ _ _ ih => exact step_pool_cap self _ _ _ c ih
  intro σ _ d p hp B hBs hBp
  have hσ : sp.slot (sp.toParams.slotTime σ) = σ := by
    rw [sp.slotTime_eq]
    exact slot_of_mem sp σ (by simp [ACParams.ts]) (by
      simp only [ACParams.ts]; push_cast; have := sp.toParams.hΔ; linarith)
  change (acProposal sp A Φ (sp.toParams.slotTime σ)).2 = some (d, p) at hp
  replace hBp := hBp.trans (acProposal_payload hp)
  rw [hσ] at hBp
  have hnd := (pool_nodup_from sp h₀ hr).2
  have hvotes : declaredHeadVotes B = ((A : ACState sp.n).poolAt ((σ : Int) - 1)).filter
      (fun v => (A : ACState sp.n).voteStamp v < ⊤) := by
    simp only [declaredHeadVotes, hBp, voteViewList]
  have hsupp : declaredSupportVotes B = (declaredHeadVotes B).filter
      (fun v => resolutionTime (A : ACState sp.n) Φ v < ⊤) := by
    simp only [declaredSupportVotes, declaredHeadVotes, hBp, voteViewList]
  have hsub : (declaredHeadVotes B).Sublist ((A : ACState sp.n).pool (σ - 1)) := by
    rw [hvotes]
    refine List.filter_sublist.trans ?_
    simp only [ACState.poolAt]
    split_ifs with hneg
    · exact List.nil_sublist _
    · rw [show ((σ : Int) - 1).toNat = σ - 1 by omega]
  refine ⟨fun v hv => ?_, hsupp ▸ List.filter_sublist, (hnd _).sublist hsub, fun i => ?_⟩
  · rw [hvotes] at hv
    simp only [List.mem_filter, ACState.poolAt] at hv
    split_ifs at hv with hneg
    · simp at hv
    · have := (hpool _).1 v hv.1
      omega
  · have hl := ((hsub.filter (fun v => decide (v.val = i)))).length_le
    have hd : (((A : ACState sp.n).pool (σ - 1)).filter (fun v => decide (v.val = i))).dedup =
        ((A : ACState sp.n).pool (σ - 1)).filter (fun v => decide (v.val = i)) :=
      ((hnd _).filter _).dedup
    exact hl.trans (hd ▸ (hpool _).2 i)

/-- **A0.9.** `proposal_payload_valid_from` at the initial state. -/
theorem proposal_payload_valid : ProposalPayloadValid sp :=
  fun _ self U _ A Φ t₀ hr => proposal_payload_valid_from sp (fun _ => rfl) self U A Φ t₀ hr

/-- At a reachable state, every pool vote is of a slot at most the slot of the last call's time
(admission at `t` takes votes of slot `slot(t) − 1` or `slot(t)`, and calls are at nondecreasing
times from `0`). -/
private theorem pool_slot_le {FGP : Type} {self : Fin sp.n}
    {U : Set (Blk sp.n FGP)} {A : (goldilocksAC sp FGP).State}
    {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (h : (goldilocksAC sp FGP).ReachableAt self U A Φ t₀) :
    0 ≤ t₀ ∧ ∀ σ, ∀ x ∈ (A : ACState sp.n).pool σ, x.slot ≤ sp.slot t₀ := by
  induction h with
  | init Φ _ _ =>
    refine ⟨le_rfl, fun σ x hx => ?_⟩
    change x ∈ (ACState.initial sp.genesisRoot : ACState sp.n).pool σ at hx
    simp [ACState.initial] at hx
  | @step A Φ Φ' t t' c hr ht hok ih =>
    obtain ⟨h0, hle⟩ := ih
    refine ⟨le_trans h0 ht, fun σ x hx => ?_⟩
    rcases admission_slots sp FGP self A Φ' t' c σ x hx with
      ⟨hx, -⟩ | hx | hx
    · exact le_trans (hle σ x hx) (slot_mono sp h0 ht)
    · omega
    · omega

/-- The stamp invariant holds at every reachable state. -/
private theorem sinv_of_reachable {FGP : Type} {self : Fin sp.n}
    {U : Set (Blk sp.n FGP)} (hU : Coherent U) {A : (goldilocksAC sp FGP).State}
    {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (h : (goldilocksAC sp FGP).ReachableAt self U A Φ t₀) : SInv U A Φ := by
  induction h with
  | init Φ hi hf =>
    obtain ⟨htree, hroot, -, hpar, -⟩ := hi
    have hFt : Φ.F ∈ Φ.tree := htree ▸ rfl
    refine ⟨fun x hx => absurd rfl hx, fun r hr => ?_, hf, ⟨Φ.F, hf.2 hFt, hroot, hpar⟩⟩
    have hg : r = sp.genesisRoot := by
      by_contra hne
      refine hr ?_
      change (ACState.initial sp.genesisRoot : ACState sp.n).blockStamp r = ⊤
      simp [ACState.initial, hne]
    exact ⟨Φ.F, hf.2 hFt, hroot.trans hg.symm, Or.inl hFt⟩
  | @step A Φ Φ' t t' c hr ht hok ih =>
    have h0 : 0 ≤ t' := (pool_slot_le sp hr).1.trans ht
    have hΦ' := hok.1
    have hret := callOK_retains sp hU ih.frame hok
    have hkeep : ∀ X, (X ∈ Φ.tree ∨ ¬ Anc U Φ.F X) → X ∈ Φ'.tree ∨ ¬ Anc U Φ'.F X := by
      rintro X (hX | hX)
      · by_cases hF : Anc U Φ'.F X
        · exact Or.inl (hret.2 X hX hF)
        · exact Or.inr hF
      · exact Or.inr fun hF => hX (hret.1.trans hF)
    have hstep := step_blockStamp_eq self A hΦ'.1 h0 c
    by_cases hc : c = .restart
    · subst hc
      refine ⟨acRestart_vok self A Φ' t', fun r hr' => ?_, hΦ', ih.genesis⟩
      rcases (restart_state sp FGP self A Φ' t' hΦ'.1 h0).2.2.2.2.2.2.2.2.2 r with
        hq | ⟨-, -, X, hX, hXr⟩
      · obtain ⟨G, hG, hGr, hGp⟩ := ih.genesis
        have hg : r = sp.genesisRoot := by
          by_contra hne
          refine hr' ?_
          change (acRestart sp self A Φ' t').1.blockStamp r = ⊤
          rw [hq]
          simp [ACState.initial, hne]
        refine ⟨G, hG, hGr.trans hg.symm, ?_⟩
        by_cases hA : Anc U Φ'.F G
        · rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hA with hFG | ⟨p, -, hp⟩
          · exact Or.inl (hFG ▸ hΦ'.1.rooted.1)
          · have hpar := hp.2.2
            rw [hGp] at hpar
            cases hpar
        · exact Or.inr hA
      · exact ⟨X, hΦ'.2 hX, hXr, Or.inl hX⟩
    refine ⟨(step_vok_keep self ih.vok Φ' t' hc).1, fun r hr' => ?_, hΦ', ih.genesis⟩
    by_cases hb : ∃ B, c = .block B
    · obtain ⟨B, rfl⟩ := hb
      rw [hstep.1 B rfl] at hr'
      by_cases hrB : r = B.root
      · obtain ⟨-, hst, -, -⟩ := hok
        have hB : B ∈ Φ'.tree := by
          rw [hst.tree_eq]
          exact ⟨Set.mem_insert _ _, hst.F'_anc_B⟩
        exact ⟨B, hΦ'.2 hB, hrB.symm, Or.inl hB⟩
      · rw [Function.update_of_ne hrB] at hr'
        obtain ⟨X, hXU, hXr, hX⟩ := ih.block r hr'
        exact ⟨X, hXU, hXr, hkeep X hX⟩
    · rw [hstep.2.2 (fun B hB => hb ⟨B, hB⟩) hc] at hr'
      obtain ⟨X, hXU, hXr, hX⟩ := ih.block r hr'
      exact ⟨X, hXU, hXr, hkeep X hX⟩

/-- **A0.1, stamps.** -/
theorem stamp_stable : StampStable sp := by
  intro FGP self U hU A Φ t₀ hr c Φ' t ht hok hc
  dsimp only
  have h := sinv_of_reachable sp hU hr
  have h0 : 0 ≤ t := (pool_slot_le sp hr).1.trans ht
  refine ⟨fun x hx => (step_vok_keep self h.vok Φ' t hc).2.2 x (h.vok x hx), fun r hr' => ?_⟩
  have hstep := step_blockStamp_eq self A hok.1.1 h0 c
  by_cases hb : ∃ B, c = .block B
  · obtain ⟨B, rfl⟩ := hb
    rw [hstep.1 B rfl]
    by_cases hrB : r = B.root
    · exfalso
      subst hrB
      obtain ⟨X, hXU, hXr, hX⟩ := h.block _ hr'
      obtain ⟨⟨-, hΦ'U⟩, hst, -, -⟩ := hok
      have hB : B ∈ Φ'.tree := by
        rw [hst.tree_eq]
        exact ⟨Set.mem_insert _ _, hst.F'_anc_B⟩
      have hXB : X = B := hU.1 hXU (hΦ'U hB) hXr
      subst hXB
      have hins : insert X Φ.tree ⊆ U := Set.insert_subset hXU h.frame.2
      rcases hX with hX | hX
      · exact hst.new hX
      · exact hX (Goldilocks.Anc.mono hins (hst.F_anc_F'.trans hst.F'_anc_B))
    · exact Function.update_of_ne hrB _ _
  · rw [hstep.2.2 (fun B hB => hb ⟨B, hB⟩) hc]

/-- **A0.7, joining.** A joined node's restarts were before `t_{slot(t)−1}`, and before each the
node had been asleep after its previous call (at `t'`), so the votes it erased are of slot at most
`slot(t') < slot(t) − 1`. -/
theorem joined_keeps_votes : JoinedKeepsVotes sp := by
  intro FGP H U tr h y hy i ℓ hc hj j hji hr σ x hx
  have hle := (joined_awake sp FGP H U tr h y hy i ℓ hc hj).2 j hji hr
  obtain ⟨ℓr, hcr, hrr⟩ := hr
  obtain ⟨u, -, hu, -, hbefore⟩ := h.sleep_of_restart y hy j ℓr hcr hrr
  rcases tr.noCall_or_lastCall y j with hn | ⟨j', hj', ℓ', hc', hnb⟩
  · rw [tr.state_of_noCall hn, h.init y hy] at hx
    change x ∈ (ACState.initial sp.genesisRoot : ACState sp.n).pool σ at hx
    simp [ACState.initial] at hx
  · rw [tr.state_of_lastCall hc' hj' hnb] at hx
    have hreach := localRun_reachable h y hy j' ℓ' hc'
    have hxs := (pool_slot_le sp hreach).2 σ x hx
    have hlt : tr.time j' < sp.ts ((sp.slot (tr.time i) : Int) - 1) :=
      lt_of_lt_of_le ((hbefore j' hj' ℓ' hc').trans hu) hle
    have := (ts_le_iff_le_slot sp (h.time_nonneg j') ((sp.slot (tr.time i) : Int) - 1)).not.mp
      (not_le.mpr hlt)
    omega

end Consensus.Goldilocks.AC

end
