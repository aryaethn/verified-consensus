module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Calls
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers

public section

/-! # FG chains are runs of a deterministic step

An FG call has at most one post-state (`FGLabel.Step` is functional): `fgApply` computes it, and
an FG chain ends at the fold of `fgApply` over its calls, with every call executing on the state
the earlier ones left (`FGChain.iff_steps`). -/

namespace Consensus.EpbsGoldilocks.FGProjection

open Goldilocks

variable {P : Goldilocks.Params} {ACP : Type}

/-- The post-state of an FG call of `v` from `s`. -/
noncomputable def fgApply (v : Fin P.n) (s : FGState P ACP) : FGLabel P ACP → FGState P ACP
  | .block B true => ((s.1.onBlock B).getD s.1, s.2)
  | .block _ false => s
  | .attestation a => (s.1.onAttestation a, s.2)
  | .attest src _ => match s.1.attest s.2 v src with
    | some (_, Λ') => (s.1, Λ')
    | none => s

theorem Step.eq_apply {v : Fin P.n} {s s' : FGState P ACP} {ℓ : FGLabel P ACP}
    (h : FGLabel.Step v s ℓ s') : s' = fgApply v s ℓ := by
  cases ℓ with
  | block B acc =>
    rcases h with ⟨rfl, hb, hr⟩ | ⟨rfl, -, rfl⟩
    · simp only [fgApply, hb, Option.getD_some]
      exact Prod.ext rfl hr
    · rfl
  | attestation a => exact h
  | attest src signed =>
    obtain ⟨h1, h2⟩ := h
    simp only [fgApply]
    split at h2
    · rename_i a Λ' hx
      rw [hx]
      exact Prod.ext h1 h2.2
    · rename_i hx
      rw [hx]
      exact Prod.ext h1 h2.2

/-- The fold of `fgApply` over the calls `ℓs` from `s`. -/
noncomputable def fgFold (v : Fin P.n) (s : FGState P ACP) (ℓs : List (FGLabel P ACP)) :
    FGState P ACP :=
  ℓs.foldl (fgApply v) s

theorem fgFold_nil (v : Fin P.n) (s : FGState P ACP) : fgFold v s [] = s := by rfl

theorem fgFold_eq (v : Fin P.n) (s : FGState P ACP) (ℓs : List (FGLabel P ACP)) :
    fgFold v s ℓs = ℓs.foldl (fgApply v) s := by rfl

theorem fgFold_append (v : Fin P.n) (s : FGState P ACP) (ℓs ℓs' : List (FGLabel P ACP)) :
    fgFold v s (ℓs ++ ℓs') = fgFold v (fgFold v s ℓs) ℓs' := by
  simp only [fgFold, List.foldl_append]

/-- An FG call keeps every attestation of the store. -/
theorem atts_fgApply (v : Fin P.n) (s : FGState P ACP) (ℓ : FGLabel P ACP) :
    s.1.atts ⊆ (fgApply v s ℓ).1.atts := by
  intro a ha
  cases ℓ with
  | block B acc =>
    cases acc with
    | false => exact ha
    | true =>
      change a ∈ ((s.1.onBlock B).getD s.1).atts
      rcases hb : s.1.onBlock B with _ | st'
      · exact ha
      · obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := Store.onBlock_eq_some hb
        refine Store.mem_addAtts (Or.inl ?_)
        rw [(Store.updateFinality_spec _ _).2.2.1]
        exact ha
  | attestation b => exact Store.mem_onAttestation (Or.inl ha)
  | attest src _ =>
    change a ∈ (match s.1.attest s.2 v src with
      | some (_, Λ') => (s.1, Λ') | none => s).1.atts
    split <;> exact ha

/-- The calls keep every attestation of the store. -/
theorem atts_fgFold (v : Fin P.n) (s : FGState P ACP) (ℓs : List (FGLabel P ACP)) :
    s.1.atts ⊆ (fgFold v s ℓs).1.atts := by
  induction ℓs generalizing s with
  | nil => exact fun _ h => h
  | cons ℓ ℓs ih => exact fun _ h => ih _ (atts_fgApply v s ℓ h)

namespace FGChain

variable {v : Fin P.n}

/-- An FG chain ends at the fold. -/
theorem eq_fold {s s' : FGState P ACP} {ℓs : List (FGLabel P ACP)}
    (h : FGChain v s ℓs s') : s' = fgFold v s ℓs := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [ih, Step.eq_apply hs]
    rfl

/-- In an FG chain, the `j`-th call executes on the fold of the calls before it. -/
theorem step_at {s s' : FGState P ACP} {ℓs : List (FGLabel P ACP)}
    (h : FGChain v s ℓs s') {j : Nat} {ℓ : FGLabel P ACP} (hj : ℓs[j]? = some ℓ) :
    FGLabel.Step v (fgFold v s (ℓs.take j)) ℓ (fgFold v s (ℓs.take (j + 1))) := by
  induction h generalizing j with
  | nil => cases hj
  | @cons s s₁ s' ℓ₀ ℓs hs _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp only [fgFold, List.take_zero, List.foldl_nil, zero_add, List.take_succ_cons,
        List.foldl_cons]
      rw [← Step.eq_apply hs]
      exact hs
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have := ih hj
      simp only [fgFold, List.take_succ_cons, List.foldl_cons] at this ⊢
      rw [← Step.eq_apply hs]
      exact this

theorem atts_mono {s s' : FGState P ACP} {ℓs : List (FGLabel P ACP)}
    (h : FGChain v s ℓs s') : s.1.atts ⊆ s'.1.atts := by
  rw [h.eq_fold]; exact atts_fgFold v s ℓs

end FGChain

namespace Calls

/-! ## Processed attestations along a list of calls -/

section Good

variable {P : Goldilocks.Params} {ACP : Type}

/-- Every attestation that a call processes with an honest signer is in `A` or signed by an
earlier call of the list. -/
def Good (A : FG.Att P.n → Prop) (hon : Fin P.n → Prop) (ℓs : List (FGLabel P ACP)) : Prop :=
  ∀ j (hj : j < ℓs.length), ∀ a ∈ ℓs[j].processed, hon a.val → A a ∨ signedIn (ℓs.take j) a

theorem good_iff {A : FG.Att P.n → Prop} {hon : Fin P.n → Prop} {ℓs : List (FGLabel P ACP)} :
    Good A hon ℓs ↔
      ∀ j (hj : j < ℓs.length), ∀ a ∈ ℓs[j].processed, hon a.val →
        A a ∨ signedIn (ℓs.take j) a := Iff.rfl

theorem signedIn_append {ℓs ℓs' : List (FGLabel P ACP)} {a : FG.Att P.n} :
    signedIn (ℓs ++ ℓs') a ↔ signedIn ℓs a ∨ signedIn ℓs' a := by
  simp only [signedIn_iff, List.mem_append]
  constructor
  · rintro ⟨src, h | h⟩
    exacts [Or.inl ⟨src, h⟩, Or.inr ⟨src, h⟩]
  · rintro (⟨src, h⟩ | ⟨src, h⟩)
    exacts [⟨src, Or.inl h⟩, ⟨src, Or.inr h⟩]

theorem CallsOk.good {A : FG.Att P.n → Prop} {hon : Fin P.n → Prop} {ℓs : List (FGLabel P ACP)}
    (h : CallsOk A hon ℓs) : Good A hon ℓs := fun _ hj a ha hh =>
  Or.inl (callsOk_iff.mp h _ (List.getElem_mem hj) a ha hh)

theorem Good.mono {A A' : FG.Att P.n → Prop} {hon : Fin P.n → Prop}
    {ℓs : List (FGLabel P ACP)} (h : Good A hon ℓs) (hA : ∀ a, A a → A' a) : Good A' hon ℓs :=
  fun j hj a ha hh => (h j hj a ha hh).imp (hA a) id

theorem Good.append {A : FG.Att P.n → Prop} {hon : Fin P.n → Prop}
    {ℓs ℓs' : List (FGLabel P ACP)} (h : Good A hon ℓs)
    (h' : Good (fun a => A a ∨ signedIn ℓs a) hon ℓs') : Good A hon (ℓs ++ ℓs') := by
  intro j hj a ha hh
  by_cases hjl : j < ℓs.length
  · rw [List.getElem_append_left hjl] at ha
    rw [List.take_append_of_le_length hjl.le]
    exact h j hjl a ha hh
  · have hj' : j - ℓs.length < ℓs'.length := by simp at hj; omega
    rw [List.getElem_append_right (by omega)] at ha
    rw [List.take_append, List.take_of_length_le (by omega), signedIn_append]
    rcases h' _ hj' a ha hh with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)

end Good

end Calls

end Consensus.EpbsGoldilocks.FGProjection

end
