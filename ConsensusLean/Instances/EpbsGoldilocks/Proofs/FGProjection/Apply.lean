module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Calls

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

end FGChain

end Consensus.EpbsGoldilocks.FGProjection

end
