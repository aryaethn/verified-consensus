module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.FG.Safety

public section

/-! # FG finalized safety for a reader honest at a read time

`Growing/FG/Safety` supplies replay safety at two observation times. This module projects
its finalized-chain witness to the fields needed by ready reads. -/

namespace Consensus.Goldilocks.Growing

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Time → Set (Fin P.n)}
  {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}

/-- An honest store read through `t` supplies a finalized chain and genuine signatures for
signers still honest at `t`. -/
theorem FGLocalRun.finalized_chain_upTo_at (hr : FGLocalRun acp₀ H U tr)
    {y : Fin P.n} {j : Nat} {t : Time} (ht : 0 ≤ t) (hle : ∀ k < j, tr.time k ≤ t)
    (hy : y ∈ H t) :
    ∃ c σ, P.fg.chainState c = some σ ∧ σ.F = (tr.store y j).F.root ∧
      (tr.store y j).F ∈ U ∧ (∀ X ∈ U, X.root ∈ P.fg.roots c → Compatible U X (tr.store y j).F) ∧
      (∀ a ∈ P.fg.chainAtts c, a.val ∈ H t → ∃ k < j, tr.SignAt a.val k a) := by
  obtain ⟨c, σ, hc, hF, hU, hcompat, hsign, -⟩ := hr.finalized_chain_upTo ht hle hy
  exact ⟨c, σ, hc, hF, hU, hcompat, hsign⟩

end Consensus.Goldilocks.Growing

end
