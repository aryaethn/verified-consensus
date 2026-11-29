module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.ChainRows

public section

/-! # Goldilocks Healing: an honest proposal crosses the entry

The handoff of `E_0`, at block and trace level. The paper-conditional inputs stay premises: the
set `S` of honest reporters of the entry, their attestations, and the slot `s**` of the
proposal. `Store.cross_of_rows` proves the height crossing; `cross_step` also identifies the
new entry and says when the crossing justifies or finalizes.

An early crossing (`X.slot < ThSlot + δ_t`) justifies: `FGParams.early_cross_justifies`, and with
target attestations `justify_of_signed_rows'`. -/

namespace Consensus.Goldilocks.Healing

open _root_.Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- **The crossing at one block**: a held block `X` on the held parent `Pr`, at a slot at least
`δ_t` after `Pr`'s entry, and a set `S` of weight `≥ q` of validators, each with an attestation
(target or timeout) for `Pr`'s entry in `X`'s payload or on `Pr`'s chain: `X` enters the next height
as its own entry; it has its previous height justified exactly when `X` justified `Pr`'s entry, and
then, at a height whose previous height is justified, `h_F = h_j`. -/
theorem cross_step (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {X Pr : NodeBlock P ACP} (hX : X ∈ (tr.store y i).tree) (hPr : Pr ∈ (tr.store y i).tree)
    (hpar : X.parent = some Pr.root)
    (S : Finset (Fin P.n)) (hS : P.fg.q ≤ S.card)
    (hrow : ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = ((tr.store y i).σ Pr.root).h ∧
      a.T = ((tr.store y i).σ Pr.root).Th ∧ (a ∈ X.fgPayload ∨ (tr.store y i).OnChain Pr a))
    (hage : ((tr.store y i).σ Pr.root).ThSlot + P.fg.δt ≤ X.slot) :
    ((tr.store y i).σ X.root).h = ((tr.store y i).σ Pr.root).h + 1 ∧
      ((tr.store y i).σ X.root).Th = X.root ∧
      (((tr.store y i).σ X.root).previousHeightJustified ↔
        ((tr.store y i).σ X.root).hj = ((tr.store y i).σ Pr.root).h) ∧
      (((tr.store y i).σ X.root).hj = ((tr.store y i).σ Pr.root).h →
        ((tr.store y i).σ Pr.root).previousHeightJustified →
        ((tr.store y i).σ X.root).hF = ((tr.store y i).σ Pr.root).hj) := by
  have hstep := step_σ hr hy hX hpar
  have hr' := store_reachable hr hy i
  have hh := cross_of_rows hr' hX hPr hpar S hS hrow hage
  obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain P ACP acp₀ _ hr' Pr hPr
  obtain ⟨-, -, -, -, h5⟩ := FG.height_step P.fg _ _ _ _ hc hstep
  obtain ⟨hT, hiff, -⟩ := h5 hh
  exact ⟨hh, hT, hiff, fun hj hb => P.fg.previousHeightJustified_justify_finalizes hstep hb hj⟩

end Consensus.Goldilocks.Healing

end
