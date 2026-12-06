module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CountedCrossing

public section

/-! # Selected held-chain crossing consumers

Native accepted certificates are mapped to observations without forgetting their
configuration, semantic root or counted height. No stock replay is imported.
-/

namespace Consensus.Goldilocks.Healing.Growing

open Consensus.ProtocolBlocks

variable {P : Params} {A : NodeAC P} {ι : Type} {K : QuorumFamily ι P.n}
  {tr : RunTrace A} {H : Time → Set (Fin P.n)} {E : FGExecution P.fg K}

/-- Supply the replay-free crossing interface from native held-chain executions.
The observation map preserves the accepted certificate's root and counted height. -/
theorem selectedCrossingFacts
    (facts : Generic.SelectedQuorumFacts K tr H)
    (exec : ∀ y i t, 0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
      FGStoreExecution E A.genesisPayload (tr.state y i).fg)
    (genesis : ∀ y i t, 0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
      P.genesisBlock A.genesisPayload ∈ (tr.state y i).fg.tree)
    (counted : ∀ y i t ht hi hy, ∀ B ∈ (tr.state y i).fg.tree, ∀ cfg j root Q,
      SelectedCountedQuorum E
        (((exec y i t ht hi hy).chains B.root).map (exec y i t ht hi hy).embed) cfg j root Q →
        facts.Counted y i cfg Q root j) : Generic.SelectedCrossingFacts facts := {
  finalized := by
    intro y i t z k u ht hi hy hu hk hz X F W hX hFr hW hlt hoff
    obtain ⟨R, cfg, cfg', Q, Q', hc, hc', hw⟩ :=
      (exec y i t ht hi hy).finalized_counted_crossing (exec z k u hu hk hz)
        (genesis y i t ht hi hy) (genesis z k u hu hk hz) hX hFr hW hlt hoff
    exact ⟨R, cfg, cfg', Q, Q', counted y i t ht hi hy X hX cfg _ _ Q hc,
      counted z k u hu hk hz W hW cfg' _ R Q' hc', hw⟩
  justified := by
    intro y i t z k u ht hi hy hu hk hz B B' hB hB' he hn
    obtain ⟨cfg, cfg', Q, Q', hc, hc', hw⟩ :=
      (exec y i t ht hi hy).justified_counted_crossing (exec z k u hu hk hz)
        (genesis y i t ht hi hy) (genesis z k u hu hk hz) hB hB' he hn
    exact ⟨cfg, cfg', Q, Q', counted y i t ht hi hy B hB cfg _ _ Q hc.counted,
      counted z k u hu hk hz B' hB' cfg' _ _ Q' hc'.counted, hw⟩ }

/-- A finalized root is on the other held ancestor chain, unless the two actual
counted certificates yield an honest slashable pair. Both budgets are charged at t. -/
theorem selected_finalized_on_chain
    (facts : Generic.SelectedQuorumFacts K tr H)
    {y z : Fin P.n} {i m : Nat} {t : Time}
    (C₁ : FGStoreExecution E A.genesisPayload (tr.state y i).fg)
    (C₂ : FGStoreExecution E A.genesisPayload (tr.state z m).fg)
    (hg₁ : P.genesisBlock A.genesisPayload ∈ (tr.state y i).fg.tree)
    (hg₂ : P.genesisBlock A.genesisPayload ∈ (tr.state z m).fg.tree)
    (hc₁ : ∀ B ∈ (tr.state y i).fg.tree, ∀ cfg j root Q,
      SelectedCountedQuorum E ((C₁.chains B.root).map C₁.embed) cfg j root Q →
        facts.Counted y i cfg Q root j)
    (hc₂ : ∀ B ∈ (tr.state z m).fg.tree, ∀ cfg j root Q,
      SelectedCountedQuorum E ((C₂.chains B.root).map C₂.embed) cfg j root Q →
        facts.Counted z m cfg Q root j)
    (hb₁ : ∀ cfg Q root j, facts.Counted y i cfg Q root j → facts.LiveBudget cfg t)
    (hb₂ : ∀ cfg Q root j, facts.Counted z m cfg Q root j → facts.LiveBudget cfg t)
    (hsafe : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload,
      ∀ W ∈ (tr.state z m).fg.tree, ∀ b ∈ W.fgPayload,
        a.val ∈ H t → ¬ FG.slashable a b)
    {X F W : A.Blk} (hX : X ∈ (tr.state y i).fg.tree)
    (hFr : F.root = ((tr.state y i).fg.σ X.root).F)
    (hW : W ∈ (tr.state z m).fg.tree)
    (hlt : ((tr.state y i).fg.σ X.root).hF < ((tr.state z m).fg.σ W.root).h) :
    ∃ Y ∈ (tr.state z m).fg.tree, (tr.state z m).fg.Anc Y W ∧ Y.root = F.root := by
  classical
  by_contra hn
  have hoff : ∀ Y ∈ (tr.state z m).fg.tree, (tr.state z m).fg.Anc Y W → Y.root ≠ F.root := by
    intro Y hY ha he
    exact hn ⟨Y, hY, ha, he⟩
  obtain ⟨R, cfg, cfg', Q, Q', hQ, hQ', hrows⟩ :=
    C₁.finalized_counted_crossing C₂ hg₁ hg₂ hX hFr hW hlt hoff
  have hc := hc₁ X hX cfg _ _ Q hQ
  have hc' := hc₂ W hW cfg' _ R Q' hQ'
  have hb := hb₁ cfg _ _ _ hc
  have hb' := hb₂ cfg' _ _ _ hc'
  obtain ⟨v, hv, hh⟩ := facts.share cfg cfg' t Q Q'
    (facts.compat y i cfg Q _ _ z m cfg' Q' R t hc hc' hb hb') hb hb'
    (facts.counted_quorum y i cfg Q _ _ hc) (facts.counted_quorum z m cfg' Q' R _ hc')
  obtain ⟨a, ⟨Z, hZ, _, ha⟩, b, ⟨V, hV, _, hb⟩, hav, hab⟩ := hrows v hv
  exact hsafe Z hZ a ha V hV b hb (hav ▸ hh) hab

/-- Equal justified heights have equal roots, using actual target tests rather
than assuming compatibility of observations at different pre-event heights. -/
theorem selected_justified_roots_eq
    (facts : Generic.SelectedQuorumFacts K tr H)
    {y z : Fin P.n} {i m : Nat} {t : Time}
    (C₁ : FGStoreExecution E A.genesisPayload (tr.state y i).fg)
    (C₂ : FGStoreExecution E A.genesisPayload (tr.state z m).fg)
    (hg₁ : P.genesisBlock A.genesisPayload ∈ (tr.state y i).fg.tree)
    (hg₂ : P.genesisBlock A.genesisPayload ∈ (tr.state z m).fg.tree)
    (hc₁ : ∀ B ∈ (tr.state y i).fg.tree, ∀ cfg j root Q,
      SelectedCountedQuorum E ((C₁.chains B.root).map C₁.embed) cfg j root Q →
        facts.Counted y i cfg Q root j)
    (hc₂ : ∀ B ∈ (tr.state z m).fg.tree, ∀ cfg j root Q,
      SelectedCountedQuorum E ((C₂.chains B.root).map C₂.embed) cfg j root Q →
        facts.Counted z m cfg Q root j)
    (hb₁ : ∀ cfg Q root j, facts.Counted y i cfg Q root j → facts.LiveBudget cfg t)
    (hb₂ : ∀ cfg Q root j, facts.Counted z m cfg Q root j → facts.LiveBudget cfg t)
    (hsafe : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload,
      ∀ W ∈ (tr.state z m).fg.tree, ∀ b ∈ W.fgPayload,
        a.val ∈ H t → ¬ FG.slashable a b)
    {B B' : A.Blk} (hB : B ∈ (tr.state y i).fg.tree) (hB' : B' ∈ (tr.state z m).fg.tree)
    (he : ((tr.state y i).fg.σ B.root).hj = ((tr.state z m).fg.σ B'.root).hj) :
    ((tr.state y i).fg.σ B.root).J = ((tr.state z m).fg.σ B'.root).J := by
  by_contra hn
  obtain ⟨cfg, cfg', Q, Q', hQ, hQ', hrows⟩ :=
    C₁.justified_counted_crossing C₂ hg₁ hg₂ hB hB' he hn
  have hc := hc₁ B hB cfg _ _ Q hQ.counted
  have hc' := hc₂ B' hB' cfg' _ _ Q' hQ'.counted
  have hb := hb₁ cfg _ _ _ hc
  have hb' := hb₂ cfg' _ _ _ hc'
  obtain ⟨v, hv, hh⟩ := facts.share cfg cfg' t Q Q'
    (facts.compat y i cfg Q _ _ z m cfg' Q' _ t hc hc' hb hb') hb hb'
    (facts.counted_quorum y i cfg Q _ _ hc) (facts.counted_quorum z m cfg' Q' _ _ hc')
  obtain ⟨a, ⟨Z, hZ, _, ha⟩, b, ⟨V, hV, _, hb⟩, hav, hab⟩ := hrows v hv
  exact hsafe Z hZ a ha V hV b hb (hav ▸ hh) hab

end Consensus.Goldilocks.Healing.Growing
end
