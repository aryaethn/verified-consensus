module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldChains
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Internal

public section

/-! # Held crossing certificates retaining their tested height -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- A successful accepted counting test, indexed by its semantic height.
Finality tests use the pending pair's height; target and guarded progress tests
use the pre-event height. The accepted configuration is retained in every case. -/
def SelectedCountedQuorum {ι : Type} {gp : FG.FGParams} {K : QuorumFamily ι gp.n}
    (E : FGExecution gp K) (c : List E.Block) (cfg : ι) (j root : Nat)
    (Q : Finset (Fin gp.n)) : Prop :=
  letI := Classical.propDecidable
  ∃ pre B suf s t, c = pre ++ B :: suf ∧ E.replay pre = some s ∧
    E.step s B = some t ∧ E.index s = cfg ∧
    let σ := { (E.block B).atts.foldl FG.ChainState.processAtt
      { E.view s with s := (E.block B).slot } with L := (E.block B).root }
    ((j, root) ∈ σ.pending ∧ Q = σ.fin j ∧ (K.model cfg).Q Q ∧
      (FG.QuorumStep.heightEvents (K.model cfg).Q gp.δt σ).hF = j ∧
      (FG.QuorumStep.heightEvents (K.model cfg).Q gp.δt σ).F = root) ∨
      (σ.h = j ∧ σ.Th = root ∧ ((Q = σ.target ∧ (K.model cfg).Q Q ∧
        FG.QuorumStep.justifies (K.model cfg).Q
          (FG.QuorumStep.finalizePrune (K.model cfg).Q σ)) ∨
        (¬ FG.QuorumStep.justifies (K.model cfg).Q (FG.QuorumStep.finalizePrune (K.model cfg).Q σ) ∧
          Q = σ.prog ∧ (K.model cfg).Q Q ∧
          FG.QuorumStep.timesOut (K.model cfg).Q gp.δt
            (FG.QuorumStep.finalizePrune (K.model cfg).Q σ))))

theorem selectedCountedQuorum_iff {ι : Type} {gp : FG.FGParams}
    {K : QuorumFamily ι gp.n} (E : FGExecution gp K) (c : List E.Block)
    (cfg : ι) (j root : Nat) (Q : Finset (Fin gp.n)) :
    SelectedCountedQuorum E c cfg j root Q ↔ FGExecution.CountedAtHeight E c cfg j root Q := by
  exact (E.countedAtHeight_iff _ _ _ _ _).symm

private theorem selected_of_countedAtHeight {ι : Type} {gp : FG.FGParams}
    {K : QuorumFamily ι gp.n} {E : FGExecution gp K} {c : List E.Block}
    {cfg : ι} {j root : Nat} {Q : Finset (Fin gp.n)}
    (h : FGExecution.CountedAtHeight E c cfg j root Q) :
    SelectedCountedQuorum E c cfg j root Q := by
  exact (E.countedAtHeight_iff _ _ _ _ _).1 h

theorem SelectedCountedQuorum.forget {ι : Type} {gp : FG.FGParams}
    {K : QuorumFamily ι gp.n} {E : FGExecution gp K} {c : List E.Block}
    {cfg : ι} {j root : Nat} {Q : Finset (Fin gp.n)}
    (h : SelectedCountedQuorum E c cfg j root Q) : E.CountedQuorum c cfg Q := by
  exact FGExecution.CountedAtHeight.forget E ((E.countedAtHeight_iff _ _ _ _ _).2 h)

/-- Finality and crossing select accepted tests at the same semantic height.
The finality test may occur at a strictly later pre-event height. -/
theorem finalization_meets_counted_crossing {ι : Type} {gp : FG.FGParams}
    {K : QuorumFamily ι gp.n} (E : FGExecution gp K)
    {c₁ c₂ : List E.Block} {s₁ s₂ : E.State}
    (h₁ : E.replay c₁ = some s₁) (h₂ : E.replay c₂ = some s₂)
    (hF : 1 ≤ (E.view s₁).hF) (hlt : (E.view s₁).hF < (E.view s₂).h)
    (hnot : (E.view s₁).F ∉ gp.roots (c₂.map E.block)) :
    ∃ R ∈ gp.roots (c₂.map E.block), ∃ cfg cfg' Q Q',
      SelectedCountedQuorum E c₁ cfg (E.view s₁).hF (E.view s₁).F Q ∧
      SelectedCountedQuorum E c₂ cfg' (E.view s₁).hF R Q' ∧
      ∀ v ∈ Q ∩ Q', ∃ a ∈ gp.chainAtts (c₁.map E.block),
        ∃ b ∈ gp.chainAtts (c₂.map E.block), a.val = v ∧ FG.slashable a b := by
  obtain ⟨cfg, Q, hQ, hv⟩ := E.replay_counted_finality h₁ hF
  obtain ⟨R, hR, cfg', Q', hQ', hv'⟩ := E.replay_counted_crossing h₂ _ hF hlt
  refine ⟨R, hR, cfg, cfg', Q, Q', selected_of_countedAtHeight hQ,
    selected_of_countedAtHeight hQ', fun v hvQ => ?_⟩
  obtain ⟨a, ha, rfl, hfa⟩ := hv v (Finset.mem_inter.1 hvQ).1
  obtain ⟨b, hb, hvb, hbh, rfl⟩ := hv' a.val (Finset.mem_inter.1 hvQ).2
  refine ⟨a, ha, b, hb, rfl, hvb.symm,
    Or.inl ⟨((E.view s₁).hF, (E.view s₁).F), by simp [hfa], hbh, ?_⟩⟩
  intro he
  exact hnot (by simpa [he] using hR)

/-- A target quorum at its actual accepted counting step. Its configuration,
signer set, root and height remain visible to selected-quorum consumers. -/
def SelectedJustificationQuorum {ι : Type} {gp : FG.FGParams} {K : QuorumFamily ι gp.n}
    (E : FGExecution gp K) (c : List E.Block) (cfg : ι) (Q : Finset (Fin gp.n))
    (root j : Nat) : Prop :=
  ∃ pre B suf s t, c = pre ++ B :: suf ∧ E.replay pre = some s ∧ E.step s B = some t ∧
    E.index s = cfg ∧ (E.view s).h = j ∧ (E.view s).Th = root ∧ (E.view t).hj = j ∧
    (K.model cfg).Q Q ∧ Q = ((E.block B).atts.foldl FG.ChainState.processAtt
      { E.view s with s := (E.block B).slot }).target

theorem selectedJustificationQuorum_iff {ι : Type} {gp : FG.FGParams}
    {K : QuorumFamily ι gp.n} (E : FGExecution gp K) (c : List E.Block)
    (cfg : ι) (Q : Finset (Fin gp.n)) (root j : Nat) :
    SelectedJustificationQuorum E c cfg Q root j ↔
      ∃ pre B suf s t, c = pre ++ B :: suf ∧ E.replay pre = some s ∧ E.step s B = some t ∧
        E.index s = cfg ∧ (E.view s).h = j ∧ (E.view s).Th = root ∧ (E.view t).hj = j ∧
        (K.model cfg).Q Q ∧ Q = ((E.block B).atts.foldl FG.ChainState.processAtt
          { E.view s with s := (E.block B).slot }).target := by rfl

theorem SelectedJustificationQuorum.counted {ι : Type} {gp : FG.FGParams}
    {K : QuorumFamily ι gp.n} {E : FGExecution gp K} {c : List E.Block}
    {cfg : ι} {Q : Finset (Fin gp.n)} {root j : Nat}
    (h : SelectedJustificationQuorum E c cfg Q root j) :
    SelectedCountedQuorum E c cfg j root Q := by
  classical
  obtain ⟨pre, B, suf, s, t, hc, hs, ht, hi, hj, hroot, hjt, hQ, hset⟩ :=
    (selectedJustificationQuorum_iff _ _ _ _ _ _).1 h
  apply (selectedCountedQuorum_iff _ _ _ _ _ _).2
  apply (E.countedAtHeight_iff _ _ _ _ _).2
  obtain ⟨f, p, target, he⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  refine ⟨pre, B, suf, s, t, hc, hs, ht, hi, Or.inr ⟨?_, ?_, Or.inl ⟨hset, hQ, ?_⟩⟩⟩
  · rw [he]
    exact hj
  · rw [he]
    exact hroot
  · have hinv := (E.invariant hs).hj_lt_h
    rw [(E.step_sound s B t ht).2.2, hi, he, FG.QuorumStep.heightEvents_eq] at hjt
    rw [he]
    dsimp only at hjt ⊢
    by_contra hn
    simp only [hn, ↓reduceIte] at hjt
    obtain ⟨F, hF, hprune, _⟩ := FG.QuorumStep.finalizePrune_eq (K.model cfg).Q
      { E.view s with s := (E.block B).slot, L := (E.block B).root, fin := f,
                      prog := p, target := target }
    rw [hprune] at hjt
    split_ifs at hjt <;>
      simp only [FG.ChainState.advance] at hjt <;> omega

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- Off-chain held finality selects two accepted certificates at the finalized
height, retaining held slashable rows for every intersecting signer. -/
theorem FGStoreExecution.finalized_counted_crossing {ι : Type}
    {K : QuorumFamily ι P.n} {E : FGExecution P.fg K} {st₁ st₂ : Store P ACP}
    (C₁ : FGStoreExecution E acp₀ st₁) (C₂ : FGStoreExecution E acp₀ st₂)
    (hg₁ : P.genesisBlock acp₀ ∈ st₁.tree) (hg₂ : P.genesisBlock acp₀ ∈ st₂.tree)
    {X F W : NodeBlock P ACP} (hX : X ∈ st₁.tree)
    (hFr : F.root = (st₁.σ X.root).F) (hW : W ∈ st₂.tree)
    (hlt : (st₁.σ X.root).hF < (st₂.σ W.root).h)
    (hoff : ∀ Y ∈ st₂.tree, st₂.Anc Y W → Y.root ≠ F.root) :
    ∃ R, ∃ cfg cfg' Q Q',
      SelectedCountedQuorum E ((C₁.chains X.root).map C₁.embed)
        cfg (st₁.σ X.root).hF (st₁.σ X.root).F Q ∧
      SelectedCountedQuorum E ((C₂.chains W.root).map C₂.embed) cfg' (st₁.σ X.root).hF R Q' ∧
      ∀ v ∈ Q ∩ Q',
        ∃ a, (∃ Y ∈ st₁.tree, st₁.Anc Y X ∧ a ∈ Y.fgPayload) ∧
          ∃ b, (∃ Y ∈ st₂.tree, st₂.Anc Y W ∧ b ∈ Y.fgPayload) ∧
            a.val = v ∧ FG.slashable a b := by
  have hr₁ := C₁.replay X hX
  have hr₂ := C₂.replay W hW
  have hh₁ := C₁.view_stateAt X.root
  have hh₂ := C₂.view_stateAt W.root
  have hroots : P.fg.roots (((C₂.chains W.root).map C₂.embed).map E.block) =
      P.genesisRoot :: (C₂.chains W.root).map Block.root := by
    simp only [FG.FGParams.roots, List.map_map]
    congr 1
    apply List.map_congr_left
    intro Y _
    exact congrArg FG.FGBlock.root (C₂.block_view Y)
  have hnot : (st₁.σ X.root).F ∉
      P.fg.roots (((C₂.chains W.root).map C₂.embed).map E.block) := by
    rw [hroots, ← hFr]
    intro hmem
    obtain ⟨Y, hY, hYr⟩ : ∃ Y ∈ P.genesisBlock acp₀ :: C₂.chains W.root,
        Y.root = F.root := by
      rcases List.mem_cons.1 hmem with he | hm
      · exact ⟨P.genesisBlock acp₀, List.mem_cons_self, he.symm⟩
      · obtain ⟨Y, hY, he⟩ := List.mem_map.1 hm
        exact ⟨Y, List.mem_cons_of_mem _ hY, he⟩
    exact hoff Y ((C₂.held_chain hg₂ hW).1 Y hY).1
      ((C₂.held_chain hg₂ hW).1 Y hY).2 hYr
  have hpos : 1 ≤ (E.view (C₁.stateAt X.root)).hF := by
    by_contra h0
    have hf := (E.invariant hr₁).F_eq (by omega)
    rw [hh₁] at hf
    exact hnot (by rw [hf, hroots]; exact List.mem_cons_self)
  have hlt' : (E.view (C₁.stateAt X.root)).hF < (E.view (C₂.stateAt W.root)).h := by
    simpa only [hh₁, hh₂] using hlt
  obtain ⟨R, _, cfg, cfg', Q, Q', hQ, hQ', hv⟩ :=
    finalization_meets_counted_crossing E hr₁ hr₂ hpos hlt'
      (by simpa only [hh₁] using hnot)
  rw [hh₁] at hQ hQ'
  refine ⟨R, cfg, cfg', Q, Q', hQ, hQ', fun v hv' => ?_⟩
  obtain ⟨a, ha, b, hb, hav, hab⟩ := hv v hv'
  exact ⟨a, (C₁.held_chain hg₁ hX).2 a ha, b, (C₂.held_chain hg₂ hW).2 b hb, hav, hab⟩

/-- Conflicting held justifications select accepted target certificates at the
same justified height, with E2 witnesses on the two held ancestor chains. -/
theorem FGStoreExecution.justified_counted_crossing {ι : Type}
    {K : QuorumFamily ι P.n} {E : FGExecution P.fg K} {st₁ st₂ : Store P ACP}
    (C₁ : FGStoreExecution E acp₀ st₁) (C₂ : FGStoreExecution E acp₀ st₂)
    (hg₁ : P.genesisBlock acp₀ ∈ st₁.tree) (hg₂ : P.genesisBlock acp₀ ∈ st₂.tree)
    {B B' : NodeBlock P ACP} (hB : B ∈ st₁.tree) (hB' : B' ∈ st₂.tree)
    (he : (st₁.σ B.root).hj = (st₂.σ B'.root).hj)
    (hne : (st₁.σ B.root).J ≠ (st₂.σ B'.root).J) :
    ∃ cfg cfg' Q Q',
      SelectedJustificationQuorum E ((C₁.chains B.root).map C₁.embed)
        cfg Q (st₁.σ B.root).J (st₁.σ B.root).hj ∧
      SelectedJustificationQuorum E ((C₂.chains B'.root).map C₂.embed)
        cfg' Q' (st₂.σ B'.root).J (st₁.σ B.root).hj ∧
      ∀ v ∈ Q ∩ Q',
        ∃ a, (∃ Y ∈ st₁.tree, st₁.Anc Y B ∧ a ∈ Y.fgPayload) ∧
          ∃ b, (∃ Y ∈ st₂.tree, st₂.Anc Y B' ∧ b ∈ Y.fgPayload) ∧
            a.val = v ∧ FG.slashable a b := by
  classical
  have hr₁ := C₁.replay B hB
  have hr₂ := C₂.replay B' hB'
  have hh₁ := C₁.view_stateAt B.root
  have hh₂ := C₂.view_stateAt B'.root
  have h0 : 1 ≤ (st₁.σ B.root).hj := by
    by_contra h0
    have h₁ := (E.invariant hr₁).J_eq
    have h₂ := (E.invariant hr₂).J_eq
    rw [hh₁] at h₁
    rw [hh₂] at h₂
    exact hne ((h₁ (by omega)).trans (h₂ (by omega)).symm)
  have hq₁ := (replay_justification_quorum E hr₁).2
  have hq₂ := (replay_justification_quorum E hr₂).2
  rw [hh₁] at hq₁
  rw [hh₂, ← he] at hq₂
  have hq₁ := (justificationQuorum_iff _ _ _ _).1 (hq₁ h0)
  have hq₂ := (justificationQuorum_iff _ _ _ _).1 (hq₂ h0)
  obtain ⟨pre₁, X₁, suf₁, s₁, t₁, Q, hc₁, hs₁, ht₁, hj₁, hT₁, hjt₁,
    hQ, hset₁, hv₁⟩ := hq₁
  obtain ⟨pre₂, X₂, suf₂, s₂, t₂, Q', hc₂, hs₂, ht₂, hj₂, hT₂, hjt₂,
    hQ', hset₂, hv₂⟩ := hq₂
  refine ⟨E.index s₁, E.index s₂, Q, Q',
    (selectedJustificationQuorum_iff _ _ _ _ _ _).2
      ⟨pre₁, X₁, suf₁, s₁, t₁, hc₁, hs₁, ht₁, rfl, hj₁, hT₁, hjt₁, hQ, hset₁⟩,
    (selectedJustificationQuorum_iff _ _ _ _ _ _).2
      ⟨pre₂, X₂, suf₂, s₂, t₂, hc₂, hs₂, ht₂, rfl, hj₂, hT₂, hjt₂, hQ', hset₂⟩,
    fun v hv => ?_⟩
  obtain ⟨a, ha, rfl, hah, haT, hat⟩ := hv₁ v (Finset.mem_inter.1 hv).1
  obtain ⟨b, hb, hbv, hbh, hbT, hbt⟩ := hv₂ a.val (Finset.mem_inter.1 hv).2
  exact ⟨a, (C₁.held_chain hg₁ hB).2 a ha, b, (C₂.held_chain hg₂ hB').2 b hb, rfl,
    hbv.symm, Or.inr (Or.inr ⟨by rw [hah, hbh], hat, hbt,
      by rw [haT, hbT]; exact hne⟩)⟩

end Consensus.ProtocolBlocks
end
