module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Results
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreExecution

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `FGStore/HeldChains.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Consensus.Goldilocks.Store

/-- A target bit after counting is old or set by a counted non-timeout attestation on the
entry. -/
theorem mem_foldl_target {n : Nat} {σ : FG.ChainState n} {atts : List (FG.Att n)}
    {v : Fin n} (h : v ∈ (atts.foldl FG.ChainState.processAtt σ).target) :
    v ∈ σ.target ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false := by
  induction atts generalizing σ with
  | nil => exact Or.inl h
  | cons a as ih =>
    obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq σ [a]
    have hh : (σ.processAtt a).h = σ.h := by simpa using congrArg FG.ChainState.h he
    have hT : (σ.processAtt a).Th = σ.Th := by simpa using congrArg FG.ChainState.Th he
    rcases ih h with h | ⟨b, hb, hb'⟩
    · have : v ∈ σ.target ∨ (a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false) := by
        clear ih he hh hT
        unfold FG.ChainState.processAtt at h
        dsimp only at h
        repeat' split at h
        all_goals aesop
      exact this.imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [hh, hT] at hb'
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- A justification quorum, retaining the actual accepted step that tested it. -/
def JustificationQuorum {ι : Type} {gp : FG.FGParams} {K : QuorumFamily ι gp.n}
    (E : FGExecution gp K) (c : List E.Block) (j T : Nat) : Prop :=
  ∃ pre B suf s t Q, c = pre ++ B :: suf ∧ E.replay pre = some s ∧ E.step s B = some t ∧
    (E.view s).h = j ∧ (E.view s).Th = T ∧ (E.view t).hj = j ∧
    (K.model (E.index s)).Q Q ∧
    Q = ((E.block B).atts.foldl FG.ChainState.processAtt
      { E.view s with s := (E.block B).slot }).target ∧
    ∀ v ∈ Q, ∃ a ∈ gp.chainAtts (c.map E.block),
      a.val = v ∧ a.h = j ∧ a.T = T ∧ a.timeout = false

theorem justificationQuorum_iff {ι : Type} {gp : FG.FGParams} {K : QuorumFamily ι gp.n}
    (E : FGExecution gp K) (c : List E.Block) (j T : Nat) :
    JustificationQuorum E c j T ↔
      ∃ pre B suf s t Q, c = pre ++ B :: suf ∧ E.replay pre = some s ∧ E.step s B = some t ∧
        (E.view s).h = j ∧ (E.view s).Th = T ∧ (E.view t).hj = j ∧
        (K.model (E.index s)).Q Q ∧
        Q = ((E.block B).atts.foldl FG.ChainState.processAtt
          { E.view s with s := (E.block B).slot }).target ∧
        ∀ v ∈ Q, ∃ a ∈ gp.chainAtts (c.map E.block),
          a.val = v ∧ a.h = j ∧ a.T = T ∧ a.timeout = false := by rfl

/-- Every positive justification on a concrete replay has its actual quorum certificate. -/
theorem replay_justification_quorum {ι : Type} {gp : FG.FGParams}
    {K : QuorumFamily ι gp.n} (E : FGExecution gp K) {c : List E.Block}
    {s : E.State} (h : E.replay c = some s) :
    (∀ v ∈ (E.view s).target, ∃ a ∈ gp.chainAtts (c.map E.block),
      a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th ∧ a.timeout = false) ∧
    (1 ≤ (E.view s).hj → JustificationQuorum E c (E.view s).hj (E.view s).J) := by
  classical
  refine E.replay_induction (P := fun c s =>
    (∀ v ∈ (E.view s).target, ∃ a ∈ gp.chainAtts (c.map E.block),
      a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th ∧ a.timeout = false) ∧
    (1 ≤ (E.view s).hj → JustificationQuorum E c (E.view s).hj (E.view s).J)) ?_ ?_ h
  · rw [E.initial_view]
    exact ⟨by simp [FG.ChainState.init], by simp [FG.ChainState.init]⟩
  intro c s b s' hc ⟨ht, hq⟩ hB
  let σ := E.view s
  let B := E.block b
  have hatts : gp.chainAtts ((c ++ [b]).map E.block) =
      gp.chainAtts (c.map E.block) ++ B.atts := by
    simp [FG.FGParams.chainAtts, B]
  have liftA : ∀ {a}, a ∈ gp.chainAtts (c.map E.block) →
      a ∈ gp.chainAtts ((c ++ [b]).map E.block) := fun h => by
    rw [hatts]; exact List.mem_append_left _ h
  have liftB : ∀ {a}, a ∈ B.atts → a ∈ gp.chainAtts ((c ++ [b]).map E.block) := fun h => by
    rw [hatts]; exact List.mem_append_right _ h
  have liftQ : ∀ {j T}, JustificationQuorum E c j T →
      JustificationQuorum E (c ++ [b]) j T := by
    rintro j T ⟨pre, B, suf, s, t, Q, he, hs, ht, hh, hT, hj, hQ, hset, hv⟩
    exact ⟨pre, B, suf ++ [b], s, t, Q, by simp [he], hs, ht, hh, hT, hj, hQ, hset,
      fun v hv' => let ⟨a, ha, h1⟩ := hv v hv'; ⟨a, liftA ha, h1⟩⟩
  have hsound := (E.step_sound s b s' hB).2.2
  rw [hsound]
  have hT := fun v => @mem_foldl_target _ { σ with s := B.slot } B.atts v
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hT ⊢
  dsimp only at hT
  have ht₀ : ∀ v ∈ t, ∃ a ∈ gp.chainAtts ((c ++ [b]).map E.block),
      a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false := by
    intro v hv
    rcases hT v hv with hv | ⟨a, ha, h'⟩
    · obtain ⟨a, ha, h'⟩ := ht v hv
      exact ⟨a, liftA ha, h'⟩
    · exact ⟨a, liftB ha, h'⟩
  have hq₀ : 1 ≤ σ.hj → JustificationQuorum E (c ++ [b]) σ.hj σ.J :=
    fun h1 => liftQ (hq h1)
  obtain ⟨F, hF', σ₁, rfl, -, hcase⟩ := FG.QuorumStep.heightEvents_cases
    (K.model (E.index s)).Q gp.δt
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  rcases hcase with ⟨hj, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · refine ⟨by simp [FG.ChainState.advance], fun _ => ?_⟩
    refine ⟨c, b, [], s, s', t, by simp, hc, hB, rfl, rfl, ?_,
      (FG.QuorumStep.justifies_iff _ _).mp hj |>.1, by rw [he], ht₀⟩
    rw [hsound, he, he']
  · exact ⟨by simp [FG.ChainState.advance], hq₀⟩
  · exact ⟨ht₀, hq₀⟩

/-- The stock justification witness specializes the concrete quorum-family replay. -/
theorem justification_quorum (gp : FG.FGParams) {c : List (FG.FGBlock gp.n)}
    {σ : FG.ChainState gp.n} (h : gp.chainState c = some σ) :
    (∀ v ∈ σ.target, ∃ a ∈ gp.chainAtts c,
      a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false) ∧
    (1 ≤ σ.hj → ∃ Q : Finset (Fin gp.n), gp.q ≤ Q.card ∧ ∀ v ∈ Q, ∃ a ∈ gp.chainAtts c,
      a.val = v ∧ a.h = σ.hj ∧ a.T = σ.J ∧ a.timeout = false) := by
  have hr : (FGExecution.stock gp).replay c = some σ :=
    (FGExecution.stock_replay gp c).trans h
  have hn := replay_justification_quorum (FGExecution.stock gp) hr
  refine ⟨by simpa using hn.1, fun h1 => ?_⟩
  obtain ⟨pre, B, suf, s, t, Q, -, -, -, -, -, -, hQ, _, hv⟩ := hn.2 h1
  rw [QuorumFamily.stock_model] at hQ
  refine ⟨Q, (QuorumModel.stock_quorum gp Q).mp hQ, ?_⟩
  simpa using hv

/-- Different targets justified at one height have a slashable signer outside the fault
set when the actual certificate indices are compatible and both budgets hold. Equal
heights alone do not supply this compatibility. -/
theorem justification_quorums_cross {ι : Type} {gp : FG.FGParams}
    {K : QuorumFamily ι gp.n} (E : FGExecution gp K) {c₁ c₂ : List E.Block}
    {j T₁ T₂ : Nat} (h₁ : JustificationQuorum E c₁ j T₁)
    (h₂ : JustificationQuorum E c₂ j T₂) (hne : T₁ ≠ T₂) (F : Finset (Fin gp.n))
    (hbudget : ∀ c ∈ [c₁, c₂], ∀ pre B suf s t,
      c = pre ++ B :: suf → E.replay pre = some s → E.step s B = some t →
      (E.view s).h = j → (K.model (E.index s)).Ok F)
    (hcompat : ∀ pre₁ B₁ suf₁ s₁ t₁ pre₂ B₂ suf₂ s₂ t₂,
      c₁ = pre₁ ++ B₁ :: suf₁ → E.replay pre₁ = some s₁ → E.step s₁ B₁ = some t₁ →
      (E.view s₁).h = j → (E.view t₁).hj = j →
      c₂ = pre₂ ++ B₂ :: suf₂ → E.replay pre₂ = some s₂ → E.step s₂ B₂ = some t₂ →
      (E.view s₂).h = j → (E.view t₂).hj = j → K.Compat (E.index s₁) (E.index s₂)) :
    ∃ a ∈ gp.chainAtts (c₁.map E.block), ∃ b ∈ gp.chainAtts (c₂.map E.block),
      a.val ∉ F ∧ FG.slashable a b := by
  obtain ⟨pre₁, B₁, suf₁, s₁, t₁, Q₁, he₁, hr₁, hs₁, hh₁, -, hj₁, hQ₁, _, hv₁⟩ := h₁
  obtain ⟨pre₂, B₂, suf₂, s₂, t₂, Q₂, he₂, hr₂, hs₂, hh₂, -, hj₂, hQ₂, _, hv₂⟩ := h₂
  have hf₁ := hbudget c₁ (by simp) pre₁ B₁ suf₁ s₁ t₁ he₁ hr₁ hs₁ hh₁
  have hf₂ := hbudget c₂ (by simp) pre₂ B₂ suf₂ s₂ t₂ he₂ hr₂ hs₂ hh₂
  have hc := hcompat pre₁ B₁ suf₁ s₁ t₁ pre₂ B₂ suf₂ s₂ t₂
    he₁ hr₁ hs₁ hh₁ hj₁ he₂ hr₂ hs₂ hh₂ hj₂
  obtain ⟨v, hv, hvF⟩ := K.shareAcross _ _ F Q₁ Q₂ hc hf₁ hf₂ hQ₁ hQ₂
  obtain ⟨a, ha, hav, hah, haT, hat⟩ := hv₁ v (Finset.mem_inter.mp hv).1
  obtain ⟨b, hb, hbv, hbh, hbT, hbt⟩ := hv₂ v (Finset.mem_inter.mp hv).2
  refine ⟨a, ha, b, hb, hav ▸ hvF, hav.trans hbv.symm, Or.inr (Or.inr ?_)⟩
  exact ⟨hah.trans hbh.symm, hat, hbt, by rw [haT, hbT]; exact hne⟩

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- Actual outer linkage lifts replay roots and attestations to held ancestors,
independently of the quorum family used by the full execution. -/
theorem FGStoreExecution.held_chain {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} {st : Store P ACP} (C : FGStoreExecution E acp₀ st)
    (hg : P.genesisBlock acp₀ ∈ st.tree) {B : NodeBlock P ACP} (hB : B ∈ st.tree) :
    (∀ X ∈ P.genesisBlock acp₀ :: C.chains B.root, X ∈ st.tree ∧ st.Anc X B) ∧
      ∀ a ∈ P.fg.chainAtts (((C.chains B.root).map C.embed).map E.block),
        ∃ Y ∈ st.tree, st.Anc Y B ∧ a ∈ Y.fgPayload := by
  have hc := C.held B hB
  have hanc := anc_of_linked (C.chains B.root) _ hg hc (C.linked B hB) B (by
    rcases C.terminal B hB with ⟨he, rfl⟩ | he
    · simp [he]
    · simp [List.getLast?_cons, he])
  refine ⟨fun X hX => ⟨?_, hanc X hX⟩, fun a ha => ?_⟩
  · rcases List.mem_cons.1 hX with rfl | h
    exacts [hg, hc _ h]
  · change a ∈ ((((C.chains B.root).map C.embed).map E.block).flatMap FG.FGBlock.atts) at ha
    obtain ⟨_, hX, haX⟩ := List.mem_flatMap.1 ha
    obtain ⟨eb, heb, he⟩ := List.mem_map.1 hX
    rw [← he] at haX
    obtain ⟨X, hXc, heX⟩ := List.mem_map.1 heb
    rw [← heX] at haX
    rw [C.block_view] at haX
    exact ⟨X, hc X hXc, hanc X (List.mem_cons_of_mem _ hXc), haX⟩

/-- **The chain of a held block.** A block `B` of a reachable store has a chain from genesis
whose state is `B`'s, every block of which (and genesis) is at or below `B` in the store, and
whose attestations are on blocks at or below `B`. -/
theorem held_chain {st : Store P ACP} (hR : st.Reachable acp₀) {B : NodeBlock P ACP}
    (hB : B ∈ st.tree) :
    ∃ c : List (NodeBlock P ACP), P.fg.chainState (c.map Block.fgView) = some (st.σ B.root) ∧
      (∀ X ∈ P.genesisBlock acp₀ :: c, X ∈ st.tree ∧ st.Anc X B) ∧
      ∀ a ∈ P.fg.chainAtts (c.map Block.fgView), ∃ Y ∈ st.tree, st.Anc Y B ∧ a ∈ Y.fgPayload := by
  obtain ⟨-, -, hg, -⟩ := accepted_tree P ACP acp₀ _ hR
  let C := FGStoreExecution.stock hR
  have he : C.embed = Block.fgView := funext C.block_view
  have hs : C.stateAt B.root = st.σ B.root := C.view_stateAt B.root
  have hc := C.replay B hB
  rw [FGExecution.stock_replay, he, hs] at hc
  refine ⟨C.chains B.root, hc, ?_⟩
  have hl := C.held_chain hg hB
  have hb : (FGExecution.stock P.fg).block = id := rfl
  rw [hb, List.map_id, he] at hl
  exact hl

/-- Conflicting held justifications expose their accepted quorum indices and payloads.
Intersection and cross-configuration compatibility are left to the consumer. -/
theorem FGStoreExecution.justified_crossing {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} {st₁ st₂ : Store P ACP}
    (C₁ : FGStoreExecution E acp₀ st₁) (C₂ : FGStoreExecution E acp₀ st₂)
    (hg₁ : P.genesisBlock acp₀ ∈ st₁.tree) (hg₂ : P.genesisBlock acp₀ ∈ st₂.tree)
    {B B' : NodeBlock P ACP} (hB : B ∈ st₁.tree) (hB' : B' ∈ st₂.tree)
    (he : (st₁.σ B.root).hj = (st₂.σ B'.root).hj)
    (hne : (st₁.σ B.root).J ≠ (st₂.σ B'.root).J) :
    ∃ i j Q₁ Q₂,
      E.CountedQuorum ((C₁.chains B.root).map C₁.embed) i Q₁ ∧
      E.CountedQuorum ((C₂.chains B'.root).map C₂.embed) j Q₂ ∧
      ∀ v ∈ Q₁ ∩ Q₂,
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
  rw [hh₂] at hq₂
  obtain ⟨pre₁, X₁, suf₁, s₁, t₁, Q₁, hc₁, hs₁, ht₁, -, -, -, hQ₁, hset₁, hv₁⟩ := hq₁ h0
  obtain ⟨pre₂, X₂, suf₂, s₂, t₂, Q₂, hc₂, hs₂, ht₂, -, -, -, hQ₂, hset₂, hv₂⟩ :=
    hq₂ (he ▸ h0)
  refine ⟨E.index s₁, E.index s₂, Q₁, Q₂,
    (E.countedQuorum_iff _ _ _).2
      ⟨pre₁, X₁, suf₁, s₁, t₁, hc₁, hs₁, ht₁, rfl,
        (FG.QuorumStep.tested_iff _ _ _).2 (Or.inr (Or.inl ⟨hset₁, hQ₁⟩)), hQ₁⟩,
    (E.countedQuorum_iff _ _ _).2
      ⟨pre₂, X₂, suf₂, s₂, t₂, hc₂, hs₂, ht₂, rfl,
        (FG.QuorumStep.tested_iff _ _ _).2 (Or.inr (Or.inl ⟨hset₂, hQ₂⟩)), hQ₂⟩,
    fun v hv => ?_⟩
  obtain ⟨a, ha, rfl, hah, haT, hat⟩ := hv₁ v (Finset.mem_inter.1 hv).1
  obtain ⟨b, hb, hbv, hbh, hbT, hbt⟩ := hv₂ a.val (Finset.mem_inter.1 hv).2
  exact ⟨a, (C₁.held_chain hg₁ hB).2 a ha, b, (C₂.held_chain hg₂ hB').2 b hb, rfl,
    hbv.symm, Or.inr (Or.inr ⟨by rw [hah, hbh, he], hat, hbt,
      by rw [haT, hbT]; exact hne⟩)⟩

/-- An off-chain held finalization exposes the selected finality and crossing quorums,
with signed witnesses on actual ancestors of the two readers. -/
theorem FGStoreExecution.finalized_crossing {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} {st₁ st₂ : Store P ACP}
    (C₁ : FGStoreExecution E acp₀ st₁) (C₂ : FGStoreExecution E acp₀ st₂)
    (hg₁ : P.genesisBlock acp₀ ∈ st₁.tree) (hg₂ : P.genesisBlock acp₀ ∈ st₂.tree)
    {X F W : NodeBlock P ACP} (hX : X ∈ st₁.tree)
    (hFr : F.root = (st₁.σ X.root).F) (hW : W ∈ st₂.tree)
    (hlt : (st₁.σ X.root).hF < (st₂.σ W.root).h)
    (hoff : ∀ Y ∈ st₂.tree, st₂.Anc Y W → Y.root ≠ F.root) :
    ∃ i j Q₁ Q₂,
      E.CountedQuorum ((C₁.chains X.root).map C₁.embed) i Q₁ ∧
      E.CountedQuorum ((C₂.chains W.root).map C₂.embed) j Q₂ ∧
      ∀ v ∈ Q₁ ∩ Q₂,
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
  obtain ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, hv⟩ :=
    E.finalization_meets_crossing hr₁ hr₂ hpos hlt' (by simpa only [hh₁] using hnot)
  refine ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, fun v hv' => ?_⟩
  obtain ⟨a, ha, b, hb, hav, hab⟩ := hv v hv'
  exact ⟨a, (C₁.held_chain hg₁ hX).2 a ha, b, (C₂.held_chain hg₂ hW).2 b hb, hav, hab⟩

/-- **Two justifications at one height cross.** Held blocks of two reachable stores with the
same `h_j` and different `J` give at least `2q − n` validators, each with an E2 pair among the
attestations on blocks at or below the two held blocks. -/
theorem justified_crossing {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {B B' : NodeBlock P ACP} (hB : B ∈ st₁.tree) (hB' : B' ∈ st₂.tree)
    (he : (st₁.σ B.root).hj = (st₂.σ B'.root).hj) (hne : (st₁.σ B.root).J ≠ (st₂.σ B'.root).J) :
    ∃ W : Finset (Fin P.n), 2 * P.fg.q - P.n ≤ W.card ∧ ∀ v ∈ W,
      ∃ a, (∃ Y ∈ st₁.tree, st₁.Anc Y B ∧ a ∈ Y.fgPayload) ∧
        ∃ b, (∃ Y ∈ st₂.tree, st₂.Anc Y B' ∧ b ∈ Y.fgPayload) ∧ a.val = v ∧ FG.slashable a b := by
  obtain ⟨-, -, hg₁, -⟩ := accepted_tree P ACP acp₀ _ hR₁
  obtain ⟨-, -, hg₂, -⟩ := accepted_tree P ACP acp₀ _ hR₂
  obtain ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, hv⟩ :=
    (FGStoreExecution.stock hR₁).justified_crossing
      (FGStoreExecution.stock hR₂) hg₁ hg₂ hB hB' he hne
  obtain ⟨-, -, -, -, -, -, -, -, -, _, hq₁⟩ :=
    ((FGExecution.stock P.fg).countedQuorum_iff _ _ _).1 hQ₁
  obtain ⟨-, -, -, -, -, -, -, -, -, _, hq₂⟩ :=
    ((FGExecution.stock P.fg).countedQuorum_iff _ _ _).1 hQ₂
  rw [QuorumFamily.stock_model, QuorumModel.stock_quorum] at hq₁ hq₂
  exact ⟨Q₁ ∩ Q₂, (FG.quorum_intersection P.fg Q₁ Q₂ hq₁ hq₂).1, hv⟩

/-- **A finalization off a higher chain crosses it** (G1.2 at chain level). A block `F`
finalized by the state of a held `X` of one reachable store, whose root is not the root of any
block at or below a held `W` of another reachable store with a state height above the finalized
height, gives at least `2q − n` validators, each with a slashable pair among the attestations on
blocks at or below `X` and at or below `W`. -/
theorem finalized_crossing {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {X F W : NodeBlock P ACP} (hX : X ∈ st₁.tree)
    (hFr : F.root = (st₁.σ X.root).F) (hW : W ∈ st₂.tree)
    (hlt : (st₁.σ X.root).hF < (st₂.σ W.root).h)
    (hoff : ∀ Y ∈ st₂.tree, st₂.Anc Y W → Y.root ≠ F.root) :
    ∃ S : Finset (Fin P.n), 2 * P.fg.q - P.n ≤ S.card ∧ ∀ v ∈ S,
      ∃ a, (∃ Y ∈ st₁.tree, st₁.Anc Y X ∧ a ∈ Y.fgPayload) ∧
        ∃ b, (∃ Y ∈ st₂.tree, st₂.Anc Y W ∧ b ∈ Y.fgPayload) ∧ a.val = v ∧ FG.slashable a b := by
  obtain ⟨-, -, hg₁, -⟩ := accepted_tree P ACP acp₀ _ hR₁
  obtain ⟨-, -, hg₂, -⟩ := accepted_tree P ACP acp₀ _ hR₂
  obtain ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, hv⟩ :=
    (FGStoreExecution.stock hR₁).finalized_crossing
      (FGStoreExecution.stock hR₂) hg₁ hg₂ hX hFr hW hlt hoff
  obtain ⟨-, -, -, -, -, -, -, -, -, _, hq₁⟩ :=
    ((FGExecution.stock P.fg).countedQuorum_iff _ _ _).1 hQ₁
  obtain ⟨-, -, -, -, -, -, -, -, -, _, hq₂⟩ :=
    ((FGExecution.stock P.fg).countedQuorum_iff _ _ _).1 hQ₂
  rw [QuorumFamily.stock_model, QuorumModel.stock_quorum] at hq₁ hq₂
  exact ⟨Q₁ ∩ Q₂, (FG.quorum_intersection P.fg Q₁ Q₂ hq₁ hq₂).1, hv⟩

end

end Consensus.ProtocolBlocks

end
