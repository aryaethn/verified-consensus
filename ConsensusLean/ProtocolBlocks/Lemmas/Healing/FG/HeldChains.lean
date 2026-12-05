module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable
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
    ∀ v ∈ Q, ∃ a ∈ gp.chainAtts (c.map E.block),
      a.val = v ∧ a.h = j ∧ a.T = T ∧ a.timeout = false

theorem justificationQuorum_iff {ι : Type} {gp : FG.FGParams} {K : QuorumFamily ι gp.n}
    (E : FGExecution gp K) (c : List E.Block) (j T : Nat) :
    JustificationQuorum E c j T ↔
      ∃ pre B suf s t Q, c = pre ++ B :: suf ∧ E.replay pre = some s ∧ E.step s B = some t ∧
        (E.view s).h = j ∧ (E.view s).Th = T ∧ (E.view t).hj = j ∧
        (K.model (E.index s)).Q Q ∧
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
    rintro j T ⟨pre, B, suf, s, t, Q, he, hs, ht, hh, hT, hj, hQ, hv⟩
    exact ⟨pre, B, suf ++ [b], s, t, Q, by simp [he], hs, ht, hh, hT, hj, hQ,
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
      (FG.QuorumStep.justifies_iff _ _).mp hj |>.1, ht₀⟩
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
  obtain ⟨pre, B, suf, s, t, Q, -, -, -, -, -, -, hQ, hv⟩ := hn.2 h1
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
  obtain ⟨pre₁, B₁, suf₁, s₁, t₁, Q₁, he₁, hr₁, hs₁, hh₁, -, hj₁, hQ₁, hv₁⟩ := h₁
  obtain ⟨pre₂, B₂, suf₂, s₂, t₂, Q₂, he₂, hr₂, hs₂, hh₂, -, hj₂, hQ₂, hv₂⟩ := h₂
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

/-- **The chain of a held block.** A block `B` of a reachable store has a chain from genesis
whose state is `B`'s, every block of which (and genesis) is at or below `B` in the store, and
whose attestations are on blocks at or below `B`. -/
theorem held_chain {st : Store P ACP} (hR : st.Reachable acp₀) {B : NodeBlock P ACP}
    (hB : B ∈ st.tree) :
    ∃ c : List (NodeBlock P ACP), P.fg.chainState (c.map Block.fgView) = some (st.σ B.root) ∧
      (∀ X ∈ P.genesisBlock acp₀ :: c, X ∈ st.tree ∧ st.Anc X B) ∧
      ∀ a ∈ P.fg.chainAtts (c.map Block.fgView), ∃ Y ∈ st.tree, st.Anc Y B ∧ a ∈ Y.fgPayload := by
  obtain ⟨c, hc, hl, hlast, hσ⟩ := chain_state_of_chain P ACP acp₀ _ hR B hB
  obtain ⟨-, -, hg, -⟩ := accepted_tree P ACP acp₀ _ hR
  have hanc := anc_of_linked c _ hg hc hl B (by
    rcases hlast with ⟨rfl, rfl⟩ | h
    · rfl
    · simp [List.getLast?_cons, h])
  refine ⟨c, hσ, fun X hX => ⟨?_, hanc X hX⟩, fun a ha => ?_⟩
  · rcases List.mem_cons.1 hX with rfl | h
    exacts [hg, hc _ h]
  · obtain ⟨_, hX, haX⟩ := List.mem_flatMap.1 ha
    obtain ⟨X, hXc, rfl⟩ := List.mem_map.1 hX
    exact ⟨X, hc X hXc, hanc X (List.mem_cons_of_mem _ hXc), haX⟩

/-- **Two justifications at one height cross.** Held blocks of two reachable stores with the
same `h_j` and different `J` give at least `2q − n` validators, each with an E2 pair among the
attestations on blocks at or below the two held blocks. -/
theorem justified_crossing {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {B B' : NodeBlock P ACP} (hB : B ∈ st₁.tree) (hB' : B' ∈ st₂.tree)
    (he : (st₁.σ B.root).hj = (st₂.σ B'.root).hj) (hne : (st₁.σ B.root).J ≠ (st₂.σ B'.root).J) :
    ∃ W : Finset (Fin P.n), 2 * P.fg.q - P.n ≤ W.card ∧ ∀ v ∈ W,
      ∃ a, (∃ Y ∈ st₁.tree, st₁.Anc Y B ∧ a ∈ Y.fgPayload) ∧
        ∃ b, (∃ Y ∈ st₂.tree, st₂.Anc Y B' ∧ b ∈ Y.fgPayload) ∧ a.val = v ∧ FG.slashable a b := by
  obtain ⟨c₁, h₁, -, ha₁⟩ := held_chain hR₁ hB
  obtain ⟨c₂, h₂, -, ha₂⟩ := held_chain hR₂ hB'
  have h0 : 1 ≤ (st₁.σ B.root).hj := by
    by_contra h0
    exact hne ((FG.chain_invariants P.fg _ _ h₁).2.2.2.1 (by omega) |>.trans
      ((FG.chain_invariants P.fg _ _ h₂).2.2.2.1 (by omega)).symm)
  obtain ⟨Q₁, hQ₁, hv₁⟩ := (justification_quorum P.fg h₁).2 h0
  obtain ⟨Q₂, hQ₂, hv₂⟩ := (justification_quorum P.fg h₂).2 (he ▸ h0)
  refine ⟨Q₁ ∩ Q₂, (FG.quorum_intersection P.fg Q₁ Q₂ hQ₁ hQ₂).1, fun v hv => ?_⟩
  obtain ⟨a, ha, rfl, hah, haT, hat⟩ := hv₁ v (Finset.mem_inter.1 hv).1
  obtain ⟨b, hb, hvb, hbh, hbT, hbt⟩ := hv₂ a.val (Finset.mem_inter.1 hv).2
  exact ⟨a, ha₁ a ha, b, ha₂ b hb, rfl,
    ⟨hvb.symm, Or.inr (Or.inr ⟨by rw [hah, hbh, he], hat, hbt, by rw [haT, hbT]; exact hne⟩)⟩⟩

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
  obtain ⟨c₁, hσ₁, -, ha₁⟩ := held_chain hR₁ hX
  obtain ⟨c₂, hσ₂, hc₂, ha₂⟩ := held_chain hR₂ hW
  have hnot : (st₁.σ X.root).F ∉ P.fg.roots (c₂.map Block.fgView) := by
    intro hmem
    rw [← hFr] at hmem
    obtain ⟨Y, hY, hYF⟩ : ∃ Y ∈ P.genesisBlock acp₀ :: c₂, Y.root = F.root := by
      simpa [FG.FGParams.roots, Block.fgView, Goldilocks.Params.fg,
        Goldilocks.Params.genesisBlock, eq_comm] using hmem
    exact hoff Y (hc₂ Y hY).1 (hc₂ Y hY).2 hYF
  have hF1 : 1 ≤ (st₁.σ X.root).hF := by
    by_contra h0
    apply hnot
    rw [(FG.chain_invariants P.fg _ _ hσ₁).2.2.2.2.1 (by omega)]
    exact List.mem_cons_self
  obtain ⟨S, hS, hSv⟩ := P.fg.finalization_meets_crossing hσ₁ hσ₂ hF1 hlt hnot
  refine ⟨S, hS, fun v hv => ?_⟩
  obtain ⟨a, ha, b, hb, hav, hab⟩ := hSv v hv
  exact ⟨a, ha₁ a ha, b, ha₂ b hb, hav, hab⟩

end

end Consensus.ProtocolBlocks

end
