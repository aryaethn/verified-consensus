module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Crossing
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/Retention/Finality.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- Along one block, the finalized pair and the pending pairs of the new state are old ones
(pending, or the old finalized pair) or the old height's entry pair. -/
private theorem step_pairs {n : Nat} (test : Finset (Fin n) → Prop) [DecidablePred test]
    (δt : Nat) {σ σ' : FG.ChainState n} {B : FG.FGBlock n}
    (h : σ' = FG.QuorumStep.heightEvents test δt
      { B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot } with L := B.root })
    (Q : Nat × Nat → Prop)
    (hp : ∀ p ∈ σ.pending, Q p) (hF : Q (σ.hF, σ.F)) (hE : Q (σ.h, σ.Th)) :
    (∀ p ∈ σ'.pending, Q p) ∧ Q (σ'.hF, σ'.F) := by
  rw [h]
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he]
  dsimp only
  obtain ⟨F, hF', σ₁, rfl, hFc, hcase⟩ := FG.QuorumStep.heightEvents_cases test δt
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  have hpend : ∀ r ∈ σ.pending.filter (fun p => hF' < p.1), Q r :=
    fun r hr => hp r (List.mem_of_mem_filter hr)
  have hF₁ : Q (hF', F) := by
    rcases hFc with ⟨rfl, rfl⟩ | ⟨hm, -⟩
    · exact hF
    · exact hp _ hm
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · refine ⟨fun r hr => ?_, hF₁⟩
    simp only [FG.ChainState.advance] at hr
    rcases List.mem_append.1 (List.mem_of_mem_drop hr) with hr | hr
    · exact hpend r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact hE
  · exact ⟨hpend, hF₁⟩
  · exact ⟨hpend, hF₁⟩

/-- Finalized pairs retain actual held self-entry witnesses for a coherent concrete
parent-step trajectory. No stock transition or quorum-size assumption is needed. -/
theorem FGStoreExecution.fin_pair_self_entry {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hgen : st.σ P.genesisRoot = FG.ChainState.init P.fg)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hentry : ∀ Y ∈ st.tree, ∃ A ∈ st.tree,
      A.root = (st.σ Y.root).Th ∧ st.Anc A Y ∧
      (st.σ A.root).h = (st.σ Y.root).h ∧ (st.σ A.root).Th = A.root)
    {X : NodeBlock P ACP} (hX : st.Anc (P.genesisBlock acp₀) X) :
    ((st.σ X.root).F = P.genesisRoot ∧ (st.σ X.root).hF = 0) ∨ ∃ W ∈ st.tree,
      W.root = (st.σ X.root).F ∧ (st.σ W.root).h = (st.σ X.root).hF ∧
      (st.σ W.root).Th = W.root := by
  let Q : Nat × Nat → Prop := fun p =>
    (p.2 = P.genesisRoot ∧ p.1 = 0) ∨ ∃ W ∈ st.tree,
      W.root = p.2 ∧ (st.σ W.root).h = p.1 ∧ (st.σ W.root).Th = W.root
  suffices key : (∀ p ∈ (st.σ X.root).pending, Q p) ∧ Q ((st.σ X.root).hF, (st.σ X.root).F) from
    key.2
  classical
  induction hX with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hgen]
    exact ⟨fun p hp => by simp [FG.ChainState.init] at hp, Or.inl ⟨rfl, rfl⟩⟩
  | tail _ hYW ih =>
    have ht := (E.step_sound _ _ _ (hstep _ _ hYW.1 hYW.2.1 hYW.2.2)).2.2
    rw [C.view_stateAt, C.view_stateAt, C.block_view] at ht
    obtain ⟨A, hA, hAr, _, hAh, hAT⟩ := hentry _ hYW.1
    exact @step_pairs P.n _ (Classical.decPred _) _ _ _ _ ht Q ih.1 ih.2
      (Or.inr ⟨A, hA, hAr, hAh, hAT⟩)

/-- The stock finalized pair is the initial pair or has a held self-entry witness. -/
theorem fin_pair_self_entry (hr : st.Reachable acp₀) {X : NodeBlock P ACP}
    (hX : X ∈ st.tree) :
    ((st.σ X.root).F = P.genesisRoot ∧ (st.σ X.root).hF = 0) ∨ ∃ W ∈ st.tree,
      W.root = (st.σ X.root).F ∧ (st.σ W.root).h = (st.σ X.root).hF ∧
      (st.σ W.root).Th = W.root := by
  let C := FGStoreExecution.stock hr
  have hs : ∀ r, C.stateAt r = st.σ r := C.view_stateAt
  have hb : ∀ B, C.embed B = B.fgView := C.block_view
  refine C.fin_pair_self_entry (σ_genesis hr) ?_ ?_
    ((Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.2.2 X hX)
  · intro Y Z hY hZ hp
    rw [hs, hs, hb]
    obtain ⟨Y', hY', hYr, ht⟩ := hr.step_σ hZ hp
    have he : Y' = Y := Option.some.inj
      ((hY' : st.blocks Y'.root = some Y').symm.trans
        (hYr ▸ (hY : st.blocks Y.root = some Y)))
    subst Y'
    exact ht
  · intro Y hY
    obtain ⟨⟨A, hA, hAr, hAY, hAh, hAT⟩, _⟩ :=
      Goldilocks.Store.entry_state_of_source P ACP acp₀ _ hr _ hY
    exact ⟨A, hA, hAr, hAY, hAh, hAT.trans hAr.symm⟩

end

/-- Replay finality lies below a retained justification for a concrete quorum execution.
Only the selected finality/crossing comparisons require budget evidence; equal-height
entries are compared geometrically on the receiving store's actual trajectory. -/
theorem FGStoreExecution.replay_finalized_below_justification {P : Goldilocks.Params}
    {ACP : Type} {acp₀ : ACP} {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} {st₁ st₂ : Store P ACP}
    (C₁ : FGStoreExecution E acp₀ st₁) (C₂ : FGStoreExecution E acp₀ st₂)
    {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U)
    (hgen₁ : st₁.σ P.genesisRoot = FG.ChainState.init P.fg)
    (hstep₁ : ∀ A B, A ∈ st₁.tree → B ∈ st₁.tree → B.parent = some A.root →
      E.step (C₁.stateAt A.root) (C₁.embed B) = some (C₁.stateAt B.root))
    (hentry₁ : ∀ Y ∈ st₁.tree, ∃ A ∈ st₁.tree,
      A.root = (st₁.σ Y.root).Th ∧ st₁.Anc A Y ∧
      (st₁.σ A.root).h = (st₁.σ Y.root).h ∧ (st₁.σ A.root).Th = A.root)
    (hstep₂ : ∀ A B, A ∈ st₂.tree → B ∈ st₂.tree → B.parent = some A.root →
      E.step (C₂.stateAt A.root) (C₂.embed B) = some (C₂.stateAt B.root))
    (hgen₂ : ∀ Y ∈ st₂.tree, st₂.Anc (P.genesisBlock acp₀) Y)
    (hσ : ∀ A ∈ st₁.tree, A ∈ st₂.tree → st₁.σ A.root = st₂.σ A.root)
    {B X Y J : NodeBlock P ACP}
    (hB : st₁.Anc (P.genesisBlock acp₀) B) (hX : X ∈ st₁.tree)
    (hXr : X.root = (st₁.σ B.root).F)
    (hY : Y ∈ st₂.tree) (hJ : J ∈ st₂.tree)
    (hJY : st₂.Anc J Y) (hJT : (st₂.σ J.root).Th = J.root)
    (hJh : (st₂.σ Y.root).hj ≤ (st₂.σ J.root).h)
    (hcover : ∀ W ∈ st₂.tree, (st₁.σ B.root).hF < (st₂.σ W.root).h → st₂.Anc X W)
    (hh : (st₁.σ B.root).hF ≤ (st₂.σ Y.root).hj) : Anc U X J := by
  rcases C₁.fin_pair_self_entry hgen₁ hstep₁ hentry₁ hB with ⟨hg, _⟩ |
      ⟨X', hX', hX'r, hXh, hXT⟩
  · have he : X = P.genesisBlock acp₀ := hU.1 (hsub₁ hX)
      (hsub₂ (by
        by_cases he : P.genesisBlock acp₀ = J
        · exact he ▸ hJ
        · exact (Anc.mem (hgen₂ J hJ) he).1)) (hXr.trans hg)
    rw [he]
    exact (hgen₂ J hJ).mono hsub₂
  have he : X' = X := hU.1 (hsub₁ hX') (hsub₁ hX) (hX'r.trans hXr.symm)
  subst X'
  have hI := E.invariant (C₂.replay Y hY)
  rw [C₂.view_stateAt] at hI
  have hXY := hcover Y hY (hh.trans_lt hI.hj_lt_h)
  have hXt : X ∈ st₂.tree := by
    by_cases he : X = Y
    · exact he ▸ hY
    · exact (Anc.mem hXY he).1
  by_cases hlt : (st₁.σ B.root).hF < (st₂.σ J.root).h
  · exact (hcover J hJ hlt).mono hsub₂
  · have he : X = J := C₂.self_entries_eq (hU.mono hsub₂) hstep₂ hXt hJ hXY hJY
      (by rw [← hσ X hX hXt, hXh]; omega)
      (by rw [← hσ X hX hXt]; exact hXT) hJT
    rw [he]
    exact .refl

/-- A retained justification at least as high as a replay-finalized target covers that
target. At equal height the retained carrier supplies the common descendant and self-entries. -/
theorem replay_finalized_below_justification {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (hr : FGLocalRun acp₀ H U tr) (hH : Hᶜ.ncard < 2 * P.fg.q - P.n)
    {x y : Fin P.n} (hx : x ∈ H) (hy : y ∈ H) {i j : Nat} {B X Y J : NodeBlock P ACP}
    (hB : B ∈ (tr.store x i).tree) (hX : X ∈ (tr.store x i).tree)
    (hXr : X.root = ((tr.store x i).σ B.root).F)
    (hY : Y ∈ (tr.store y j).tree) (hJ : J ∈ (tr.store y j).tree)
    (hJr : J.root = ((tr.store y j).σ Y.root).J)
    (hh : ((tr.store x i).σ B.root).hF ≤ ((tr.store y j).σ Y.root).hj) :
    Anc U X J := by
  have hrx := Goldilocks.Store.store_reachable hr hx i
  have hry := Goldilocks.Store.store_reachable hr hy j
  have subx := hr.tree_subset x hx i
  have suby := hr.tree_subset y hy j
  obtain ⟨J', hJ', hJ'r, hJY, hcase⟩ := J_entry_of_reachable hry hY
  have he : J' = J := hr.coherent.1 (suby hJ') (suby hJ) (hJ'r.trans hJr.symm)
  subst J'
  have hJT : ((tr.store y j).σ J.root).Th = J.root := by
    rcases hcase with rfl | hcase
    · rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, σ_genesis hry]
      rfl
    · exact hcase.2
  have steps : ∀ {st : Store P ACP} (hs : st.Reachable acp₀), ∀ A B,
      A ∈ st.tree → B ∈ st.tree → B.parent = some A.root →
      (FGExecution.stock P.fg).step ((FGStoreExecution.stock hs).stateAt A.root)
        ((FGStoreExecution.stock hs).embed B) =
          some ((FGStoreExecution.stock hs).stateAt B.root) := by
    intro st hs A B hA hB hp
    have hv : ∀ r, (FGStoreExecution.stock hs).stateAt r = st.σ r :=
      (FGStoreExecution.stock hs).view_stateAt
    have hb : ∀ B, (FGStoreExecution.stock hs).embed B = B.fgView :=
      (FGStoreExecution.stock hs).block_view
    rw [hv, hv, hb]
    change P.fg.stateTransition (st.σ A.root) B.fgView = some (st.σ B.root)
    obtain ⟨A', hA', hAr, ht⟩ := hs.step_σ hB hp
    have he : A' = A := (Goldilocks.Store.accepted_tree P ACP acp₀ st hs).2.1.1
      hA' hA hAr
    exact he ▸ ht
  refine (FGStoreExecution.stock hrx).replay_finalized_below_justification
    (FGStoreExecution.stock hry) hr.coherent subx suby (σ_genesis hrx) (steps hrx) ?_
    (steps hry) (Goldilocks.Store.accepted_tree P ACP acp₀ _ hry).2.2.2
    (fun A hA hA' => Goldilocks.Store.σ_eq_of_held hr hx hy hA hA')
    ((Goldilocks.Store.accepted_tree P ACP acp₀ _ hrx).2.2.2 B hB)
    hX hXr hY hJ hJY hJT (J_height_le hry hY hJ hJr) ?_ hh
  · intro Y hY
    obtain ⟨⟨A, hA, hAr, hAY, hAh, hAT⟩, _⟩ :=
      Goldilocks.Store.entry_state_of_source P ACP acp₀ _ hrx Y hY
    exact ⟨A, hA, hAr, hAY, hAh, hAT.trans hAr.symm⟩
  · intro W hW hlt
    exact Goldilocks.Store.anc_of_U hr hy
      (finalized_anc_of_lt_fg hr hH hx hy hB hX hXr hW hlt) hW

/-- Cache acceptance uses the actual inserted post-state, independently of its quorum law.
The two replay premises are supplied by selected-certificate safety and replay geometry. -/
theorem accepted_replay_finalized_cachedWith {P : Goldilocks.Params} {ACP : Type}
    {pre post : Store P ACP} {B X : NodeBlock P ACP} {σ : FG.ChainState P.n}
    (hp : post = (Goldilocks.Store.updateFinality
      { pre with blocks := Function.update pre.blocks B.root (some B),
                 σ := Function.update pre.σ B.root σ } σ).addAtts B.fgPayload)
    (hX : X ∈ post.tree) (hXr : X.root = (post.σ B.root).F)
    (hFX : post.Anc pre.F X) (hmono : post.Anc pre.F post.F)
    (hXB : post.Anc X B) (hfin : (post.σ B.root).hF ≤ (post.σ B.root).hj)
    (hlimits : (post.σ B.root).hj < (post.σ B.root).h)
    (hJ : ∃ J ∈ post.tree, J.root = (post.σ B.root).J ∧ post.Anc X J)
    (hcacheJ : pre.J ∈ post.tree ∧ ∃ Y ∈ post.tree,
      (post.σ Y.root).J = pre.J.root ∧ (post.σ Y.root).hj = pre.hj)
    (hmax : ∃ M ∈ post.tree, (post.σ M.root).h = pre.hmax)
    (hbelowJ : ∀ Y ∈ post.tree, ∀ J ∈ post.tree, J.root = (post.σ Y.root).J →
      (post.σ B.root).hF ≤ (post.σ Y.root).hj → post.Anc X J)
    (hcover : ∀ W ∈ post.tree, (post.σ B.root).hF < (post.σ W.root).h → post.Anc X W) :
    post.Anc X post.F := by
  classical
  let ins : Store P ACP :=
    { pre with blocks := Function.update pre.blocks B.root (some B),
               σ := Function.update pre.σ B.root σ }
  obtain ⟨atts, hatts⟩ := Goldilocks.Store.addAtts_eq (ins.updateFinality σ) B.fgPayload
  have heq : post = { ins.updateFinality σ with atts := atts } := hp.trans hatts
  have hb : post.blocks = ins.blocks := by
    rw [heq]; exact (Goldilocks.Store.updateFinality_spec ins σ).1
  have hs : post.σ = ins.σ := by
    rw [heq]; exact (Goldilocks.Store.updateFinality_spec ins σ).2.1
  have ht : post.tree = ins.tree := Goldilocks.Store.tree_congr hb
  have hB : B ∈ post.tree := by
    change post.blocks B.root = some B
    rw [hb]; simp [ins]
  by_cases he : pre.F = X
  · exact he ▸ hmono
  have hXF : ins.blocks (ins.σ B.root).F = some X := by
    rw [← hs, ← hb, ← hXr]; exact hX
  obtain ⟨J, hJ, hJr, hXJ⟩ := hJ
  have hafter : (Goldilocks.Store.afterJustification P ACP ins (ins.σ B.root)).Anc X
      (Goldilocks.Store.afterJustification P ACP ins (ins.σ B.root)).J := by
    have hlookup : ins.blocks (ins.σ B.root).J = some J := by
      rw [← hs, ← hb, ← hJr]; exact hJ
    have hFJ : ins.Anc ins.F J := by
      change Anc ins.tree pre.F J
      rw [← ht]; exact hFX.trans hXJ
    unfold Goldilocks.Store.afterJustification
    simp only [hlookup]
    split_ifs with htake
    · change Anc ins.tree X J
      rw [← ht]; exact hXJ
    · have hn : ¬ Goldilocks.Store.LexLt (pre.hj, pre.J.root) ((post.σ B.root).hj,
          (post.σ B.root).J) := by
        intro hn
        exact htake ⟨hFJ, by simpa only [hs] using hn⟩
      have hh : (post.σ B.root).hj ≤ pre.hj := by
        by_contra h
        exact hn (Or.inl (by omega))
      obtain ⟨hJpre, Y, hY, hYJ, hYh⟩ := hcacheJ
      change Anc ins.tree X pre.J
      rw [← ht]
      exact hbelowJ Y hY pre.J hJpre hYJ.symm (hfin.trans (hh.trans hYh.symm.le))
  have hv : ({ ins with hmax := max ins.hmax (ins.σ B.root).h } :
      Store P ACP).HasViableDescendant X := by
    obtain ⟨M, hM, hMh⟩ := hmax
    have hm : ∃ W ∈ post.tree, (post.σ W.root).h = max pre.hmax (post.σ B.root).h := by
      by_cases h : pre.hmax ≤ (post.σ B.root).h
      · exact ⟨B, hB, (max_eq_right h).symm⟩
      · exact ⟨M, hM, by rw [hMh, max_eq_left (le_of_not_ge h)]⟩
    obtain ⟨W, hW, hWh⟩ := hm
    have hXW := hcover W hW
      ((hfin.trans_lt hlimits).trans_le (hWh ▸ le_max_right _ _))
    refine ⟨W, ht ▸ hW, ?_, Or.inl ?_⟩
    · change Anc ins.tree X W; rw [← ht]; exact hXW
    · change max ins.hmax (ins.σ B.root).h ≤ (ins.σ W.root).h
      rw [← hs]
      exact hWh.ge
  have hc := Goldilocks.Store.cache_acceptance P ACP ins B X
    (ht ▸ hB) (by rw [← hs]; exact hlimits) hXF
    (by change Anc ins.tree X B; rw [← ht]; exact hXB)
    (by change Anc ins.tree pre.F X; rw [← ht]; exact hFX) he hafter hv
  rw [show ins.σ B.root = σ by simp [ins]] at hc
  have hF : post.F = (ins.updateFinality σ).F := by rw [heq]
  have htree : (ins.updateFinality σ).tree = post.tree :=
    Goldilocks.Store.tree_congr ((Goldilocks.Store.updateFinality_spec ins σ).1.trans hb.symm)
  change Anc (ins.updateFinality σ).tree X (ins.updateFinality σ).F at hc
  rw [htree, ← hF] at hc
  exact hc

/-- Successful acceptance transfers replay finality into the actual cache when the old
cache is below the target. The inserted store is used only through its actual post-state. -/
theorem accepted_replay_finalized_cached {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (hr : FGLocalRun acp₀ H U tr) (hH : Hᶜ.ncard < 2 * P.fg.q - P.n)
    {y : Fin P.n} (hy : y ∈ H) {k : Nat} {B X : NodeBlock P ACP}
    (ha : tr.AcceptAt y k B) (hX : X ∈ (tr.store y (k + 1)).tree)
    (hXr : X.root = ((tr.store y (k + 1)).σ B.root).F)
    (hFX : Anc U (tr.store y k).F X) : Anc U X (tr.store y (k + 1)).F := by
  classical
  let pre := tr.store y k
  let post := tr.store y (k + 1)
  have hpre := Goldilocks.Store.store_reachable hr hy k
  have hpost := Goldilocks.Store.store_reachable hr hy (k + 1)
  have hab := Goldilocks.Store.accept_onBlock hr hy ha
  obtain ⟨pr, σ, _, _, _, _, _, hp⟩ := Goldilocks.Store.onBlock_eq_some hab
  let ins : Goldilocks.Store P ACP :=
    { pre with blocks := Function.update pre.blocks B.root (some B),
               σ := Function.update pre.σ B.root σ }
  have hp' : post = (ins.updateFinality σ).addAtts B.fgPayload := hp
  obtain ⟨atts, hatts⟩ := Goldilocks.Store.addAtts_eq (ins.updateFinality σ) B.fgPayload
  have heq : post = { ins.updateFinality σ with atts := atts } := hp'.trans hatts
  have hb : post.blocks = ins.blocks := by
    rw [heq]; exact (Goldilocks.Store.updateFinality_spec ins σ).1
  have hs : post.σ = ins.σ := by
    rw [heq]; exact (Goldilocks.Store.updateFinality_spec ins σ).2.1
  have ht : post.tree = ins.tree := Goldilocks.Store.tree_congr hb
  have hB : B ∈ post.tree := by
    change post.blocks B.root = some B
    rw [hb]; simp [ins]
  have hσ : post.σ B.root = σ := by rw [hs]; simp [ins]
  have sub := hr.tree_subset y hy (k + 1)
  have hFX' : post.Anc pre.F X := Goldilocks.Store.anc_of_U hr hy hFX hX
  have hXB : post.Anc X B := by
    obtain ⟨_, ⟨X', hX', hX'r, hX'B⟩, _⟩ :=
      Goldilocks.Store.entry_state_of_source P ACP acp₀ _ hpost B hB
    have h := hr.coherent.1 (sub hX') (sub hX) (hX'r.trans hXr.symm)
    exact h ▸ hX'B
  have hlimits := Goldilocks.Store.entry_input hpost B.root
  have hfin : (post.σ B.root).hF ≤ (post.σ B.root).hj := by
    obtain ⟨c, _, _, _, hc⟩ := Goldilocks.Store.chain_state_of_chain P ACP acp₀ _ hpost B hB
    exact (FG.chain_invariants P.fg _ _ hc).2.1
  obtain ⟨J, hJ, hJr, _⟩ :=
    (Goldilocks.Store.entry_state_of_source P ACP acp₀ _ hpost B hB).2.2
  have hXJ : post.Anc X J := Goldilocks.Store.anc_of_U hr hy
    (replay_finalized_below_justification hr hH hy hy hB hX hXr hB hJ hJr hfin) hJ
  refine (accepted_replay_finalized_cachedWith hp hX hXr hFX'
    ((Goldilocks.Store.finalized_monotone P ACP _).1 B _ hab) hXB hfin hlimits.2.1
    ⟨J, hJ, hJr, hXJ⟩ ?_ ?_ ?_ ?_).mono sub
  · obtain ⟨_, hJpre, _, ⟨Y, hY, hYJ, hYh⟩, _⟩ :=
      Goldilocks.Store.cache_invariants P ACP acp₀ _ hpre
    have hJpost := (Goldilocks.Store.held_mono hr hy (Nat.le_succ k) hJpre).1
    have hYpost := Goldilocks.Store.held_mono hr hy (Nat.le_succ k) hY
    exact ⟨hJpost, Y, hYpost.1, by rw [hYpost.2]; exact hYJ,
      by rw [hYpost.2]; exact hYh⟩
  · obtain ⟨_, _, _, _, _, ⟨M, hM, hMh⟩, _⟩ :=
      Goldilocks.Store.cache_invariants P ACP acp₀ _ hpre
    have hm := Goldilocks.Store.held_mono hr hy (Nat.le_succ k) hM
    exact ⟨M, hm.1, by rw [hm.2]; exact hMh⟩
  · intro Y hY J hJ hJr hh
    exact Goldilocks.Store.anc_of_U hr hy
      (replay_finalized_below_justification hr hH hy hy hB hX hXr hY hJ hJr hh) hJ
  · intro W hW hlt
    exact Goldilocks.Store.anc_of_U hr hy
      (finalized_anc_of_lt_fg hr hH hy hy hB hX hXr hW hlt) hW


/-- Target rows justify an actual transition. Rows already on the parent chain supply
only guarded target/finality credit; newly carried rows are counted by the actual payload. -/
theorem FGStoreExecution.justify_step {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n} {E : FGExecution P.fg K}
    (C : FGStoreExecution E acp₀ st) {X Pr : NodeBlock P ACP}
    (hPr : Pr ∈ st.tree)
    (ht : E.step (C.stateAt Pr.root) (C.embed X) = some (C.stateAt X.root))
    (S : Finset (Fin P.n)) (hS : (K.model (E.index (C.stateAt Pr.root))).Q S)
    (hrow : ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = (st.σ Pr.root).h ∧
      a.T = (st.σ Pr.root).Th ∧ a.timeout = false ∧
      ((st.σ Pr.root).previousHeightJustified →
        ((st.σ Pr.root).hj, (st.σ Pr.root).J) ∈ (st.σ Pr.root).pending →
        a.fin = some ((st.σ Pr.root).hj, (st.σ Pr.root).J)) ∧
      (a ∈ X.fgPayload ∨ st.OnChain Pr a))
    (hcredit : ∀ a, st.OnChain Pr a → a.h = (st.σ Pr.root).h →
      a.T = (st.σ Pr.root).Th →
      (a.timeout = false → a.val ∈ (st.σ Pr.root).target) ∧
      (∀ pr, a.fin = some pr → pr ∈ (st.σ Pr.root).pending →
        a.val ∈ (st.σ Pr.root).fin pr.1)) :
    (st.σ X.root).hj = (st.σ Pr.root).h ∧ (st.σ X.root).J = (st.σ Pr.root).Th ∧
      ((st.σ Pr.root).previousHeightJustified → (st.σ X.root).hF = (st.σ Pr.root).hj) := by
  classical
  have hv := C.view_stateAt
  have hb := C.block_view
  have htarget : (K.model (E.index (C.stateAt Pr.root))).Q
      (X.fgPayload.foldl FG.ChainState.processAtt { st.σ Pr.root with s := X.slot }).target := by
    apply (K.model (E.index (C.stateAt Pr.root))).mono (T := _) _ hS
    intro v hmem
    obtain ⟨a, rfl, hah, haT, hto, _, ha⟩ := hrow v hmem
    obtain ⟨_, bt, brow⟩ := Store.foldl_bits { st.σ Pr.root with s := X.slot } X.fgPayload
    rcases ha with ha | ha
    · exact (brow a ha hah haT).1 hto
    · exact bt ((hcredit a ha hah haT).1 hto)
  have hfin : (st.σ Pr.root).previousHeightJustified →
      ((st.σ Pr.root).hj, (st.σ Pr.root).J) ∈ (st.σ Pr.root).pending →
      (K.model (E.index (C.stateAt Pr.root))).Q
        ((X.fgPayload.foldl FG.ChainState.processAtt
          { st.σ Pr.root with s := X.slot }).fin (st.σ Pr.root).hj) := by
    intro hprev hpend
    apply (K.model (E.index (C.stateAt Pr.root))).mono (T := _) _ hS
    intro v hmem
    obtain ⟨a, rfl, hah, haT, _, hfa, ha⟩ := hrow v hmem
    obtain ⟨bf, _, brow⟩ := Store.foldl_bits { st.σ Pr.root with s := X.slot } X.fgPayload
    rcases ha with ha | ha
    · exact (brow a ha hah haT).2 _ (hfa hprev hpend) hpend
    · exact bf _ ((hcredit a ha hah haT).2 _ (hfa hprev hpend) hpend)
  have h := E.justify_of_target (C.replay Pr hPr) ht
    (by simpa only [hv, hb, Block.fgView, Params.fg] using htarget)
    (by simpa only [hv, hb, Block.fgView, Params.fg] using hfin)
  simpa only [hv, Params.fg] using h

/-- Progress rows cross on an actual mature transition. Parent credit is required only
for on-chain rows at the parent's current height and target, with no timeout restriction. -/
theorem FGStoreExecution.cross_step {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n} {E : FGExecution P.fg K}
    (C : FGStoreExecution E acp₀ st) {X Pr : NodeBlock P ACP}
    (ht : E.step (C.stateAt Pr.root) (C.embed X) = some (C.stateAt X.root))
    (S : Finset (Fin P.n)) (hS : (K.model (E.index (C.stateAt Pr.root))).Q S)
    (hrow : ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = (st.σ Pr.root).h ∧
      a.T = (st.σ Pr.root).Th ∧ (a ∈ X.fgPayload ∨ st.OnChain Pr a))
    (hcredit : ∀ a, st.OnChain Pr a → a.h = (st.σ Pr.root).h →
      a.T = (st.σ Pr.root).Th → a.val ∈ (st.σ Pr.root).prog)
    (hage : (st.σ Pr.root).ThSlot + P.fg.δt ≤ X.slot) :
    (st.σ X.root).h = (st.σ Pr.root).h + 1 ∧ (st.σ X.root).Th = X.root := by
  have hq : (K.model (E.index (C.stateAt Pr.root))).Q
      (X.fgPayload.foldl FG.ChainState.processAtt { st.σ Pr.root with s := X.slot }).prog := by
    apply (K.model (E.index (C.stateAt Pr.root))).mono (T := _) _ hS
    intro v hv
    obtain ⟨a, rfl, hh, hT, ha | ha⟩ := hrow v hv
    · exact Store.mem_foldl_prog_of (Or.inr ⟨a, ha, rfl, hh, hT⟩)
    · exact Store.mem_foldl_prog_of (Or.inl (hcredit a ha hh hT))
  have hh := E.cross_of_progress ht
    (by simpa only [C.view_stateAt, C.block_view, Block.fgView, Params.fg] using hq)
    (by simpa only [C.view_stateAt, C.block_view, Block.fgView, Params.fg] using hage)
  have hshape := E.step_ThSlot ht
  simp only [C.view_stateAt, C.block_view, Block.fgView, Params.fg] at hh hshape
  rcases hshape with ⟨he, _, _⟩ | ⟨_, _, hT⟩
  · omega
  · exact ⟨hh, hT⟩

end Consensus.ProtocolBlocks

end
