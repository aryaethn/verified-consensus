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


/-- Replay safety and actual cache mutation compose without a stock local run. The
strict-height coverage input is the selected-certificate safety result; equal-height
justifications are discharged by actual replay entry geometry. -/
theorem accepted_finality_cachedWith {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {pre post : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ post)
    (hcoh : Coherent post.tree)
    (hgen : post.σ P.genesisRoot = FG.ChainState.init P.fg)
    (hstep : ∀ Y Z, Y ∈ post.tree → Z ∈ post.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hentry : ∀ Y ∈ post.tree, ∃ A ∈ post.tree,
      A.root = (post.σ Y.root).Th ∧ post.Anc A Y ∧
      (post.σ A.root).h = (post.σ Y.root).h ∧ (post.σ A.root).Th = A.root)
    (hgenanc : ∀ Y ∈ post.tree, post.Anc (P.genesisBlock acp₀) Y)
    (hjust : ∀ Y ∈ post.tree, ∃ J ∈ post.tree,
      J.root = (post.σ Y.root).J ∧ post.Anc J Y ∧
      (post.σ J.root).Th = J.root ∧ (post.σ Y.root).hj ≤ (post.σ J.root).h)
    {B X : NodeBlock P ACP} {σ : FG.ChainState P.n}
    (hp : post = (Goldilocks.Store.updateFinality
      { pre with blocks := Function.update pre.blocks B.root (some B),
                 σ := Function.update pre.σ B.root σ } σ).addAtts B.fgPayload)
    (hB : B ∈ post.tree) (hX : X ∈ post.tree) (hXr : X.root = (post.σ B.root).F)
    (hcompat : post.Anc X pre.F ∨ post.Anc pre.F X)
    (hmono : post.Anc pre.F post.F) (hXB : post.Anc X B)
    (hcacheJ : pre.J ∈ post.tree ∧ ∃ Y ∈ post.tree,
      (post.σ Y.root).J = pre.J.root ∧ (post.σ Y.root).hj = pre.hj)
    (hmax : ∃ M ∈ post.tree, (post.σ M.root).h = pre.hmax)
    (hcover : ∀ W ∈ post.tree, (post.σ B.root).hF < (post.σ W.root).h → post.Anc X W) :
    post.Anc X post.F := by
  rcases hcompat with hXF | hFX
  · exact hXF.trans hmono
  have hi := E.invariant (C.replay B hB)
  rw [C.view_stateAt] at hi
  have below : ∀ Y ∈ post.tree, ∀ J ∈ post.tree, J.root = (post.σ Y.root).J →
      (post.σ B.root).hF ≤ (post.σ Y.root).hj → post.Anc X J := by
    intro Y hY J hJ hJr hh
    obtain ⟨J', hJ', hJ'r, hJY, hJT, hJh⟩ := hjust Y hY
    have he : J' = J := hcoh.1 hJ' hJ (hJ'r.trans hJr.symm)
    subst J'
    exact C.replay_finalized_below_justification C hcoh (fun _ h => h) (fun _ h => h)
      hgen hstep hentry hstep hgenanc (fun _ _ _ => rfl)
      (hgenanc B hB) hX hXr hY hJ hJY hJT hJh hcover hh
  obtain ⟨J, hJ, hJr, _, _, _⟩ := hjust B hB
  exact accepted_replay_finalized_cachedWith hp hX hXr hFX hmono hXB
    hi.hF_le_hj hi.hj_lt_h ⟨J, hJ, hJr, below B hB J hJ hJr hi.hF_le_hj⟩
    hcacheJ hmax below hcover

private theorem actual_current {n : Nat} (test : Finset (Fin n) → Prop)
    [DecidablePred test] (gp : FG.FGParams) (σ τ : FG.ChainState n)
    (he : τ = FG.QuorumStep.heightEvents test gp.δt σ)
    (hhj : σ.hj < σ.h)
    (hpw : σ.pending.Pairwise (fun p r => p.1 < r.1))
    (hmem : ∀ p ∈ σ.pending, σ.hF < p.1 ∧ p.1 ≤ σ.hj)
    (hP : σ.previousHeightJustified →
      (σ.hj, σ.J) ∈ σ.pending ∨ σ.hF = σ.hj ∧ σ.F = σ.J)
    (hforce : σ.s < σ.ThSlot + gp.δt ∨ τ.hj = σ.h) :
    (τ.h = σ.h ∧ τ.Th = σ.Th ∧ τ.ThSlot = σ.ThSlot ∧ τ.hj = σ.hj ∧ τ.J = σ.J ∧
      (σ.previousHeightJustified → (σ.hj, σ.J) ∈ τ.pending ∨ τ.hF = σ.hj ∧ τ.F = σ.J)) ∨
    (τ.h = σ.h + 1 ∧ τ.Th = σ.L ∧ τ.hj = σ.h ∧ τ.J = σ.Th ∧
      (σ.h, σ.Th) ∈ τ.pending ∧
      (σ.previousHeightJustified → τ.F = σ.J ∧ τ.hF = σ.hj)) := by
  obtain ⟨F, hF, σ₁, rfl, hc, hcase⟩ := FG.QuorumStep.heightEvents_cases test gp.δt σ
  have hP₁ : σ.previousHeightJustified →
      (σ.hj, σ.J) ∈ σ.pending.filter (fun p => hF < p.1) ∨ hF = σ.hj ∧ F = σ.J := by
    intro hb
    simp only [List.mem_filter, decide_eq_true_eq]
    rcases hP hb with hm | ⟨e1, e2⟩ <;> rcases hc with ⟨rfl, rfl⟩ | ⟨hm', _⟩
    · exact Or.inl ⟨hm, (hmem _ hm).1⟩
    · by_cases hlt : hF < σ.hj
      · exact Or.inl ⟨hm, hlt⟩
      · have heq : hF = σ.hj := le_antisymm (hmem _ hm').2 (not_lt.1 hlt)
        have hepair := FG.eq_of_pairwise_fst_lt hpw hm' hm heq
        exact Or.inr ⟨heq, (Prod.ext_iff.1 hepair).2⟩
    · exact Or.inr ⟨e1, e2⟩
    · have := hmem _ hm'
      omega
  rcases hcase with ⟨hg, ht⟩ | ⟨_, hto, ht⟩ | ⟨_, _, ht⟩
  · rw [← he] at ht
    rw [ht]
    refine Or.inr ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · apply List.mem_of_getLast?
      dsimp only [FG.ChainState.advance]
      rw [List.getLast?_drop]
      simp
    · intro hb
      have hgate := ((FG.QuorumStep.justifies_iff test _).1 hg).2
      rcases hgate with hn | hj
      · exact (hn hb).elim
      · rcases hP₁ hb with hm | ⟨_, hFJ⟩
        · have := (List.mem_filter.1 hm).2
          simp only [decide_eq_true_eq] at this
          dsimp only at hj
          omega
        · exact ⟨hFJ, hj⟩
  · have hs := ((FG.QuorumStep.timesOut_iff test gp.δt _).1 hto).2
    rcases hforce with hs' | hj
    · exact (Nat.not_lt_of_ge hs hs').elim
    · rw [he, ht] at hj
      dsimp only [FG.ChainState.advance] at hj
      omega
  · rw [he, ht]
    exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hP₁⟩

private theorem actual_step_bits {n : Nat} (test : Finset (Fin n) → Prop)
    [DecidablePred test] (δt : Nat) {σ σ' : FG.ChainState n} {B : FG.FGBlock n}
    (he : σ' = FG.QuorumStep.heightEvents test δt
      { B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot } with L := B.root }) :
    (σ'.h = σ.h ∧ σ'.Th = σ.Th ∧
      (∀ pr ∈ σ'.pending, pr ∈ σ.pending) ∧
      σ'.prog = (B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).prog ∧
      σ'.target = (B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).target ∧
      σ'.fin = (B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).fin) ∨
      σ'.h = σ.h + 1 := by
  obtain ⟨f, p, t, hf⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [hf] at he ⊢
  rw [he]
  obtain ⟨F, hF, σ₁, rfl, _, hcase⟩ := FG.QuorumStep.heightEvents_cases test δt _
  rcases hcase with ⟨_, he'⟩ | ⟨_, _, he'⟩ | ⟨_, _, he'⟩ <;> rw [he']
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl ⟨rfl, rfl, fun _ hp => List.mem_of_mem_filter hp, rfl, rfl, rfl⟩

/-- Actual parent steps preserve credits for every carried row while its height remains
current. Rows from an earlier height cannot become current again. -/
theorem FGStoreExecution.rows_at {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n} {E : FGExecution P.fg K}
    (C : FGStoreExecution E acp₀ st)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {W : NodeBlock P ACP} (hW : st.Anc (P.genesisBlock acp₀) W) :
    ∀ X, st.Anc X W → ∀ a ∈ X.fgPayload,
      a.h < (st.σ W.root).h ∨
        (a.h = (st.σ W.root).h ∧ a.T = (st.σ W.root).Th ∧
          a.val ∈ (st.σ W.root).prog ∧
          (a.timeout = false → a.val ∈ (st.σ W.root).target) ∧
          ∀ pr, a.fin = some pr → pr ∈ (st.σ W.root).pending →
            a.val ∈ (st.σ W.root).fin pr.1) := by
  classical
  induction hW with
  | refl =>
    intro X hX a ha
    rcases Relation.ReflTransGen.cases_tail hX with rfl | ⟨Z, _, _, _, hZ⟩
    · cases ha
    · cases hZ
  | @tail Y Z _ hp ih =>
    have ht := E.step_sound _ _ _ (hstep Y Z hp.1 hp.2.1 hp.2.2)
    simp only [C.view_stateAt, C.block_view] at ht
    have hcase := @actual_step_bits P.n (K.model (E.index (C.stateAt Y.root))).Q
      (Classical.decPred _) P.fg.δt _ _ _ ht.2.2
    intro X hX a ha
    obtain ⟨bf, bt, brow⟩ := Store.foldl_bits { st.σ Y.root with s := Z.slot } Z.fgPayload
    have hrow : a.h < (st.σ Y.root).h ∨
        (a.h = (st.σ Y.root).h ∧ a.T = (st.σ Y.root).Th ∧
          a.val ∈ (Z.fgPayload.foldl FG.ChainState.processAtt
            { st.σ Y.root with s := Z.slot }).prog ∧
          (a.timeout = false → a.val ∈ (Z.fgPayload.foldl FG.ChainState.processAtt
            { st.σ Y.root with s := Z.slot }).target) ∧
          ∀ pr, a.fin = some pr → pr ∈ (st.σ Y.root).pending →
            a.val ∈ (Z.fgPayload.foldl FG.ChainState.processAtt
              { st.σ Y.root with s := Z.slot }).fin pr.1) := by
      rcases Store.anc_parent hp.1 hp.2.2 hX with rfl | hXY
      · rcases (ht.2.1 a ha).2 with ⟨hh, hT⟩ | ⟨pr, _, _, _, hh⟩
        · exact Or.inr ⟨hh, hT,
            Store.mem_foldl_prog_of (Or.inr ⟨a, ha, rfl, hh, hT⟩), brow a ha hh hT⟩
        · exact Or.inl hh
      · rcases ih X hXY a ha with hlt | ⟨hh, hT, hb, htg, hfin⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨hh, hT, Store.mem_foldl_prog_of (Or.inl hb),
            fun h => bt (htg h), fun pr h hm => bf _ (hfin pr h hm)⟩
    rcases hrow with hlt | ⟨hh, hT, hb, htg, hfin⟩
    · left
      rcases hcase with ⟨he, _⟩ | he <;> omega
    · rcases hcase with ⟨he, hTe, hpend, hprog, htarget, hfinal⟩ | he
      · rw [he, hTe, hprog, htarget, hfinal]
        exact Or.inr ⟨hh, hT, hb, htg, fun pr hf hm => hfin pr hf (hpend pr hm)⟩
      · left
        omega

/-- On-chain rows at the current entry have their actual replay credits. Only the
queried block's genesis ancestry and concrete parent steps are required. -/
theorem FGStoreExecution.onChain_credit {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n} {E : FGExecution P.fg K}
    (C : FGStoreExecution E acp₀ st)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {Pr : NodeBlock P ACP} (hPr : st.Anc (P.genesisBlock acp₀) Pr)
    {a : FG.Att P.n} (ha : st.OnChain Pr a) (hh : a.h = (st.σ Pr.root).h)
    (_hT : a.T = (st.σ Pr.root).Th) :
    a.val ∈ (st.σ Pr.root).prog ∧
      (a.timeout = false → a.val ∈ (st.σ Pr.root).target) ∧
      ∀ pr, a.fin = some pr → pr ∈ (st.σ Pr.root).pending →
        a.val ∈ (st.σ Pr.root).fin pr.1 := by
  obtain ⟨X, _, hX, hrow⟩ := ha
  rcases C.rows_at hstep hPr X hX a hrow with hlt | ⟨_, _, hcredit⟩
  · omega
  · exact hcredit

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

private theorem actual_step_current {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n} {E : FGExecution P.fg K}
    (C : FGStoreExecution E acp₀ st) {Y Z : NodeBlock P ACP} (hY : Y ∈ st.tree)
    (ht : E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hP : (st.σ Y.root).previousHeightJustified →
      ((st.σ Y.root).hj, (st.σ Y.root).J) ∈ (st.σ Y.root).pending ∨
      (st.σ Y.root).hF = (st.σ Y.root).hj ∧ (st.σ Y.root).F = (st.σ Y.root).J)
    (hforce : Z.slot < (st.σ Y.root).ThSlot + P.fg.δt ∨
      (st.σ Z.root).hj = (st.σ Y.root).h) :
    ((st.σ Z.root).h = (st.σ Y.root).h ∧
      (st.σ Z.root).Th = (st.σ Y.root).Th ∧
      (st.σ Z.root).ThSlot = (st.σ Y.root).ThSlot ∧
      (st.σ Z.root).hj = (st.σ Y.root).hj ∧ (st.σ Z.root).J = (st.σ Y.root).J ∧
      ((st.σ Y.root).previousHeightJustified →
        ((st.σ Y.root).hj, (st.σ Y.root).J) ∈ (st.σ Z.root).pending ∨
        (st.σ Z.root).hF = (st.σ Y.root).hj ∧ (st.σ Z.root).F = (st.σ Y.root).J)) ∨
    ((st.σ Z.root).h = (st.σ Y.root).h + 1 ∧ (st.σ Z.root).Th = Z.root ∧
      (st.σ Z.root).hj = (st.σ Y.root).h ∧ (st.σ Z.root).J = (st.σ Y.root).Th ∧
      ((st.σ Y.root).h, (st.σ Y.root).Th) ∈ (st.σ Z.root).pending ∧
      ((st.σ Y.root).previousHeightJustified →
        (st.σ Z.root).F = (st.σ Y.root).J ∧ (st.σ Z.root).hF = (st.σ Y.root).hj)) := by
  classical
  have hi := E.invariant (C.replay Y hY)
  rw [C.view_stateAt] at hi
  have he := (E.step_sound _ _ _ ht).2.2
  simp only [C.view_stateAt, C.block_view] at he
  change st.σ Z.root = @FG.QuorumStep.heightEvents P.n _ (Classical.decPred _) P.fg.δt
    { Z.fgPayload.foldl FG.ChainState.processAtt { st.σ Y.root with s := Z.slot }
      with L := Z.root } at he
  obtain ⟨f, p, t, hf⟩ := FG.ChainState.foldl_processAtt_eq
    { st.σ Y.root with s := Z.slot } Z.fgPayload
  rw [hf] at he
  exact @actual_current P.n _ (Classical.decPred _) P.fg _ _ he
    hi.hj_lt_h hi.pairwise hi.mem_pending hP hforce

/-- A mature actual crossing has the stock crossing's complete justification and
predecessor-finalization suffix, without changing the published two-field core. -/
theorem FGStoreExecution.cross_step_full {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n} {E : FGExecution P.fg K}
    (C : FGStoreExecution E acp₀ st) {X Pr : NodeBlock P ACP}
    (hPr : Pr ∈ st.tree)
    (ht : E.step (C.stateAt Pr.root) (C.embed X) = some (C.stateAt X.root))
    (S : Finset (Fin P.n)) (hS : (K.model (E.index (C.stateAt Pr.root))).Q S)
    (hrow : ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = (st.σ Pr.root).h ∧
      a.T = (st.σ Pr.root).Th ∧ (a ∈ X.fgPayload ∨ st.OnChain Pr a))
    (hcredit : ∀ a, st.OnChain Pr a → a.h = (st.σ Pr.root).h →
      a.T = (st.σ Pr.root).Th → a.val ∈ (st.σ Pr.root).prog)
    (hage : (st.σ Pr.root).ThSlot + P.fg.δt ≤ X.slot) :
    (st.σ X.root).h = (st.σ Pr.root).h + 1 ∧ (st.σ X.root).Th = X.root ∧
      ((st.σ X.root).previousHeightJustified ↔
        (st.σ X.root).hj = (st.σ Pr.root).h) ∧
      ((st.σ X.root).hj = (st.σ Pr.root).h →
        (st.σ Pr.root).previousHeightJustified →
        (st.σ X.root).hF = (st.σ Pr.root).hj) := by
  classical
  obtain ⟨hh, hT⟩ := C.cross_step ht S hS hrow hcredit hage
  have hi := E.invariant (C.replay Pr hPr)
  rw [C.view_stateAt] at hi
  refine ⟨hh, hT, ?_, ?_⟩
  · simp only [FG.ChainState.previousHeightJustified, hh]
    have := hi.one_le_h
    omega
  · intro hj hb
    have he := (E.step_sound _ _ _ ht).2.2
    simp only [C.view_stateAt, C.block_view] at he
    change st.σ X.root = @FG.QuorumStep.heightEvents P.n _ (Classical.decPred _) P.fg.δt
      { X.fgPayload.foldl FG.ChainState.processAtt { st.σ Pr.root with s := X.slot }
        with L := X.root } at he
    obtain ⟨f, p, t, hf⟩ := FG.ChainState.foldl_processAtt_eq
      { st.σ Pr.root with s := X.slot } X.fgPayload
    rw [hf] at he
    rw [he]
    exact FG.QuorumStep.previousHeightJustified_justify_finalizes
      (K.model (E.index (C.stateAt Pr.root))).Q P.fg.δt _ hb (by rw [← he]; exact hj)

/-- A serving proposal's target rows justify the entry before any timeout. The quorum
test is that of the actual serving parent; no stock count or fixed snapshot is assumed. -/
theorem FGStoreExecution.window_justifies {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n} {E : FGExecution P.fg K}
    (C : FGStoreExecution E acp₀ st) (hcoh : Coherent st.tree)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {T Bs Pr : NodeBlock P ACP} (_hT : T ∈ st.tree) (hBs : Bs ∈ st.tree)
    (hPr : Pr ∈ st.tree) (hpar : Bs.parent = some Pr.root)
    (hTPr : st.Anc T Pr) (hgenPr : st.Anc (P.genesisBlock acp₀) Pr)
    (hTe : (st.σ T.root).Th = T.root) (hTs : (st.σ T.root).ThSlot = T.slot)
    (hPE : (st.σ T.root).previousHeightJustified →
      ((st.σ T.root).hj, (st.σ T.root).J) ∈ (st.σ T.root).pending)
    (hearly : Pr.slot < T.slot + P.fg.δt)
    (S : Finset (Fin P.n))
    (hS : (K.model (E.index (C.stateAt Pr.root))).Q S)
    (hrow : ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = (st.σ T.root).h ∧
      a.T = T.root ∧ a.timeout = false ∧
      ((st.σ T.root).previousHeightJustified →
        a.fin = some ((st.σ T.root).hj, (st.σ T.root).J)) ∧
      (a ∈ Bs.fgPayload ∨ st.OnChain Pr a)) :
    ∃ X, Goldilocks.Store.JustifiesEntry P ACP st T (st.σ T.root).h X ∧ st.Anc X Bs ∧
      (st.σ X.root).h = (st.σ T.root).h + 1 ∧ (st.σ X.root).Th = X.root ∧
      ((st.σ T.root).h, T.root) ∈ (st.σ X.root).pending ∧
      ((st.σ T.root).previousHeightJustified →
        (st.σ X.root).F = (st.σ T.root).J ∧ (st.σ X.root).hF = (st.σ T.root).hj) := by
  have hPrBs : ParentIn st.tree Pr Bs := ⟨hPr, hBs, hpar⟩
  let ε := st.σ T.root
  have walk : ∀ W, st.Anc T W → st.Anc W Pr →
      ((st.σ W.root).h = ε.h ∧ (st.σ W.root).Th = T.root ∧
        (st.σ W.root).ThSlot = T.slot ∧ (st.σ W.root).hj = ε.hj ∧
        (st.σ W.root).J = ε.J ∧
        (ε.previousHeightJustified → (ε.hj, ε.J) ∈ (st.σ W.root).pending ∨
          (st.σ W.root).hF = ε.hj ∧ (st.σ W.root).F = ε.J)) ∧
        (∀ Y ∈ st.tree, st.Anc T Y → st.Anc Y W →
          (st.σ Y.root).h = ε.h ∧ (st.σ Y.root).Th = T.root) ∨
      ∃ X, Goldilocks.Store.JustifiesEntry P ACP st T ε.h X ∧ st.Anc X Bs ∧
        (st.σ X.root).h = ε.h + 1 ∧ (st.σ X.root).Th = X.root ∧
        (ε.h, T.root) ∈ (st.σ X.root).pending ∧
        (ε.previousHeightJustified → (st.σ X.root).F = ε.J ∧ (st.σ X.root).hF = ε.hj) := by
    intro W hTW
    induction hTW with
    | refl =>
      refine fun _ => Or.inl ⟨⟨rfl, hTe, hTs, rfl, rfl, fun hb => Or.inl (hPE hb)⟩,
        fun Y _ hTY hYT => ?_⟩
      obtain rfl := hTY.antisymm hcoh hYT
      exact ⟨rfl, hTe⟩
    | @tail V W hTV hp ih =>
      intro hWPr
      rcases ih (Relation.ReflTransGen.head hp hWPr) with
        ⟨⟨hh, hTh, hu, hj, hJ, hP⟩, hkeep⟩ | hgoal
      · have hb : (st.σ V.root).previousHeightJustified ↔ ε.previousHeightJustified := by
          simp only [FG.ChainState.previousHeightJustified, hh, hj]
        have hP' : (st.σ V.root).previousHeightJustified →
            ((st.σ V.root).hj, (st.σ V.root).J) ∈ (st.σ V.root).pending ∨
            (st.σ V.root).hF = (st.σ V.root).hj ∧ (st.σ V.root).F = (st.σ V.root).J := by
          simpa only [hj, hJ] using fun h => hP (hb.mp h)
        have hslot : W.slot < (st.σ V.root).ThSlot + P.fg.δt := by
          have := (hWPr.slot_le hcoh).1
          rw [hu]; omega
        have hkeep' : ∀ Y ∈ st.tree, st.Anc T Y → st.Anc Y W → Y ≠ W →
            (st.σ Y.root).h = ε.h ∧ (st.σ Y.root).Th = T.root := by
          intro Y hY hTY hYW hne
          rcases Store.anc_parent hp.1 hp.2.2 hYW with rfl | hYV
          · exact (hne rfl).elim
          · exact hkeep Y hY hTY hYV
        rcases actual_step_current C hp.1 (hstep _ _ hp.1 hp.2.1 hp.2.2) hP'
          (Or.inl hslot) with hcur | hcross
        · obtain ⟨hc, ht, hs, hj', hJ', hP''⟩ := hcur
          refine Or.inl ⟨⟨hc.trans hh, ht.trans hTh, hs.trans hu, hj'.trans hj,
            hJ'.trans hJ, ?_⟩, ?_⟩
          · simpa only [hj, hJ] using fun h => hP'' (hb.mpr h)
          · intro Y hY hTY hYW
            by_cases he : Y = W
            · subst Y; exact ⟨hc.trans hh, ht.trans hTh⟩
            · exact hkeep' Y hY hTY hYW he
        · obtain ⟨hc, ht, hj', hJ', hp', hf⟩ := hcross
          refine Or.inr ⟨W, ⟨hp.2.1, hTV.tail hp, hj'.trans hh, hJ'.trans hTh, hkeep'⟩,
            hWPr.tail hPrBs, ?_, ht, ?_, ?_⟩
          · omega
          · simpa only [hh, hTh] using hp'
          · simpa only [hj, hJ] using fun h => hf (hb.mpr h)
      · exact Or.inr hgoal
  rcases walk Pr hTPr .refl with ⟨⟨hh, hTh, hu, hj, hJ, hP⟩, hkeep⟩ | hgoal
  · have hb : (st.σ Pr.root).previousHeightJustified ↔ ε.previousHeightJustified := by
      simp only [FG.ChainState.previousHeightJustified, hh, hj]
    have hP' : (st.σ Pr.root).previousHeightJustified →
        ((st.σ Pr.root).hj, (st.σ Pr.root).J) ∈ (st.σ Pr.root).pending ∨
        (st.σ Pr.root).hF = (st.σ Pr.root).hj ∧ (st.σ Pr.root).F = (st.σ Pr.root).J := by
      simpa only [hj, hJ] using fun h => hP (hb.mp h)
    have hjust := C.justify_step hPr (hstep _ _ hPr hBs hpar) S
      hS (fun v hv => by
        obtain ⟨a, ha, hah, haT, hto, hf, hon⟩ := hrow v hv
        exact ⟨a, ha, hah.trans hh.symm, haT.trans hTh.symm, hto,
          fun h _ => by simpa only [hj, hJ] using hf (hb.mp h), hon⟩)
      (fun a ha hah haT => (C.onChain_credit hstep hgenPr ha hah haT).2)
    rcases actual_step_current C hPr (hstep _ _ hPr hBs hpar) hP' (Or.inr hjust.1) with
      hcur | ⟨hc, ht, hj', hJ', hp', hf⟩
    · have hi := E.invariant (C.replay Pr hPr)
      rw [C.view_stateAt] at hi
      have := hi.hj_lt_h
      have := hcur.2.2.2.1
      have := hjust.1
      omega
    · refine ⟨Bs, ⟨hBs, hTPr.tail hPrBs, hj'.trans hh, hJ'.trans hTh, ?_⟩,
        .refl, hc.trans (congrArg (fun h => h + 1) hh), ht, ?_, ?_⟩
      · intro Y hY hTY hYB hne
        rcases Store.anc_parent hPr hpar hYB with rfl | hYPr
        · exact (hne rfl).elim
        · exact hkeep Y hY hTY hYPr
      · simpa only [hh, hTh] using hp'
      · simpa only [hj, hJ] using fun h => hf (hb.mpr h)
  · exact hgoal

end Consensus.ProtocolBlocks

end
