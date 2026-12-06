module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreExecution
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/Retention/Records.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- Equal endpoint heights preserve the entry along an actual parent-step trajectory. -/
theorem FGStoreExecution.entry_eq_of_anc {P : Goldilocks.Params} {ACP : Type}
    {acp₀ : ACP} {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {A W : NodeBlock P ACP} (h : st.Anc A W) :
    (st.σ A.root).h ≤ (st.σ W.root).h ∧
      ((st.σ W.root).h = (st.σ A.root).h → (st.σ W.root).Th = (st.σ A.root).Th) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | tail _ hYZ ih =>
    have ht := E.step_ThSlot (hstep _ _ hYZ.1 hYZ.2.1 hYZ.2.2)
    rw [C.view_stateAt, C.view_stateAt, C.block_view] at ht
    rcases ht with ⟨hh, _, hT⟩ | ⟨hh, _, _⟩
    · exact ⟨by omega, fun he => hT.trans (ih.2 (by omega))⟩
    · exact ⟨by omega, fun he => by omega⟩

/-- Same-height self-entries below one carrier agree for any concrete quorum execution. -/
theorem FGStoreExecution.self_entries_eq {P : Goldilocks.Params} {ACP : Type}
    {acp₀ : ACP} {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hcoh : Coherent st.tree)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {X J Y : NodeBlock P ACP} (hX : X ∈ st.tree) (hJ : J ∈ st.tree)
    (hXY : st.Anc X Y) (hJY : st.Anc J Y)
    (hh : (st.σ X.root).h = (st.σ J.root).h)
    (hXT : (st.σ X.root).Th = X.root) (hJT : (st.σ J.root).Th = J.root) : X = J := by
  apply hcoh.1 hX hJ
  rcases Anc.total hcoh hXY hJY with h | h
  · exact hXT.symm.trans (((C.entry_eq_of_anc hstep h).2 hh.symm).symm.trans hJT)
  · exact hXT.symm.trans (((C.entry_eq_of_anc hstep h).2 hh).trans hJT)

/-- Two self-entries at the same height below one held carrier are the same block. -/
theorem self_entries_eq {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {X J Y : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hJ : J ∈ st.tree) (hXY : st.Anc X Y) (hJY : st.Anc J Y)
    (hh : (st.σ X.root).h = (st.σ J.root).h)
    (hXT : (st.σ X.root).Th = X.root) (hJT : (st.σ J.root).Th = J.root) : X = J := by
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ st hr).2.1
  apply hcoh.1 hX hJ
  rcases Anc.total hcoh hXY hJY with h | h
  · exact hXT.symm.trans ((Goldilocks.Healing.Th_eq_of_anc hr h hh.symm).symm.trans hJT)
  · exact hXT.symm.trans ((Goldilocks.Healing.Th_eq_of_anc hr h hh).trans hJT)

/-- One accepted block: its justification is the parent's, or the parent's entry at the parent's
height; its pending pairs are the parent's or the parent's `(h, T_h)`. -/
private theorem step_pending {n : Nat} (Q : Finset (Fin n) → Prop) [DecidablePred Q]
    (δt : Nat) {σ σ' : FG.ChainState n} {B : FG.FGBlock n}
    (h : σ' = FG.QuorumStep.heightEvents Q δt
      { B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot } with L := B.root }) :
    ((σ'.J = σ.J ∧ σ'.hj = σ.hj) ∨ (σ'.J = σ.Th ∧ σ'.hj = σ.h)) ∧
      ∀ p ∈ σ'.pending, p ∈ σ.pending ∨ p = (σ.h, σ.Th) := by
  rw [h]
  obtain ⟨f, pr, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he]
  dsimp only
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := FG.QuorumStep.heightEvents_cases Q δt
    { σ with s := B.slot, L := B.root, fin := f, prog := pr, target := t }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
    intro q hq
    simp only [FG.ChainState.advance] at hq
    rcases List.mem_append.1 (List.mem_of_mem_drop hq) with hq | hq
    · exact Or.inl (List.mem_filter.1 hq).1
    · exact Or.inr (List.mem_singleton.1 hq)
  · refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro q hq
    simp only [FG.ChainState.advance] at hq
    exact Or.inl (List.mem_filter.1 hq).1
  · exact ⟨Or.inl ⟨rfl, rfl⟩, fun _ hq => Or.inl (List.mem_filter.1 hq).1⟩

/-- Justifications and pending pairs name actual ancestor entries, for any concrete
quorum-family execution with parent-step consistency and current-entry witnesses. -/
theorem FGStoreExecution.chain_pairs_entry {P : Goldilocks.Params} {ACP : Type}
    {acp₀ : ACP} {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hgen : st.σ P.genesisRoot = FG.ChainState.init P.fg)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hentry : ∀ Y ∈ st.tree, ∃ A ∈ st.tree,
      A.root = (st.σ Y.root).Th ∧ st.Anc A Y ∧
      (st.σ A.root).h = (st.σ Y.root).h ∧ (st.σ A.root).Th = A.root)
    {W : NodeBlock P ACP} (hW : Goldilocks.Anc st.tree (P.genesisBlock acp₀) W) :
    (1 ≤ (st.σ W.root).hj → ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = (st.σ W.root).J ∧
      (st.σ Z.root).h = (st.σ W.root).hj ∧ (st.σ Z.root).Th = Z.root) ∧
    ∀ p ∈ (st.σ W.root).pending, ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = p.2 ∧
      (st.σ Z.root).h = p.1 ∧ (st.σ Z.root).Th = Z.root := by
  classical
  induction hW with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hgen]
    exact ⟨fun h => absurd h (by simp [FG.ChainState.init]),
      fun p hp => by simp [FG.ChainState.init] at hp⟩
  | tail _ hYW ih =>
    have ht := (E.step_sound _ _ _ (hstep _ _ hYW.1 hYW.2.1 hYW.2.2)).2.2
    rw [C.view_stateAt, C.view_stateAt, C.block_view] at ht
    obtain ⟨A, hA, hAr, hAY, hAh, hAT⟩ := hentry _ hYW.1
    obtain ⟨hJ, hpend⟩ := @step_pending P.n _ (Classical.decPred _) _ _ _ _ ht
    refine ⟨fun h1 => ?_, fun p hp => ?_⟩
    · rcases hJ with ⟨hJ, hj⟩ | ⟨hJ, hj⟩
      · obtain ⟨Z, hZ, hZY, hZr, hZh, hZT⟩ := ih.1 (by rw [← hj]; exact h1)
        exact ⟨Z, hZ, hZY.tail hYW, hZr.trans hJ.symm, hZh.trans hj.symm, hZT⟩
      · exact ⟨A, hA, hAY.tail hYW, hAr.trans hJ.symm, hAh.trans hj.symm, hAT⟩
    · rcases hpend p hp with hp | rfl
      · obtain ⟨Z, hZ, hZY, hZr, hZh, hZT⟩ := ih.2 p hp
        exact ⟨Z, hZ, hZY.tail hYW, hZr, hZh, hZT⟩
      · exact ⟨A, hA, hAY.tail hYW, hAr, hAh, hAT⟩

/-- **The justification and the pending pairs of a held block name entries of its chain**
(G0.2 (h)): the justification at `h_j ≥ 1`, and each pending pair `(j, T)`, is the root of an
ancestor whose state has height `j` and itself as entry. -/
theorem chain_pairs_entry {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    (1 ≤ (st.σ W.root).hj → ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = (st.σ W.root).J ∧
      (st.σ Z.root).h = (st.σ W.root).hj ∧ (st.σ Z.root).Th = Z.root) ∧
    ∀ p ∈ (st.σ W.root).pending, ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = p.2 ∧
      (st.σ Z.root).h = p.1 ∧ (st.σ Z.root).Th = Z.root := by
  let C := FGStoreExecution.stock hr
  have hs : ∀ r, C.stateAt r = st.σ r := C.view_stateAt
  have hb : ∀ B, C.embed B = B.fgView := C.block_view
  refine C.chain_pairs_entry (σ_genesis hr) ?_ ?_
    ((Store.accepted_tree _ _ _ _ hr).2.2.2 W hW)
  · intro Y Z hY hZ hp
    rw [hs, hs, hb]
    obtain ⟨Y', hY', hYr, ht⟩ := hr.step_σ hZ hp
    have he : Y' = Y := Option.some.inj
      ((hY' : st.blocks Y'.root = some Y').symm.trans
        (hYr ▸ (hY : st.blocks Y.root = some Y)))
    subst Y'
    exact ht
  · intro Y hY
    obtain ⟨⟨A, hA, hAr, hAY, hAh, hAT⟩, -⟩ :=
      Store.entry_state_of_source _ _ _ _ hr _ hY
    exact ⟨A, hA, hAr, hAY, hAh, hAT.trans hAr.symm⟩


end Consensus.ProtocolBlocks

end
