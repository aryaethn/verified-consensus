module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldChains
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

/-! # A finalized block is at least two slots below a block of its store

Finality takes two block steps after the finalized block: the height it entered is justified by
a later block of the chain (strictly later slot), and the pair it heads is finalized by a block
after that, counting finality bits only for pairs already pending. So in a chain state the
finalized block, unless genesis, is at least two slots below a block of the chain
(`chainState_F_slot`), and in a reachable FG store the finalized block, unless genesis, is at
least two slots below a block of the store (`store_F_slot`). -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.FG

namespace FinalitySlot

variable (gp : FGParams)

/-- The slot bookkeeping of a chain state: the entry's slot is at most the latest slot and
names a block of the chain at that slot or below (or genesis); pending pairs name blocks of
the chain strictly below the latest slot (or genesis); the finalized block is genesis or two
slots below the latest; the latest slot is that of a block of the chain (or `0`). -/
private def Inv (c : List (FGBlock gp.n)) (σ : ChainState gp.n) : Prop :=
  σ.ThSlot ≤ σ.s ∧
    (σ.Th = gp.genesis ∨ ∃ X ∈ c, X.root = σ.Th ∧ X.slot ≤ σ.ThSlot) ∧
    (∀ p ∈ σ.pending, p.2 = gp.genesis ∨ ∃ X ∈ c, X.root = p.2 ∧ X.slot < σ.s) ∧
    (σ.F = gp.genesis ∨ ∃ X ∈ c, X.root = σ.F ∧ X.slot + 2 ≤ σ.s) ∧
    (σ.s = 0 ∨ ∃ Y ∈ c, Y.slot = σ.s)

private theorem inv_step {c : List (FGBlock gp.n)} {σ σ' : ChainState gp.n} {B : FGBlock gp.n}
    (hI : Inv gp c σ) (h : gp.stateTransition σ B = some σ') : Inv gp (c ++ [B]) σ' := by
  obtain ⟨⟨hs, -⟩, he⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, p, t, hfold⟩ := ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [hfold] at he
  obtain ⟨F, hF, σ₁, rfl, hc, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  obtain ⟨hTs, hTh, hP, hFs, -⟩ := hI
  have mem {X : FGBlock gp.n} (hX : X ∈ c) : X ∈ c ++ [B] := List.mem_append_left _ hX
  have hB : B ∈ c ++ [B] := List.mem_append_right _ (List.mem_singleton_self B)
  -- the state after the finality step and the prune
  have hP₁ : ∀ q ∈ σ.pending.filter (fun q => hF < q.1),
      q.2 = gp.genesis ∨ ∃ X ∈ c ++ [B], X.root = q.2 ∧ X.slot < B.slot := by
    intro q hq
    rcases hP q (List.mem_filter.1 hq).1 with h | ⟨X, hX, hXr, hXs⟩
    · exact Or.inl h
    · exact Or.inr ⟨X, mem hX, hXr, by omega⟩
  have hF₁ : F = gp.genesis ∨ ∃ X ∈ c ++ [B], X.root = F ∧ X.slot + 2 ≤ B.slot := by
    rcases hc with ⟨rfl, -⟩ | ⟨hm, -⟩
    · rcases hFs with h | ⟨X, hX, hXr, hXs⟩
      · exact Or.inl h
      · exact Or.inr ⟨X, mem hX, hXr, by omega⟩
    · rcases hP _ hm with h | ⟨X, hX, hXr, hXs⟩
      · exact Or.inl h
      · exact Or.inr ⟨X, mem hX, hXr, by omega⟩
  have hTh₁ : σ.Th = gp.genesis ∨ ∃ X ∈ c ++ [B], X.root = σ.Th ∧ X.slot ≤ σ.ThSlot := by
    rcases hTh with h | ⟨X, hX, hXr, hXs⟩
    · exact Or.inl h
    · exact Or.inr ⟨X, mem hX, hXr, hXs⟩
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he'] at he <;> subst he
  · refine ⟨le_rfl, Or.inr ⟨B, hB, rfl, le_rfl⟩, fun q hq => ?_, hF₁, Or.inr ⟨B, hB, rfl⟩⟩
    rcases List.mem_append.1 (List.mem_of_mem_drop hq) with hq | hq
    · exact hP₁ q hq
    · rw [List.mem_singleton] at hq
      subst hq
      rcases hTh₁ with h | ⟨X, hX, hXr, hXs⟩
      · exact Or.inl h
      · exact Or.inr ⟨X, hX, hXr, show X.slot < B.slot by omega⟩
  · exact ⟨le_rfl, Or.inr ⟨B, hB, rfl, le_rfl⟩, hP₁, hF₁, Or.inr ⟨B, hB, rfl⟩⟩
  · exact ⟨by simp only; omega, hTh₁, hP₁, hF₁, Or.inr ⟨B, hB, rfl⟩⟩

end FinalitySlot

/-- **In a chain state the finalized block is genesis or two slots below a block of the chain.** -/
theorem chainState_F_slot (gp : FGParams) {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : gp.chainState c = some σ) :
    σ.F = gp.genesis ∨ ∃ X ∈ c, X.root = σ.F ∧ ∃ Y ∈ c, X.slot + 2 ≤ Y.slot := by
  have hI : FinalitySlot.Inv gp c σ := gp.chainState_induction
    (P := fun c σ => FinalitySlot.Inv gp c σ)
    ⟨le_rfl, Or.inl rfl, by simp [ChainState.init], Or.inl rfl, Or.inl rfl⟩
    (fun _ _ _ _ _ hI hB => FinalitySlot.inv_step gp hI hB) h
  obtain ⟨-, -, -, hF, hs⟩ := hI
  rcases hF with h | ⟨X, hX, hXr, hXs⟩
  · exact Or.inl h
  · rcases hs with h0 | ⟨Y, hY, hYs⟩
    · omega
    · exact Or.inr ⟨X, hX, hXr, Y, hY, by omega⟩

/-- **In a reachable FG store the finalized block is genesis or two slots below a block of the
store.** -/
theorem store_F_slot {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) :
    st.F.root = P.genesisRoot ∨ ∃ Y ∈ st.tree, st.F.slot + 2 ≤ Y.slot := by
  obtain ⟨hFm, -, -, -, -, -, B, hB, hBF⟩ := Store.cache_invariants _ _ _ _ hr
  obtain ⟨c, hc, hmem, -⟩ := ProtocolBlocks.held_chain hr hB
  have hcoh := (Store.accepted_tree _ _ _ st hr).2.1
  rcases chainState_F_slot P.fg hc with h | ⟨X, hX, hXr, Y, hY, hXY⟩
  · exact Or.inl (hBF.symm.trans h)
  · obtain ⟨X', hX', rfl⟩ := List.mem_map.1 hX
    obtain ⟨Y', hY', rfl⟩ := List.mem_map.1 hY
    have hX'm := (hmem X' (List.mem_cons_of_mem _ hX')).1
    have hY'm := (hmem Y' (List.mem_cons_of_mem _ hY')).1
    obtain rfl : X' = st.F := hcoh.1 hX'm hFm (hXr.trans hBF)
    exact Or.inr ⟨Y', hY'm, hXY⟩

end Consensus.EpbsGoldilocks

end
