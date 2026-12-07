module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreExecution
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Obligations/WindowAnchors.lean`
-/

public section

/-! # Goldilocks Obligations: the first crossing after an anchor

The first crossing, structural part: `Store.first_crossing_of_anc`. On `A ⪯ B₃` with a higher
height at `B₃`, the first crossing `T_B` after `A` is held, `A ⪯ T_B ⪯ B₃`, it is at height
`σ[A].h + 1`, and it is its own entry block. So `A ⪯` the entry block of `T_B`
(`Store.entry_anc_of_self`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **The first crossing after `A` (structural part).** In a
reachable store, on a held `A ⪯ B` with `σ[A].h < σ[B].h`, a held `X` with `A ⪯ X ⪯ B` enters
height `σ[A].h + 1` and is its own entry block (`σ[X].Th = X.root`). -/
theorem FGStoreExecution.first_crossing_of_anc {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {A B : NodeBlock P ACP}
    (hAB : st.Anc A B) (hh : (st.σ A.root).h < (st.σ B.root).h) :
    ∃ X ∈ st.tree, st.Anc A X ∧ st.Anc X B ∧ (st.σ X.root).h = (st.σ A.root).h + 1 ∧
      (st.σ X.root).Th = X.root := by
  suffices key : (st.σ A.root).h ≤ (st.σ B.root).h ∧ ((st.σ A.root).h < (st.σ B.root).h →
      ∃ X ∈ st.tree, st.Anc A X ∧ st.Anc X B ∧ (st.σ X.root).h = (st.σ A.root).h + 1 ∧
        (st.σ X.root).Th = X.root) from key.2 hh
  clear hh
  induction hAB with
  | refl => exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
  | @tail W W' hAW hWW' ih =>
    obtain ⟨hle, ih⟩ := ih
    obtain ⟨hW, hW', hp⟩ := hWW'
    have ht := E.step_ThSlot (hstep W W' hW hW' hp)
    rw [C.view_stateAt, C.view_stateAt, C.block_view] at ht
    have hst : st.Anc W W' := .single ⟨hW, hW', hp⟩
    rcases ht with ⟨e, -, -⟩ | ⟨e, -, eT⟩
    · refine ⟨e ▸ hle, fun hlt => ?_⟩
      obtain ⟨X, hX, hAX, hXW, h1, h2⟩ := ih (e ▸ hlt)
      exact ⟨X, hX, hAX, hXW.trans hst, h1, h2⟩
    · refine ⟨by omega, fun hlt => ?_⟩
      rcases Nat.lt_or_ge (st.σ A.root).h (st.σ W.root).h with hl | hl
      · obtain ⟨X, hX, hAX, hXW, h1, h2⟩ := ih hl
        exact ⟨X, hX, hAX, hXW.trans hst, h1, h2⟩
      · exact ⟨W', hW', hAW.trans hst, Relation.ReflTransGen.refl, by omega, eT⟩

/-- Stock execution specializes the concrete first-crossing geometry. -/
theorem first_crossing_of_anc (hr : st.Reachable acp₀) {A B : NodeBlock P ACP}
    (hAB : st.Anc A B) (hh : (st.σ A.root).h < (st.σ B.root).h) :
    ∃ X ∈ st.tree, st.Anc A X ∧ st.Anc X B ∧ (st.σ X.root).h = (st.σ A.root).h + 1 ∧
      (st.σ X.root).Th = X.root := by
  let C := FGStoreExecution.stock hr
  apply C.first_crossing_of_anc ?_ hAB hh
  intro Y Z hY hZ hp
  have hs : ∀ r, C.stateAt r = st.σ r := C.view_stateAt
  have hb : ∀ B, C.embed B = B.fgView := C.block_view
  rw [hs, hs, hb]
  obtain ⟨Y', hY', hYr, ht⟩ := hr.step_σ hZ hp
  obtain rfl : Y' = Y := (accepted_tree P ACP acp₀ st hr).2.1.1 hY' hY hYr
  exact ht

/-- **The entry block of a self entry.** If `X` is its own entry block and `B₀ ⪯ X`, then
`B₀ ⪯ T` for every held `T` of root `σ[X].Th` (roots of held blocks are unique). This is the
premise `hB₀` of `finalized_covers_of_window''`. -/
theorem FGStoreExecution.entry_anc_of_self {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (_C : FGStoreExecution E acp₀ st) (hcoh : Coherent st.tree)
    {B₀ X : NodeBlock P ACP} (hX : X ∈ st.tree)
    (hXT : (st.σ X.root).Th = X.root) (hB : st.Anc B₀ X) :
    ∀ T ∈ st.tree, T.root = (st.σ X.root).Th → st.Anc B₀ T := by
  intro T hT he
  obtain rfl : T = X := hcoh.1 hT hX (he.trans hXT)
  exact hB

/-- Stock root uniqueness specializes the concrete self-entry geometry. -/
theorem entry_anc_of_self (hr : st.Reachable acp₀) {B₀ X : NodeBlock P ACP} (hX : X ∈ st.tree)
    (hXT : (st.σ X.root).Th = X.root) (hB : st.Anc B₀ X) :
    ∀ T ∈ st.tree, T.root = (st.σ X.root).Th → st.Anc B₀ T := by
  exact (FGStoreExecution.stock hr).entry_anc_of_self
    (accepted_tree P ACP acp₀ st hr).2.1 hX hXT hB

end

end Consensus.ProtocolBlocks

end
