module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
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
theorem first_crossing_of_anc (hr : st.Reachable acp₀) {A B : NodeBlock P ACP}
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
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hW' hp
    have hst : st.Anc W W' := .single ⟨hW, hW', hp⟩
    rcases P.fg.stateTransition_ThSlot ht with ⟨e, -, -⟩ | ⟨e, -, eT⟩
    · refine ⟨e ▸ hle, fun hlt => ?_⟩
      obtain ⟨X, hX, hAX, hXW, h1, h2⟩ := ih (e ▸ hlt)
      exact ⟨X, hX, hAX, hXW.trans hst, h1, h2⟩
    · refine ⟨by omega, fun hlt => ?_⟩
      rcases Nat.lt_or_ge (st.σ A.root).h (st.σ W.root).h with hl | hl
      · obtain ⟨X, hX, hAX, hXW, h1, h2⟩ := ih hl
        exact ⟨X, hX, hAX, hXW.trans hst, h1, h2⟩
      · exact ⟨W', hW', hAW.trans hst, Relation.ReflTransGen.refl, by omega, eT⟩

/-- **The entry block of a self entry.** If `X` is its own entry block and `B₀ ⪯ X`, then
`B₀ ⪯ T` for every held `T` of root `σ[X].Th` (roots of held blocks are unique). This is the
premise `hB₀` of `finalized_covers_of_window''`. -/
theorem entry_anc_of_self (hr : st.Reachable acp₀) {B₀ X : NodeBlock P ACP} (hX : X ∈ st.tree)
    (hXT : (st.σ X.root).Th = X.root) (hB : st.Anc B₀ X) :
    ∀ T ∈ st.tree, T.root = (st.σ X.root).Th → st.Anc B₀ T := by
  intro T hT he
  obtain rfl : T = X := (accepted_tree P ACP acp₀ st hr).2.1.1 hT hX (he.trans hXT)
  exact hB

end

end Consensus.ProtocolBlocks

end
