module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `FGStore/ChainRows.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Consensus.Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- Attestations on a held chain are not above its height. Those at its current entry have
set their progress bits. -/
private theorem rows_prog (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∀ X, st.Anc X W → ∀ a ∈ X.fgPayload, a.h ≤ (st.σ W.root).h ∧
      (a.h = (st.σ W.root).h → a.T = (st.σ W.root).Th → a.val ∈ (st.σ W.root).prog) := by
  have hg := (accepted_tree _ _ _ _ hr).2.2.2 W hW
  clear hW
  induction hg with
  | refl =>
    intro X hX a ha
    rcases Relation.ReflTransGen.cases_tail hX with rfl | ⟨Z, -, -, -, hp⟩
    · cases ha
    · cases hp
  | @tail V W _ hpar ih =>
    obtain ⟨hV, hW, hp⟩ := hpar
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hW hp
    intro X hX a ha
    have hX' := anc_parent hV hp hX
    have hle : a.h ≤ (st.σ V.root).h := by
      rcases hX' with rfl | hX'
      · rcases ((P.fg.stateTransition_eq_some.1 ht).1.2 a ha).2 with ⟨h, -⟩ | ⟨_, -, -, -, h⟩
        · exact h.le
        · exact h.le
      · exact (ih X hX' a ha).1
    rcases step_entry ht with ⟨hh, hT, -, hprog, -⟩ | ⟨hh, -, -⟩
    · refine ⟨hh ▸ hle, fun haH haT => hprog _ ?_⟩
      rw [hh] at haH
      rw [hT] at haT
      rcases hX' with rfl | hX'
      · exact Or.inr ⟨a, ha, rfl, haH, haT⟩
      · exact Or.inl ((ih X hX' a ha).2 haH haT)
    · exact ⟨by omega, fun haH => by omega⟩

/-- A mature block with a quorum of progress rows in its payload or on its parent's chain
enters the next height. -/
theorem cross_of_rows (hr : st.Reachable acp₀) {X Pr : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hPr : Pr ∈ st.tree) (hpar : X.parent = some Pr.root)
    (S : Finset (Fin P.n)) (hS : P.fg.q ≤ S.card)
    (hrow : ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = (st.σ Pr.root).h ∧
      a.T = (st.σ Pr.root).Th ∧ (a ∈ X.fgPayload ∨ st.OnChain Pr a))
    (hage : (st.σ Pr.root).ThSlot + P.fg.δt ≤ X.slot) :
    (st.σ X.root).h = (st.σ Pr.root).h + 1 := by
  obtain ⟨-, -, -, ht⟩ := hr.step_σ hX hpar
  refine P.fg.cross_of_progress ht (hS.trans (Finset.card_le_card fun v hv => ?_)) hage
  obtain ⟨a, rfl, hh, hT, ha | ⟨Z, -, hZ, ha⟩⟩ := hrow v hv
  · exact mem_foldl_prog_of (Or.inr ⟨a, ha, rfl, hh, hT⟩)
  · exact mem_foldl_prog_of (Or.inl ((rows_prog hr hPr Z hZ a ha).2 hh hT))

end

end Consensus.ProtocolBlocks

end
