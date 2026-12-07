module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `FGStore/Strict.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Goldilocks.FG

variable (gp : FGParams)

/-- The blocks of a chain are at most at the slot of its state. -/
private theorem slot_le_of_chainState {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : gp.chainState c = some σ) : ∀ X ∈ c, X.slot ≤ σ.s := by
  refine gp.chainState_induction (P := fun c σ => ∀ X ∈ c, X.slot ≤ σ.s)
    (by simp) (fun c σ B σ' _ ih hB => ?_) h
  obtain ⟨-, hs, hlt⟩ := gp.stateTransition_L_s hB
  intro X hX
  rcases List.mem_append.1 hX with hX | hX
  · exact hs ▸ ((ih X hX).trans hlt.le)
  · rw [List.mem_singleton.1 hX, hs]

/-- A block whose root is not a root of the chain below it is not the finalization of its own
state. -/
private theorem F_ne_of_stateTransition {c : List (FGBlock gp.n)} {σ σ' : ChainState gp.n}
    {B : FGBlock gp.n} (hc : gp.chainState c = some σ) (hB : gp.stateTransition σ B = some σ')
    (hr : B.root ∉ gp.roots c) : σ'.F ≠ B.root := by
  intro he
  rcases (gp.step_fin hB).1 with ⟨h, -⟩ | hpm
  · exact hr (he ▸ h ▸ gp.mem_roots_of_chainState_F hc)
  · exact hr (he ▸ gp.mem_roots_of_chainState_pending hc _ hpm)

end

section

open Consensus.Goldilocks.Store

/-- **The finalizer of `Σ.F` strictly extends it**. -/
theorem F_lt_finalizer {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) (hF : st.F ≠ P.genesisBlock acp₀) :
    ∃ B ∈ st.tree, (st.σ B.root).F = st.F.root ∧ st.Anc st.F B ∧ st.F ≠ B := by
  obtain ⟨hFt, -, -, -, -, -, B, hB, hBF⟩ := cache_invariants P ACP acp₀ st hr
  obtain ⟨-, ⟨X, hX, hXr, hXB⟩, -⟩ := entry_state_of_source P ACP acp₀ st hr B hB
  obtain ⟨-, ⟨hinj, -⟩, hg, -⟩ := accepted_tree P ACP acp₀ st hr
  have hXF : X = st.F := hinj hX hFt (hXr.trans hBF)
  refine ⟨B, hB, hBF, hXF ▸ hXB, ?_⟩
  rintro rfl
  obtain ⟨c, hc, -, hlast, hcs⟩ := chain_state_of_chain P ACP acp₀ st hr st.F hFt
  rcases hlast with ⟨-, h⟩ | hlast
  · exact hF h
  obtain ⟨c', rfl⟩ : ∃ c', c = c' ++ [st.F] :=
    ⟨c.dropLast, (List.dropLast_append_getLast? _ hlast).symm⟩
  have hca := (P.fg.chainState_append (c'.map Block.fgView) st.F.fgView).symm.trans
    ((congrArg P.fg.chainState (List.map_append ..)).symm.trans hcs)
  obtain ⟨σ, hσ, hstep⟩ := Option.bind_eq_some_iff.1 hca
  refine F_ne_of_stateTransition P.fg hσ hstep (fun hm => ?_) hBF
  rcases List.mem_cons.1 hm with hm | hm
  · exact hF (hinj hFt hg hm)
  · obtain ⟨Y, hY, hm⟩ := List.mem_map.1 hm
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hY
    have hZF : Z = st.F := hinj (hc Z (List.mem_append_left _ hZ)) hFt hm
    have hle := slot_le_of_chainState P.fg hσ _ (List.mem_map_of_mem hZ)
    rw [hZF] at hle
    exact absurd (P.fg.stateTransition_L_s hstep).2.2 hle.not_gt

end

end Consensus.ProtocolBlocks

end
