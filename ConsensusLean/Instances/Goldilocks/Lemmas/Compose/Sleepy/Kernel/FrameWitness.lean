module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry

public section

/-! # Frozen-witness geometry at one held store

The geometric proof uses a single store and its actual block universe. Source
provenance and store invariants are supplied separately at bounded observations.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

theorem viable_of_frozen_witnesses {P : Params} {A : NodeAC P}
    {U : Set A.Blk} (hU : Coherent U) (st : Store P A.Payload)
    (hΦ : FrameOK st.toFrame)
    (hsU : st.tree ⊆ U)
    (hheight : ∀ B W, st.Anc B W → (st.σ B.root).h ≤ (st.σ W.root).h)
    (hlift : ∀ B W, Anc U B W → W ∈ st.tree → st.Anc B W)
    (hJt : st.J ∈ st.tree) (hFJ : st.Anc st.F st.J) (hjm : st.hj < st.hmax)
    {G : A.Blk → Prop} {B : A.Blk}
    (hJ : Compatible U st.J B)
    (hJsource : st.hmax = st.hj + 1 → ¬ Anc U st.J B →
      ∃ D, G D ∧ Anc U st.J D)
    (hJviable : st.hmax = st.hj + 1 → st.IsViable st.J)
    (hcross : B ∈ st.tree → st.hmax - 1 ≤ (st.σ B.root).h ∨
      ∃ D E, G D ∧ E ∈ st.tree ∧ st.Anc B E ∧
        (st.σ E.root).h = st.hmax - 1 ∧ Anc U E D)
    {T : Set A.Blk} (hTt : T ⊆ st.toFrame.tree)
    (hTa : ∀ W ∈ T, ∀ X, st.toFrame.Anc X W → X ∈ T)
    (hGW : ∀ D, G D → Anc U st.toFrame.F D → ∃ W ∈ T, Anc U D W)
    (hw : Anc U st.toFrame.F B → ∃ W ∈ T, Anc U B W) :
    B ∈ st.toFrame.viableTree T ∨ Anc U B st.toFrame.F := by
  have hΦU : st.toFrame.tree ⊆ U := fun _ h => hsU h.1
  have hF : Compatible U st.F B := by
    rcases hJ with h | h
    · exact Or.inl ((hFJ.mono hsU).trans h)
    · exact Anc.total hU (hFJ.mono hsU) h
  change _ ∨ Anc U B st.F
  rcases hF with hFB | hBf
  swap
  · exact Or.inr hBf
  left
  obtain ⟨W, hW, hBW⟩ := hw hFB
  have hWt := hTt hW
  have hBW' := hlift B W hBW hWt.1
  have hBt : B ∈ st.tree := by
    by_cases he : B = W
    · exact he ▸ hWt.1
    · exact (Anc.mem hBW' he).1
  have hBΦ : B ∈ st.toFrame.tree := ⟨hBt, hlift _ _ hFB hBt⟩
  have hΦBW : st.toFrame.Anc B W :=
    ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hBΦ hBW hWt
  have hΦfB : st.toFrame.Anc st.toFrame.F B :=
    ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hΦ.rooted.1 hFB hBΦ
  refine ⟨hTa W hW B hΦBW, hΦfB, ?_⟩
  have hΦs : st.toFrame.tree ⊆ st.tree := fun _ h => h.1
  have head : ∀ W' ∈ T, st.toFrame.Anc B W' → st.IsViable W' →
      ∃ W' ∈ T, W' ∈ st.toFrame.viableHeads ∧ st.toFrame.Anc B W' :=
    fun W' hW' hBW'' hv => ⟨W', hW', ⟨(hTt hW').1, (hTt hW').2, hv⟩, hBW''⟩
  by_cases hcase : st.hj + 1 < st.hmax ∨ Anc U st.J B
  swap
  · have htop : st.hmax = st.hj + 1 := by omega
    have hBJ : Anc U B st.J := hJ.resolve_left fun h => hcase (Or.inr h)
    obtain ⟨D, hD, hJD⟩ := hJsource htop (fun h => hcase (Or.inr h))
    obtain ⟨W', hW', hDW'⟩ := hGW D hD (hFB.trans (hBJ.trans hJD))
    have hJΦ : st.J ∈ st.toFrame.tree := ⟨hJt, hFJ⟩
    have hJT : st.J ∈ T := hTa W' hW' st.J
      (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hJΦ (hJD.trans hDW') (hTt hW'))
    exact ⟨st.J, hJT, ⟨hJt, hFJ, hJviable htop⟩,
      ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hBΦ hBJ hJΦ⟩
  have viab : ∀ W', W' ∈ st.tree → st.Anc B W' → st.hmax - 1 ≤ (st.σ W'.root).h →
      st.IsViable W' := by
    intro W' hW' hBW'' hh
    by_cases hm : st.hmax ≤ (st.σ W'.root).h
    · exact Or.inl hm
    refine Or.inr ⟨by omega, hcase.imp id fun hJB => ?_⟩
    exact hlift _ _ (hJB.trans (hBW''.mono hsU)) hW'
  rcases hcross hBt with hle | ⟨D, E, hD, hE, hBE, hEh, hED⟩
  · exact head W hW hΦBW (viab W hWt.1 (Anc.mono hΦs hΦBW)
      (hle.trans (hheight _ _ (Anc.mono hΦs hΦBW))))
  · obtain ⟨W', hW', hDW'⟩ := hGW D hD (hFB.trans ((hBE.mono hsU).trans hED))
    have hW't := hTt hW'
    have hEW' := hlift _ _ (hED.trans hDW') hW't.1
    have hΦBW' := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hBΦ
      ((hBE.mono hsU).trans (hED.trans hDW')) hW't
    refine head W' hW' hΦBW' (viab W' hW't.1 (Anc.mono hΦs hΦBW') ?_)
    rw [← hEh]
    exact hheight _ _ hEW'

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
