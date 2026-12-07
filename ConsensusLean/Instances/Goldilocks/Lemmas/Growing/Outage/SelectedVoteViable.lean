module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability

public section

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- A frozen viable witness and cache compatibility suffice at a selected vote.
The retained AC run keeps the original honest-block universe. -/
theorem vote_viable_at_with
    {y : Fin sp.n} {k : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time k))
    (hc : AC.CastAt tr.projAC y k ℓ e) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hcache : Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.F B ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.J B)
    (hK2 : (∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame e.msg.slot,
        Anc (tr.HonestBlocksAt H) B W ∧ (tr.state y k).fg.IsViable W) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F) :
    B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame e.msg.slot) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  have hd := D.hrun.time_nonneg k
  have hr := D.acRun.upTo hd
  have hcT := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have ht : ∀ j < k, tr.time j ≤ tr.time k := fun _ hj => D.hrun.time_mono hj.le
  have hfr : ℓ.frame = Node.frame (tr.state y k) :=
    (D.hrun.cutLaw y k _ (projAC_callAt.mp hc.1) hy).1
  have hΦ : FrameOK ℓ.frame := hfr ▸ D.geometry.frameOK y k (tr.time k) hd
    (D.call_le_horizon y k ⟨_, projAC_callAt.mp hc.1⟩) ht hy
  have hΦU : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
    intro X hX
    rw [hfr] at hX
    exact ⟨y, k, tr.time k, hd, ht, hy, hX.1⟩
  have hcomp : Compatible (tr.HonestBlocksAt H) ℓ.frame.F B := by
    rw [hfr]
    exact hcache.1
  rcases hK2 with ⟨W, hW, hBW, hvW⟩ | h
  · rcases hcomp with hfB | hBf
    · have hWt : W ∈ ℓ.frame.tree := hW.1
      have hBt := AC.frame_mem_of_between sp D.coherent hΦ hΦU hWt hBW hfB
      have hΦBW := ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hBt hBW hWt
      have hΦfB := ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU
        hΦ.rooted.1 hfB hBt
      refine Or.inl (Frame.mem_viableTree_iff.mpr ⟨
        AC.voterBlockTree_ancU hr.localRun.toU hr.vstart hy hcT W hW B hΦBW,
        hΦfB, W, hW, ?_, hΦBW⟩)
      rw [hfr] at hWt ⊢
      exact ⟨hWt.1, hWt.2, hvW⟩
    · exact Or.inr hBf
  · exact Or.inr h

end Consensus.Goldilocks.Compose.Growing

end
