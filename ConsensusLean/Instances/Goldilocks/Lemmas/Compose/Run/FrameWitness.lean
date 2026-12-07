module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FrameViability
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameWitness

public section

/-! # Frame viability from frozen witnesses over any AC

The store geometry of S3 at a vote with the voter block tree abstracted to any set `T` of the
node's frame tree closed under ancestors, on a run of any AC (`viable_of_frozen_witnesses`): a block
compatible with the sources of the node's honest rows lies between `Σ.F` and a witness of `T`,
hence in the frame, and `h_max − 1`, a crossing source or `Σ.J` (in a top frame) places it in
the viable tree of `T`.
`Compose.vote_frame_of_witnesses` (`Lemmas/Compose/Sleepy/FrameWitness`) is the Goldilocks instance
at the voter block tree of a vote, whose cut frame is the node's frame. -/

namespace Consensus.Goldilocks.Compose.FrameGeometry

variable {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)}
  {sg : A.Msg → Fin P.n} {tr : RunTrace A} {ini}

/-- **S3 over sources `G`, with frozen witnesses in `T`**: a block `B` of the honest blocks,
compatible with every source of the node's honest rows at heights `≥ h_j` (sources pairwise
compatible), is in the viable tree of `T` or at or below `F`, when `T` is a part of the
node's frame tree closed under ancestors and `B` and every source above `Σ.F` have witnesses in
`T` above them. -/
theorem viable_of_frozen_witnesses (hr : Node.LocalRun proposer dg H sg tr ini)
    (hfg : FGLocalRun A.genesisPayload H (tr.HonestBlocks H) tr.projFG)
    (hf : 2 * Hᶜ.ncard < P.n) {y : Fin P.n} (hy : y ∈ H) {i : Nat} {G : A.Blk → Prop}
    (hsrc : RowsAbove tr H G y i (tr.state y i).fg.hj)
    (hGG : ∀ D D', G D → G D' → Compatible (tr.HonestBlocks H) D D')
    {T : Set A.Blk} (hTt : T ⊆ (Node.frame (tr.state y i)).tree)
    (hTa : ∀ W ∈ T, ∀ X, (Node.frame (tr.state y i)).Anc X W → X ∈ T)
    (hGW : ∀ D, G D → Anc (tr.HonestBlocks H) (Node.frame (tr.state y i)).F D →
      ∃ W ∈ T, Anc (tr.HonestBlocks H) D W)
    {B : A.Blk} (hB : B ∈ tr.HonestBlocks H) (hGB : ∀ D, G D → Compatible (tr.HonestBlocks H) D B)
    (hw : Anc (tr.HonestBlocks H) (Node.frame (tr.state y i)).F B →
      ∃ W ∈ T, Anc (tr.HonestBlocks H) B W) :
    B ∈ (Node.frame (tr.state y i)).viableTree T ∨
      Anc (tr.HonestBlocks H) B (Node.frame (tr.state y i)).F := by
  have hU := hfg.coherent
  have hR := fg_reachable hr hy i
  have hΦ : FrameOK (Node.frame (tr.state y i)) := Store.frame_realization _ _ _ _ hR
  have hsU := fg_tree_subset_honest (tr := tr) hy i
  obtain ⟨-, hJt, hFJ, -⟩ := Store.cache_invariants _ _ _ _ hR
  have hjm := Healing.Store.hj_lt_hmax_of_reachable hR
  have hJ := J_compatible hr hfg hf hy hsrc hGB hB
  refine Growing.SleepyKernel.viable_of_frozen_witnesses (A := A) hU _ hΦ hsU
    (fun _ _ h => (honest_held_height hr hy h).1)
    (fun _ _ h hW => honest_held_anc hr hfg hy h hW) hJt hFJ hjm hJ ?_
    (J_viable_of_top hr hfg hf hy hsrc) ?_ hTt hTa hGW hw
  · intro _ hnot
    have h1 : 1 ≤ (tr.state y i).fg.hj := by
      by_contra h0
      have hJg := justified_genesis hr (show (tr.state y i).fg.hj = 0 by omega) hy
      exact hnot (hJg ▸ (honest_genesis_anc hr hB).2)
    obtain ⟨-, -, D, hD, hDs⟩ := justified_honest_source_of hr hfg hf hy hsrc h1
    obtain ⟨x, hx, k, -, -, hJD, -, -⟩ := honest_source_entry hr hfg hDs ⟨y, hy, i, hJt⟩ rfl
    exact ⟨D, hD, hJD.mono (fg_tree_subset_honest hx k)⟩
  · intro hBt
    rcases floor_or_crossing_of hr hfg hf hy hsrc hGG hGB hBt with hle |
        ⟨D, E, _, hD, hDs, hE, hBE, hEh, _⟩
    · exact Or.inl hle
    obtain ⟨x₀, hx₀, k₀, -, -, hED, -, -⟩ := honest_source_entry hr hfg hDs ⟨y, hy, i, hE⟩ rfl
    exact Or.inr ⟨D, E, hD, hE, hBE, hEh, hED.mono (fg_tree_subset_honest hx₀ k₀)⟩

end Consensus.Goldilocks.Compose.FrameGeometry

end
