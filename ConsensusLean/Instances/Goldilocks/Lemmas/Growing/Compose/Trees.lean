module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees

public section

/-! # Coherence of trees held while honest in Goldilocks -/

namespace Consensus.Goldilocks.Compose.Growing

/-- Blocks held while honest in a Goldilocks run form a coherent tree universe. -/
theorem honest_blocks_coherent {sp : AC.ACParams}
    {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
    (h : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) : Coherent (tr.HonestBlocksAt H) :=
  honest_blocks_coherent_local h.toLocalRun hnc

end Consensus.Goldilocks.Compose.Growing

end
