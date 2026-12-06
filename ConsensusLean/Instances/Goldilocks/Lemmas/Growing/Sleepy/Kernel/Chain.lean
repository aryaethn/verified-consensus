module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain

public section

/-! # Origin-chain geometry with observed genesis witnesses -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- Only the two compared blocks need genesis ancestry. Bounded store observations
supply these witnesses without asserting geometry at future observations. -/
theorem chain_compatible
    (hU : Coherent (tr.HonestBlocksAt H))
    {Q : (goldilocksNode sp).Blk → Nat → Prop}
    (hcomp : ∀ C s C' s', Q C s → Q C' s' → Compatible (tr.HonestBlocksAt H) C C')
    {B B' : (goldilocksNode sp).Blk} (hB : B ∈ tr.HonestBlocksAt H)
    (hB' : B' ∈ tr.HonestBlocksAt H)
    (hg : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H)
    (hgB : Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B)
    (hgB' : Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B')
    (h : B.root = sp.genesisRoot ∨ ∃ C s, Q C s ∧ Anc (tr.HonestBlocksAt H) B C)
    (h' : B'.root = sp.genesisRoot ∨ ∃ C s, Q C s ∧ Anc (tr.HonestBlocksAt H) B' C) :
    Compatible (tr.HonestBlocksAt H) B B' := by
  rcases h with hr | ⟨C, s, hC, hBC⟩
  · rw [hU.1 hB hg hr]
    exact Or.inl hgB'
  rcases h' with hr | ⟨C', s', hC', hBC'⟩
  · rw [hU.1 hB' hg hr]
    exact Or.inr hgB
  rcases hcomp C s C' s' hC hC' with hCC | hCC
  · exact Anc.total hU (hBC.trans hCC) hBC'
  · exact Anc.total hU hBC (hBC'.trans hCC)

theorem onOriginChainWithin_of_anc
    (hU : Coherent (tr.HonestBlocksAt H))
    (hg : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H)
    {b : Time} {A B : (goldilocksNode sp).Blk}
    (hA : A ∈ tr.HonestBlocksAt H) (hAB : Anc (tr.HonestBlocksAt H) A B)
    (h : OnOriginChainWithin tr H B b) : OnOriginChainWithin tr H A b :=
  onOriginChainWithin_iff.2
    (chain_of_anc hU hg hA hAB (onOriginChainWithin_iff.1 h))

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
