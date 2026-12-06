module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedPremises
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreExecution

public section

/-! # Native replay provider for selected outage assembly

Only assembly reads concrete replay evidence. The outage premise package and its
consumers use the resulting frame, cache, source-entry and counted-crossing facts.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)
open Consensus.ProtocolBlocks

/-- Actual held executions at bounded observations, supplied separately from the kernel. -/
structure OutageReplayProvider {sp : ACParams} {ι : Type} (Kfg : QuorumFamily ι sp.n)
    (horizon : Time) (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) where
  execution : FGExecution sp.toParams.fg Kfg
  replay : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    FGStoreExecution execution (goldilocksNode sp).genesisPayload (tr.state y i).fg

end Consensus.Goldilocks.Compose.Growing

end
