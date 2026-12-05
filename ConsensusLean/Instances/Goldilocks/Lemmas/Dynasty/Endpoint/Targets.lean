module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows

public section
namespace Consensus.Goldilocks.Dynasty

open Goldilocks.AsChainShape (Setup)

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V) (K : DynamicContract S A)

theorem accountable : Accountable S A V cfg C K := by
  sorry

theorem chain_claims
    (hv : OutputValid S A V cfg C K) (hn : Nested S A V cfg C K)
    (hm : FinalMonotone S A V cfg C K) (ha : Accountable S A V cfg C K)
    (hh : HealthyLive S A V cfg C K) (hs : SleepySafe S A V cfg C K)
    (hl : SleepyLive S A V cfg C K) (he : HealedSafe S A V cfg C K)
    (hp : Persists S A V cfg C K) : ChainClaims S A V cfg C K := by
  sorry

end Consensus.Goldilocks.Dynasty
end
