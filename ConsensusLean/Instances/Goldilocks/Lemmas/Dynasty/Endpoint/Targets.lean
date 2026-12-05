module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Accountable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.RoleLogs

public section
namespace Consensus.Goldilocks.Dynasty

open Goldilocks.AsChainShape (Setup)

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V) (K : DynamicContract S A)

/-- The remaining assembly facts admissible, progressTolerant, serves and final
are supplied by the stock contract and output schema. -/
theorem progress_fits :
    ∀ M ∈ C.supports, Shape.ProgressFits K.toCapabilityContract.base
      ((AsChainShape.dynamicAdapter S cfg C).shape M) := by
  sorry

theorem accountable : Accountable S A V cfg C K := by
  apply accountable_of_installed_logs S A cfg C K
  intro hC M hM r v i e he
  obtain ⟨binding⟩ := K.serviceBinding V C hC M hM
  exact Binding.event_installed_logs S cfg M (C.serves M hM) K.service binding r v i e he

theorem chain_claims
    (hv : OutputValid S V cfg C) (hn : Nested S V cfg C)
    (hm : FinalMonotone S V cfg C) (ha : Accountable S A V cfg C K)
    (hh : HealthyLive S A V cfg C K) (hs : SleepySafe S A V cfg C K)
    (hl : SleepyLive S A V cfg C K) (he : HealedSafe S A V cfg C K)
    (hp : Persists S A V cfg C K) : ChainClaims S A V cfg C K := by
  sorry

end Consensus.Goldilocks.Dynasty
end
