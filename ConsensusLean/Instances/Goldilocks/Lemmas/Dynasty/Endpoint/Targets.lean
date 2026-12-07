module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Accountable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.RoleLogs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Targets

public section
namespace Consensus.Goldilocks.Dynasty

open Goldilocks.AsChainShape (Setup)

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V) (K : DynamicContract S A)

/-- The remaining assembly facts admissible, progressTolerant, serves and final
are supplied by the stock contract and output schema. -/
theorem progress_fits :
    ∀ M ∈ C.supports, Shape.ProgressFits K.toCapabilityContract.base
      (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)) := by
  intro M _ cap i pub s
  rfl

theorem accountable : Accountable S A V cfg C K := by
  apply accountable_of_installed_logs S A cfg C K
  intro hC M hM r v i e he
  obtain ⟨binding⟩ := K.serviceBinding V C hC M hM
  exact Binding.event_installed_logs S cfg M (C.serves M hM) K.service binding r v i e he

theorem chain_claims : ChainClaims S A V cfg C K := by
  intro H M hM
  refine ⟨?_, ?_, ?_, accountable S A V cfg C K H.advertisement M hM,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr _
    exact output_valid S V cfg C M hM r hr
  · intro c₁ c₂ g₁ g₂ rank h₁ h₂ r hr _
    exact nested S V cfg C M hM c₁ c₂ g₁ g₂ rank h₁ h₂ r hr
  · intro g hg r hr _
    exact final_monotone S V cfg C M hM g hg r hr
  · intro cap g hg idx gst r hr h
    exact healthy_live S A V cfg C K H M hM cap g hg idx gst r hr h.2
  · intro cap g hc hg r hr h
    exact sleepy_safe S A V cfg C K M hM cap g hc hg r hr h.2
  · intro cap g hc hg idx r hr h
    exact sleepy_live S A V cfg C K M hM cap g hc hg idx r hr h.2
  · intro cap g hc hg idx gst r hr h
    exact healed_safe S A V cfg C K H M hM cap g hc hg idx gst r hr h.2
  · intro g hg T b₀ b₁ r hr h
    exact persists S A V cfg C K M hM g hg T b₀ b₁ r hr h.2

end Consensus.Goldilocks.Dynasty
end
