module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Accountable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Bind
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Targets
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Valset
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ChangeLiveness
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.HandoffLive
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OnChainFresh
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealthySeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeJustifiedWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeReportAcquisition

public section
namespace Consensus.Goldilocks.Dynasty

open Goldilocks.AsChainShape (Setup)

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (K : DynamicContract S A)

/-- The remaining assembly facts admissible, progressTolerant, serves and final
are supplied by the stock contract and output schema. -/
theorem progress_fits :
    Shape.ProgressFits K.toCapabilityContract.base
      (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape) := by
  intro cap i pub s
  rfl

theorem accountable : Accountable S A V cfg K := by
  apply accountable_of_role_prefixes S A cfg K
  intro r hv hcol v i e he
  have prefixes := Binding.event_role_prefixes S cfg r hv v i e he
  exact ⟨prefixes.1.trans prefixes.2.1, prefixes.2.1⟩

theorem chain_claims : ChainClaims S A V cfg K := by
  intro H
  refine ⟨?_, ?_, ?_, accountable S A V cfg K, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr _
    exact output_valid S V cfg r hr
  · intro c₁ c₂ g₁ g₂ rank h₁ h₂ r hr _
    exact nested S V cfg c₁ c₂ g₁ g₂ rank h₁ h₂ r hr
  · intro g hg r hr _
    exact final_monotone S V cfg g hg r hr
  · intro cap g hg idx gst r hr h
    exact healthy_live S A V cfg K H cap g hg idx gst r hr h.2
  · intro cap g hc hg r hr h
    exact sleepy_safe S A V cfg K cap g hc hg r hr h.2
  · intro cap g hc hg idx r hr h
    exact sleepy_live S A V cfg K cap g hc hg idx r hr h.2
  · intro cap g hc hg idx gst r hr h
    exact healed_safe S A V cfg K H cap g hc hg idx gst r hr h.2
  · intro g hg T b₀ b₁ r hr h
    exact persists S A V cfg K g hg T b₀ b₁ r hr h.2

/-- **Change liveness.** Every finalized request is applied by each ready reader's governing
tables by the advertised deadline: the handoff window of on-chain fresh finality, of width
`2D` below the handoff bound and latency `D + R` at most it, with `change_liveness_of_facts`. -/
theorem change_liveness : ChangeLivenessAt := by
  intro S A V _ _ cfg K H
  have hF : OnChainFreshFinal S A V cfg K (fun idx => 4 * ((idx.1 : Nat) + 3 * A.finalSlots))
      (fun idx => 2 * contract_latency S A .final idx.1 + 8) :=
    FinalProgress.on_chain_fresh_final_of_windows K
    fun _ Q => FinalProgress.final_window_facts Q
      (fun Q => FinalProgress.final_report_cover_post_drain_native Q)
      (fun Q => FinalProgress.final_seeded_of_start Q)
  have hL : ∀ idx : {X : ℕ+ // DeepAdmits S A X},
      contract_latency S A .final idx.1 = 4 * ((idx.1 : Nat) + 3 * A.finalSlots) + 1 :=
    fun _ => rfl
  refine change_liveness_of_facts S A cfg K H
    (fun idx => 2 * (4 * ((idx.1 : Nat) + 3 * A.finalSlots)))
    (fun idx => 4 * ((idx.1 : Nat) + 3 * A.finalSlots) +
      (2 * contract_latency S A .final idx.1 + 8))
    (fun idx => ?_) (fun idx => ?_) ?_
  · change 2 * (4 * ((idx.1 : Nat) + 3 * A.finalSlots)) <
      4 * (contract_latency S A .final idx.1 + 1)
    rw [hL]
    omega
  · change 4 * ((idx.1 : Nat) + 3 * A.finalSlots) + (2 * contract_latency S A .final idx.1 + 8) ≤
      4 * (contract_latency S A .final idx.1 + 1)
    rw [hL]
    have := idx.1.pos
    omega
  · intro g hg idx gst r hv hA
    refine ((Valset.handoffWindow_iff _ _ _ _ _ _).mp (handoff_window_of_fresh_final _ _ hF H)
      g hg idx gst r hv hA).imp (fun hq => ?_) id
    intro t v i hi hheal hwin hready
    obtain ⟨pre, h, f, post, he, h₁, h₂, -, -⟩ := hq t v i hi hheal hwin hready
    exact ⟨pre, h, f, post, he, h₁, h₂⟩

end Consensus.Goldilocks.Dynasty
end
