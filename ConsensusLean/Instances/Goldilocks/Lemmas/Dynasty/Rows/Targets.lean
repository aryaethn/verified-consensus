module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Chains
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeSleepyLive
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativePersists
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealthySeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeReportAcquisition
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeFinalProgress

public section
namespace Consensus.Goldilocks.Dynasty

open Goldilocks.AsChainShape (Setup)

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V) (K : DynamicContract S A)

theorem output_valid : OutputValid S V cfg C := by
  intro M _ r _ cap g _
  exact Simulation.engine_output_valid S _ r.2 g

theorem nested : Nested S V cfg C := by
  intro M _ c₁ c₂ g₁ g₂ hr h₁ h₂ r _
  cases c₁ <;> cases c₂ <;> cases g₁ <;> cases g₂ <;>
    simp_all [Goldilocks.AsChainShape.schema, Capability.rank]
  · intro v i _ _
    exact ⟨[], by simp⟩
  · exact Simulation.engine_nested S _ r.2
  · exact Simulation.engine_nested S _ r.2

theorem final_monotone : FinalMonotone S V cfg C := by
  intro M _ g hg r _
  cases g <;> simp_all [Goldilocks.AsChainShape.schema]
  exact Simulation.engine_final_monotone S _ r.2

theorem healthy_live : HealthyLive S A V cfg C K := by
  sorry

theorem sleepy_safe : SleepySafe S A V cfg C K :=
  native_sleepy_safe S A V cfg C K

theorem sleepy_live : SleepyLive S A V cfg C K :=
  native_sleepy_live S A V cfg C K

theorem healed_safe : HealedSafe S A V cfg C K := by
  sorry

theorem persists : Persists S A V cfg C K :=
  native_persists S A V cfg C K

theorem final_progress : FinalProgress S A V cfg C K :=
  FinalProgress.final_progress_of_seed_and_cover C K
    (fun Q => FinalProgress.final_report_cover_post_drain_native Q)
    (fun Q => FinalProgress.final_seeded_designated Q)

end Consensus.Goldilocks.Dynasty
end
