module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Chains
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeSleepyLive
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativePersists
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealedSafe
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealthySeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealthyInclusion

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
  refine FinalProgress.native_healed_safe_of C K (fun M cap hcap Q a ha => ?_)
    (fun M cap Q a ha hcover u hR hgu B hBs z q k ho hta hdes hz y j₀ ell hup i t hj₀i hrp
      hmargin htb c hc hready =>
      FinalProgress.final_healed_read_eq_record Q ha hcover hR hgu hBs ho hta hdes hz hup hj₀i
        hrp hmargin htb hc hready)
  have hspan : Q.query + (((if cap = .final then finalWindow A else Blocks.Pattern.single).span :
      Nat) : Time) * Q.grid.slotLen ≤ Q.stop := by
    rcases hcap with rfl | rfl <;>
      simpa [Blocks.Pattern.single, Blocks.Pattern.span] using Q.query_stop
  obtain ⟨u, B, z, q, hBs, ho, hta, hdes, hz, hR, -, hgu, -, hq, -⟩ :=
    FinalProgress.healthy_seed_proposal Q ha hspan
  exact ⟨u, B, z, q, hBs, ho, hta, hdes, hz, hR, hgu, hq⟩

theorem persists : Persists S A V cfg C K :=
  native_persists S A V cfg C K

theorem final_progress : FinalProgress S A V cfg C K := by
  sorry

end Consensus.Goldilocks.Dynasty
end
