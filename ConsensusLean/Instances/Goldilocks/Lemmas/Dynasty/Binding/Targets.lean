module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Adequacy
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Bind
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Epochs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Finality
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ReadCoverage
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ClientHistory

public section
namespace Consensus.Goldilocks.Dynasty

open Consensus Shape Goldilocks.AsChainShape

theorem Binding.execution_binding (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V)
    (K : DynamicContract S A) (H : DynamicPremises S A V cfg K) :
    ∃ B : Valset.ExecutionBinding
      (WSys (AsChainShape.goldilocks S cfg.epochOf) V) (AsChainShape.interface S cfg.epochOf),
      B.toExecutionData = AsChainShape.execution S cfg := by
  classical
  refine ⟨{ AsChainShape.execution S cfg with
    extraction := fun _ _ => ⟨rfl, rfl⟩
    requestProjection := fun r L => Binding.request_projection _ L
    readBlocks := fun r g v i hv hi =>
      ⟨Binding.read_actual_blocks S cfg r hv.1 hv.2 g v i hi,
        Binding.read_parent_links S cfg.epochOf r hv.1 hv.2 g v i hi⟩
    parentSlot := fun r root hv hb => Binding.parent_slot_clean S cfg r hv.1 hv.2 root hb
    finalizedPrefixExact := fun r root c hv hb hl ha hp hg =>
      ⟨Binding.finalized_prefix_exact S cfg r hv.1 hv.2 root hb c hl ha hp hg, rfl⟩
    stamp := fun r root hv hb h f hm => Binding.stamp_exact S cfg r hv.1 hv.2 root hb h f hm
    entryTimeExact := ?_
    entryFinalityExact := ?_
    entryFinalizedTimeExact := ?_
    epochsMonotone := fun r g v i hv hi => Binding.read_epochs_ordered S cfg.epochOf
      (Binding.epoch_mono S A cfg K H) r hv.1 hv.2 g v i hi
    eventsExact := fun _ _ _ _ => Iff.rfl
    eventWellFormed := ?_
    testsExact := fun _ _ _ => rfl
    readTestCoverage := ?_
    governingExact := ?_
    appliedMonotone := fun r a b hv ha hb _ hl _ =>
      Binding.applied_monotone S cfg.epochOf r hv.1 hv.2 a b ha hb hl
    rootExact := fun r s ha => Binding.authentic_root_exact S cfg.epochOf r s ha
    provenance := fun r s ha => Binding.authentic_provenance S cfg.epochOf r s ha }, rfl⟩
  · intro r L before root after j eq hj
    subst L
    exact (Binding.entry_clocks S cfg.epochOf r before after root j hj).1
  · intro r L before root after j eq hj
    subst L
    exact (Binding.entry_clocks S cfg.epochOf r before after root j hj).2.1
  · intro r L before root after j eq hj
    subst L
    exact (Binding.entry_clocks S cfg.epochOf r before after root j hj).2.2
  · intro r v i e hv he
    have bounds := Binding.event_bounds S V cfg r v i e hv he
    have candidate := Binding.event_candidate S cfg r hv.1 hv.2 v i e he
    obtain ⟨logs, cur, applied⟩ := Binding.event_role_prefixes S cfg r hv.1 v i e he
    obtain ⟨p, c, ⟨hset, _⟩, tp, tc⟩ := Binding.event_dynasty_roles S cfg r hv.1 hv.2 v i e he
    exact ⟨bounds.1, bounds.2, candidate.1, candidate.2.1,
      Binding.event_predecessor_log S cfg r hv.1 hv.2 v i e he, logs, cur, applied,
      ⟨p, by rw [hset]; exact Or.inl rfl, tp⟩, ⟨c, by rw [hset]; exact Or.inr rfl, tc⟩,
      Binding.event_verdict S cfg r v i e he, candidate.2.2.1, candidate.2.2.2⟩
  · intro r g v i _ _ _ hg
    exact Binding.read_test_coverage S cfg r g v i hg
  · intro r v i
    refine ⟨fun hv => ⟨(Binding.governing_roles S cfg.epochOf r hv.1 hv.2 v i).1,
      fun s hs => Binding.governing_log_prefix S cfg.epochOf r hv.1 hv.2 v i s hs⟩,
      fun s hs => Binding.governing_chain S cfg.epochOf r v i s hs⟩

theorem valset_bindings : ValsetBindings := by
  intro S A V _ _ cfg K H
  have binding := Binding.execution_binding S A V cfg K H
  refine ⟨⟨AsChainShape.engine_pinned S cfg, binding⟩, binding, ?_, ?_, ?_, ?_,
    Binding.adequate S cfg.epochOf⟩
  · intro r hv _
    by_cases hc : (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Excuse r
    · exact Or.inr hc
    · exact Or.inl (Binding.bind_clean S cfg r hv hc)
  · intro r hv _
    by_cases hc : (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Excuse r
    · exact Or.inr hc
    · exact Or.inl (Binding.pair_schedule_clean S cfg r hv hc)
  · intro r hv _
    by_cases hc : (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Excuse r
    · exact Or.inr hc
    · exact Or.inl (Binding.read_binding_clean S cfg.epochOf r hv hc)
  · intro r hv _
    by_cases hc : (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Excuse r
    · exact Or.inr hc
    · exact Or.inl (Binding.path_binding_clean S cfg.epochOf r hv hc)

theorem guard_idle : GuardIdle := by
  intro S V _ _ cfg F W _ _ r hv
  exact Guard.engine_guardIdle S _ r.2 hv

end Consensus.Goldilocks.Dynasty
end
