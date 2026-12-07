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
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (H : DynamicPremises S A V cfg C K)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports) :
    ∃ B : Valset.ExecutionBinding
      (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V)
      M (AsChainShape.interface S (cfg.policies M)),
      B.toExecutionData = AsChainShape.execution S cfg M := by
  classical
  obtain ⟨binding⟩ := K.serviceBinding V C H.advertisement M hM
  have heq := cfg.policy_eq M
  let Q : (cfg.policies M (Fintype.card V)).policy.Serves := heq.symm ▸ C.serves M hM
  have bind : Valset.ServiceBinding (cfg.policies M (Fintype.card V)).policy Q K.service := by
    have transport : ∀ (N : Valset.Policy (Valset.Slot V)) (h : N = M),
        Valset.ServiceBinding N (h.symm ▸ C.serves M hM) K.service := by
      intro N h
      subst N
      exact binding
    exact transport _ heq
  refine ⟨{ AsChainShape.execution S cfg M with
    extraction := fun _ _ => ⟨rfl, rfl⟩
    requestProjection := fun r L => Binding.request_projection _ L
    readBlocks := fun r g v i hv hi =>
      ⟨Binding.read_actual_blocks S cfg M r hv.1 hv.2 g v i hi,
        Binding.read_parent_links S (cfg.policies M) r hv.1 hv.2 g v i hi⟩
    parentSlot := fun r root hv hb => Binding.parent_slot_clean S cfg M r hv.1 hv.2 root hb
    finalizedPrefixExact := fun r root c hv hb hl ha hp hg =>
      ⟨Binding.finalized_prefix_exact S cfg M r hv.1 hv.2 root hb c hl ha hp hg, rfl⟩
    stamp := fun r root hv hb h f hm => Binding.stamp_exact S cfg M r hv.1 hv.2 root hb h f hm
    entryTimeExact := ?_
    entryFinalityExact := ?_
    entryFinalizedTimeExact := ?_
    epochsMonotone := fun r g v i hv hi => Binding.read_epochs_ordered S (cfg.policies M)
      (Binding.epoch_mono S A cfg C K H M hM) r hv.1 hv.2 g v i hi
    eventsExact := fun _ _ _ _ => Iff.rfl
    eventWellFormed := ?_
    testsExact := fun _ _ _ => rfl
    readTestCoverage := ?_
    governingExact := ?_
    rootExact := fun r s ha => Binding.authentic_root_exact S (cfg.policies M) r s ha
    provenance := ?_ }, rfl⟩
  · intro r L before root after j eq hj
    subst L
    exact (Binding.entry_clocks S (cfg.policies M) r before after root j hj).1
  · intro r L before root after j eq hj
    subst L
    exact (Binding.entry_clocks S (cfg.policies M) r before after root j hj).2.1
  · intro r L before root after j eq hj
    subst L
    exact (Binding.entry_clocks S (cfg.policies M) r before after root j hj).2.2
  · intro r v i e hv he
    have bounds := Binding.event_bounds S A V cfg C K H.advertisement M hM r v i e hv he
    have candidate := Binding.event_candidate S cfg M r hv.1 hv.2 v i e he
    have logs := Binding.event_installed_logs S cfg M (C.serves M hM) K.service binding r v i e he
    exact ⟨bounds.1, bounds.2, candidate.1, candidate.2.1,
      Binding.event_predecessor_log S cfg M r hv.1 hv.2 v i e he, logs.1, logs.2,
      Binding.event_verdict S cfg M r v i e he, candidate.2.2.1, candidate.2.2.2⟩
  · intro r g v i _ _ _ hg
    exact Binding.read_test_coverage S cfg M r g v i hg
  · intro r v i
    refine ⟨?_, fun s hs => Binding.governing_chain S (cfg.policies M) r v i s hs⟩
    intro hv
    simpa only [heq] using Binding.governing_logs_clean_all S (cfg.policies M)
      r hv.1 hv.2 Q K.service bind v i
  · intro r s ha
    have result := Binding.authentic_provenance S (cfg.policies M) Q K.service bind r s ha
    change (s.snapshot.index = 0 ∧ s.ledger = [] ∧ s.log = [] ∧
      s.snapshot.weights = Valset.pull r.2.key
        ((cfg.policies M (Fintype.card V)).policy.captured
          (cfg.policies M (Fintype.card V)).policy.init)) ∨
      (s.snapshot.index = ((cfg.policies M (Fintype.card V)).policy.snapshot s.log).1 ∧
        s.snapshot.weights = Valset.pull r.2.key
          ((cfg.policies M (Fintype.card V)).policy.snapshot s.log).2) at result
    rw [heq] at result
    exact result

theorem valset_bindings : ValsetBindings := by
  intro S A V _ _ cfg C K H
  have extraction : Valset.DynamicExtractionFaithful C (AsChainShape.dynamicAdapter S cfg C) := by
    intro M hM
    exact ⟨AsChainShape.engine_pinned S cfg M, Binding.execution_binding S A V cfg C K H M hM⟩
  refine ⟨extraction, ?_⟩
  intro M hM
  refine ⟨Binding.execution_binding S A V cfg C K H M hM, ?_, ?_, ?_,
    Binding.adequate S (cfg.policies M)⟩
  · intro r hv _
    by_cases hc : (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Excuse r
    · exact Or.inr hc
    · exact Or.inl (Binding.bind_clean S A V cfg C K H.advertisement M hM r hv hc)
  · intro r hv _
    by_cases hc : (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Excuse r
    · exact Or.inr hc
    · exact Or.inl (Binding.read_binding_clean S (cfg.policies M) r hv hc)
  · intro r hv _
    by_cases hc : (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Excuse r
    · exact Or.inr hc
    · exact Or.inl (Binding.path_binding_clean S (cfg.policies M) r hv hc)

theorem guard_idle : GuardIdle := by
  intro S V _ _ cfg C F M _ W _ _ r hv
  exact Guard.engine_guardIdle S _ r.2 hv

end Consensus.Goldilocks.Dynasty
end
