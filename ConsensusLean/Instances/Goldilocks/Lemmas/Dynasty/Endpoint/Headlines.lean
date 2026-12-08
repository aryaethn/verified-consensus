module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements
import ConsensusLean.Lemmas.Problem.Valset.Targets
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Targets
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Targets
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.Targets
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Realizable.Targets

public section

/-! # Dynasty headlines

The obligations assemble from the dynasty targets and the stock contract facts; correctness
follows by the dynamic Review statement, and the per-run form by moving the model's failed
bindings out of validity (`Valset.DynamicBehaviour.with_excuses`). -/

namespace Consensus.Goldilocks.Dynasty

theorem dynamic_meets_obligations : DynamicMeetsObligations := by
  intro S A V _ _ cfg C K H
  obtain ⟨fidelity, bindings⟩ := valset_bindings S A V cfg C K H
  exact
    { advertisement := H.advertisement
      admissible := Obligations.meetsObligations_admissible S A
      serves := Or.inl rfl
      claims := chain_claims S A V cfg C K H
      progressFits := progress_fits S A V cfg C K
      progressTolerant := Obligations.meetsObligations_progressTolerant S A
      guardIdle := guard_idle S V cfg C
      fidelity := fidelity
      integrity := fun M hM _ _ _ => Or.inl (H.integrity M hM)
      final := rfl
      adequate := fun M hM => (bindings M hM).2.2.2.2
      stamps := stamps S A V cfg C K H
      binding := fun M hM => (bindings M hM).2.1
      reads := fun M hM => (bindings M hM).2.2.1
      paths := fun M hM => (bindings M hM).2.2.2.1
      handoff := handoff_live S A V cfg C K H
      adoption := adoption S A V cfg C K H
      active := witness_rows S A V cfg C K H
      changes := changes_run S A V cfg C K H }

theorem dynamic_goldilocks_correct : DynamicGoldilocksCorrect := by
  intro S A V _ _ cfg C K H
  have h := dynamic_meets_obligations S A V cfg C K H
  exact ⟨h.fidelity, Obligations.meetsObligations_optimalFaultTolerance S A,
    fun M hM => Review.dynamic_obligations_sufficient C _ _ h M hM⟩

theorem dynamic_goldilocks_correct_with_excuses : DynamicGoldilocksCorrectWithExcuses := by
  intro S A V _ _ cfg C K H
  have h := dynamic_meets_obligations S A V cfg C K H
  refine ⟨h.fidelity, fun M hM => ?_⟩
  have hc := Review.dynamic_obligations_sufficient C _ _ h M hM
  exact ⟨hc.rows.laws, fun r hs => hc.toDynamicBehaviour.with_excuses r hs, hc.adequate,
    fun hn => ⟨hc.realizable hn, hc.changes hn⟩⟩

end Consensus.Goldilocks.Dynasty
end
