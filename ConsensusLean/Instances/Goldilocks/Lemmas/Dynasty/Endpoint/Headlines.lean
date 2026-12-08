module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements
import ConsensusLean.Lemmas.Problem.Valset.Targets
import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Targets
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Targets
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.RequestProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.Targets
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Run.Targets
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Realizable.Lift

public section

/-! # Dynasty headlines

The obligations assemble from the dynasty targets and the stock contract facts; correctness
follows by the dynamic Review statement, and the per-run form by moving the model's failed
bindings out of validity (`Valset.DynamicBehaviour.with_excuses`). The witness rows and the
deposit run come from the run facts they consume: run coverage, request provenance (the
binding lemmas `authentic_request_submitted` and `final_request_submitted`), healthy
liveness, final transaction liveness (healthy liveness through the payload bridge) and change
liveness. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Blocks

private theorem request_provenance : Realizable.RequestProvenance := by
  refine Realizable.requestProvenance_iff.mpr ?_
  intro S V _ _ epochOf r hv _ hc hrel
  exact ⟨fun s ha x t hm => Binding.authentic_request_submitted S epochOf r hv hc hrel s ha hm,
    fun g u k x t _ _ hm => Binding.final_request_submitted S epochOf r hv hc hrel g u k hm⟩

private theorem final_tx_live : Realizable.FinalTxLive := by
  refine Realizable.finalTxLive_iff.mpr ?_
  intro S A V _ _ cfg K H idx gst
  rintro ⟨E, rho⟩ hv ⟨hH, hB, hp⟩
  have trace : ((WSys (AsChainShape.dynamicAdapter S cfg).shape V).trace ⟨E, rho⟩) =
      (chainTrace rho).map ledgerOf := ledgerTrace rho
  simp only [trace]
  exact (healthy_live S A V cfg K H .final .finalized rfl idx gst ⟨E, rho⟩ hv
    ⟨hH, hB, hp⟩).imp
    (proposalLive_txLive hv (Obligations.meetsObligations_admissible S A).catchUp_pos
      (psync_of_sys hH.1) (gst_le_heal _ rho .final idx gst)) id

theorem dynamic_meets_obligations : DynamicMeetsObligations := by
  intro S A V _ _ cfg K H
  obtain ⟨fidelity, execution, bind, schedule, reads, paths, adequate⟩ :=
    valset_bindings S A V cfg K H
  refine ⟨?_, schedule⟩
  exact
    { admissible := Obligations.meetsObligations_admissible S A
      serves := Or.inl rfl
      claims := chain_claims S A V cfg K H
      progressFits := progress_fits S A V cfg K
      progressTolerant := Obligations.meetsObligations_progressTolerant S A
      guardIdle := guard_idle S V cfg
      fidelity := fidelity
      integrity := fun _ _ _ => Or.inl H.integrity
      final := rfl
      adequate := adequate
      stamps := stamps S A V cfg K H
      binding := bind
      reads := reads
      paths := paths
      changeLiveness := change_liveness S A V cfg K H
      active := Realizable.witness_rows_of run_coverage request_provenance S A V cfg K H
      nonVacuous := Realizable.deposit_run_of run_coverage request_provenance
        valset_bindings healthy_live final_tx_live change_liveness S A V cfg K H }

theorem dynamic_goldilocks_correct : DynamicGoldilocksCorrect := by
  intro S A V _ _ cfg K H
  have h := dynamic_meets_obligations S A V cfg K H
  exact ⟨h.1.fidelity, Obligations.meetsObligations_optimalFaultTolerance S A,
    Review.dynamic_obligations_sufficient _ _ h.1, h.2⟩

theorem dynamic_goldilocks_correct_with_excuses : DynamicGoldilocksCorrectWithExcuses := by
  intro S A V _ _ cfg K H
  have h := dynamic_meets_obligations S A V cfg K H
  have hc := Review.dynamic_obligations_sufficient _ _ h.1
  exact ⟨h.1.fidelity, h.2, hc.rows.laws, fun r hs => hc.toDynamicBehaviour.with_excuses r hs,
    hc.adequate, fun hn => ⟨hc.realizable hn, hc.nonVacuous hn⟩⟩

end Consensus.Goldilocks.Dynasty
end
