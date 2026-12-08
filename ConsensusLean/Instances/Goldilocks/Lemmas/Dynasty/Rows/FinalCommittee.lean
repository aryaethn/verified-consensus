module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedFinalTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The final query's committees as a time-indexed committee

The stock committee consumers read a committee indexed by time at each slot
start. The final query's run committee is that committee: at each slot start it
is the vote committee, and its healthy fault bound holds from GST onward. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- The final query's run committees, read at each slot start, are its vote
committees: the stock committee consumers' facts and their `βK = 1/2` fault
bound from GST through the horizon hold for this time-indexed committee. -/
theorem final_committee_faults (Q : HealthyQueryAt S A V cfg M cap) :
    Compose.Growing.CommitteeFacts Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (Generic.dictOfTime Q.params (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2)) ∧
    Generic.CommitteeFaultsUpTo (P := Q.params.toParams) (1 / 2)
      (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2)
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst Q.run.2.horizon := by
  have hdict : Generic.dictOfTime Q.params
      (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2) =
      voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 := by
    have eta : ∀ K : AC.CommitteeDict (Fintype.card V), K = ⟨K.committee⟩ := fun _ => rfl
    refine (eta _).trans ((congrArg AC.CommitteeDict.mk (funext fun r => ?_)).trans (eta _).symm)
    rw [final_voteK_eq_runCommittee Q r]
    simp only [Generic.dictOfTime]
    congr 2
  refine ⟨hdict ▸ native_committeeFacts S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2
    Q.hn Q.valid Q.noCollision, ?_⟩
  intro t d hg ht _ hd hne
  have h := final_runCommittee_fraction Q hg ht hd hne
  have h' : (2 : ℚ) * ((↑(NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2 t) :
      Set (Fin (Fintype.card V))) ∩ {y | Q.run.2.key y ∉ Q.run.2.faultyAt d}ᶜ).ncard <
      (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2 t).card := by exact_mod_cast h
  change _ < 1 / 2 * _
  linarith

end Consensus.Goldilocks.Dynasty.FinalProgress
end
