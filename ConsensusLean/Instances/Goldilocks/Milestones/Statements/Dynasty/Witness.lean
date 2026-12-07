module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements

@[expose] public section

namespace Consensus.Goldilocks.Dynasty
noncomputable section
open Shape
open Goldilocks.AsChainShape (Setup schema)

/-- All seven same-run budgeted activity clauses and the bad-proposer witness. -/
def WitnessRowsAll : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A), DynamicPremises S A V cfg C K →
    K.toCapabilityContract.base.params.Room (Fintype.card V) →
    ∀ M ∈ C.supports,
      let F := AsChainShape.dynamicAdapter S cfg C
      Valset.DynamicActive schema (F.shape M) (F.interface M) K.toCapabilityContract.base

/-- Actual authorized-request adoption and changed captured weights, on one clean run. -/
def ChangesRun : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A), DynamicPremises S A V cfg C K →
    K.toCapabilityContract.base.params.Room (Fintype.card V) →
    ∀ M, ∀ h : M ∈ C.supports,
      let F := AsChainShape.dynamicAdapter S cfg C
      let sys := WSys (F.shape M) V
      ∃ r, sys.Valid r ∧ ¬ sys.Excuse r ∧
        Valset.Changes sys M (C.serves M h) (F.interface M)
          (shapeProgress (Shape.unweighted (F.shape M)) V) K.toCapabilityContract.base r

end
end Consensus.Goldilocks.Dynasty
end
