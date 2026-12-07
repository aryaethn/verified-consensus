module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements

@[expose] public section

namespace Consensus.Goldilocks.Dynasty
noncomputable section
open Shape
open Goldilocks.AsChainShape (Setup)

/-- Marker recurrence at the advertised interval, under the explicit dynamic premises. -/
def HandoffLiveAt : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A), DynamicPremises S A V cfg C K →
    ∀ M ∈ C.supports,
      let F := AsChainShape.dynamicAdapter S cfg C
      Valset.HandoffLive (WSys (F.shape M) V) (F.interface M)
        (shapeProgress (Shape.unweighted (F.shape M)) V) K.toCapabilityContract.base K.service

/-- Every supported request is processed by each ready governing reader at its deadline. -/
def AdoptionAt : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A), DynamicPremises S A V cfg C K →
    ∀ M, ∀ h : M ∈ C.supports,
      let F := AsChainShape.dynamicAdapter S cfg C
      Valset.Adoption (WSys (F.shape M) V) M (C.serves M h) (F.interface M)
        (shapeProgress (Shape.unweighted (F.shape M)) V) K.toCapabilityContract.base K.service

/-- Canonical entry clocks are faithful on the same healthy, budgeted run. -/
def Stamps : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A), DynamicPremises S A V cfg C K →
    ∀ M ∈ C.supports, ∀ gst,
      let F := AsChainShape.dynamicAdapter S cfg C
      let sys := WSys (F.shape M) V
      sys.Holds (fun r => sys.Healthy (shapeProgress (Shape.unweighted (F.shape M)) V).toExternal
        K.toCapabilityContract.base gst r ∧ Valset.FGObservationBudget sys (F.interface M) r)
        (Valset.FaithfulStamps sys (F.interface M) K.service)

end
end Consensus.Goldilocks.Dynasty
end
