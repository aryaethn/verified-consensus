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
    (cfg : AsChainShape.AdapterConfig V)
    (K : DynamicContract S A), DynamicPremises S A V cfg K →
    let F := AsChainShape.dynamicAdapter S cfg
    HandoffLive (WSys F.shape V) F.interface
      (shapeProgress (Shape.unweighted F.shape) V) K.toCapabilityContract.base K.handoffInterval

/-- Every finalized request is applied by each ready reader's governing tables by the
advertised change deadline. -/
def ChangeLivenessAt : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V)
    (K : DynamicContract S A), DynamicPremises S A V cfg K →
    let F := AsChainShape.dynamicAdapter S cfg
    Valset.ChangeLiveness (WSys F.shape V) F.interface
      (shapeProgress (Shape.unweighted F.shape) V) K.toCapabilityContract.base K.service

/-- Canonical entry clocks are faithful on the same healthy, budgeted run. -/
def Stamps : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V)
    (K : DynamicContract S A), DynamicPremises S A V cfg K →
    ∀ gst,
    let F := AsChainShape.dynamicAdapter S cfg
    let sys := WSys F.shape V
    sys.Holds (fun r => sys.Healthy (shapeProgress (Shape.unweighted F.shape) V).toExternal
      K.toCapabilityContract.base gst r ∧ Valset.FGObservationBudget sys F.interface r)
      (Valset.FaithfulStamps sys F.interface K.service)

end
end Consensus.Goldilocks.Dynasty
end
