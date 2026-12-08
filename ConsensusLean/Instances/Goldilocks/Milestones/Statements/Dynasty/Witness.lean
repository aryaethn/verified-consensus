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
    (cfg : AsChainShape.AdapterConfig V)
    (K : DynamicContract S A), DynamicPremises S A V cfg K →
    K.toCapabilityContract.base.params.Room (Fintype.card V) →
    let F := AsChainShape.dynamicAdapter S cfg
    Valset.DynamicActive schema F.shape F.interface K.toCapabilityContract.base

/-- Non-vacuity: one clean healthy run on which a fresh positive deposit is finalized and
applied by a ready reader's governing table after its change deadline. -/
def DepositRun : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V)
    (K : DynamicContract S A), DynamicPremises S A V cfg K →
    K.toCapabilityContract.base.params.Room (Fintype.card V) →
    let F := AsChainShape.dynamicAdapter S cfg
    let sys := WSys F.shape V
    ∃ r, sys.Valid r ∧ ¬ sys.Excuse r ∧
      Valset.DepositRealized sys F.interface
        (shapeProgress (Shape.unweighted F.shape) V) K.toCapabilityContract.base K.service r

end
end Consensus.Goldilocks.Dynasty
end
