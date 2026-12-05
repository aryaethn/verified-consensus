module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.Goldilocks.AsChainShape.Dynasty

@[expose] public section

/-! # Pending dynasty headlines

These trusted statements are not yet proved and are outside the Challenge/Solution endpoint.
-/

namespace Consensus.Goldilocks.Dynasty

noncomputable section

open Blocks Shape
open Goldilocks.AsChainShape (Setup schema)

/-- The dynamic extension chooses only service and advertisement data. The stock
Goldilocks base, including its admitted deep indices, is fixed definitionally. -/
structure DynamicContract (S : Setup) (A : ContractAssumptions S) where
  service : Valset.Service (goldilocksContract A (contract_coefficients S A)).Idx
  advertisement : (V : Type) → [Fintype V] → [DecidableEq V] →
    Option (Valset.Advertisement V) := fun _ => none
  serviceBinding : ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Valset.Advertisement V),
    advertisement V = some C → ∀ M (h : M ∈ C.supports),
      Nonempty (Valset.ServiceBinding M (C.serves M h) service)

/-- Assemble the capability contract without an equality premise or index cast. -/
abbrev DynamicContract.toCapabilityContract {S : Setup} {A : ContractAssumptions S}
    (K : DynamicContract S A) : Valset.CapabilityContract ProgressReq where
  base := goldilocksContract A (contract_coefficients S A)
  service := K.service
  advertisement := K.advertisement
  serviceBinding := K.serviceBinding

/-- Local prototype: four final-latency intervals with their reserves, in ΔAC units.
Indexed by the same outer proposer gap as final progress. The conservative bound
still needs its handoff proof and owner approval before freezing. -/
def handoffBound (S : Setup) (A : ContractAssumptions S)
    (idx : {X : ℕ+ // DeepAdmits S A X}) : Nat :=
  4 * (contract_latency S A .final idx.val + 1)

/-- Local prototype premises. The service binding supplies the actual per-prefix,
unit-aware gateAndDrainBound law, not a scalar comparison to a proposition.
HandoffLive and Adoption remain conclusions of the dynamic claims. -/
structure DynamicPremises (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (C : Valset.Advertisement V) (K : DynamicContract S A) : Prop where
  advertisement : K.advertisement V = some C
  handoff : ∀ idx, handoffBound S A idx ≤ K.service.handoffInterval idx
  epoch : ∀ M ∈ C.supports, ∀ s, (cfg.policies M (Fintype.card V)).epochOf s =
    4 * s / K.service.epochDuration
  integrity : ∀ M, M ∈ C.supports →
    Valset.RequestIntegrity M (AsChainShape.execution S cfg M)

/-- The class, public service and operational configuration are fixed before
correctness is asserted. Unsupported policies still build the same total shape. -/
def DynamicMeetsObligationsAt (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (C : Valset.Advertisement V) (K : DynamicContract S A) : Prop :=
  Valset.DynamicShapeObligations C (AsChainShape.dynamicAdapter S cfg C) K.toCapabilityContract

/-- Concrete optional headline: fixed class, policy-built shape, progress and
service; arbitrary validator types and per-run PKIs remain quantified by the system. -/
def DynamicGoldilocksCorrectAt (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (C : Valset.Advertisement V) (D : DynamicContract S A) : Prop :=
  let K := D.toCapabilityContract
  Valset.DynamicExtractionFaithful C (AsChainShape.dynamicAdapter S cfg C) ∧
  K.base.params.OptimalFaultTolerance ∧
  ∀ M, ∀ h : M ∈ C.supports,
    let F := AsChainShape.dynamicAdapter S cfg C
    Valset.DynamicCorrect (Shape.Sys (F.shape M) V) (shapeProgress (F.shape M) V)
      K.base M (C.serves M h)
      (F.interface M) K.service (F.execution M)

/-- Actual compiled structural validity and binding failure only. Extraction,
global laws, adequacy and clean realizability are not hidden by the disjunction. -/
def DynamicGoldilocksCorrectWithExcusesAt (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (C : Valset.Advertisement V) (D : DynamicContract S A) : Prop :=
  let K := D.toCapabilityContract
  Valset.DynamicExtractionFaithful C (AsChainShape.dynamicAdapter S cfg C) ∧
  ∀ M, ∀ h : M ∈ C.supports,
    let F := AsChainShape.dynamicAdapter S cfg C
    let S := Shape.Sys (F.shape M) V
    let X := shapeProgress (F.shape M) V
    S.Laws ∧ (∀ r : S.Run, r.2.StructuralValid →
      Valset.DynamicBehaviour (S.atRun r) (X.atRun r) K.base M (C.serves M h)
        ((F.interface M).atRun r) K.service ((F.execution M).atRun r) ∨ r.2.BindingFailure) ∧
    Valset.Adequate S X (F.interface M) ∧
    (K.base.params.Room (Fintype.card V) →
      Valset.WitnessRows S X K.base (Valset.FGObservationBudget S (F.interface M))
        (fun r => Valset.PairBudget S (F.interface M) (S.aheadDur K.base r) r) ∧
      ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧
        Valset.Changes S M (C.serves M h) (F.interface M) X K.base r)

/-- Local universal prototype; the unresolved handoff bound prevents freezing it. -/
def DynamicMeetsObligations : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A),
    DynamicPremises S A V cfg C K → DynamicMeetsObligationsAt S A V cfg C K

/-- All implementations meeting the explicit premises, not an existential choice. -/
def DynamicGoldilocksCorrect : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A),
    DynamicPremises S A V cfg C K → DynamicGoldilocksCorrectAt S A V cfg C K

/-- The universal closure retains actual structural validity and binding excuses. -/
def DynamicGoldilocksCorrectWithExcuses : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A),
    DynamicPremises S A V cfg C K → DynamicGoldilocksCorrectWithExcusesAt S A V cfg C K

/-- Non-vacuity at the useful handoff bound, with at most one epoch of rounding
in the per-unit allowance. The supported policy has C1's genuine captured-weight
change at a committed handoff, separate from protocol correctness.
This is a statement only; a proof lane supplies its concrete inhabitants. -/
def DynamicPremisesRealizable : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V],
    0 < Fintype.card V →
    ∃ (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
      (K : DynamicContract S A),
      DynamicPremises S A V cfg C K ∧
      (∀ idx, K.service.handoffInterval idx = handoffBound S A idx) ∧
      (∀ idx, K.service.epochsPerChurnUnit idx * K.service.epochDuration ≤
        handoffBound S A idx + K.service.epochDuration) ∧
      ∃ (M : Valset.Policy (Valset.Slot V)) (h : M ∈ C.supports),
        ∃ pre x t mid epoch finalizedEpoch,
          Valset.Fresh M pre x ∧ (C.serves M h).due pre x t ≤ epoch ∧
          (M.snapshot (pre ++ [.request x t] ++ mid ++ [.handoff epoch finalizedEpoch])).2 ≠
            (M.snapshot (pre ++ mid ++ [.handoff epoch finalizedEpoch])).2

end

end Consensus.Goldilocks.Dynasty

end
