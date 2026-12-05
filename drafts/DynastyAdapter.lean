module
public import ConsensusLean.Instances.Goldilocks.AsChainShape.Dynasty
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations

/-! Integration draft against the assigned key-slot signatures, not a library root.
It intentionally awaits the key-slot signature migration before elaboration. The concrete
interface gains `runKey r := r.2.key` in the same integration. No generic declarations
are shadowed here, and no placeholder proof certifies extraction or signer binding. -/

public section

namespace Consensus.Goldilocks.Dynasty.AsChainShape

open Blocks Shape Model
open Goldilocks.AsChainShape (Setup schema Info)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Fixed operational execution metadata, including a global slot-signature reader.
The signature reader is not a proof of transaction authentication or submission. -/
noncomputable def execution (S : Setup) (cfg : AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V)) :
    Valset.ExecutionData (Shape.Sys
      (goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V) where
  decoder := decoder S (cfg.policies M)
  actualBlock r root := ∃ hn : 1 ≤ Fintype.card V,
    (heldBlock S _ r hn root).isSome ∧ root ≠ S.genesisRoot
  blockTime := blockTime S (cfg.policies M)
  finalizedPrefix := finalizedPrefix S (fun n => (cfg.policies M n).toFGPolicy)
  finalizedSlot r root := (decoder S (cfg.policies M) r).slot
    ((finalizedPrefix S _ r root).getLastD S.genesisRoot)
  eligibleTest r v i e := e ∈
    (engineReadouts S (fun n => (cfg.policies M n).toFGPolicy) V).consumed r v i
  acceptedCheckpoint :=
    (engineReadouts S (fun n => (cfg.policies M n).toFGPolicy) V).acceptance
  signed := cfg.signed M

/-- Every field is the policy-built concrete implementation, not a free family or
an interface supplied independently of the actual transition. -/
noncomputable def dynamicAdapter (S : Setup) (cfg : AdapterConfig V)
    (C : Valset.Advertisement V) : Valset.DynamicShapeAdapter schema Info V C where
  shape M := goldilocks S (fun n => (cfg.policies M n).toFGPolicy)
  engine M := engineReadouts S (fun n => (cfg.policies M n).toFGPolicy) V
  interface M := interface S (cfg.policies M)
  execution M := execution S cfg M

/-- This pin proves reader identity only. ExecutionBinding, including both-source
Bound, remains a separate proof obligation. The unchanged ConsentedSubmitted run
premise supplies the mapped-owner submission convention; RequestIntegrity retains
the fixed slot verifier. No signerBinding field or extra run conjunct is added,
and neither convention is derived from protocol Unforgeable. -/
theorem engine_pinned (S : Setup) (cfg : AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V)) :
    (engineReadouts S (fun n => (cfg.policies M n).toFGPolicy) V).Pinned
      (interface S (cfg.policies M)) (execution S cfg M) := by
  exact ⟨fun _ => rfl, (fun _ _ _ => ⟨rfl, rfl⟩),
    (fun _ _ _ _ => Iff.rfl), fun _ _ _ _ => rfl⟩

end Consensus.Goldilocks.Dynasty.AsChainShape

namespace Consensus.Goldilocks.Dynasty

noncomputable section

open Blocks Shape
open Goldilocks.AsChainShape (Setup schema)

/-- The class, public service and operational configuration are fixed before
correctness is asserted. Unsupported policies still build the same total shape. -/
def DynamicMeetsObligations (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (C : Valset.Advertisement V) (K : Valset.CapabilityContract ProgressReq) : Prop :=
  K.base = goldilocksContract A (contract_coefficients S A) ∧
  Valset.DynamicShapeObligations C (AsChainShape.dynamicAdapter S cfg C) K

/-- Concrete optional headline: fixed class, policy-built shape, progress and
service; arbitrary validator types and per-run PKIs remain quantified by the system. -/
def DynamicGoldilocksCorrect (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (C : Valset.Advertisement V) (K : Valset.CapabilityContract ProgressReq) : Prop :=
  K.advertisement V = some C ∧
  K.base = goldilocksContract A (contract_coefficients S A) ∧
  Valset.DynamicExtractionFaithful C (AsChainShape.dynamicAdapter S cfg C) ∧
  (goldilocksContract A (contract_coefficients S A)).params.OptimalFaultTolerance ∧
  ∀ M, ∀ h : M ∈ C.supports,
    let F := AsChainShape.dynamicAdapter S cfg C
    Valset.DynamicCorrect (Shape.Sys (F.shape M) V) (shapeProgress (F.shape M) V)
      (goldilocksContract A (contract_coefficients S A)) M (C.serves M h)
      (F.interface M) K.service (F.execution M)

/-- Actual compiled structural validity and binding failure only. Extraction,
global laws, adequacy and clean realizability are not hidden by the disjunction. -/
def DynamicGoldilocksCorrectWithExcuses (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (C : Valset.Advertisement V) (K : Valset.CapabilityContract ProgressReq) : Prop :=
  K.advertisement V = some C ∧
  K.base = goldilocksContract A (contract_coefficients S A) ∧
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

end

end Consensus.Goldilocks.Dynasty

end
