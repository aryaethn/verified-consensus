module
public import ConsensusLean.Dynamic.Spec.Shape

@[expose] public section

/-! # Optional validator-set capability targets

These are statements only. They get their pairs in ConsensusLeanTest/ReviewAxioms
when the source theorems land. -/

namespace Consensus.Review

section Valset

open Consensus.Valset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Dynamic L2 sufficiency supplements the stock review statement. -/
def DynamicObligationsSufficient {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : CapabilityContract Blocks.ProgressReq) : Prop :=
  DynamicShapeObligations C F K → ∀ M, ∀ h : M ∈ C.supports,
    DynamicCorrect (Shape.WSys (F.shape M) V)
      (Shape.shapeProgress (Shape.unweighted (F.shape M)) V)
        K.base M (C.serves M h) (F.interface M) K.service
        (F.execution M)

/-- Restrict behavioural claims, retaining global adequacy and witnesses. -/
def DynamicObligationsSufficientOn {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : CapabilityContract Blocks.ProgressReq)
    (R : EnvPoint V → Prop) : Prop :=
  DynamicShapeObligations C F K R → ∀ M, ∀ h : M ∈ C.supports,
    DynamicCorrectOn (Shape.WSys (F.shape M) V)
      (Shape.shapeProgress (Shape.unweighted (F.shape M)) V)
      K M (C.serves M h) (F.interface M) (F.execution M) R

/-- Weighted realizability is an explicit activity obligation, not a consequence
of stock fit and tolerance alone. -/
def DynamicRegimesRealizable {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : Contract Blocks.ProgressReq) : Prop :=
  K.params.Room (Fintype.card V) →
    ∀ M, M ∈ C.supports → DynamicActive O (F.shape M) (F.interface M) K

/-- Certification pins eligible tests and accepted checkpoints to fixed engine
readers and requires a binding of the same execution data. -/
def DynamicExtractionFaithful {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) : Prop :=
  Valset.DynamicExtractionFaithful C F

end Valset

end Consensus.Review

end
