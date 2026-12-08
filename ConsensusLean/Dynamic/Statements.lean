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
    [DecidableEq Info] [Countable Info]
    (F : DynamicShapeAdapter O Info V) (K : CapabilityContract Blocks.ProgressReq) : Prop :=
  DynamicShapeObligations F K →
    DynamicCorrect (Shape.WSys F.shape V)
      (Shape.shapeProgress (Shape.unweighted F.shape) V)
        K.base F.interface K.service F.execution

/-- Restrict behavioural claims, retaining global adequacy and witnesses. -/
def DynamicObligationsSufficientOn {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info]
    (F : DynamicShapeAdapter O Info V) (K : CapabilityContract Blocks.ProgressReq)
    (R : EnvPoint V → Prop) : Prop :=
  DynamicShapeObligations F K R →
    DynamicCorrectOn (Shape.WSys F.shape V)
      (Shape.shapeProgress (Shape.unweighted F.shape) V)
      K F.interface F.execution R

/-- Weighted realizability is an explicit activity obligation, not a consequence
of stock fit and tolerance alone. -/
def DynamicRegimesRealizable {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info]
    (F : DynamicShapeAdapter O Info V) (K : Contract Blocks.ProgressReq) : Prop :=
  K.params.Room (Fintype.card V) → DynamicActive O F.shape F.interface K

/-- Certification pins eligible tests, accepted checkpoints and governing tables to fixed
engine readers and requires a binding of the same execution data. -/
def DynamicExtractionFaithful {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (F : DynamicShapeAdapter O Info V) : Prop :=
  Valset.DynamicExtractionFaithful F

end Valset

end Consensus.Review

end
