module
public import ConsensusLean.Spec.Shape.Obligations
public import ConsensusLean.Spec.Shape.OnRuns
public import ConsensusLean.Spec.Shape.Active
public import ConsensusLean.Spec.Model.Served
public import ConsensusLean.Spec.Shape.Valset

@[expose] public section

/-! # The review statements

The statements a reviewer reads, as `Prop` definitions; no theorem lives here. Each body is
exactly the type of an existing theorem (binder for binder), and
`Solution.lean` proves each one by that theorem. `ConsensusLeanTest/ReviewAxioms.lean`
checks that each definition's body is alpha-equal to its theorem's type, and the comparator
(`comparator.json`, CI) checks the proofs against these statements built from Spec alone.

`ObligationsSufficient` is *the* review statement and `ObligationsSufficientOn` its form on a class
of runs (at constant faults, the static adversary); `RegimesRealizable`, `LogFaithful` and
`HeldIffServed` are the secondary statements that `CorrectProtocol` does not imply. -/

namespace Consensus.Review

open Consensus.Shape Consensus.Model Consensus.Blocks

/-- **The review statement (L2 ⇒ L0).** Every shape instance that meets its obligations is a correct
protocol (L0 `CorrectProtocol`) for every finite validator type. Exactly the type of
`Consensus.Shape.ShapeObligations.correct`. -/
def ObligationsSufficient : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    {F : ChainShapeFamily O Info} {K : Contract ProgressReq}, ShapeObligations F K →
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocol (sysOf O (compiled F) V) (shapeProgress F V) K

/-- **The review statement on a class of runs.** For every predicate `Q` on environment points,
every shape instance that meets its obligations on the runs whose point satisfies `Q`
(`ShapeObligationsOn`) is a correct protocol on those runs (`CorrectProtocolOn`: the property table
there, with the adequacy and realizability of the whole system) for every finite validator type. At
`Q = fun _ p => p.ConstantFaults` it implies the review statement of the static adversary at full
strength, plus the adequacy and realizability (growth witnesses included) of the whole growing-fault
system. Exactly the type of `Consensus.Shape.ShapeObligationsOn.correct`. -/
def ObligationsSufficientOn : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    {F : ChainShapeFamily O Info} {K : Contract ProgressReq} (Q : ∀ V : Type, EnvPoint V → Prop),
    ShapeObligationsOn F K Q → ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocolOn (sysOf O (compiled F) V) (shapeProgress F V) K (Q V)

/-- L2 beyond `CorrectProtocol`: with a validator count satisfying `Params.Room`,
a family whose progress fits its skeleton and
an admissible, progress-tolerant contract have active witnesses, including the bad-proposer witness
that gives `ProgressTolerant` its meaning (`RealizableActive.badProposer`). `ShapeObligations F K`
carries the three premises as fields. Exactly the type of `Consensus.Shape.regimes_realizable`. -/
def RegimesRealizable : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    (F : ChainShapeFamily O Info) (K : Contract ProgressReq),
    K.params.Admissible → ProgressFits K F → ProgressTolerant O K →
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      K.params.Room (Fintype.card V) → RealizableActive F K V

/-- L1: the system's log is the engine's communication. Exactly the type of
`Consensus.Model.sysOf_log_faithful`. -/
def LogFaithful : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    (r : (sysOf O F V).Run),
    (∀ v o t, ((sysOf O F V).log r).sent v ⟨r.1, o⟩ t ↔ r.2.releases v o t) ∧
    (∀ v o t, ((sysOf O F V).log r).recv v ⟨r.1, o⟩ t ↔ r.2.receives v o t) ∧
    (∀ v m t, ((sysOf O F V).log r).sent v m t ∨ ((sysOf O F V).log r).recv v m t →
      ∃ o, m = ⟨r.1, o⟩) ∧
    ((sysOf O F V).log r).inbox = r.2.inbox

/-- L1: on valid runs, for a node honest at the deadline and deadlines in the horizon, L0 `Held`
is engine `Run.Served`. Exactly the type of `Consensus.Model.Run.held_iff_served`. -/
def HeldIffServed : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O} {E : Env V}
    (rho : Run F E), rho.ExecutionValid → ∀ (o : (protoOf F E).Object) {w : V} {d : Time},
    w ∉ rho.faultyAt d → d ≤ rho.horizon →
      (CommLog.Held rho.point rho.log w o d ↔ rho.Served w o d)

section Valset

open Consensus.Valset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Dynamic L2 sufficiency supplements the stock review statement. -/
def DynamicObligationsSufficient {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : CapabilityContract Blocks.ProgressReq) : Prop :=
  DynamicShapeObligations C F K → ∀ M, ∀ h : M ∈ C.supports,
    DynamicCorrect (Model.sysOf O (Shape.compiled (F.shape M)) V)
      (Shape.shapeProgress (F.shape M) V) K.base M (C.serves M h) (F.interface M) K.service
        (F.execution M)

/-- Restrict behavioural claims, retaining global adequacy and witnesses. -/
def DynamicObligationsSufficientOn {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : CapabilityContract Blocks.ProgressReq)
    (R : EnvPoint V → Prop) : Prop :=
  DynamicShapeObligations C F K R → ∀ M, ∀ h : M ∈ C.supports,
    DynamicCorrectOn (Shape.Sys (F.shape M) V) (Shape.shapeProgress (F.shape M) V)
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
