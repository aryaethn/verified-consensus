module
public import ConsensusLean.Dynamic.Spec.Correctness
public import ConsensusLean.Dynamic.Spec.Model
public import ConsensusLean.Spec.Shape.Obligations

/-! # Fixed engine readers for validator-set execution observations -/

@[expose] public section
namespace Consensus.Shape

/-- A chain shape with weighted observations, leaving the stock shape unchanged. -/
structure WChainShape (pub : Model.Public) (Out Info : Type)
    [DecidableEq Info] [Countable Info] extends ChainShape pub Out Info where
  weights : StateWeights (Fin pub.n) Out State := {}

/-- A weighted shape at every population. -/
abbrev WChainShapeFamily (O : OutputSchema) (Info : Type)
    [DecidableEq Info] [Countable Info] := (pub : Model.Public) → WChainShape pub O.Id Info

/-- Compile the stock shape and forward consecutive-state observations. -/
abbrev compileW {pub : Model.Public} {Out Info : Type} [DecidableEq Info] [Countable Info]
    (S : WChainShape pub Out Info) : Model.WProtocol pub Out where
  toProtocol := compile S.toChainShape
  weights.observe i pre st := S.weights.observe i pre.1 st.1

/-- The weighted protocol family of a weighted shape family. -/
abbrev compiledW {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    (F : WChainShapeFamily O Info) : Model.WProtocolFamily O := fun pub => compileW (F pub)

/-- The underlying static shape family. -/
abbrev unweighted {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    (F : WChainShapeFamily O Info) : ChainShapeFamily O Info := fun pub => (F pub).toChainShape

/-- The weighted system of a shape; its static projection is exactly `sysOf`. -/
abbrev WSys {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    (F : WChainShapeFamily O Info) (V : Type) [Fintype V] [DecidableEq V] : WSystem V :=
  Model.wsysOf O (compiledW F) V

end Consensus.Shape

namespace Consensus.Valset
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]
variable {S : WSystem V}

/-- Model-owned state readers, supplied independently of the correctness
adapter. No validity predicate or event result is chosen by a proof witness. -/
structure EngineReadouts {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (F : Shape.WChainShapeFamily O Info)
    (V : Type) [Fintype V] [DecidableEq V] where
  events : (E : Env V) → (key : Fin (Fintype.card V) ≃ V) →
    Model.Event V (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).Object →
    (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State →
    (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State → Set (TestEvent V)
  accepted : (E : Env V) → (key : Fin (Fintype.card V) ≃ V) →
    Model.Event V (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).Object →
    (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State →
    (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State → TestEvent V → Option Ledger
  adopted : (E : Env V) → V →
    (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State → Ledger
  /-- Current governing tables, with their applied sets, from fork-local engine state. -/
  governing : (E : Env V) → (key : Fin (Fintype.card V) ≃ V) → V →
    (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State → Set (Source V)

def EngineReadouts.consumed {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.WChainShapeFamily O Info}
    (R : EngineReadouts F V) (r : (Shape.WSys F V).Run) (v : V) : Nat → Set (TestEvent V)
  | 0 => ∅
  | i + 1 => match r.2.events[i]? with
    | none => ∅
    | some e => if e.node = v then
        R.events r.1 r.2.key e (r.2.stateBefore i v).st (r.2.stateBefore (i + 1) v).st
      else ∅

def EngineReadouts.acceptance {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.WChainShapeFamily O Info}
    (R : EngineReadouts F V) (r : (Shape.WSys F V).Run) (v : V) :
    Nat → TestEvent V → Option Ledger
  | 0, _ => none
  | i + 1, test => match r.2.events[i]? with
    | none => none
    | some e => if e.node = v then
        R.accepted r.1 r.2.key e (r.2.stateBefore i v).st (r.2.stateBefore (i + 1) v).st test
      else none

def EngineReadouts.Pinned {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.WChainShapeFamily O Info}
    (R : EngineReadouts F V) (I : Interface (Shape.WSys F V))
    (D : ExecutionData (Shape.WSys F V)) : Prop :=
  (∀ r, I.runKey r = r.2.key) ∧
  (∀ r v i, I.events r v i = R.consumed r v i ∧
    I.adoptedChain r v i = R.adopted r.1 v (r.2.stateBefore i v).st ∧
    I.governing r v i = R.governing r.1 r.2.key v (r.2.stateBefore i v).st) ∧
  (∀ r v i e, D.eligibleTest r v i e ↔ e ∈ R.consumed r v i) ∧
  ∀ r v i e, D.acceptedCheckpoint r v i e = R.acceptance r v i e

/-- Separate dynamic L2 target. The actual shape, compiled system, progress reader and
engine readers are fixed before the claim. There is no policy class: membership is
canonical. The engine reader implementation itself still needs concrete model review. -/
structure DynamicShapeAdapter (O : OutputSchema) (Info : Type)
    [DecidableEq Info] [Countable Info] (V : Type) [Fintype V] [DecidableEq V] where
  shape : Shape.WChainShapeFamily O Info
  engine : EngineReadouts shape V
  interface : Interface (Shape.WSys shape V)
  execution : ExecutionData (Shape.WSys shape V)

/-- Model-level extraction certification. This is a new target, NOT discharged
by supplying an arbitrary eligibleTest predicate. Promotion requires identifying
that predicate with actual engine/FG quorum consumption, before relying on it. -/
def DynamicExtractionFaithful {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (F : DynamicShapeAdapter O Info V) : Prop :=
  F.engine.Pinned F.interface F.execution ∧ ∃ B :
    ExecutionBinding (Shape.WSys F.shape V) F.interface, B.toExecutionData = F.execution

/-- Weighted, same-run L2 activity: seven budget-bearing L0 witness clauses,
plus the bad-proposer witness, with the budget on that very witness. -/
structure DynamicActive (O : OutputSchema) {Info : Type}
    [DecidableEq Info] [Countable Info] (F : Shape.WChainShapeFamily O Info)
    (I : Interface (Shape.WSys F V))
    (K : Contract Blocks.ProgressReq) : Prop where
  rows : WitnessRows (Shape.WSys F V) (Shape.shapeProgress (Shape.unweighted F) V) K
    (fun r => FGObservationBudget _ I r ∧ OwnerSubmitted _ I r)
    (fun r => PairBudget _ I ((Shape.WSys F V).aheadDur K r) r ∧ OwnerSubmitted _ I r)
    (fun cap idx start r => Shape.ProgressActive (Shape.unweighted F) K cap idx start r.2)
  badProposer : ∀ cap, (O.output cap).isSome → ∀ (a b gst : Time),
    1 < a → 1 < b → b ≤ (K.params.fgDelay : Time) * a → 0 ≤ gst →
    ∃ idx r, (Shape.WSys F V).WitnessAt a b r ∧
      (Shape.WSys F V).HealthyLive (Shape.shapeProgress (Shape.unweighted F) V) K
        cap idx gst r ∧ FGObservationBudget _ I r ∧ OwnerSubmitted _ I r ∧
      Shape.ProgressActive (Shape.unweighted F) K cap idx
        ((Shape.WSys F V).ready K gst r) r.2 ∧
      Shape.BadProposerEvery (Shape.unweighted F) K cap idx r.2

/-- Chain-level liveness and safety claims, not L0 correctness packaged as a
premise. Proposal inclusion is refined to transaction inclusion by the existing
payload bridge; weighted common-source accountability is an additional claim. -/
structure DynamicChainClaims {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (F : Shape.WChainShapeFamily O Info)
    (I : Interface (Shape.WSys F V))
    (K : Contract Blocks.ProgressReq) (R : EnvPoint V → Prop := fun _ => True) : Prop where
  outputValid : (Shape.WSys F V).HoldsAlways fun r => R ((Shape.WSys F V).pt r) →
    ∀ cap g, O.output cap = some g → Shape.OutputValid r.2 g
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → O.output c₁ = some g₁ →
    O.output c₂ = some g₂ → (Shape.WSys F V).HoldsAlways fun r => R ((Shape.WSys F V).pt r) →
      (Shape.chainTrace r.2).Nested g₁ g₂
  finalMonotone : ∀ g, O.output .final = some g → (Shape.WSys F V).HoldsAlways fun r =>
    R ((Shape.WSys F V).pt r) →
    (Shape.chainTrace r.2).Monotone g 0
  accountable : ∀ g, O.output .final = some g → (Shape.WSys F V).Holds
    (fun r => R ((Shape.WSys F V).pt r))
    (fun r => AccountablySafe _ I r K.params.α g)
  healthyLive : ∀ cap g, O.output cap = some g → ∀ idx gst, (Shape.WSys F V).Holds
    (fun r => R ((Shape.WSys F V).pt r) ∧
      (Shape.WSys F V).Healthy (Shape.shapeProgress (Shape.unweighted F) V).toExternal K gst r ∧
      FGObservationBudget _ I r ∧
      (Shape.WSys F V).prog (Shape.shapeProgress (Shape.unweighted F) V) K
        cap idx ((Shape.WSys F V).ready K gst r) ((Shape.WSys F V).pt r).horizon r)
    (fun r => Shape.ProposalLiveReady r.2 ((Shape.WSys F V).cDur K r) g
      ((Shape.WSys F V).heal K cap idx gst r) (K.params.latency cap idx))
  sleepySafe : ∀ cap g, (cap = .available ∨ cap = .stable) → O.output cap = some g →
    (Shape.WSys F V).Holds
      (fun r => R ((Shape.WSys F V).pt r) ∧
        (Shape.WSys F V).Sleepy (Shape.shapeProgress (Shape.unweighted F) V).toExternal K r ∧
        PairBudget _ I ((Shape.WSys F V).aheadDur K r) r)
      (fun r => (Shape.chainTrace r.2).ReadySafe ((Shape.WSys F V).cDur K r) g 0)
  sleepyLive : ∀ cap g, (cap = .available ∨ cap = .stable) → O.output cap = some g →
    ∀ idx, (Shape.WSys F V).Holds
      (fun r => R ((Shape.WSys F V).pt r) ∧
        (Shape.WSys F V).Sleepy (Shape.shapeProgress (Shape.unweighted F) V).toExternal K r ∧
        PairBudget _ I ((Shape.WSys F V).aheadDur K r) r ∧
        (Shape.WSys F V).prog (Shape.shapeProgress (Shape.unweighted F) V) K cap idx 0
          ((Shape.WSys F V).pt r).horizon r)
      (fun r => Shape.ProposalLiveReady r.2 ((Shape.WSys F V).cDur K r) g 0
        (K.params.latency cap idx))
  healedSafe : ∀ cap g, (cap = .available ∨ cap = .stable) → O.output cap = some g →
    ∀ idx gst, (Shape.WSys F V).Holds
      (fun r => R ((Shape.WSys F V).pt r) ∧
        (Shape.WSys F V).Healthy (Shape.shapeProgress (Shape.unweighted F) V).toExternal K gst r ∧
        FGObservationBudget _ I r ∧
        (Shape.WSys F V).prog (Shape.shapeProgress (Shape.unweighted F) V) K
          cap idx ((Shape.WSys F V).ready K gst r) ((Shape.WSys F V).heal K cap idx gst r) r)
      (fun r => (Shape.chainTrace r.2).ReadySafe ((Shape.WSys F V).cDur K r) g
        ((Shape.WSys F V).heal K cap idx gst r))
  persists : ∀ g, O.output .stable = some g → ∀ T b₀ b₁, (Shape.WSys F V).Holds
    (fun r => R ((Shape.WSys F V).pt r) ∧
      (Shape.WSys F V).Outage (Shape.shapeProgress (Shape.unweighted F) V).toExternal K T b₀ b₁ r ∧
      PairBudget _ I ((Shape.WSys F V).aheadDur K r) r)
    (fun r => (Shape.chainTrace r.2).ProtectedReadyFrom ((Shape.WSys F V).cDur K r) g
      (resilienceTarget O g) T ((Shape.WSys F V).recoveryAt K b₁ r))

structure DynamicShapeObligations {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (F : DynamicShapeAdapter O Info V)
    (K : CapabilityContract Blocks.ProgressReq)
    (R : EnvPoint V → Prop := fun _ => True) : Prop where
  admissible : K.base.params.Admissible
  serves : O.Serves
  claims : DynamicChainClaims F.shape F.interface K.base R
  progressFits : Shape.ProgressFits K.base (Shape.unweighted F.shape)
  progressTolerant : Shape.ProgressTolerant O K.base
  guardIdle : Shape.GuardIdleAlways (Shape.unweighted F.shape)
  fidelity : DynamicExtractionFaithful F
  /-- Request classification under an explicit environment convention, not
  request authentication: signed is not pinned and no safety row consumes this
  premise. L0 runKey is unpinned; fidelity's L2 Pinned fixes the actual key. -/
  integrity : (Shape.WSys F.shape V).Holds (ConsentedSubmitted _ F.interface)
    (fun _ => RequestIntegrity F.execution)
  final : (O.output .final).isSome
  adequate : Adequate (Shape.WSys F.shape V)
    (Shape.shapeProgress (Shape.unweighted F.shape) V) F.interface
  stamps : ∀ gst, (Shape.WSys F.shape V).Holds
    (fun r => (Shape.WSys F.shape V).Healthy
      (Shape.shapeProgress (Shape.unweighted F.shape) V).toExternal K.base gst r ∧
      FGObservationBudget _ F.interface r)
    (FaithfulStamps _ F.interface K.service)
  binding : (Shape.WSys F.shape V).Holds (fun _ => True) (Bind _ F.interface)
  reads : (Shape.WSys F.shape V).Holds (fun _ => True) (ReadBinding _ F.interface)
  paths : (Shape.WSys F.shape V).Holds (fun _ => True) (PathBinding _ F.interface)
  changeLiveness : ChangeLiveness _ F.interface
    (Shape.shapeProgress (Shape.unweighted F.shape) V) K.base K.service
  active : K.base.params.Room (Fintype.card V) →
    DynamicActive O F.shape F.interface K.base
  nonVacuous : K.base.params.Room (Fintype.card V) →
    ∃ r, (Shape.WSys F.shape V).Valid r ∧ ¬ (Shape.WSys F.shape V).Excuse r ∧
      DepositRealized _ F.interface
        (Shape.shapeProgress (Shape.unweighted F.shape) V) K.base K.service r

end
end Consensus.Valset
end
