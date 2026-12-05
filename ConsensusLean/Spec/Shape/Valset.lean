module
public import ConsensusLean.Spec.Problem.Valset.Binding
public import ConsensusLean.Spec.Shape.Obligations

/-! # Fixed engine readers for validator-set execution observations -/

@[expose] public section
namespace Consensus.Valset
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]
variable {S : System V}

/-- Model-owned state readers, supplied independently of the correctness
adapter. No validity predicate or event result is chosen by a proof witness. -/
structure EngineReadouts {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (F : Shape.ChainShapeFamily O Info)
    (V : Type) [Fintype V] [DecidableEq V] where
  events : (E : Env V) → Model.Event V (Model.protoOf (Shape.compiled F) E).Object →
    (Model.protoOf (Shape.compiled F) E).State →
    (Model.protoOf (Shape.compiled F) E).State → Set (TestEvent V)
  accepted : (E : Env V) → Model.Event V (Model.protoOf (Shape.compiled F) E).Object →
    (Model.protoOf (Shape.compiled F) E).State →
    (Model.protoOf (Shape.compiled F) E).State → TestEvent V → Option Ledger
  adopted : (E : Env V) → V → (Model.protoOf (Shape.compiled F) E).State → Ledger

def EngineReadouts.consumed {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.ChainShapeFamily O Info}
    (R : EngineReadouts F V) (r : (Shape.Sys F V).Run) (v : V) : Nat → Set (TestEvent V)
  | 0 => ∅
  | i + 1 => match r.2.events[i]? with
    | none => ∅
    | some e => if e.node = v then
        R.events r.1 e (r.2.stateBefore i v).st (r.2.stateBefore (i + 1) v).st
      else ∅

def EngineReadouts.acceptance {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.ChainShapeFamily O Info}
    (R : EngineReadouts F V) (r : (Shape.Sys F V).Run) (v : V) :
    Nat → TestEvent V → Option Ledger
  | 0, _ => none
  | i + 1, test => match r.2.events[i]? with
    | none => none
    | some e => if e.node = v then
        R.accepted r.1 e (r.2.stateBefore i v).st (r.2.stateBefore (i + 1) v).st test
      else none

def EngineReadouts.Pinned {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.ChainShapeFamily O Info}
    (R : EngineReadouts F V) (I : Interface (Shape.Sys F V))
    (D : ExecutionData (Shape.Sys F V)) : Prop :=
  (∀ r v i, I.events r v i = R.consumed r v i ∧
    I.adoptedChain r v i = R.adopted r.1 v (r.2.stateBefore i v).st) ∧
  (∀ r v i e, D.eligibleTest r v i e ↔ e ∈ R.consumed r v i) ∧
  ∀ r v i e, D.acceptedCheckpoint r v i e = R.acceptance r v i e

end
end Consensus.Valset
end
