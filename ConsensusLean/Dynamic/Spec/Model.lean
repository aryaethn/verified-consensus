module
public import ConsensusLean.Dynamic.Spec.Weights
public import ConsensusLean.Spec.Model.System

/-! # Weighted protocol compilation into the unchanged static system -/

@[expose] public section
namespace Consensus.Model

/-- A protocol with independently extracted weighted observations. -/
structure WProtocol (pub : Public) (Out : Type) extends Protocol pub Out where
  weights : StateWeights (Fin pub.n) Out State := {}

/-- A weighted protocol for each public parameter set. -/
abbrev WProtocolFamily (O : OutputSchema) := (pub : Public) → WProtocol pub O.Id

/-- Add consecutive-state weighted observations to exactly `sysOf`.
The instance must return no uses on equal states, at cut zero and other nodes' events. -/
def wsysOf (O : OutputSchema) (F : WProtocolFamily O) (V : Type)
    [Fintype V] [DecidableEq V] : WSystem V where
  toSystem := sysOf O (fun pub => (F pub).toProtocol) V
  weights r v i :=
    ((F (pubOf r.1)).weights.observe i (r.2.stateBefore (i - 1) v).st
      (r.2.stateBefore i v).st).reindex r.2.key.symm

end Consensus.Model
end
