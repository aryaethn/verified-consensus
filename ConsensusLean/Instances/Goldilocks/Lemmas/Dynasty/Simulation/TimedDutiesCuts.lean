module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEngine
import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # Native duty cuts over an appended duty list -/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- The native cuts of a duty list split at an append, the second part from the node after
the first. -/
theorem dutiesCuts_append (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (xs ys : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    dutiesCuts S P rho hn v nd (xs ++ ys) = dutiesCuts S P rho hn v nd xs ++
      dutiesCuts S P rho hn v (rho.runDuties v nd xs).1 ys := by
  induction xs generalizing nd with
  | nil => rw [List.nil_append, dutiesCuts_nil, rho.runDuties_nil, List.nil_append]
  | cons x xs ih =>
    rw [List.cons_append, dutiesCuts_cons, dutiesCuts_cons, ih,
      rho.runDuties_cons, List.append_assoc]

end Consensus.Goldilocks.Dynasty.Simulation
end
