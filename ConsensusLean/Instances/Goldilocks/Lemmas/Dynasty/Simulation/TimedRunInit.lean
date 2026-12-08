module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Registry erasure starts from the node initialization with its actual
selected vote permission, rather than resetting that permission to a default. -/
theorem projectedTrace_init (y : Fin (Fintype.card V)) :
    (projectedTrace S epochOf rho hn).init y =
      Goldilocks.Node.initWith (goldilocksNode (S.params (pubOf E) hn))
        ((nativeACTrace S epochOf rho hn).init y) := by
  have hi := projectedTrace_state S epochOf rho hn y 0
  change (projectedTrace S epochOf rho hn).init y =
    project ((nativeTrace S epochOf rho hn).init y) at hi
  rw [hi]
  rw [nativeACTrace_init_eq, nativeTrace_init_eq, project_eq]
  change _ = Goldilocks.Node.initWith _
    ((rho.initWorld (rho.key y)).st.1 hn).node.ac
  dsimp only [Model.Run.initWorld, protoOf, compiled, compile, withMempool,
    Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
    Goldilocks.NodeAsChainShape.familyOps]
  rfl

end Consensus.Goldilocks.Dynasty.Simulation
end
