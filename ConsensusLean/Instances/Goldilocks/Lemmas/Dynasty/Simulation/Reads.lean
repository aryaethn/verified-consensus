module
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.Spec.Shape.Run

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)

/-- The dynasty state at the actual engine cut; no simulation witness is chosen. -/
noncomputable abbrev stateAt (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat) :=
  (rho.stateBefore i v).st.1 hn

/-- Engine reads use the dynasty store's stock projection and the stored clock. -/
theorem read_eq_out (hn : 1 ≤ Fintype.card V) (g : Out) (v : V) (i : Nat) :
    (chainTrace rho).read g v i =
      outOf ⟨(stateAt S epochOf rho hn v i).fg.toStore,
        (stateAt S epochOf rho hn v i).envelope.node.ac,
        (stateAt S epochOf rho hn v i).envelope.node.record⟩
        (stateAt S epochOf rho hn v i).envelope.now g := by
  change (if h : 1 ≤ Fintype.card V then _ else _) = _
  rw [dite_eq_left hn]
  rfl

/-- Empty populations have no chain read, including at the terminal engine cut. -/
theorem read_eq_nil (hn : ¬ 1 ≤ Fintype.card V) (g : Out) (v : V) (i : Nat) :
    (chainTrace rho).read g v i = [] := by
  change (if h : 1 ≤ Fintype.card V then _ else _) = _
  rw [dite_eq_right hn]

end Consensus.Goldilocks.Dynasty.Simulation

end
