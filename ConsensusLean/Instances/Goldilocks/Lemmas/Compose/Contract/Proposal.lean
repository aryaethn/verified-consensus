module
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State

public section

/-! # The node wrapper for an AC proposal -/

namespace Consensus.Goldilocks.Node

variable {P : Params} {A : NodeAC P}

/-- The proposal wrapper stores the AC's returned state, emits a proposal cut with no votes,
and forwards the AC's result. It leaves the other node components alone. -/
theorem acProposal_eq (st : NodeState A) (t : Time) :
    acProposal st t =
      ({ st with ac := (A.proposal st.ac (frame st) t).1 }, .ac ⟨.proposal, frame st, []⟩,
        (A.proposal st.ac (frame st) t).2) := by
  rfl

end Consensus.Goldilocks.Node

end
