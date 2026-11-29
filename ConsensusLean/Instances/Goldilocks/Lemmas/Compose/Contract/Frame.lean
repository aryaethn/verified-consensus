module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Frame.Stable
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State

public section

/-! # Frame contract: concrete store and node frames -/

namespace Consensus.Goldilocks

theorem Store.toFrame_forkRoot {P : Params} {ACP : Type} (st : Store P ACP) :
    st.toFrame.forkRoot = st.F := by rfl

theorem Node.frame_forkRoot {P : Params} {A : NodeAC P} (st : NodeState A) :
    (Node.frame st).forkRoot = st.fg.F := Store.toFrame_forkRoot st.fg

end Consensus.Goldilocks

end
