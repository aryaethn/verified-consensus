module
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.Store.Sigma

/-! # Dynasty extension -/

@[expose] public section
namespace Consensus.Goldilocks.Dynasty

/-- Dynasty nodes share the stock AC and wire codec. Only the FG store is registry-indexed;
the durable anti-slashing record is unchanged. -/
structure NodeState {P : Params} (A : NodeAC P) (R : Registry P.n) where
  fg : Store P A.Payload R
  ac : A.State
  record : FG.Record

namespace Node

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- Initial dynasty node at an explicit AC start. -/
def initWith (A : NodeAC P) (R : Registry P.n) (a : A.State) : NodeState A R :=
  ⟨Store.init A.genesisPayload, a, FG.Record.empty⟩

/-- Component calls see the stock frame of the dynasty store, not a second FG replay. -/
noncomputable def acCall (self : Fin P.n) (st : NodeState A R) (t : Time) (c : A.Call) :
    NodeState A R × Cut A :=
  let Φ := st.fg.toStore.toFrame
  let r := A.step self st.ac Φ t c
  ({ st with ac := r.1 }, .ac ⟨c, Φ, r.2⟩)

end Node
end Consensus.Goldilocks.Dynasty
end
