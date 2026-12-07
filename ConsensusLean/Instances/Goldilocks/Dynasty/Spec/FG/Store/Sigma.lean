module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Sigma
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State

/-! # Dynasty extension -/

@[expose] public section
namespace Consensus.Goldilocks.Dynasty

/-- Registry-indexed FG store. The stock projection supplies the unchanged tree, caches,
pool and AC frame; each held block additionally owns its fork-local configuration and
root-to-slot table. No configuration is selected from the node's latest cache. -/
structure Store (P : Params) (ACP : Type) (R : Registry P.n) extends Goldilocks.Store P ACP where
  cfg : Nat → Cfg P.n R.App
  slots : Nat → Nat → Nat
  /-- Exact accepted ancestry, excluding the implicit genesis. -/
  chains : Nat → List (NodeBlock P ACP)
  /-- Authenticated quorum-test receipts attached to the candidate's last block. -/
  tests : Nat → List (QuorumTest P.n)

namespace Store

variable {P : Params} {ACP : Type} {R : Registry P.n}

/-- The complete replay state belonging to one stored root. -/
def chainState (st : Store P ACP R) (root : Nat) : ChainState P.n R.App :=
  { st.σ root with cfg := st.cfg root, slots := st.slots root }

/-- Genesis initializes both the stock projection and the registry state. -/
def init (acp₀ : ACP) : Store P ACP R :=
  let gp : FGParams := { P.fg with registry := R }
  { Goldilocks.Store.init acp₀ with
    cfg := fun _ => (initial gp).cfg
    slots := fun _ => (initial gp).slots
    chains := fun _ => []
    tests := fun _ => [] }

end Store

/-- A cache certificate comes from a successfully replayed parent-linked chain of held
outer blocks. Its cfg is exactly the replayed pre-cfg. The selected finality pair or the
successful justification names X; a timeout alone never certifies a cache target.
Reachable caches must satisfy this predicate; it assumes no such theorem. -/
def CountedOnStoreChain {P : Params} {ACP : Type}
    (R : Registry P.n) (encode : ACP → Nat) (st : Goldilocks.Store P ACP)
    (c : Cfg P.n R.App) (Q : Finset (Fin P.n)) (X : NodeBlock P ACP) : Prop :=
  let gp : FGParams := { P.fg with registry := R }
  ∃ chain : List (NodeBlock P ACP),
    (∀ B ∈ chain, B ∈ st.tree) ∧
    (let blocks := chain.map (fun B =>
       (⟨B.fgView, B.parent.getD P.genesisRoot, B.input, encode B.acPayload⟩ : FGBlock P.n))
     ParentLinked P.genesisRoot blocks ∧
       (∃ out, replay gp blocks = some out) ∧
       ∃ pre B suf s t j, blocks = pre ++ B :: suf ∧ replay gp pre = some s ∧
         stateTransition gp s B = some t ∧ c = s.cfg ∧
         CountedAt gp blocks j c Q (pre ++ [B]) ∧
         ((∃ p, bestFinal c (countingState s B) = some p ∧ p.1 = j ∧
             p.2 = X.root ∧ Q = (countingState s B).fin j) ∨
           (let post := finalizedCountingState c (countingState s B)
            JustificationGuard c post ∧ j = post.h ∧ post.Th = X.root ∧ Q = post.target)))

end Consensus.Goldilocks.Dynasty
end
