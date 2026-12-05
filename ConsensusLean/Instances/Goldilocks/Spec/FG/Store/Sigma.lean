module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Params
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Tree

@[expose] public section

/-! # Goldilocks FG store: the FG state `Σ`

The FG state of a node (`specs/goldilocks/tex/shared/composition.tex` §"State";
`specs/goldilocks/tex/shared/fg.tex` §"Finality caches and frame"):
`Σ = (T, σ[·], F, J, h_j, h_max, attestations)`. The tree `Σ.T` is kept by root, the way the
store tests it (a block enters only when no held block has its root), so a held root names one
block; `Σ.σ` is kept by root too. `Σ.F` and `Σ.J` are blocks of the tree. The FG reads a block
through `Block.fgView` (root, slot, proposer, attestations; the proposer is carried, not read)
before `state_transition`, and its
parameters `Params.fg` are derived from the shared parameters. -/

namespace Consensus.Goldilocks

/-- The FG parameters derived from the shared parameters: `n`, `δ_t`, and genesis root. -/
def Params.fg (P : Params) : FG.FGParams := ⟨P.n, P.hn, P.δt, P.genesisRoot⟩

/-- A node block: its FG payload is the attestation list. -/
abbrev NodeBlock (P : Params) (ACP : Type) := Block P.n (List (FG.Att P.n)) ACP

/-- What the FG sees of a block: root, slot, proposer and the attestation list (order and
repeats kept). No FG function reads the proposer (`FGBlock`). -/
def Block.fgView {n : Nat} {ACP : Type} (B : Block n (List (FG.Att n)) ACP) : FG.FGBlock n :=
  ⟨B.root, B.slot, B.proposer, B.fgPayload⟩

/-- Genesis: the genesis root, no parent, slot `0`, input `0`, no attestations, the AC payload
`acp₀`. Its proposer is the fixed index zero, independent of leader selection.
(Its proposer, input and AC payload are never read by the transition.) -/
def Params.genesisBlock (P : Params) {ACP : Type} (acp₀ : ACP) : NodeBlock P ACP where
  root := P.genesisRoot
  parent := none
  slot := 0
  proposer := ⟨0, P.hn⟩
  input := 0
  fgPayload := []
  acPayload := acp₀

/-- The FG state `Σ`. -/
structure Store (P : Params) (ACP : Type) where
  /-- `Σ.T` by root: the accepted block with each root, if any. -/
  blocks : Nat → Option (NodeBlock P ACP)
  /-- `Σ.σ` by root: the chain state of the accepted block with each root (read only for
  held roots). -/
  σ : Nat → FG.ChainState P.n
  /-- `Σ.F`, the accepted finalization. -/
  F : NodeBlock P ACP
  /-- `Σ.J`, the justification cache (fg.tex: the lex-greatest accepted justification that
  extends `Σ.F`). -/
  J : NodeBlock P ACP
  /-- `Σ.h_j`, the height of `Σ.J`. -/
  hj : Nat
  /-- `Σ.h_max`, the greatest accepted state height. -/
  hmax : Nat
  /-- `Σ.attestations`: the processed attestations, one copy of each, in the order of first
  acceptance. -/
  atts : List (FG.Att P.n)

namespace Store

variable {P : Params} {ACP : Type} (st : Store P ACP)

/-- The tree `Σ.T` as a set of blocks. -/
def tree : Set (NodeBlock P ACP) := {B | st.blocks B.root = some B}

/-- Ancestry inside `Σ.T`. -/
abbrev Anc : NodeBlock P ACP → NodeBlock P ACP → Prop := Goldilocks.Anc st.tree

/-- The initial FG state: genesis alone, `F = J = genesis`, `h_j = 0`, `h_max = 1`, the
initial chain state, an empty pool. -/
def init (acp₀ : ACP) : Store P ACP where
  blocks r := if r = P.genesisRoot then some (P.genesisBlock acp₀) else none
  σ _ := FG.ChainState.init P.fg
  F := P.genesisBlock acp₀
  J := P.genesisBlock acp₀
  hj := 0
  hmax := 1
  atts := []

end Store

namespace Dynasty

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
This predicate requires no observation or top-level correctness interface. The store lane
must prove its reachable caches satisfy it; the predicate itself assumes no such theorem. -/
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

end Dynasty

end Consensus.Goldilocks

end
