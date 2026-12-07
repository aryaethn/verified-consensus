module
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- Replay evidence for the chains held by a store. Full execution states are retained;
the store's FG projection is not assumed to execute the stock transition. -/
structure FGStoreExecution {P : Goldilocks.Params} {ACP : Type} {ι : Type}
    {K : QuorumFamily ι P.n} (E : FGExecution P.fg K) (acp₀ : ACP)
    (st : Store P ACP) where
  stateAt : Nat → E.State
  embed : NodeBlock P ACP → E.Block
  block_view : ∀ B, E.block (embed B) = B.fgView
  view_stateAt : ∀ r, E.view (stateAt r) = st.σ r
  chains : Nat → List (NodeBlock P ACP)
  held : ∀ B ∈ st.tree, ∀ X ∈ chains B.root, X ∈ st.tree
  linked : ∀ B ∈ st.tree, Goldilocks.Store.LinkedFromGenesis P ACP (chains B.root)
  terminal : ∀ B ∈ st.tree,
    (chains B.root = [] ∧ B = P.genesisBlock acp₀) ∨ (chains B.root).getLast? = some B
  replay : ∀ B ∈ st.tree, E.replay ((chains B.root).map embed) = some (stateAt B.root)

/-- The stock store certificate follows from its existing chain invariant. -/
noncomputable def FGStoreExecution.stock {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} (hr : st.Reachable acp₀) :
    FGStoreExecution (FGExecution.stock P.fg) acp₀ st := by
  classical
  have hc := Goldilocks.Store.chain_state_of_chain P ACP acp₀ st hr
  let chains := fun r => if h : ∃ B ∈ st.tree, B.root = r then
    Classical.choose (hc (Classical.choose h) (Classical.choose_spec h).1) else []
  have key : ∀ B ∈ st.tree,
      (∀ X ∈ chains B.root, X ∈ st.tree) ∧
      Goldilocks.Store.LinkedFromGenesis P ACP (chains B.root) ∧
      ((chains B.root = [] ∧ B = P.genesisBlock acp₀) ∨
        (chains B.root).getLast? = some B) ∧
      P.fg.chainState ((chains B.root).map Block.fgView) = some (st.σ B.root) := by
    intro B hB
    have hex : ∃ X ∈ st.tree, X.root = B.root := ⟨B, hB, rfl⟩
    have heq : Classical.choose hex = B :=
      (Goldilocks.Store.accepted_tree P ACP acp₀ st hr).2.1.1
        (Classical.choose_spec hex).1 hB (Classical.choose_spec hex).2
    simpa only [chains, dite_eq_left hex, heq] using Classical.choose_spec (hc B hB)
  exact {
    stateAt := st.σ
    embed := Block.fgView
    block_view := fun _ => rfl
    view_stateAt := fun _ => rfl
    chains := chains
    held := fun B hB => (key B hB).1
    linked := fun B hB => (key B hB).2.1
    terminal := fun B hB => (key B hB).2.2.1
    replay := fun B hB => (FGExecution.stock_replay P.fg _).trans (key B hB).2.2.2 }

/-- Dynasty stores supply their actual chains and replay states. The outer-linkage
input is stronger than linkage after `blockView`, which defaults an absent parent. -/
noncomputable def FGStoreExecution.dynasty {P : Goldilocks.Params} {ACP : Type}
    {R : Dynasty.Registry P.n} (encode : ACP → Nat) (acp₀ : ACP)
    (st : Dynasty.Store P ACP R)
    (hheld : ∀ B ∈ st.toStore.tree, ∀ X ∈ st.chains B.root, X ∈ st.toStore.tree)
    (hlinked : ∀ r, Goldilocks.Store.LinkedFromGenesis P ACP (st.chains r))
    (hterminal : ∀ B ∈ st.toStore.tree,
      (st.chains B.root = [] ∧ B = P.genesisBlock acp₀) ∨ (st.chains B.root).getLast? = some B)
    (hreplay : ∀ B ∈ st.toStore.tree,
      Dynasty.replay { P.fg with registry := R }
        ((st.chains B.root).map (Dynasty.Store.blockView encode)) =
          some (st.chainState B.root)) :
    FGStoreExecution (FGExecution.dynasty { P.fg with registry := R }) acp₀ st.toStore where
  stateAt := st.chainState
  embed := Dynasty.Store.blockView encode
  block_view _ := rfl
  view_stateAt _ := rfl
  chains := st.chains
  held := hheld
  linked B _ := hlinked B.root
  terminal := hterminal
  replay B hB := (FGExecution.dynasty_replay _ _).trans (hreplay B hB)

end Consensus.ProtocolBlocks

end
