module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreExecution
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.Store.Handlers

public section

/-! # Dynasty stores as FG store executions -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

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
