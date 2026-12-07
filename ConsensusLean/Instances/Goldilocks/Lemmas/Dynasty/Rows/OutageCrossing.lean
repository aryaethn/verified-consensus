module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchors
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldChains

public section

/-! # Held entries on the native dynasty stores

`held_entry_at_height`: in a reachable dynasty store, every positive height up to a held block's
height has its entry on the block's ancestry (`h = j`, `Th = E.root`): genesis at height one,
then each first crossing above it. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open ProtocolBlocks

/-- **Held entries at every crossed height**: in a reachable dynasty store, every positive height
`j` up to a held block's height has its entry on the block's ancestry. -/
theorem held_entry_at_height {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hr : Store.Reachable encode acp₀ st) {W : NodeBlock P ACP} (hW : W ∈ st.tree)
    {j : Nat} (hj1 : 1 ≤ j) (hjW : j ≤ (st.σ W.root).h) :
    ∃ E ∈ st.tree, st.toStore.Anc E W ∧ (st.σ E.root).h = j ∧ (st.σ E.root).Th = E.root := by
  classical
  let C := store_execution hr
  have hg := (Store.tree_coherent hr).2.2
  have hstep : ∀ Y Z, Y ∈ st.toStore.tree → Z ∈ st.toStore.tree → Z.parent = some Y.root →
      (FGExecution.dynasty { P.fg with registry := R }).step (C.stateAt Y.root) (C.embed Z) =
        some (C.stateAt Z.root) :=
    fun _ _ hY hZ hp => store_execution_step hr hY hZ hp
  have hG : st.toStore.Anc (P.genesisBlock acp₀) W :=
    ((C.held_chain hg hW).1 _ List.mem_cons_self).2
  have hG1 : (st.σ (P.genesisBlock acp₀).root).h = 1 ∧
      (st.σ (P.genesisBlock acp₀).root).Th = (P.genesisBlock acp₀).root := by
    have hrep := C.replay _ hg
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, store_execution_chains,
      (Store.genesis_tables hr).1, List.map_nil, FGExecution.replay_nil] at hrep
    have hv := C.view_stateAt P.genesisRoot
    rw [← Option.some.inj hrep, FGExecution.initial_view] at hv
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, ← hv]
    exact ⟨rfl, rfl⟩
  -- the entry at every positive height up to `W`'s
  have entries : ∀ k, 1 ≤ k → k ≤ (st.σ W.root).h → ∃ X ∈ st.toStore.tree,
      st.toStore.Anc X W ∧ (st.σ X.root).h = k ∧ (st.σ X.root).Th = X.root := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => ⟨_, hg, hG, hG1.1, hG1.2⟩
    | succ k hk ih =>
      intro hkW
      obtain ⟨X, -, hXW, hXk, -⟩ := ih (by omega)
      obtain ⟨Y, hY, -, hYW, hYk, hYT⟩ :=
        C.first_crossing_of_anc hstep hXW (by rw [hXk]; omega)
      exact ⟨Y, hY, hYW, by rw [hYk, hXk], hYT⟩
  exact entries j hj1 hjW

end Consensus.Goldilocks.Dynasty
end
