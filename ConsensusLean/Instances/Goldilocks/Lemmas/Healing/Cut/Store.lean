module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.CutSteps
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore

public section

/-! # Goldilocks Healing, HR.1: facts of one reachable FG store

The store facts that HR.1 reads at the honest nodes of a run:

* an unheld root has the initial chain state, and so does genesis (`σ_of_blocks_none`,
  `σ_genesis`); an accepted block's state is the transition of its parent's (`step_σ`);
* the height pair `(h, T)` that `fg_attest` signs names a held block `E` with root `T` whose state
  has height `h` (`exists_entry_of_createAtt`), so `h ≤ Σ.h_max`;
* two reachable stores whose trees lie in a set with injective roots give a common block the same
  state (`σ_eq_of_mem`);
* **G0.2 (f)**: a chain leaves a height only with a progress quorum of attestations of that height
  on it, so with fewer than `q` faulty validators every height below a block's state height has an
  honest attestation on the block's chain (`exists_honest_att_of_lt`);
* along the store's ancestry the state height does not decrease (`h_le_of_store_anc`), and while
  it stays the entry stays (`Th_eq_of_anc`, G0.2 (i)) and so does its slot (`ThSlot_eq_of_anc`);
  a held block's entry slot is at most its slot (`ThSlot_le_slot`). -/

namespace Consensus.Goldilocks.Healing

open FG


/-! ## A reachable store -/

namespace Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- An unheld root has the initial chain state. -/
theorem σ_of_blocks_none (hr : st.Reachable acp₀) {r : Nat} (hn : st.blocks r = none) :
    st.σ r = ChainState.init P.fg := by
  exact Consensus.ProtocolBlocks.σ_of_blocks_none hr hn

/-- Genesis is held. -/
theorem genesis_mem (hr : st.Reachable acp₀) : P.genesisBlock acp₀ ∈ st.tree := by
  exact Consensus.ProtocolBlocks.genesis_mem hr

/-- Genesis has the initial chain state. -/
theorem σ_genesis (hr : st.Reachable acp₀) : st.σ P.genesisRoot = ChainState.init P.fg := by
  exact Consensus.ProtocolBlocks.σ_genesis hr

/-- An accepted block's state is the transition of its parent's, and the parent is held. -/
theorem step_σ (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) {pr : Nat}
    (hp : W.parent = some pr) :
    ∃ X ∈ st.tree, X.root = pr ∧
      P.fg.stateTransition (st.σ pr) W.fgView = some (st.σ W.root) := by
  exact Consensus.ProtocolBlocks.step_σ hr hW hp

/-- A report from a held source preserves its entry ancestor, self-entry and
source-height witnesses, not only the height pair that is signed. -/
theorem entry_of_createAtt (hr : st.Reachable acp₀) {Λ Λ' : FG.Record} {v : Fin P.n}
    {src : NodeBlock P ACP} {a : Att P.n} (hsrc : src ∈ st.tree)
    (h : Λ.createAtt v (st.σ (st.σ src.root).Th) = some (a, Λ')) :
    ∃ E ∈ st.tree, E.root = a.T ∧ st.Anc E src ∧
      (st.σ src.root).Th = E.root ∧ (st.σ E.root).Th = E.root ∧
      (st.σ E.root).h = (st.σ src.root).h ∧ (st.σ src.root).h = a.h := by
  exact Consensus.ProtocolBlocks.entry_of_createAtt hr hsrc h

/-- **The height pair that `fg_attest` signs names a held block**: its root is the pair's
`T` and its state has the pair's height. -/
theorem exists_entry_of_createAtt (hr : st.Reachable acp₀) {Λ Λ' : FG.Record} {v : Fin P.n}
    {src : NodeBlock P ACP} {a : Att P.n}
    (h : Λ.createAtt v (st.σ (st.σ src.root).Th) = some (a, Λ')) :
    ∃ E ∈ st.tree, E.root = a.T ∧ (st.σ E.root).h = a.h := by
  exact Consensus.ProtocolBlocks.exists_entry_of_createAtt hr h

/-- The height pair that `fg_attest` signs is at most `Σ.h_max`. -/
theorem createAtt_h_le (hr : st.Reachable acp₀) {Λ Λ' : FG.Record} {v : Fin P.n}
    {src : NodeBlock P ACP} {a : Att P.n}
    (h : Λ.createAtt v (st.σ (st.σ src.root).Th) = some (a, Λ')) : a.h ≤ st.hmax := by
  exact Consensus.ProtocolBlocks.createAtt_h_le hr h

/-- **One state per block across stores**: two reachable stores whose trees lie in a set with
injective roots give a block they both hold the same state. -/
theorem σ_eq_of_mem {st₁ st₂ : Store P ACP} (hr₁ : st₁.Reachable acp₀) (hr₂ : st₂.Reachable acp₀)
    {U : Set (NodeBlock P ACP)} (hU : Set.InjOn Block.root U) (h₁ : st₁.tree ⊆ U)
    (h₂ : st₂.tree ⊆ U) {B : NodeBlock P ACP} (hB₁ : B ∈ st₁.tree) (hB₂ : B ∈ st₂.tree) :
    st₁.σ B.root = st₂.σ B.root := by
  exact Consensus.ProtocolBlocks.σ_eq_of_mem hr₁ hr₂ hU h₁ h₂ hB₁ hB₂

/-- **G0.2 (f) at a store.** With fewer than `q` faulty validators, every height `h ≥ 1` below
the state height of a held block `X` has an honest attestation of height `h` on `X`'s chain
(a chain leaves a height only with a progress quorum of attestations of that height). -/
theorem exists_honest_att_of_lt (hr : st.Reachable acp₀) {H : Set (Fin P.n)}
    (hq : Hᶜ.ncard < P.fg.q) {X : NodeBlock P ACP} (hX : X ∈ st.tree) :
    ∀ h, 1 ≤ h → h < (st.σ X.root).h →
      ∃ Y, st.Anc Y X ∧ ∃ a ∈ Y.fgPayload, a.val ∈ H ∧ a.h = h := by
  exact Consensus.ProtocolBlocks.exists_honest_att_of_lt hr hq hX

end Store

/-! ## Along the store's ancestry -/

section Anc

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **Entry-slot constancy:** while the height stays along ancestry, the entry slot stays. -/
theorem ThSlot_eq_of_anc (hr : st.Reachable acp₀) {A W : NodeBlock P ACP} (h : st.Anc A W)
    (hh : (st.σ W.root).h = (st.σ A.root).h) :
    (st.σ W.root).ThSlot = (st.σ A.root).ThSlot := by
  exact Consensus.ProtocolBlocks.ThSlot_eq_of_anc hr h hh

/-- **The entry slot is at most the slot.** In a reachable store, a held `Z` has
`σ[Z].ThSlot ≤ Z.slot`. -/
theorem ThSlot_le_slot (hr : st.Reachable acp₀) {Z : NodeBlock P ACP} (hZ : Z ∈ st.tree) :
    (st.σ Z.root).ThSlot ≤ Z.slot := by
  exact Consensus.ProtocolBlocks.ThSlot_le_slot hr hZ

end Anc

end Consensus.Goldilocks.Healing

end
