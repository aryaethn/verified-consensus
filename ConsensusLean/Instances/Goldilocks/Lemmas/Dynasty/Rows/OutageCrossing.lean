module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.PairQuorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Tree
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchors
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldChains
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

public section

/-! # Held crossings on the native dynasty stores

* `heldCounted_crossing`: in a reachable dynasty store, every positive height `j` below a held
  block `W`'s height has its entry `E` on `W`'s ancestry (`h = j`, `Th = E.root`) and an
  accepted counted crossing test of `E.root` at height `j` on a held chain, whose signers all
  attest `E.root` on `W`'s ancestry;
* `native_outage_crossing`: the outage crossing supply on the native projected history, with
  the pair-budget selected quorum facts' counting events. It reads no honesty, budget or time. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open ProtocolBlocks

/-- **Held crossings**: each crossed positive height below a held block has its entry on the
block's ancestry and an accepted crossing test naming it, with every signer's attestation held
on that ancestry. -/
theorem heldCounted_crossing {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hr : Store.Reachable encode acp₀ st) {W : NodeBlock P ACP} (hW : W ∈ st.tree)
    {j : Nat} (hj1 : 1 ≤ j) (hjW : j < (st.σ W.root).h) :
    ∃ E ∈ st.tree, st.toStore.Anc E W ∧ (st.σ E.root).h = j ∧ (st.σ E.root).Th = E.root ∧
      ∃ pair Q, HeldCounted encode st pair Q E.root j ∧
        ∀ v ∈ Q, ∃ X ∈ st.tree, st.toStore.Anc X W ∧
          ∃ a ∈ X.fgPayload, a.val = v ∧ a.T = E.root := by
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
  obtain ⟨E, hE, hEW, hEj, hET⟩ := entries j hj1 hjW.le
  obtain ⟨Y, Z, i, Q, -, hZW, hY, hZ, hp, hQ, hv⟩ :=
    C.entry_change_counted hg hstep hEW hET (fun h => by omega)
  refine ⟨E, hE, hEW, hEj, hET, i, Q, (heldCounted_iff _ _ _ _ _ _).2 ⟨Z, hZ, ?_⟩,
    fun v hvQ => ?_⟩
  · rcases Store.block_origin hr hZ with ⟨rfl, _⟩ | ⟨pr, hpr, -, hchain, -⟩
    · cases hp
    have he : pr = Y.root := Option.some.inj (hpr.symm.trans hp)
    subst pr
    rw [hchain, ← hEj]
    have h := (selectedCountedQuorum_iff _ _ _ _ _ _).2 hQ
    have hmap : (C.chains Y.root).map C.embed ++ [C.embed Z] =
        (st.chains Y.root ++ [Z]).map (Store.blockView encode) := by
      simp only [C, store_execution_chains, store_execution_embed, List.map_append,
        List.map_singleton]
      rfl
    exact hmap ▸ h
  · obtain ⟨a, ⟨X, hX, hXZ, ha⟩, hav, haT⟩ := hv v hvQ
    exact ⟨X, hX, hXZ.trans hZW, a, ha, hav, haT⟩

/-- **The native outage crossing supply**: at every cut, the projected FG store's crossings of
the pair-budget selected quorum facts (`pairSelectedQuorumFacts`). -/
theorem native_outage_crossing {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) (i : Nat) :
    let st := ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg
    ∀ W ∈ st.tree, ∀ j, 1 ≤ j → j < (st.σ W.root).h →
      ∃ E ∈ st.tree, st.Anc E W ∧ (st.σ E.root).h = j ∧ (st.σ E.root).Th = E.root ∧
        ∃ cfg Q, (pairSelectedQuorumFacts S P run hn).Counted y i cfg Q E.root j ∧
          ∀ v ∈ Q, ∃ X ∈ st.tree, st.Anc X W ∧
            ∃ a ∈ X.fgPayload, a.val = v ∧ a.T = E.root := by
  intro st W hW j hj1 hjW
  have state : Trace.state (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) y i =
      Simulation.project
        ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i) :=
    projectedTrace_state S (fun n => (P n).toFGPolicy) run.2 hn y i
  simp only [st, state, Simulation.project_eq, pairSelectedQuorumFacts_counted_iff] at hW hjW ⊢
  exact heldCounted_crossing
    (Simulation.nativeTrace_store_reachable S (fun n => (P n).toFGPolicy) run.2 hn y i)
    hW hj1 hjW

end Consensus.Goldilocks.Dynasty
end
