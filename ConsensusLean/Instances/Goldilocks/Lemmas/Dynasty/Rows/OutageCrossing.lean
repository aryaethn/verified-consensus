module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalLeftRow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchors
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldChains

public section

/-! # Held crossings on the native dynasty run

* `held_entry_at_height`: in a reachable dynasty store, every positive height up to a held
  block's height has its entry on the block's ancestry (`h = j`, `Th = E.root`): genesis at
  height one, then each first crossing above it;
* `native_outage_crossing`: the outage crossing supply on the native projected history: below
  every held block, each crossed height's entry is named by a held row signed while honest
  (`native_left_signed_row`), under the consumption-time pair budget. -/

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

/-- **The native outage crossing supply**: at a bounded honest read, every crossed positive
height below a held block has its entry on the block's ancestry, named by a held row signed at
an earlier cut while its signer was honest. -/
theorem native_outage_crossing {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (y : Fin (Fintype.card V)) (i : Nat) (t : Time) (ht : 0 ≤ t)
    (hi : ∀ k < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t) :
    let st := ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg
    ∀ W ∈ st.tree, ∀ j, 1 ≤ j → j < (st.σ W.root).h →
      ∃ E ∈ st.tree, st.Anc E W ∧ (st.σ E.root).h = j ∧ (st.σ E.root).Th = E.root ∧
        ∃ X ∈ st.tree, ∃ a ∈ X.fgPayload, a.T = E.root ∧ ∃ k < i,
          (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).SignAt a.val k a ∧
          run.2.key a.val ∉ run.2.faultyAt
            ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k) := by
  intro st W hW j hj1 hjW
  have state : Trace.state (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) y i =
      Simulation.project
        ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i) :=
    projectedTrace_state S (fun n => (P n).toFGPolicy) run.2 hn y i
  have hW' := hW
  have hjW' := hjW
  simp only [st, state, Simulation.project_eq] at hW' hjW'
  obtain ⟨E, hE, hEW, hEj, hET⟩ := held_entry_at_height
    (Simulation.nativeTrace_store_reachable S (fun n => (P n).toFGPolicy) run.2 hn y i)
    hW' hj1 hjW'.le
  have hE' : E ∈ st.tree := by simpa only [st, state, Simulation.project_eq] using hE
  have hEW' : st.Anc E W := by simpa only [st, state, Simulation.project_eq] using hEW
  have hEj' : (st.σ E.root).h = j := by simpa only [st, state, Simulation.project_eq] using hEj
  have hET' : (st.σ E.root).Th = E.root := by
    simpa only [st, state, Simulation.project_eq] using hET
  obtain ⟨X, hX, a, ha, hsigned, -, haT⟩ := native_left_signed_row S P run hn hv hcol ahead
    hahead hb y i t ht hi hy hW hEW' (by rw [hEj']; exact hjW)
  exact ⟨E, hE', hEW', hEj', hET', X, hX, a, ha, haT.trans hET', hsigned⟩

end Consensus.Goldilocks.Dynasty
end
