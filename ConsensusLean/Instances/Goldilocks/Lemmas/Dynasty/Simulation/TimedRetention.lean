module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every flattened native cut preserves every node's held blocks, including
cuts on another node and calls whose block admission is refused. -/
theorem nativeTrace_tree_succ (y : Fin (Fintype.card V)) (k : Nat) :
    ((nativeTrace S P rho hn).state y k).fg.tree ⊆
      ((nativeTrace S P rho hn).state y (k + 1)).fg.tree := by
  classical
  rw [Trace.state]
  split
  · rename_i h
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h.2
    obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hc
    have ht := nativeTrace_at S P rho hn he hg
    rw [hk, ht.2.2.2.2.2, ← h.1, hnode,
      nativeTrace_state_at S P rho hn he (List.getElem?_eq_some_iff.mp hg).1.le,
      timedMicroState_succ S P rho hn e.node i j hg]
    exact cutPost_tree_mono _ _ _ _
  · exact Set.Subset.refl _

/-- Retention holds across arbitrary timed cuts without honesty or collision
assumptions; outages and recovery do not remove blocks from the native store. -/
theorem nativeTrace_tree_mono (y : Fin (Fintype.card V)) {i j : Nat} (hij : i ≤ j) :
    ((nativeTrace S P rho hn).state y i).fg.tree ⊆
      ((nativeTrace S P rho hn).state y j).fg.tree := by
  induction j, hij using Nat.le_induction with
  | base => exact Set.Subset.refl _
  | succ j _ ih => exact ih.trans (nativeTrace_tree_succ S P rho hn y j)

/-- The projected dynasty trace retains the native store's holdings. -/
theorem projectedTrace_tree_mono (y : Fin (Fintype.card V)) {i j : Nat} (hij : i ≤ j) :
    ((projectedTrace S P rho hn).state y i).fg.tree ⊆
      ((projectedTrace S P rho hn).state y j).fg.tree := by
  rw [Dynasty.projectedTrace_state S P rho hn y i,
    Dynasty.projectedTrace_state S P rho hn y j, project_eq, project_eq]
  exact nativeTrace_tree_mono S P rho hn y hij

/-- Genesis is retained at every projected observation, not just at event
boundaries or honest cuts. -/
theorem projectedTrace_genesis_held (y : Fin (Fintype.card V)) (k : Nat) :
    (S.params (pubOf E) hn).toParams.genesisBlock
        (goldilocksNode (S.params (pubOf E) hn)).genesisPayload ∈
      ((projectedTrace S P rho hn).state y k).fg.tree := by
  rw [Dynasty.projectedTrace_state S P rho hn y k, project_eq]
  exact genesis_held (nativeTrace_reachable S P rho hn y k)

/-- Actual native acceptance puts its block in the next flattened store. -/
theorem nativeTrace_accept_mem {y : Fin (Fintype.card V)} {k : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S P rho hn).CallAt y k (.fg (.block B true))) :
    B ∈ ((nativeTrace S P rho hn).state y (k + 1)).fg.tree := by
  classical
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hc.2
  obtain ⟨next, ha, _, _⟩ := timedMicroState_accept_next S P rho hn e.node i j _ B hg
  have ht := nativeTrace_at S P rho hn he hg
  rw [Trace.state, ite_eq_left ⟨hc.1, by rw [hc.2]; simp⟩, hk, ht.2.2.2.2.2,
    timedMicroState_succ S P rho hn e.node i j hg, Node.cutPost_fg_store]
  simp only [ha, Option.getD_some]
  obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ :=
    Goldilocks.Store.onBlock_fieldsWith (OnBlockLaw.dynasty_accept ha)
  change next.blocks B.root = some B
  rw [hblocks, Function.update_self]

/-- The relay kernel's retention premise holds at every later projected cut,
without an honesty, execution-validity or collision premise. -/
theorem projectedTrace_accepted_mem {y : Fin (Fintype.card V)} {i j : Nat}
    {B : Blk (S.params (pubOf E) hn)} (hij : i < j)
    (hc : (projectedTrace S P rho hn).AcceptAt y i B) :
    B ∈ ((projectedTrace S P rho hn).state y j).fg.tree := by
  apply projectedTrace_tree_mono S P rho hn y (Nat.succ_le_of_lt hij)
  rw [Dynasty.projectedTrace_state S P rho hn y (i + 1), project_eq]
  exact nativeTrace_accept_mem S P rho hn
    ((projectedTrace_callAt S P rho hn y i _).mp hc)

end Consensus.Goldilocks.Dynasty.Simulation
