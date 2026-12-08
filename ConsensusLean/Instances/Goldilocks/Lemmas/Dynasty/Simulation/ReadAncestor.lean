module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFinalDelivery
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility

public section

/-! # Honest ancestors of a captured block are on the finalized read

A stored ancestry ending at a block holds the ancestry of each of its members as a prefix
(`chains_prefix_of_mem`). An honest-run ancestor of a block on a reader's finalized chain is
itself on that chain, with positive slot (`read_ancestor_captured`). Together they place the
complete ancestry of an earlier honest anchor at the start of the reader's finalized read. -/

namespace Consensus.Goldilocks.Dynasty

namespace Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

/-- Stored ancestry is prefix order of stored chains. -/
theorem chains_prefix_of_anc {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) {F X : NodeBlock P ACP} (hanc : st.toStore.Anc X F) :
    (st.chains X.root).IsPrefix (st.chains F.root) := by
  induction hanc with
  | refl => exact List.prefix_refl _
  | @tail Y Z _ edge ih =>
    have hZne : Z ≠ P.genesisBlock acp₀ := by
      intro he
      have hlt := (tree_coherent hs).2.1.2 Y edge.1 Z edge.2.1 edge.2.2
      rw [he] at hlt
      exact Nat.not_lt_zero _ hlt
    obtain ⟨pr, hp, hc, _⟩ := (chain_local hs edge.2.1).2.2.2.2.2 hZne
    have he : pr = Y.root := Option.some.inj (hp.symm.trans edge.2.2)
    rw [hc, he]
    exact ih.trans (List.prefix_append _ _)

/-- The stored ancestry of a member of a stored ancestry is a prefix of it. -/
theorem chains_prefix_of_mem {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) {F X : NodeBlock P ACP} (hF : F ∈ st.toStore.tree)
    (hX : X ∈ st.chains F.root) : (st.chains X.root).IsPrefix (st.chains F.root) := by
  have hanc : st.toStore.Anc X F := by
    have h := linked_anc (tree_coherent hs).2.2 (chains_mem hs F.root) (chains_linked hs F.root)
      (Or.inr hX)
    rwa [chains_last hs hF] at h
  exact chains_prefix_of_anc hs hanc

end Store

end Consensus.Goldilocks.Dynasty

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (epochOf : Nat → Nat)
  (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)

set_option backward.isDefEq.respectTransparency false in
/-- **Honest ancestors of a captured block are captured.** At an honest engine boundary, a
positive-slot honest-run ancestor of a block on the reader's finalized chain is on it. -/
theorem read_ancestor_captured (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    {y : Fin (Fintype.card V)} {r : Nat} {t : Time} (ht : 0 ≤ t)
    (hprefix : ∀ q < nativeCutMap S epochOf run.2 hn r, (projectedTrace S epochOf run.2 hn).time q
        ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {B C : Blk (S.params (pubOf run.1) hn)} (hpos : 0 < B.slot)
    (hC : C ∈ (stateAt S epochOf run.2 hn (run.2.key y) r).fg.chains
      (stateAt S epochOf run.2 hn (run.2.key y) r).fg.F.root)
    (hBC : Anc ((projectedTrace S epochOf run.2 hn).HonestBlocksAt
      (fun u => {z | run.2.key z ∉ run.2.faultyAt u})) B C) :
    B ∈ (stateAt S epochOf run.2 hn (run.2.key y) r).fg.chains
      (stateAt S epochOf run.2 hn (run.2.key y) r).fg.F.root := by
  have hr := engine_reachable S epochOf run.2 hn (run.2.key y) r
  have hF := (Store.cache_invariants hr).1
  have sub : (stateAt S epochOf run.2 hn (run.2.key y) r).fg.tree ⊆
      (projectedTrace S epochOf run.2 hn).HonestBlocksAt
        (fun u => {z | run.2.key z ∉ run.2.faultyAt u}) := by
    intro X hX
    refine ⟨y, nativeCutMap S epochOf run.2 hn r, t, ht, hprefix, hy, ?_⟩
    rw [projectedTrace_state, project_eq, nativeTrace_state_boundary]
    exact hX
  have hCF : (stateAt S epochOf run.2 hn (run.2.key y) r).fg.toStore.Anc C
      (stateAt S epochOf run.2 hn (run.2.key y) r).fg.F := by
    have h := Store.linked_anc (Store.tree_coherent hr).2.2 (Store.chains_mem hr _)
      (Store.chains_linked hr _) (Or.inr hC)
    rwa [Store.chains_last hr hF] at h
  have hBF := store_lift_ancestry hr sub
    (projectedTrace_honest_blocks_coherent S epochOf run.2 hn hv hcol).1
    (hBC.trans (Goldilocks.Anc.mono sub hCF)) hF
  have hBt : B ∈ (stateAt S epochOf run.2 hn (run.2.key y) r).fg.toStore.tree := by
    by_cases he : B = (stateAt S epochOf run.2 hn (run.2.key y) r).fg.F
    · exact he ▸ hF
    · exact (Goldilocks.Anc.mem hBF he).1
  have hne : B ≠ (S.params (pubOf run.1) hn).toParams.genesisBlock
      (goldilocksNode (S.params (pubOf run.1) hn)).genesisPayload := by
    intro he
    have hz : B.slot = 0 := congrArg (·.slot) he
    omega
  have hlast : B ∈ (stateAt S epochOf run.2 hn (run.2.key y) r).fg.chains B.root := by
    rcases (Store.chain_local hr hBt).2.2.1 with ⟨-, hg⟩ | hl
    · exact (hne hg).elim
    · exact List.mem_of_mem_getLast? hl
  exact (Store.chains_prefix_of_anc hr hBF).subset hlast

/-- Engine cut times are nonnegative on execution-valid runs. -/
theorem cutTime_nonneg (hv : run.2.ExecutionValid) (j : Nat) : 0 ≤ run.2.cutTime j := by
  cases j with
  | zero => simp [Model.Run.cutTime]
  | succ j =>
    simp only [Model.Run.cutTime]
    split
    · rename_i e he
      exact (hv.in_horizon e (List.mem_of_getElem? he)).1
    · exact le_rfl

/-- The store of a node honest at an engine cut holds only honest-run blocks. -/
theorem honest_store_sub (hv : run.2.ExecutionValid) {v : V} {j : Nat}
    (hj : j ≤ run.2.events.length) (hh : run.2.point.HonestAt v (run.2.cutTime j)) :
    ((run.2.stateBefore j v).st.1 hn).fg.toStore.tree ⊆
      (projectedTrace S epochOf run.2 hn).HonestBlocksAt
        (fun u => {z | run.2.key z ∉ run.2.faultyAt u}) := by
  have h0 := cutTime_nonneg S epochOf run hv j
  intro X hX
  refine ⟨run.2.key.symm v, nativeCutMap S epochOf run.2 hn j, run.2.cutTime j, h0,
    fun q hq => projectedTrace_prefix_before_boundary S epochOf run.2 hn hv hj hq, ?_, ?_⟩
  · change run.2.key (run.2.key.symm v) ∉ run.2.faultyAt (run.2.cutTime j)
    rw [Equiv.apply_symm_apply]
    exact hh
  · rw [projectedTrace_state, project_eq, nativeTrace_state_boundary, Equiv.apply_symm_apply]
    exact hX

/-- Two nodes honest at engine cuts that both hold `B` store the same ancestry of `B`. -/
theorem honest_shared_chain (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    {v w : V} {i j : Nat} (hi : i ≤ run.2.events.length) (hj : j ≤ run.2.events.length)
    (hhi : run.2.point.HonestAt v (run.2.cutTime i))
    (hhj : run.2.point.HonestAt w (run.2.cutTime j))
    {B : Blk (S.params (pubOf run.1) hn)}
    (hBi : B ∈ ((run.2.stateBefore i v).st.1 hn).fg.toStore.tree)
    (hBj : B ∈ ((run.2.stateBefore j w).st.1 hn).fg.toStore.tree) :
    ((run.2.stateBefore i v).st.1 hn).fg.chains B.root =
      ((run.2.stateBefore j w).st.1 hn).fg.chains B.root :=
  stores_shared_chain (engine_reachable S epochOf run.2 hn v i) (engine_reachable S epochOf run.2 hn
      w j)
    ((projectedTrace_honest_blocks_root_injective S epochOf run.2 hn hv hcol).mono
      (Set.union_subset (honest_store_sub S epochOf run hn hv hi hhi)
        (honest_store_sub S epochOf run hn hv hj hhj))) hBi hBj

end Consensus.Goldilocks.Dynasty.Simulation

end
