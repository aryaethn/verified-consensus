module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry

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
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (run : (WSys (AsChainShape.goldilocks S P) V).Run) (hn : 1 ≤ Fintype.card V)

set_option backward.isDefEq.respectTransparency false in
/-- **Honest ancestors of a captured block are captured.** At an honest engine boundary, a
positive-slot honest-run ancestor of a block on the reader's finalized chain is on it. -/
theorem read_ancestor_captured (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    {y : Fin (Fintype.card V)} {r : Nat} {t : Time} (ht : 0 ≤ t)
    (hprefix : ∀ q < nativeCutMap S P run.2 hn r, (projectedTrace S P run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {B C : Blk (S.params (pubOf run.1) hn)} (hpos : 0 < B.slot)
    (hC : C ∈ (stateAt S P run.2 hn (run.2.key y) r).fg.chains
      (stateAt S P run.2 hn (run.2.key y) r).fg.F.root)
    (hBC : Anc ((projectedTrace S P run.2 hn).HonestBlocksAt
      (fun u => {z | run.2.key z ∉ run.2.faultyAt u})) B C) :
    B ∈ (stateAt S P run.2 hn (run.2.key y) r).fg.chains
      (stateAt S P run.2 hn (run.2.key y) r).fg.F.root := by
  have hr := engine_reachable S P run.2 hn (run.2.key y) r
  have hF := (Store.cache_invariants hr).1
  have sub : (stateAt S P run.2 hn (run.2.key y) r).fg.tree ⊆
      (projectedTrace S P run.2 hn).HonestBlocksAt
        (fun u => {z | run.2.key z ∉ run.2.faultyAt u}) := by
    intro X hX
    refine ⟨y, nativeCutMap S P run.2 hn r, t, ht, hprefix, hy, ?_⟩
    rw [projectedTrace_state, project_eq, nativeTrace_state_boundary]
    exact hX
  have hCF : (stateAt S P run.2 hn (run.2.key y) r).fg.toStore.Anc C
      (stateAt S P run.2 hn (run.2.key y) r).fg.F := by
    have h := Store.linked_anc (Store.tree_coherent hr).2.2 (Store.chains_mem hr _)
      (Store.chains_linked hr _) (Or.inr hC)
    rwa [Store.chains_last hr hF] at h
  have hBF := store_lift_ancestry hr sub
    (projectedTrace_honest_blocks_coherent S P run.2 hn hv hcol).1
    (hBC.trans (Goldilocks.Anc.mono sub hCF)) hF
  have hBt : B ∈ (stateAt S P run.2 hn (run.2.key y) r).fg.toStore.tree := by
    by_cases he : B = (stateAt S P run.2 hn (run.2.key y) r).fg.F
    · exact he ▸ hF
    · exact (Goldilocks.Anc.mem hBF he).1
  have hne : B ≠ (S.params (pubOf run.1) hn).toParams.genesisBlock
      (goldilocksNode (S.params (pubOf run.1) hn)).genesisPayload := by
    intro he
    have hz : B.slot = 0 := congrArg (·.slot) he
    omega
  have hlast : B ∈ (stateAt S P run.2 hn (run.2.key y) r).fg.chains B.root := by
    rcases (Store.chain_local hr hBt).2.2.1 with ⟨-, hg⟩ | hl
    · exact (hne hg).elim
    · exact List.mem_of_mem_getLast? hl
  exact (Store.chains_prefix_of_anc hr hBF).subset hlast

end Consensus.Goldilocks.Dynasty.Simulation

end
