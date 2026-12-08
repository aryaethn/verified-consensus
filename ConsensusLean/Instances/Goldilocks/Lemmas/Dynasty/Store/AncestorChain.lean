module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Entry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Tree

/-! # Held ancestors lie on the stored chain

In a reachable dynasty store, every non-genesis ancestor of a held block is on that block's
stored chain (`mem_chains_of_anc`). -/

public section
namespace Consensus.Goldilocks.Dynasty.Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

/-- A non-genesis ancestor of a held block is on the block's stored chain. -/
theorem mem_chains_of_anc {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) {B F : NodeBlock P ACP}
    (hF : F ∈ st.toStore.tree) (hBF : st.toStore.Anc B F)
    (hne : B ≠ P.genesisBlock acp₀) : B ∈ st.chains F.root := by
  classical
  induction hBF with
  | refl =>
      rcases (chain_local hs hF).2.2.1 with hgen | hlast
      · exact (hne hgen.2).elim
      · exact List.mem_of_mem_getLast? hlast
  | @tail X Y hBX edge ih =>
      have hYne : Y ≠ P.genesisBlock acp₀ := by
        intro he
        have hlt := (tree_coherent hs).2.1.2 X edge.1 Y edge.2.1 edge.2.2
        rw [he] at hlt
        exact Nat.not_lt_zero _ hlt
      obtain ⟨pr, hp, hc, _⟩ := (chain_local hs edge.2.1).2.2.2.2.2 hYne
      have he : pr = X.root := Option.some.inj (hp.symm.trans edge.2.2)
      rw [hc, he]
      exact List.mem_append_left _ (ih edge.1)

end Consensus.Goldilocks.Dynasty.Store
end
