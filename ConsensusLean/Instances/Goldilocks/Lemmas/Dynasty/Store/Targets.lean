module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Certificates
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CacheQuorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.CacheQuorum

public section
namespace Consensus.Goldilocks.Dynasty

theorem store_local : StoreLocal := by
  intro P ACP R encode acp₀ st hs
  obtain ⟨hf, hc, hg⟩ := Store.tree_coherent hs
  obtain ⟨hF, hJ, hFJ, hJo, hmax, hmaxo, hFo⟩ := Store.cache_invariants hs
  refine ⟨hf, hc, hg, fun _ hb => Store.genesis_anc hs hb,
    fun _ hb => Store.chain_local hs hb, hF, hJ, hFJ, hJo, hmax, hmaxo, hFo,
    Store.frame_ok hs, fun _ _ hb => ⟨Store.onBlock_tree hb, Store.accept_frame_step hs hb⟩,
    fun _ hb => ⟨Store.entry_state hs hb, (Store.checkpoint_anc hs hb).2.2,
      (Store.checkpoint_anc hs hb).2.1⟩, ?_⟩
  intro X hX hne
  have hXm : X ∈ st.toStore.tree := by
    rcases hX with rfl | rfl
    · exact hF
    · exact hJ
  obtain ⟨Y, hY, hcache⟩ : ∃ Y ∈ st.toStore.tree,
      (st.σ Y.root).J = X.root ∨ (st.σ Y.root).F = X.root := by
    rcases hX with rfl | rfl
    · obtain ⟨Y, hY, he⟩ := hFo
      exact ⟨Y, hY, Or.inr he⟩
    · obtain ⟨Y, hY, he, _⟩ := hJo
      exact ⟨Y, hY, Or.inl he⟩
  have hnative := Consensus.ProtocolBlocks.dynasty_replay_cache_quorum
    { P.fg with registry := R } (Store.chains_replay hs Y.root) hcache
  rcases hnative with hgen | ⟨pre, B, suf, s, t, Q, he, hr, ht, hc, hj, hv⟩
  · exact False.elim (hne (hc.1 hXm hg hgen))
  · exact ⟨s.cfg, Q, Store.certificate_on_store_chain hs hY he hr ht hc hj hv⟩

end Consensus.Goldilocks.Dynasty
end
