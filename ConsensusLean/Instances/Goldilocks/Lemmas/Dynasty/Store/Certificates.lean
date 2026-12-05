module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Entry

public section
namespace Consensus.Goldilocks.Dynasty.Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

/-- Transport a native, same-step naming certificate to the actual held outer
chain. The signer set is unchanged through counting and attestation provenance. -/
theorem certificate_on_store_chain {encode : ACP → Nat} {acp₀ : ACP}
    {st : Store P ACP R} (hs : Reachable encode acp₀ st)
    {Y X : NodeBlock P ACP} (hY : Y ∈ st.toStore.tree)
    {pre suf : List (FGBlock P.n)} {B : FGBlock P.n}
    {s t : ChainState P.n R.App} {Q : Finset (Fin P.n)}
    (he : (st.chains Y.root).map (blockView encode) = pre ++ B :: suf)
    (hr : replay { P.fg with registry := R } pre = some s)
    (ht : stateTransition { P.fg with registry := R } s B = some t)
    (hc : CountedAt { P.fg with registry := R }
      ((st.chains Y.root).map (blockView encode)) s.h s.cfg Q (pre ++ [B]))
    (hj : let post := finalizedCountingState s.cfg (countingState s B)
      JustificationGuard s.cfg post ∧ post.Th = X.root ∧ Q = post.target)
    (hv : ∀ v ∈ Q, ∃ a ∈ P.fg.chainAtts
      (((st.chains Y.root).map (blockView encode)).map FGBlock.toFGBlock),
      a.val = v ∧ a.T = X.root) :
    dualQuorum s.cfg Q ∧ CountedOnStoreChain R encode st.toStore s.cfg Q X ∧
      ∀ v ∈ Q, ∃ Z ∈ st.toStore.tree, ∃ a ∈ Z.fgPayload,
        a.val = v ∧ a.T = X.root := by
  have hQ : dualQuorum s.cfg Q := by
    rw [hj.2.2]
    exact hj.1.1
  refine ⟨hQ, ?_, ?_⟩
  · refine ⟨st.chains Y.root, chains_mem hs Y.root, ?_⟩
    change ParentLinked P.genesisRoot ((st.chains Y.root).map (blockView encode)) ∧ _
    refine ⟨(chain_local hs hY).2.1, ⟨_, chains_replay hs Y.root⟩,
      pre, B, suf, s, t, s.h, he, hr, ht, rfl, hc, Or.inr ?_⟩
    exact ⟨hj.1, by
      exact ((finalizedCountingState_fields s.cfg (countingState s B)).1.trans
        (countingState_fields s B).1).symm, hj.2.1, hj.2.2⟩
  · intro v hmem
    obtain ⟨a, ha, hav, haT⟩ := hv v hmem
    change a ∈ (((st.chains Y.root).map (blockView encode)).map FGBlock.toFGBlock).flatMap
      FG.FGBlock.atts at ha
    obtain ⟨fb, hfb, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hfb
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hb
    exact ⟨Z, chains_mem hs Y.root Z hZ, a, ha, hav, haT⟩

end Consensus.Goldilocks.Dynasty.Store
end
