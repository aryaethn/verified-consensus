module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Keys
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Chains
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Fields
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

public section
namespace Consensus.Goldilocks.Dynasty.Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

private theorem basic_tree {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) :
    st.toStore.tree.Finite ∧ P.genesisBlock acp₀ ∈ st.toStore.tree ∧
      ∀ B ∈ st.toStore.tree, ∀ pr, B.parent = some pr →
        ∃ X, st.blocks pr = some X ∧ X.slot < B.slot := by
  classical
  induction hs with
  | refl =>
      have mem : ∀ B : NodeBlock P ACP,
          B ∈ (init (P := P) (R := R) acp₀).toStore.tree ↔ B = P.genesisBlock acp₀ := by
        intro B
        change (if B.root = P.genesisRoot then some (P.genesisBlock acp₀) else none) =
          some B ↔ _
        split_ifs with h
        · exact ⟨fun e => (Option.some.inj e).symm, fun e => e ▸ rfl⟩
        · constructor
          · intro e
            cases e
          · intro e
            exact absurd (by rw [e]; rfl) h
      refine ⟨(Set.finite_singleton _).subset (fun B hb => mem B |>.mp hb),
        (mem _).mpr rfl, ?_⟩
      intro B hb pr hp
      rw [(mem B).mp hb] at hp
      cases hp
  | @tail pre post hr step ih =>
      rcases step with ⟨B, hb⟩ | ⟨a, rfl⟩
      · have htree := onBlock_tree hb
        obtain ⟨pr, next, hp, hn, hpr, _, ht, hout⟩ := onBlock_eq_some hb
        have hblocks : post.blocks = Function.update pre.blocks B.root (some B) := by
          rw [hout]
          obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
            (Goldilocks.Store.updateFinality
              { pre.toStore with
                blocks := Function.update pre.blocks B.root (some B)
                σ := Function.update pre.σ B.root next.toChainState } next.toChainState) B.fgPayload
          rw [he]
          exact (Goldilocks.Store.updateFinality_spec _ next.toChainState).1
        obtain ⟨X, hx⟩ := Option.isSome_iff_exists.mp hpr
        have hxr := root_eq_key hr hx
        have hxm : X ∈ pre.toStore.tree := by
          change pre.blocks X.root = some X
          rwa [hxr]
        have hxs : X.slot < B.slot := by
          have hslot := (stateTransition_slot ht).2.2
          change (pre.σ pr).s < B.slot at hslot
          rw [← hxr, block_slot hr hxm] at hslot
          exact hslot
        have fresh : ∀ Y ∈ pre.toStore.tree, Y.root ≠ B.root := by
          intro Y hy h
          change pre.blocks Y.root = some Y at hy
          rw [h, hn] at hy
          cases hy
        refine ⟨htree ▸ ih.1.insert B, htree ▸ Set.mem_insert_of_mem _ ih.2.1, ?_⟩
        intro Y hy r hyr
        rw [htree] at hy
        rcases hy with rfl | hy
        · have er := Option.some.inj (hp.symm.trans hyr)
          subst r
          refine ⟨X, ?_, hxs⟩
          rw [hblocks, Function.update_of_ne (hxr ▸ fresh X hxm)]
          exact hx
        · obtain ⟨Z, hz, hzs⟩ := ih.2.2 Y hy r hyr
          have hzr := root_eq_key hr hz
          have hzm : Z ∈ pre.toStore.tree := by
            change pre.blocks Z.root = some Z
            rwa [hzr]
          refine ⟨Z, ?_, hzs⟩
          rw [hblocks, Function.update_of_ne (hzr ▸ fresh Z hzm)]
          exact hz
      · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
        rw [he]
        exact ih

/-- Accepted blocks form a finite coherent tree containing genesis. -/
theorem tree_coherent {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) :
    st.toStore.tree.Finite ∧ Coherent st.toStore.tree ∧
      P.genesisBlock acp₀ ∈ st.toStore.tree := by
  obtain ⟨hf, hg, hp⟩ := basic_tree hs
  refine ⟨hf, ⟨?_, ?_⟩, hg⟩
  · intro B hb C hc he
    exact Option.some.inj ((hb : st.blocks B.root = some B).symm.trans
      (he ▸ (hc : st.blocks C.root = some C)))
  · intro B hb C hc hpar
    obtain ⟨X, hx, hxs⟩ := hp C hc B.root hpar
    have hXB : X = B := Option.some.inj (hx.symm.trans hb)
    exact hXB ▸ hxs

/-- Every held block extends genesis through actual held parent edges. -/
theorem genesis_anc {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) {B : NodeBlock P ACP} (hb : B ∈ st.toStore.tree) :
    st.toStore.Anc (P.genesisBlock acp₀) B := by
  have hg := (tree_coherent hs).2.2
  have h := linked_anc hg (chains_mem hs B.root) (chains_linked hs B.root) (Or.inl rfl)
  rwa [chains_last hs hb] at h

/-- Every replay-named checkpoint is an actual held ancestor, not a same-root
substitute from a different branch. -/
theorem checkpoint_anc {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) {B : NodeBlock P ACP} (hb : B ∈ st.toStore.tree) :
    (∃ X ∈ st.toStore.tree, X.root = (st.σ B.root).Th ∧ st.toStore.Anc X B) ∧
    (∃ X ∈ st.toStore.tree, X.root = (st.σ B.root).J ∧ st.toStore.Anc X B) ∧
    (∃ X ∈ st.toStore.tree, X.root = (st.σ B.root).F ∧ st.toStore.Anc X B) := by
  have hr := replay_roots (chains_replay hs B.root)
  have named : ∀ r ∈ P.genesisRoot :: (st.chains B.root).map (fun X => X.root),
      ∃ X ∈ st.toStore.tree, X.root = r ∧ st.toStore.Anc X B := by
    intro r hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨P.genesisBlock acp₀, (tree_coherent hs).2.2, rfl, genesis_anc hs hb⟩
    · obtain ⟨X, hx, rfl⟩ := List.mem_map.mp hm
      refine ⟨X, chains_mem hs B.root X hx, rfl, ?_⟩
      have ha := linked_anc (tree_coherent hs).2.2 (chains_mem hs B.root)
        (chains_linked hs B.root) (Or.inr hx)
      rwa [chains_last hs hb] at ha
  have hroots : (st.σ B.root).Th ∈ P.genesisRoot ::
      (st.chains B.root).map (fun X => X.root) ∧
      (st.σ B.root).J ∈ P.genesisRoot :: (st.chains B.root).map (fun X => X.root) ∧
      (st.σ B.root).F ∈ P.genesisRoot :: (st.chains B.root).map (fun X => X.root) := by
    simpa only [Params.fg, List.map_map, blockView, Block.fgView, chainState,
      Function.comp_def] using
      And.intro hr.1 (And.intro hr.2.1 hr.2.2.1)
  exact ⟨named _ hroots.1, named _ hroots.2.1, named _ hroots.2.2⟩

end Consensus.Goldilocks.Dynasty.Store
end
