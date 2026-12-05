module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Tree

public section
namespace Consensus.Goldilocks.Dynasty.Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

private structure Caches (st : Store P ACP R) : Prop where
  F_mem : st.F ∈ st.toStore.tree
  J_mem : st.J ∈ st.toStore.tree
  F_J : st.toStore.Anc st.F st.J
  J_just : ∃ B ∈ st.toStore.tree, (st.σ B.root).J = st.J.root ∧ (st.σ B.root).hj = st.hj
  hmax_ge : ∀ B ∈ st.toStore.tree, (st.σ B.root).h ≤ st.hmax
  hmax_eq : ∃ B ∈ st.toStore.tree, (st.σ B.root).h = st.hmax
  F_fin : ∃ B ∈ st.toStore.tree, (st.σ B.root).F = st.F.root

private theorem caches {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) : Caches st := by
  classical
  induction hs with
  | refl =>
      have hg : P.genesisBlock acp₀ ∈ (init (P := P) (R := R) acp₀).toStore.tree := by
        change (if P.genesisRoot = P.genesisRoot then some _ else none) = some _
        simp
      refine ⟨hg, hg, .refl, ⟨_, hg, rfl, rfl⟩, ?_, ⟨_, hg, rfl⟩, ⟨_, hg, rfl⟩⟩
      intro B hb
      exact le_rfl
  | @tail pre post hr step ih =>
      have hreach := hr.tail step
      rcases step with ⟨B, hb⟩ | ⟨a, rfl⟩
      · have htree := onBlock_tree hb
        obtain ⟨pr, next, _, hn, _, _, _, hout⟩ := onBlock_eq_some hb
        let stock : Goldilocks.Store P ACP :=
          { pre.toStore with
            blocks := Function.update pre.blocks B.root (some B)
            σ := Function.update pre.σ B.root next.toChainState }
        obtain ⟨hk, hσ, _, hm, hJ, hF⟩ :=
          Goldilocks.Store.updateFinality_spec stock next.toChainState
        obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
          (stock.updateFinality next.toChainState) B.fgPayload
        have hpost : post.toStore =
            { stock.updateFinality next.toChainState with atts := atts } := by
          rw [hout]
          exact he
        have hblocks : post.blocks = Function.update pre.blocks B.root (some B) := by
          rw [hpost]
          exact hk
        have hsigma : post.σ = Function.update pre.σ B.root next.toChainState := by
          rw [hpost]
          exact hσ
        have hmax : post.hmax = max pre.hmax next.h := by
          rw [hpost]
          exact hm
        have Jcase : (post.J = pre.J ∧ post.hj = pre.hj) ∨
            (post.blocks next.J = some post.J ∧ post.hj = next.hj ∧
              post.toStore.Anc pre.F post.J) := by
          rw [hpost]
          rcases hJ with hJ | ⟨h1, h2, h3, _⟩
          · exact Or.inl hJ
          · exact Or.inr ⟨by simpa only [hk] using h1, h2,
              by simpa only [Goldilocks.Store.Anc, Goldilocks.Store.tree, hk] using h3⟩
        have Fcase : post.F = pre.F ∨
            (post.blocks next.F = some post.F ∧ post.toStore.Anc pre.F post.F ∧
              post.toStore.Anc post.F post.J) := by
          rw [hpost]
          rcases hF with hF | ⟨h1, h2, _, h3⟩
          · exact Or.inl hF
          · exact Or.inr ⟨by simpa only [hk] using h1,
              by simpa only [Goldilocks.Store.Anc, Goldilocks.Store.tree, hk] using h2,
              by simpa only [Goldilocks.Store.Anc, Goldilocks.Store.tree, hk] using h3⟩
        have fresh : ∀ Y ∈ pre.toStore.tree, Y.root ≠ B.root := by
          intro Y hy h
          rw [← h, (hy : pre.blocks Y.root = some Y)] at hn
          cases hn
        have hold : ∀ {Y}, Y ∈ pre.toStore.tree → Y ∈ post.toStore.tree := by
          intro Y hy
          rw [htree]
          exact Or.inr hy
        have hB : B ∈ post.toStore.tree := htree ▸ Set.mem_insert _ _
        have oldσ : ∀ {Y}, Y ∈ pre.toStore.tree → post.σ Y.root = pre.σ Y.root := by
          intro Y hy
          rw [hsigma, Function.update_of_ne (fresh Y hy)]
        have newσ : post.σ B.root = next.toChainState := by
          rw [hsigma, Function.update_self]
        have lookup : ∀ {r Y}, post.blocks r = some Y → Y ∈ post.toStore.tree := by
          intro r Y hy
          change post.blocks Y.root = some Y
          rw [root_eq_key hreach hy]
          exact hy
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rcases Fcase with h | ⟨h, _, _⟩
          · exact h ▸ hold ih.F_mem
          · exact lookup h
        · rcases Jcase with ⟨h, _⟩ | ⟨h, _, _⟩
          · exact h ▸ hold ih.J_mem
          · exact lookup h
        · rcases Fcase with h | ⟨_, _, h⟩
          · rw [h]
            rcases Jcase with ⟨h, _⟩ | ⟨_, _, h⟩
            · rw [h]
              exact ih.F_J.mono (fun _ hy => hold hy)
            · exact h
          · exact h
        · rcases Jcase with ⟨hJ, hj⟩ | ⟨hJ, hj, _⟩
          · obtain ⟨W, hw, h1, h2⟩ := ih.J_just
            exact ⟨W, hold hw, by rw [oldσ hw, h1, hJ], by rw [oldσ hw, h2, hj]⟩
          · exact ⟨B, hB, by rw [newσ, root_eq_key hreach hJ], by rw [newσ, hj]⟩
        · intro Y hy
          rw [hmax]
          rw [htree] at hy
          rcases hy with rfl | hy
          · rw [newσ]
            exact le_max_right _ _
          · rw [oldσ hy]
            exact (ih.hmax_ge Y hy).trans (le_max_left _ _)
        · rw [hmax]
          rcases le_total pre.hmax next.h with h | h
          · exact ⟨B, hB, by rw [newσ, max_eq_right h]⟩
          · obtain ⟨W, hw, he⟩ := ih.hmax_eq
            exact ⟨W, hold hw, by rw [oldσ hw, he, max_eq_left h]⟩
        · rcases Fcase with h | ⟨h, _, _⟩
          · obtain ⟨W, hw, he⟩ := ih.F_fin
            exact ⟨W, hold hw, by rw [oldσ hw, he, h]⟩
          · exact ⟨B, hB, by rw [newσ, root_eq_key hreach h]⟩
      · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
        rw [he]
        exact ⟨ih.F_mem, ih.J_mem, ih.F_J, ih.J_just, ih.hmax_ge, ih.hmax_eq, ih.F_fin⟩

/-- Cached checkpoints are held and ordered; their values and maximum height come
from actual stored replay states, independently of the registry's weights. -/
theorem cache_invariants {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) :
    st.F ∈ st.toStore.tree ∧ st.J ∈ st.toStore.tree ∧ st.toStore.Anc st.F st.J ∧
    (∃ B ∈ st.toStore.tree, (st.σ B.root).J = st.J.root ∧ (st.σ B.root).hj = st.hj) ∧
    (∀ B ∈ st.toStore.tree, (st.σ B.root).h ≤ st.hmax) ∧
    (∃ B ∈ st.toStore.tree, (st.σ B.root).h = st.hmax) ∧
    (∃ B ∈ st.toStore.tree, (st.σ B.root).F = st.F.root) := by
  have h := caches hs
  exact ⟨h.F_mem, h.J_mem, h.F_J, h.J_just, h.hmax_ge, h.hmax_eq, h.F_fin⟩

/-- Restricting the accepted tree to descendants of its cached finalization
produces a well-formed AC frame. -/
theorem frame_ok {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) : FrameOK st.toStore.toFrame := by
  obtain ⟨hf, hc, _⟩ := tree_coherent hs
  have hF := (cache_invariants hs).1
  exact ⟨hf.subset (fun _ h => h.1), hc.mono (fun _ h => h.1),
    ⟨⟨hF, .refl⟩, fun _ h => Anc.restrict .refl h.2⟩, fun _ h => ⟨h.1, h.2.1⟩⟩

end Consensus.Goldilocks.Dynasty.Store
end
