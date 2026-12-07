module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Frame
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.History

public section
namespace Consensus.Goldilocks.Dynasty.Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

/-- Each stored height entry has its own stored replay at that height and entry.
The no-crossing case uses the native dynasty entry preservation theorem. -/
theorem entry_state {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) {B : NodeBlock P ACP} (hb : B ∈ st.toStore.tree) :
    ∃ E ∈ st.toStore.tree, E.root = (st.σ B.root).Th ∧ st.toStore.Anc E B ∧
      (st.σ E.root).h = (st.σ B.root).h ∧ (st.σ E.root).Th = (st.σ B.root).Th := by
  classical
  induction hs generalizing B with
  | refl =>
      change (if B.root = P.genesisRoot then some (P.genesisBlock acp₀) else none) =
        some B at hb
      split_ifs at hb
      · cases hb
        exact ⟨_, by
          change (if P.genesisRoot = P.genesisRoot then some _ else none) = some _
          simp,
          rfl, .refl, rfl, rfl⟩
  | @tail pre post hr step ih =>
      rcases step with ⟨X, hx⟩ | ⟨a, rfl⟩
      · have htree := onBlock_tree hx
        obtain ⟨pr, next, hp, hn, hpr, _, ht, hout⟩ := onBlock_eq_some hx
        obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
          (Goldilocks.Store.updateFinality
            { pre.toStore with
              blocks := Function.update pre.blocks X.root (some X)
              σ := Function.update pre.σ X.root next.toChainState } next.toChainState) X.fgPayload
        have hσ := (Goldilocks.Store.updateFinality_spec
          { pre.toStore with
            blocks := Function.update pre.blocks X.root (some X)
            σ := Function.update pre.σ X.root next.toChainState } next.toChainState).2.1
        have hsigma : post.σ = Function.update pre.σ X.root next.toChainState := by
          rw [hout, he]
          exact hσ
        have fresh : ∀ Y ∈ pre.toStore.tree, Y.root ≠ X.root := by
          intro Y hy hh
          change pre.blocks Y.root = some Y at hy
          rw [hh, hn] at hy
          cases hy
        have hold : pre.toStore.tree ⊆ post.toStore.tree := by
          rw [htree]; exact Set.subset_insert _ _
        have oldσ : ∀ {Y}, Y ∈ pre.toStore.tree → post.σ Y.root = pre.σ Y.root := by
          intro Y hy
          rw [hsigma, Function.update_of_ne (fresh Y hy)]
        have newσ : post.σ X.root = next.toChainState := by
          rw [hsigma, Function.update_self]
        rw [htree] at hb
        rcases hb with rfl | hb
        · rcases stateTransition_entry { P.fg with registry := R } ht with
            ⟨hh, hTh, _⟩ | ⟨_, hTh⟩
          · obtain ⟨Y, hy⟩ := Option.isSome_iff_exists.mp hpr
            have hyr := root_eq_key hr hy
            have hym : Y ∈ pre.toStore.tree := by
              change pre.blocks Y.root = some Y
              rwa [hyr]
            obtain ⟨E, hE, hEr, hEY, hEh, hETh⟩ := ih hym
            have hYB : post.toStore.Anc Y B := .single ⟨hold hym,
              htree ▸ Set.mem_insert _ _, by rwa [hyr]⟩
            refine ⟨E, hold hE, ?_, (hEY.mono hold).trans hYB, ?_, ?_⟩
            · rw [newσ]
              exact hEr.trans (by rw [hyr]; exact hTh.symm)
            · rw [oldσ hE, newσ, hEh, hyr]
              exact hh.symm
            · rw [oldσ hE, newσ, hETh, hyr]
              exact hTh.symm
          · exact ⟨B, htree ▸ Set.mem_insert _ _, by rw [newσ]; exact hTh.symm,
              .refl, rfl, rfl⟩
        · obtain ⟨E, hE, hEr, hEB, hEh, hETh⟩ := ih hb
          exact ⟨E, hold hE, by rw [oldσ hb]; exact hEr, hEB.mono hold,
            by rw [oldσ hE, oldσ hb]; exact hEh,
            by rw [oldσ hE, oldσ hb]; exact hETh⟩
      · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
        rw [he] at hb ⊢
        exact ih hb

/-- Full ancestry and receipt clause used by the single-store contract. -/
theorem chain_local {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) {B : NodeBlock P ACP} (hb : B ∈ st.toStore.tree) :
    (∀ X ∈ st.chains B.root, X ∈ st.toStore.tree) ∧
    ParentLinked P.genesisRoot ((st.chains B.root).map (blockView encode)) ∧
    ((st.chains B.root = [] ∧ B = P.genesisBlock acp₀) ∨
      (st.chains B.root).getLast? = some B) ∧
    replay { P.fg with registry := R } ((st.chains B.root).map (blockView encode)) =
      some (st.chainState B.root) ∧
    (B = P.genesisBlock acp₀ → st.tests B.root = []) ∧
    (B ≠ P.genesisBlock acp₀ → ∃ pr, B.parent = some pr ∧
      st.chains B.root = st.chains pr ++ [B] ∧
      st.tests B.root = transitionTests { P.fg with registry := R }
        (st.chainState pr) (blockView encode B)) := by
  refine ⟨chains_mem hs B.root, parentLinked_of_linked encode (chains_linked hs B.root),
    ?_, chains_replay hs B.root, ?_, ?_⟩
  · have hl := chains_last hs hb
    cases he : (st.chains B.root).getLast? with
    | none =>
        left
        exact ⟨List.getLast?_eq_none_iff.mp he, by simpa only [he, Option.getD_none] using hl.symm⟩
    | some X =>
        have hXB : X = B := by simpa only [he, Option.getD_some] using hl
        exact Or.inr (congrArg some hXB)
  · intro he
    subst B
    exact (genesis_tables hs).2
  · intro hne
    rcases block_origin hs hb with ⟨he, _⟩ | ⟨pr, hp, _, hc, ht⟩
    · exact False.elim (hne he)
    · exact ⟨pr, hp, hc, ht⟩

end Consensus.Goldilocks.Dynasty.Store
end
