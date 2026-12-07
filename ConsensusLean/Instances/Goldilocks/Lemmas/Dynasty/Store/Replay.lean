module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Keys
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition

public section
namespace Consensus.Goldilocks.Dynasty.Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

theorem stateTransition_slot {gp : FGParams} {s t : ChainState gp.n gp.registry.App}
    {B : FGBlock gp.n} (ht : stateTransition gp s B = some t) :
    t.s = B.slot ∧ t.L = B.root ∧ s.s < B.slot := by
  unfold stateTransition at ht
  split at ht
  · rename_i h
    cases Option.some.inj ht
    obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
      { s.toChainState with s := B.slot } B.atts
    refine ⟨?_, ?_, h.1⟩ <;>
      simp only [countingState, he, heightEvents, finalizedCountingState] <;>
      (repeat' split) <;> rfl
  · cases ht

private theorem replay_append (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) :
    replay gp (c ++ [B]) = (replay gp c).bind (fun s => stateTransition gp s B) := by
  simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Every fork-local state is the exact replay of its stored ancestry; unused keys retain
the empty replay. This includes application state, installed snapshots and root slots. -/
theorem chains_replay {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) (r : Nat) :
    replay { P.fg with registry := R } ((st.chains r).map (blockView encode)) =
      some (st.chainState r) := by
  classical
  induction hs generalizing r with
  | refl => rfl
  | @tail pre post hr step ih =>
      rcases step with ⟨B, hb⟩ | ⟨a, rfl⟩
      · obtain ⟨pr, next, _, _, _, _, ht, rfl⟩ := onBlock_eq_some hb
        obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
          (Goldilocks.Store.updateFinality
            { pre.toStore with
              blocks := Function.update pre.blocks B.root (some B)
              σ := Function.update pre.σ B.root next.toChainState } next.toChainState) B.fgPayload
        have hk := (Goldilocks.Store.updateFinality_spec
          { pre.toStore with
            blocks := Function.update pre.blocks B.root (some B)
            σ := Function.update pre.σ B.root next.toChainState } next.toChainState).2.1
        rw [he]
        simp only [chainState, hk]
        by_cases h : r = B.root
        · subst r
          simp only [Function.update_self]
          change replay ({ P.fg with registry := R } : FGParams)
            ((pre.chains pr ++ [B]).map (blockView encode)) = some next
          dsimp only [Params.fg] at ih ht ⊢
          rw [List.map_append, List.map_singleton, replay_append, ih pr, Option.bind_some, ht]
        · simp only [Function.update_of_ne h]
          exact ih r
      · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
        rw [he]
        exact ih r

/-- Every held block's replay state has the block's own slot. -/
theorem block_slot {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) {B : NodeBlock P ACP} (hb : B ∈ st.toStore.tree) :
    (st.σ B.root).s = B.slot := by
  classical
  induction hs with
  | refl =>
      change (if B.root = P.genesisRoot then some (P.genesisBlock acp₀) else none) =
        some B at hb
      split_ifs at hb
      · cases hb
        rfl
  | @tail pre post hr step ih =>
      rcases step with ⟨X, hx⟩ | ⟨a, rfl⟩
      · have htree := onBlock_tree hx
        obtain ⟨pr, next, _, hn, _, _, ht, hout⟩ := onBlock_eq_some hx
        rw [htree] at hb
        rw [hout]
        obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
          (Goldilocks.Store.updateFinality
            { pre.toStore with
              blocks := Function.update pre.blocks X.root (some X)
              σ := Function.update pre.σ X.root next.toChainState } next.toChainState) X.fgPayload
        have hk := (Goldilocks.Store.updateFinality_spec
          { pre.toStore with
            blocks := Function.update pre.blocks X.root (some X)
            σ := Function.update pre.σ X.root next.toChainState } next.toChainState).2.1
        rw [he]
        change ((Goldilocks.Store.updateFinality _ next.toChainState).σ B.root).s = B.slot
        rw [hk]
        change (Function.update pre.σ X.root next.toChainState B.root).s = B.slot
        rcases hb with rfl | hb
        · rw [Function.update_self]
          exact (stateTransition_slot ht).1
        · have hne : B.root ≠ X.root := by
            intro h
            change pre.blocks B.root = some B at hb
            rw [h, hn] at hb
            cases hb
          rw [Function.update_of_ne hne]
          exact ih hb
      · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
        rw [he] at hb ⊢
        exact ih hb

/-- Each non-genesis block retains the chain and test receipt of its actual parent state. -/
theorem block_origin {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) {B : NodeBlock P ACP} (hb : B ∈ st.toStore.tree) :
    (B = P.genesisBlock acp₀ ∧ st.tests B.root = []) ∨
      ∃ pr, B.parent = some pr ∧ (st.blocks pr).isSome ∧
        st.chains B.root = st.chains pr ++ [B] ∧
        st.tests B.root = transitionTests { P.fg with registry := R }
          (st.chainState pr) (blockView encode B) := by
  classical
  induction hs with
  | refl =>
      change (if B.root = P.genesisRoot then some (P.genesisBlock acp₀) else none) =
        some B at hb
      split_ifs at hb
      · cases hb
        exact Or.inl ⟨rfl, rfl⟩
  | @tail pre post hr step ih =>
      rcases step with ⟨X, hx⟩ | ⟨a, rfl⟩
      · have htree := onBlock_tree hx
        obtain ⟨pr, next, hp, hn, hpr, _, ht, hout⟩ := onBlock_eq_some hx
        have fresh : ∀ r, (pre.blocks r).isSome → r ≠ X.root := by
          intro r h rfl
          simp [hn] at h
        have newparent := fresh pr hpr
        rw [htree] at hb
        obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
          (Goldilocks.Store.updateFinality
            { pre.toStore with
              blocks := Function.update pre.blocks X.root (some X)
              σ := Function.update pre.σ X.root next.toChainState } next.toChainState) X.fgPayload
        obtain ⟨hk, hσ, _⟩ := Goldilocks.Store.updateFinality_spec
          { pre.toStore with
            blocks := Function.update pre.blocks X.root (some X)
            σ := Function.update pre.σ X.root next.toChainState } next.toChainState
        rw [hout, he]
        dsimp only [Params.fg] at ht ⊢
        rcases hb with rfl | hb
        · right
          refine ⟨pr, hp, ?_, ?_, ?_⟩
          · rw [hk]
            simpa only [Function.update_of_ne newparent] using hpr
          · change Function.update pre.chains B.root (pre.chains pr ++ [B]) B.root =
              Function.update pre.chains B.root (pre.chains pr ++ [B]) pr ++ [B]
            simp only [Function.update_self, Function.update_of_ne newparent]
          · simp only [chainState, hσ, Function.update_self, Function.update_of_ne newparent]
        · have oldroot : B.root ≠ X.root :=
            fresh B.root (by rw [(hb : pre.blocks B.root = some B)]; rfl)
          rcases ih hb with ⟨hg, htest⟩ | ⟨r, hpar, hheld, hc, htest⟩
          · left
            exact ⟨hg, by simpa only [Function.update_of_ne oldroot] using htest⟩
          · have oldparent := fresh r hheld
            right
            refine ⟨r, hpar, ?_, ?_, ?_⟩
            · rw [hk]
              simpa only [Function.update_of_ne oldparent] using hheld
            · simpa only [Function.update_of_ne oldroot, Function.update_of_ne oldparent] using hc
            · simpa only [Params.fg, chainState, hσ, Function.update_of_ne oldroot,
                Function.update_of_ne oldparent] using htest
      · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
        rw [he] at hb ⊢
        exact ih hb

/-- Genesis keeps its empty replay ancestry and consumes no tests. Fresh-root
admission cannot overwrite either table at the genesis key. -/
theorem genesis_tables {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) :
    st.chains P.genesisRoot = [] ∧ st.tests P.genesisRoot = [] := by
  classical
  have hg : ∀ {s : Store P ACP R}, Reachable encode acp₀ s →
      s.blocks P.genesisRoot = some (P.genesisBlock acp₀) := by
    intro s hr
    induction hr with
    | refl => simp [init, Goldilocks.Store.init]
    | @tail pre post hr step ih =>
        rcases step with ⟨B, hb⟩ | ⟨a, rfl⟩
        · obtain ⟨pr, next, _, hn, _, _, _, hout⟩ := onBlock_eq_some hb
          have hne : P.genesisRoot ≠ B.root := by
            intro he
            rw [← he, ih] at hn
            cases hn
          rw [hout]
          obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
            (Goldilocks.Store.updateFinality
              { pre.toStore with
                blocks := Function.update pre.blocks B.root (some B)
                σ := Function.update pre.σ B.root next.toChainState } next.toChainState) B.fgPayload
          rw [he]
          change (Goldilocks.Store.updateFinality _ _).blocks _ = _
          rw [(Goldilocks.Store.updateFinality_spec _ _).1]
          exact (Function.update_of_ne hne _ _).trans ih
        · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
          rw [he]
          exact ih
  induction hs with
  | refl => exact ⟨rfl, rfl⟩
  | @tail pre post hr step ih =>
      rcases step with ⟨B, hb⟩ | ⟨a, rfl⟩
      · obtain ⟨pr, next, _, hn, _, _, _, hout⟩ := onBlock_eq_some hb
        have hne : P.genesisRoot ≠ B.root := by
          intro he
          rw [← he, hg hr] at hn
          cases hn
        rw [hout]
        exact ⟨(Function.update_of_ne hne _ _).trans ih.1,
          (Function.update_of_ne hne _ _).trans ih.2⟩
      · exact ih

end Consensus.Goldilocks.Dynasty.Store
end
