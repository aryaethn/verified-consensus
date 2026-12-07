module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRetention
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

namespace Consensus.Goldilocks.Dynasty
open ProtocolBlocks

section Store
variable {P : Params} {ACP : Type} {R : Registry P.n}
  {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}

/-- Full replay gives the quorum-independent invariant at every store key. -/
theorem store_chain_invariant (hs : Store.Reachable encode acp₀ st) (r : Nat) :
    FG.QuorumStep.Invariant P.fg (st.σ r) := by
  exact (FGExecution.dynasty { P.fg with registry := R }).invariant
    ((FGExecution.dynasty_replay _ _).trans (Store.chains_replay hs r))

/-- Genesis retains its initial state, including in non-constant registries. -/
theorem store_genesis_state (hs : Store.Reachable encode acp₀ st) :
    st.σ P.genesisRoot = FG.ChainState.init P.fg := by
  have hr := Store.chains_replay hs P.genesisRoot
  rw [(Store.genesis_tables hs).1] at hr
  change some (initial { P.fg with registry := R }) = some (st.chainState P.genesisRoot) at hr
  exact (congrArg (fun s : ChainState P.n R.App => s.toChainState)
    (Option.some.inj hr)).symm

/-- Heights cannot fall along held ancestry. -/
theorem store_ancestry_height (hs : Store.Reachable encode acp₀ st)
    {B W : NodeBlock P ACP} (ha : st.toStore.Anc B W) :
    (st.σ B.root).h ≤ (st.σ W.root).h := by
  induction ha with
  | refl => exact le_rfl
  | tail _ edge ih =>
    have ht := store_execution_step hs edge.1 edge.2.1 edge.2.2
    simp only [store_execution_stateAt, store_execution_embed] at ht
    rcases stateTransition_height _ ht with hh | hh <;>
      simp only [Store.chainState] at hh <;> omega

/-- Equal heights along held ancestry keep the same entry root. -/
theorem store_ancestry_entry (hs : Store.Reachable encode acp₀ st)
    {B W : NodeBlock P ACP} (ha : st.toStore.Anc B W)
    (hh : (st.σ W.root).h = (st.σ B.root).h) :
    (st.σ W.root).Th = (st.σ B.root).Th := by
  induction ha with
  | refl => rfl
  | tail ha edge ih =>
    have ht := store_execution_step hs edge.1 edge.2.1 edge.2.2
    simp only [store_execution_stateAt, store_execution_embed] at ht
    have hm := store_ancestry_height hs ha
    rcases stateTransition_entry _ ht with he | he
    · simp only [Store.chainState] at he
      exact he.2.1.trans (ih (by omega))
    · simp only [Store.chainState] at he
      omega

/-- Every intervening height has an actual self-entry ancestor in this store. -/
theorem store_entry_at_height (hs : Store.Reachable encode acp₀ st)
    {C : NodeBlock P ACP} (hc : C ∈ st.toStore.tree) {h : Nat}
    (h1 : 1 ≤ h) (hle : h ≤ (st.σ C.root).h) :
    ∃ B ∈ st.toStore.tree, st.toStore.Anc B C ∧
      (st.σ B.root).h = h ∧ (st.σ B.root).Th = B.root := by
  have key {W : NodeBlock P ACP} (hw : W ∈ st.toStore.tree)
      (he : (st.σ W.root).h = h) :
      ∃ B ∈ st.toStore.tree, st.toStore.Anc B W ∧
        (st.σ B.root).h = h ∧ (st.σ B.root).Th = B.root := by
    obtain ⟨B, hb, hr, ha, hh, ht⟩ := Store.entry_state hs hw
    exact ⟨B, hb, ha, hh.trans he, ht.trans hr.symm⟩
  have ha := Store.genesis_anc hs hc
  induction ha with
  | refl =>
    have hg : (st.σ (P.genesisBlock acp₀).root).h = 1 := by
      rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, store_genesis_state hs]
      rfl
    exact key (Store.tree_coherent hs).2.2 (by omega)
  | @tail X Y _ edge ih =>
    rcases eq_or_lt_of_le hle with he | he
    · exact key edge.2.1 he.symm
    · have ht := store_execution_step hs edge.1 edge.2.1 edge.2.2
      simp only [store_execution_stateAt, store_execution_embed] at ht
      have lower : h ≤ (st.σ X.root).h := by
        rcases stateTransition_height _ ht with hh | hh <;>
          simp only [Store.chainState] at hh <;> omega
      obtain ⟨B, hb, ha, hh, ht⟩ := ih edge.1 lower
      exact ⟨B, hb, ha.tail edge, hh, ht⟩

private theorem step_justification {gp : FGParams}
    {s t : ChainState gp.n gp.registry.App} {b : FGBlock gp.n}
    (ht : stateTransition gp s b = some t) :
    (t.J = s.J ∧ t.hj = s.hj) ∨ (t.J = s.Th ∧ t.hj = s.h) := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  have hm := countingState_fields s b
  have hJ : (countingState s b).J = s.J := by
    obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
      { s.toChainState with s := b.slot } b.atts
    simp only [countingState, he]
  obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s b)
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s b) with
    ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
  · right
    simp only [he, FG.ChainState.advance, hf]
    exact ⟨hm.2.1, hm.1⟩
  · left
    simp only [he, FG.ChainState.advance, hf]
    exact ⟨hJ, hm.2.2.1⟩
  · left
    simp only [he, hf]
    exact ⟨hJ, hm.2.2.1⟩

private theorem step_pending_justification {gp : FGParams}
    {s t : ChainState gp.n gp.registry.App} {b : FGBlock gp.n}
    (ht : stateTransition gp s b = some t) :
    ∀ p ∈ t.pending, p ∈ s.pending ∨ p = (t.hj, t.J) := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  have hm := countingState_fields s b
  obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s b)
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s b) with
    ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
  · simp only [he, FG.ChainState.advance, hf]
    intro p hp
    exact Or.inr (List.mem_singleton.mp hp)
  · simp only [he, FG.ChainState.advance, hf]
    exact fun p hp => Or.inl (hm.2.2.2.2 ▸ (List.mem_filter.mp hp).1)
  · simp only [he, hf]
    exact fun p hp => Or.inl (hm.2.2.2.2 ▸ (List.mem_filter.mp hp).1)

/-- Pending pairs retain a held state on the block's own chain that justified
the exact pair. -/
theorem store_pending_justified (hs : Store.Reachable encode acp₀ st)
    {W : NodeBlock P ACP} (hw : W ∈ st.toStore.tree) :
    ∀ p ∈ (st.σ W.root).pending,
      ∃ D ∈ st.toStore.tree, st.toStore.Anc D W ∧
        (st.σ D.root).hj = p.1 ∧ (st.σ D.root).J = p.2 := by
  induction Store.genesis_anc hs hw with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, store_genesis_state hs]
    simp [FG.ChainState.init]
  | @tail X Y _ edge ih =>
    have ht := store_execution_step hs edge.1 edge.2.1 edge.2.2
    simp only [store_execution_stateAt, store_execution_embed] at ht
    intro p hp
    rcases step_pending_justification ht p hp with hp | hp
    · obtain ⟨D, hD, hDX, hh, hJ⟩ := ih edge.1 p hp
      exact ⟨D, hD, hDX.tail edge, hh, hJ⟩
    · exact ⟨Y, edge.2.1, .refl, congrArg Prod.fst hp.symm, congrArg Prod.snd hp.symm⟩

/-- A replay-named justification is genesis or a held self-entry at its height. -/
theorem store_justification_entry (hs : Store.Reachable encode acp₀ st)
    {W : NodeBlock P ACP} (hw : W ∈ st.toStore.tree) :
    ∃ B ∈ st.toStore.tree, B.root = (st.σ W.root).J ∧ st.toStore.Anc B W ∧
      ((B = P.genesisBlock acp₀ ∧ (st.σ W.root).hj = 0) ∨
        ((st.σ B.root).h = (st.σ W.root).hj ∧ (st.σ B.root).Th = B.root)) := by
  have ha := Store.genesis_anc hs hw
  induction ha with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, store_genesis_state hs]
    exact ⟨_, (Store.tree_coherent hs).2.2, rfl, .refl, Or.inl ⟨rfl, rfl⟩⟩
  | tail _ edge ih =>
    have ht := store_execution_step hs edge.1 edge.2.1 edge.2.2
    simp only [store_execution_stateAt, store_execution_embed] at ht
    rcases step_justification ht with he | he <;> simp only [Store.chainState] at he
    · obtain ⟨B, hb, hr, ha, hc⟩ := ih edge.1
      exact ⟨B, hb, hr.trans he.1.symm, ha.tail edge, he.2 ▸ hc⟩
    · obtain ⟨B, hb, hr, ha, hh, hTh⟩ := Store.entry_state hs edge.1
      exact ⟨B, hb, hr.trans he.1.symm, ha.tail edge,
        Or.inr ⟨hh.trans he.2.symm, hTh.trans hr.symm⟩⟩

/-- The cached justification has the same self-entry geometry as its witness. -/
theorem store_J_self_entry (hs : Store.Reachable encode acp₀ st) :
    (st.J = P.genesisBlock acp₀ ∧ st.hj = 0) ∨
      ((st.σ st.J.root).h = st.hj ∧ (st.σ st.J.root).Th = st.J.root) := by
  obtain ⟨_, hJ, _, ⟨W, hw, hr, hh⟩, _⟩ := Store.cache_invariants hs
  obtain ⟨B, hb, hB, _, hc⟩ := store_justification_entry hs hw
  have he : B = st.J := (Store.tree_coherent hs).2.1.1 hb hJ (hB.trans hr)
  subst B
  rwa [hh] at hc

private theorem update_hj_le (s : Goldilocks.Store P ACP) (q : FG.ChainState P.n) :
    s.hj ≤ (s.updateFinality q).hj := by
  rcases (Goldilocks.Store.updateFinality_spec s q).2.2.2.2.1 with h | ⟨_, he, _, hlex⟩
  · exact le_of_eq h.2.symm
  · rw [he]
    rcases hlex with h | h
    · exact h.le
    · exact le_of_eq h.1

private theorem update_hj_ge (s : Goldilocks.Store P ACP) (q : FG.ChainState P.n)
    {X : NodeBlock P ACP} (hx : X ∈ s.tree) (hr : X.root = q.J)
    (ha : s.Anc s.F X) : q.hj ≤ (s.updateFinality q).hj := by
  classical
  by_cases h : q.hj ≤ s.hj
  · exact h.trans (update_hj_le s q)
  change s.blocks X.root = some X at hx
  rw [hr] at hx
  have ht : ({ s with hmax := max s.hmax q.h } : Goldilocks.Store P ACP).Anc s.F X ∧
      Goldilocks.Store.LexLt (s.hj, s.J.root) (q.hj, q.J) :=
    ⟨ha, Or.inl (Nat.lt_of_not_ge h)⟩
  unfold Goldilocks.Store.updateFinality
  dsimp only
  simp only [hx, eq_true ht, ite_true]
  split <;> (first | exact le_rfl | split_ifs <;> exact le_rfl)

private theorem accepted_hj_le {st' : Store P ACP R} {B : NodeBlock P ACP}
    (hb : Store.onBlock encode st B = some st') : st.hj ≤ st'.hj := by
  obtain ⟨pr, next, _, _, _, _, _, hout⟩ := Store.onBlock_eq_some hb
  rw [hout]
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
    (Goldilocks.Store.updateFinality
      { st.toStore with
        blocks := Function.update st.blocks B.root (some B)
        σ := Function.update st.σ B.root next.toChainState } next.toChainState) B.fgPayload
  rw [he]
  exact update_hj_le
    { st.toStore with
      blocks := Function.update st.blocks B.root (some B)
      σ := Function.update st.σ B.root next.toChainState } next.toChainState

private theorem old_ancestry (hs : Store.Reachable encode acp₀ st)
    {B X Y : NodeBlock P ACP} (hn : st.blocks B.root = none)
    (ha : Anc (insert B st.toStore.tree) X Y) (hy : Y ∈ st.toStore.tree) :
    st.toStore.Anc X Y := by
  induction ha with
  | refl => exact .refl
  | tail _ edge ih =>
    rcases (Store.genesis_anc hs hy).cases_tail with he | ⟨Z, _, hz⟩
    · subst he
      cases edge.2.2
    have hr := Option.some.inj (hz.2.2.symm.trans edge.2.2)
    rcases edge.1 with rfl | hx
    · have hZ := hz.1
      change st.blocks Z.root = some Z at hZ
      rw [hr, hn] at hZ
      cases hZ
    · exact (ih hx).tail ⟨hx, hy, edge.2.2⟩

/-- Cached justification dominates every held justification above finality. -/
theorem store_jmax (hs : Store.Reachable encode acp₀ st) :
    ∀ D ∈ st.toStore.tree, ∀ X ∈ st.toStore.tree,
      X.root = (st.σ D.root).J → st.toStore.Anc st.F X →
      (st.σ D.root).hj ≤ st.hj := by
  classical
  induction hs with
  | refl => exact fun _ _ _ _ _ _ => le_rfl
  | @tail pre post hr step ih =>
    rcases step with ⟨B, hb⟩ | ⟨a, rfl⟩
    · have htree := Store.onBlock_tree hb
      obtain ⟨pr, next, _, hn, _, _, _, hout⟩ := Store.onBlock_eq_some hb
      let stock : Goldilocks.Store P ACP :=
        { pre.toStore with
          blocks := Function.update pre.blocks B.root (some B)
          σ := Function.update pre.σ B.root next.toChainState }
      obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
        (stock.updateFinality next.toChainState) B.fgPayload
      have hpost : post.toStore =
          { stock.updateFinality next.toChainState with atts := atts } := by
        rw [hout]
        exact he
      obtain ⟨hk, hσ, _, _, _, hF⟩ :=
        Goldilocks.Store.updateFinality_spec stock next.toChainState
      have fresh : ∀ Y ∈ pre.toStore.tree, Y.root ≠ B.root := by
        intro Y hy h
        rw [← h, (hy : pre.blocks Y.root = some Y)] at hn
        cases hn
      have oldσ : ∀ Y ∈ pre.toStore.tree, post.σ Y.root = pre.σ Y.root := by
        intro Y hy
        rw [hpost, hσ]
        exact Function.update_of_ne (fresh Y hy) _ _
      have newσ : post.σ B.root = next.toChainState := by
        rw [hpost, hσ]
        exact Function.update_self _ _ _
      have ht : stock.tree = post.toStore.tree := by
        rw [hpost]
        ext Y
        change stock.blocks Y.root = some Y ↔
          (stock.updateFinality next.toChainState).blocks Y.root = some Y
        rw [hk]
      intro D hd X hx hxr hfx
      have hfx' : stock.Anc pre.F X := by
        have hf : stock.Anc pre.F post.F := by
          rcases hF with h | ⟨_, h, _, _⟩
          · rw [show post.F = pre.F from hpost ▸ h]
            exact .refl
          · simpa only [hpost] using h
        exact hf.trans (ht ▸ hfx)
      rw [htree] at hd
      rcases hd with rfl | hd
      · rw [newσ] at hxr ⊢
        rw [hpost]
        exact update_hj_ge stock next.toChainState (ht ▸ hx) hxr hfx'
      · rw [oldσ D hd] at hxr ⊢
        obtain ⟨Z, hz, hzr, _⟩ := (Store.checkpoint_anc hr hd).2.1
        have hxs : X ∈ pre.toStore.tree := by
          rw [htree] at hx
          rcases hx with rfl | hx
          · have hroot : Z.root = X.root := hzr.trans hxr.symm
            exact False.elim (fresh Z hz hroot)
          · exact hx
        have ha : pre.toStore.Anc pre.F X :=
          old_ancestry hr hn (by rw [← htree, ← ht]; exact hfx') hxs
        exact (ih D hd X hxs hxr ha).trans
          (by rw [hpost]; exact update_hj_le stock next.toChainState)
    · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
      rw [he]
      exact ih

private theorem store_final_carrier (hs : Store.Reachable encode acp₀ st) :
    ∃ B ∈ st.toStore.tree, (st.σ B.root).F = st.F.root ∧ (st.σ B.root).hF ≤ st.hj := by
  classical
  induction hs with
  | refl =>
    exact ⟨P.genesisBlock acp₀, (Store.tree_coherent (encode := encode)
      (.refl (a := Store.init acp₀))).2.2,
      rfl, le_rfl⟩
  | @tail pre post hr step ih =>
    rcases step with ⟨B, hb⟩ | ⟨a, rfl⟩
    · have htree := Store.onBlock_tree hb
      obtain ⟨pr, next, _, hn, _, _, _, hout⟩ := Store.onBlock_eq_some hb
      let stock : Goldilocks.Store P ACP :=
        { pre.toStore with
          blocks := Function.update pre.blocks B.root (some B)
          σ := Function.update pre.σ B.root next.toChainState }
      obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
        (stock.updateFinality next.toChainState) B.fgPayload
      have hpost : post.toStore =
          { stock.updateFinality next.toChainState with atts := atts } := by
        rw [hout]
        exact he
      obtain ⟨hk, hσ, _, _, _, hF⟩ :=
        Goldilocks.Store.updateFinality_spec stock next.toChainState
      have fresh : ∀ Y ∈ pre.toStore.tree, Y.root ≠ B.root := by
        intro Y hy h
        rw [← h, (hy : pre.blocks Y.root = some Y)] at hn
        cases hn
      have hold : pre.toStore.tree ⊆ post.toStore.tree := by
        rw [htree]
        exact Set.subset_insert _ _
      have oldσ : ∀ Y ∈ pre.toStore.tree, post.σ Y.root = pre.σ Y.root := by
        intro Y hy
        rw [hpost, hσ]
        exact Function.update_of_ne (fresh Y hy) _ _
      have newσ : post.σ B.root = next.toChainState := by
        rw [hpost, hσ]
        exact Function.update_self _ _ _
      have hB : B ∈ post.toStore.tree := htree ▸ Set.mem_insert _ _
      rcases hF with hf | ⟨hf, hfold, hfneq, hfj⟩
      · obtain ⟨W, hw, hwr, hwh⟩ := ih
        refine ⟨W, hold hw, ?_, ?_⟩
        · rw [oldσ W hw, hwr]
          exact congrArg Block.root (show pre.F = post.F from by rw [hpost]; exact hf.symm)
        · rw [oldσ W hw, hpost]
          exact hwh.trans (update_hj_le stock next.toChainState)
      · have hfr : (post.σ B.root).F = post.F.root := by
          rw [newσ]
          exact (Store.root_eq_key (hr.tail (Or.inl ⟨B, hb⟩))
            (show post.blocks next.F = some post.F from by rw [hpost]; exact hk ▸ hf)).symm
        refine ⟨B, hB, hfr, ?_⟩
        have hle := (store_chain_invariant (hr.tail (Or.inl ⟨B, hb⟩)) B.root).hF_le_hj
        obtain ⟨X, hx, hxr, hax⟩ := (Store.checkpoint_anc (hr.tail (Or.inl ⟨B, hb⟩)) hB).2.1
        by_cases ha : post.toStore.Anc post.F X
        · exact hle.trans (store_jmax (hr.tail (Or.inl ⟨B, hb⟩)) B hB X hx hxr ha)
        · have hfX := (Store.checkpoint_anc (hr.tail (Or.inl ⟨B, hb⟩)) hB).2.2
          obtain ⟨Y, hy, hyr, hay⟩ := hfX
          have heq : Y = post.F := (Store.tree_coherent (hr.tail (Or.inl ⟨B, hb⟩))).2.1.1
            hy (Store.cache_invariants (hr.tail (Or.inl ⟨B, hb⟩))).1 (hyr.trans hfr)
          subst Y
          rcases Anc.total (Store.tree_coherent (hr.tail (Or.inl ⟨B, hb⟩))).2.1
              hay hax with h | h
          · exact False.elim (ha h)
          · have hh := store_ancestry_height (hr.tail (Or.inl ⟨B, hb⟩)) h
            obtain ⟨J, hj, hjr, hja, hc⟩ := store_justification_entry
              (hr.tail (Or.inl ⟨B, hb⟩)) hB
            have heJ : J = X := (Store.tree_coherent (hr.tail (Or.inl ⟨B, hb⟩))).2.1.1
              hj hx (hjr.trans hxr.symm)
            subst J
            rcases hc with ⟨_, hz⟩ | ⟨hhj, _⟩
            · exact hz ▸ hle |>.trans (Nat.zero_le _)
            · have hFJ := (Store.cache_invariants (hr.tail (Or.inl ⟨B, hb⟩))).2.2.1
              have hFheight := store_ancestry_height (hr.tail (Or.inl ⟨B, hb⟩)) hFJ
              have hself := store_J_self_entry (hr.tail (Or.inl ⟨B, hb⟩))
              rcases hself with ⟨hgen, hz⟩ | ⟨hjh, _⟩
              · have reach := hr.tail (Or.inl ⟨B, hb⟩)
                have hcoh := (Store.tree_coherent reach).2.1
                have hgF := Store.genesis_anc reach (Store.cache_invariants reach).1
                have hFg : post.toStore.Anc post.F (P.genesisBlock acp₀) := hgen ▸ hFJ
                have heF := Anc.antisymm hcoh hgF hFg
                have hp := Store.genesis_anc reach
                  (hold (Store.cache_invariants hr).1)
                have hpg : post.toStore.Anc pre.F (P.genesisBlock acp₀) := by
                  rw [heF]
                  rw [hpost]
                  exact (show stock.Anc pre.F (stock.updateFinality next.toChainState).F
                    from hfold).mono (by
                      intro Y hy
                      change (stock.updateFinality next.toChainState).blocks Y.root = some Y
                      rw [hk]
                      exact hy)
                have hepre := Anc.antisymm hcoh hp hpg
                apply False.elim
                apply hfneq
                change pre.F = (stock.updateFinality next.toChainState).F
                rw [← hepre]
                exact heF.trans (by rw [hpost])
              · omega
    · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
      rw [he]
      exact ih

/-- Root identity lifts ambient ancestry below a held endpoint into its store. -/
theorem store_lift_ancestry (hs : Store.Reachable encode acp₀ st)
    {U : Set (NodeBlock P ACP)} (hsub : st.toStore.tree ⊆ U)
    (hinj : Set.InjOn Block.root U) {B W : NodeBlock P ACP}
    (ha : Anc U B W) (hw : W ∈ st.toStore.tree) : st.toStore.Anc B W := by
  induction ha with
  | refl => exact .refl
  | tail _ edge ih =>
    rcases (Store.genesis_anc hs hw).cases_tail with he | ⟨Z, _, hz⟩
    · subst he
      simp only [Params.genesisBlock] at edge
      cases edge.2.2
    · have he := hinj (hsub hz.1) edge.1
        (Option.some.inj (hz.2.2.symm.trans edge.2.2))
      subst he
      exact (ih hz.1).tail hz

end Store

section Native
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Cached justification height never falls across native cuts. -/
theorem nativeTrace_hj_mono (y : Fin (Fintype.card V)) {i j : Nat} (hij : i ≤ j) :
    ((Simulation.nativeTrace S P rho hn).state y i).fg.hj ≤
      ((Simulation.nativeTrace S P rho hn).state y j).fg.hj := by
  classical
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply ih.trans
    rw [Trace.state]
    split
    · rename_i h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h.2
      obtain ⟨i, j, e, he, hg, hk, hnode⟩ := Simulation.nativeTrace_origin S P rho hn hc
      have ht := Simulation.nativeTrace_at S P rho hn he hg
      rw [hk, ht.2.2.2.2.2, ← h.1, hnode,
        Simulation.nativeTrace_state_at S P rho hn he
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1),
        Simulation.timedMicroState_succ S P rho hn e.node i j hg]
      cases c with
      | ac l => rw [Node.cutPost_ac]
      | fg l =>
        rw [Node.cutPost_fg_store]
        cases l with
        | block b accepted =>
          cases accepted
          · exact le_rfl
          · dsimp only
            cases hb : Store.onBlock AsChainShape.encodeAC
                (Simulation.timedMicroState S P rho hn e.node i j).fg b with
            | none => simp only [Option.getD_none]; exact le_rfl
            | some next =>
              simp only [Option.getD_some]
              exact accepted_hj_le hb
        | attestation a =>
          dsimp only
          obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq
            (Simulation.timedMicroState S P rho hn e.node i j).fg.toStore a
          rw [he]
        | attest src signed => exact le_rfl
    · exact le_rfl

/-- Finalized ancestry grows across every native cut, including failed admissions. -/
theorem nativeTrace_finalized_mono (y : Fin (Fintype.card V)) {i j : Nat} (hij : i ≤ j) :
    Anc (((Simulation.nativeTrace S P rho hn).state y j).fg.toStore.tree)
      ((Simulation.nativeTrace S P rho hn).state y i).fg.F
      ((Simulation.nativeTrace S P rho hn).state y j).fg.F := by
  classical
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih =>
    have old := ih.mono (Simulation.nativeTrace_tree_succ S P rho hn y j)
    by_cases ha : ∃ b, (Simulation.nativeTrace S P rho hn).CallAt y j (.fg (.block b true))
    · obtain ⟨b, hb⟩ := ha
      have step := (Simulation.nativeTrace_accept_frame_step S P rho hn hb).1.F_anc_F'
      apply old.trans
      apply step.mono
      intro X hx
      rcases hx with rfl | hx
      · exact Simulation.nativeTrace_accept_mem S P rho hn hb
      · exact Simulation.nativeTrace_tree_succ S P rho hn y j hx.1
    · have he := congrArg Frame.F (Simulation.nativeTrace_frame_succ S P rho hn
        (fun b hb => ha ⟨b, hb⟩))
      change ((Simulation.nativeTrace S P rho hn).state y (j + 1)).fg.F =
        ((Simulation.nativeTrace S P rho hn).state y j).fg.F at he
      rw [he]
      exact old

set_option backward.isDefEq.respectTransparency false in
/-- Native stores supply the shared geometry at bounded honest observations.
Only cross-store root identity requires execution validity and collision freedom. -/
theorem heldStoreGeometry (horizon : Time) (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) :
    Generic.HeldStoreGeometry horizon (projectedTrace S P rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
  let tr := projectedTrace S P rho hn
  let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
  have state (y : Fin (Fintype.card V)) (i : Nat) :
      (tr.state y i).fg = ((Simulation.nativeTrace S P rho hn).state y i).fg.toStore := by
    rw [projectedTrace_state, Simulation.project_eq]
  have reachable (y : Fin (Fintype.card V)) (i : Nat) :=
    Simulation.nativeTrace_store_reachable S P rho hn y i
  have held (y : Fin (Fintype.card V)) (i : Nat) (t : Time)
      (ht : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
      (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ hb => ⟨y, i, t, ht, hi, hy, hb⟩
  have inj := Simulation.projectedTrace_honest_blocks_root_injective S P rho hn hv hcol
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y i t _ _ _ _
    dsimp only
    intro B W ha
    rw [state y i] at ha ⊢
    exact ⟨store_ancestry_height (reachable y i) ha,
      store_ancestry_entry (reachable y i) ha⟩
  · intro y i t _ _ _ _
    dsimp only
    intro B _
    rw [state]
    have h := store_chain_invariant (reachable y i) B.root
    exact ⟨h.one_le_h, h.hj_lt_h, h.J_eq, h.F_eq⟩
  · intro y i t _ _ _ _
    rw [state]
    refine ⟨(Store.tree_coherent (reachable y i)).2.2, ?_, ?_, ?_,
      fun _ hb => Store.genesis_anc (reachable y i) hb⟩ <;>
      rw [store_genesis_state (reachable y i)] <;> rfl
  · intro y i t _ _ _ _
    rw [state]
    obtain ⟨hf, hj, hfj, hjc, hm, hmc, _⟩ := Store.cache_invariants (reachable y i)
    exact ⟨hf, hj, hfj, hjc, hm, hmc, store_final_carrier (reachable y i)⟩
  · intro y i t _ _ _ _
    rw [state]
    obtain ⟨_, _, _, ⟨B, hb, _, hh⟩, hmax, _⟩ := Store.cache_invariants (reachable y i)
    have hj := (store_chain_invariant (reachable y i) B.root).hj_lt_h
    exact hh ▸ hj.trans_le (hmax B hb)
  · intro y i t _ _ _ _
    rw [state]
    exact store_J_self_entry (reachable y i)
  · intro y i t _ _ _ _
    dsimp only
    intro B hb
    rw [state] at hb ⊢
    exact ⟨Store.entry_state (reachable y i) hb,
      (Store.checkpoint_anc (reachable y i) hb).2.2,
      (Store.checkpoint_anc (reachable y i) hb).2.1⟩
  · intro y i t _ _ _ _
    dsimp only
    intro C hc h h1 hle
    rw [state] at hc hle ⊢
    exact store_entry_at_height (reachable y i) hc h1 hle
  · intro y i t ht _ hi hy B W ha hw
    have hsub := held y i t ht hi hy
    rw [state] at hw hsub ⊢
    exact store_lift_ancestry (reachable y i) hsub inj ha hw
  · intro y i t z k u ht _ hi hy hu _ hk hz B hb hc
    have hsub := Set.union_subset (held y i t ht hi hy) (held z k u hu hk hz)
    rw [state, state] at hsub
    rw [state y i] at hb
    rw [state z k] at hc
    rw [state y i, state z k]
    exact congrArg ChainState.toChainState
      (stores_shared_state (reachable y i) (reachable z k) (inj.mono hsub) hb hc)
  · intro y i t _ _ _ _ k hki
    exact Simulation.projectedTrace_tree_mono S P rho hn y hki
  · intro y i t ht _ hi hy k hki
    have hsub := held y i t ht hi hy
    rw [state y i] at hsub
    rw [state y k, state y i]
    exact (nativeTrace_finalized_mono S P rho hn y hki).mono hsub
  · intro y i t _ _ _ _
    change FrameOK (Goldilocks.Node.frame (tr.state y i))
    change FrameOK (tr.state y i).fg.toFrame
    rw [state]
    exact Simulation.nativeTrace_frame_ok S P rho hn y i
  · intro y i t _ _ _ _
    dsimp only
    intro W hw p hp
    rw [state] at hw hp ⊢
    exact store_pending_justified (reachable y i) hw p hp
  · intro y i t _ _ _ _ k hki
    rw [state y k, state y i]
    exact nativeTrace_hj_mono S P rho hn y hki
  · intro y i t _ _ _ _
    rw [state]
    exact store_jmax (reachable y i)
  · intro y i t _ _ _ _
    dsimp only
    intro D hd
    rw [state] at hd ⊢
    exact store_justification_entry (reachable y i) hd

end Native
end Consensus.Goldilocks.Dynasty

end
