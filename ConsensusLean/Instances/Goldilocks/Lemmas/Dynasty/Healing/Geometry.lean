module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRetention
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence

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
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    exact Store.cache_invariants (reachable y i)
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

end Native
end Consensus.Goldilocks.Dynasty

end
