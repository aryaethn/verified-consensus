module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Completeness
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

namespace Consensus.Goldilocks.Dynasty
open Consensus.ProtocolBlocks

private theorem replay_entry_slot_le {gp : FGParams} {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hr : replay gp c = some s) :
    s.ThSlot ≤ s.s := by
  apply replay_induction gp (P := fun _ s => s.ThSlot ≤ s.s) ?_ ?_ hr
  · exact Nat.le_refl _
  · intro c s B t hc ih ht
    have hs := (Store.stateTransition_slot ht).2.2
    have hs' := (Store.stateTransition_slot ht).1
    have he := (FGExecution.dynasty gp).step_ThSlot ht
    rcases he with ⟨_, hTh, _⟩ | ⟨_, hTh, _⟩
    · change t.ThSlot = s.ThSlot at hTh
      omega
    · change t.ThSlot = B.slot at hTh
      omega

/-- Equal endpoint heights preserve the entry slot along native stored ancestry. -/
theorem ancestor_entry_slot {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) {B H : NodeBlock P ACP}
    (hanc : st.toStore.Anc B H) :
    (st.σ B.root).h ≤ (st.σ H.root).h ∧
    ((st.σ H.root).h = (st.σ B.root).h →
      (st.σ H.root).ThSlot = (st.σ B.root).ThSlot) := by
  induction hanc with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | @tail X Y hBX edge ih =>
    have ht := (FGExecution.dynasty { P.fg with registry := R }).step_ThSlot
      (store_execution_step hs edge.1 edge.2.1 edge.2.2)
    rw [(store_execution hs).view_stateAt, (store_execution hs).view_stateAt,
      (store_execution hs).block_view] at ht
    rcases ht with ⟨hh, hTh, _⟩ | ⟨hh, _, _⟩
    · exact ⟨by omega, fun he => hTh.trans (ih.2 (by omega))⟩
    · exact ⟨by omega, fun he => by omega⟩

/-- On equal-height native stored ancestry, the descendant's entry slot is at most the
ancestor's slot. -/
theorem ancestor_entry_age {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) {B H : NodeBlock P ACP}
    (hB : B ∈ st.toStore.tree) (hanc : st.toStore.Anc B H)
    (hh : (st.σ B.root).h = (st.σ H.root).h) :
    (st.σ H.root).ThSlot ≤ B.slot := by
  have he := (ancestor_entry_slot hs hanc).2 hh.symm
  have hb := replay_entry_slot_le (Store.chains_replay hs B.root)
  change (st.σ B.root).ThSlot ≤ (st.σ B.root).s at hb
  rwa [he, ← Store.block_slot hs hB]

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem own_proposal_post_store {p : Fin (Fintype.card V)} {q k : Nat}
    {X : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) p q k X) :
    ∃ next, (((nativeTrace S epochOf rho hn).state p k).fg).onBlock
        AsChainShape.encodeAC X = some next ∧
      ((nativeTrace S epochOf rho hn).state p (k + 1)).fg = next := by
  have hc := ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho).choose_spec.2.2.2.2.1
  have hc := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  obtain ⟨next, ha, _, _⟩ := timedMicroState_accept_next S epochOf rho hn e.node i j _ X hg
  have ha' : (((nativeTrace S epochOf rho hn).state p k).fg).onBlock
      AsChainShape.encodeAC X = some next := by
    rw [← hc.1, hnode, hk, nativeTrace_state_at S epochOf rho hn he
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1)]
    exact ha
  refine ⟨next, ha', ?_⟩
  rw [Trace.state, ite_eq_left ⟨hc.1, by rw [hc.2]; simp⟩,
    nativeTrace_post_cut S epochOf rho hn hc.2, hc.1, Node.cutPost_fg_store]
  simp only [ha', Option.getD_some]

/-- The own acceptance stores the proposal's ancestry as its parent's ancestry
followed by the proposal. -/
theorem own_proposal_post_chains {p : Fin (Fintype.card V)} {q k : Nat}
    {X : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) p q k X) :
    ∃ pr, X.parent = some pr ∧
      ((nativeTrace S epochOf rho hn).state p (k + 1)).fg.chains X.root =
        ((nativeTrace S epochOf rho hn).state p k).fg.chains pr ++ [X] := by
  obtain ⟨next, ha, hpost⟩ := own_proposal_post_store S epochOf rho hn ho
  obtain ⟨pr, t, hp, _, _, _, _, hout⟩ := Store.onBlock_eq_some ha
  refine ⟨pr, hp, ?_⟩
  rw [hpost, hout]
  exact Function.update_self ..

/-- The native own step's replay view is the proposal's stored post-cut view. -/
theorem own_proposal_post_view {p : Fin (Fintype.card V)} {q k : Nat}
    {X : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) p q k X)
    {pr : Nat} {t : ChainState (Fintype.card V)
      (canonicalRegistry (Fintype.card V) epochOf).App}
    (hp : X.parent = some pr)
    (ht : stateTransition { (S.params (pubOf E) hn).toParams.fg with
      registry := canonicalRegistry (Fintype.card V) epochOf }
      (((nativeTrace S epochOf rho hn).state p k).fg.chainState pr)
      (Store.blockView AsChainShape.encodeAC X) = some t) :
    t.toChainState = ((projectedTrace S epochOf rho hn).state p (k + 1)).fg.σ X.root := by
  obtain ⟨next, ha, hpost⟩ := own_proposal_post_store S epochOf rho hn ho
  obtain ⟨pr', t', hp', _, _, _, ht', hout⟩ := Store.onBlock_eq_some ha
  have hepr := Option.some.inj (hp'.symm.trans hp)
  subst pr'
  have het := Option.some.inj (ht'.symm.trans ht)
  subst t'
  rw [projectedTrace_state, project_eq, hpost, hout]
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
    (Goldilocks.Store.updateFinality
      { ((nativeTrace S epochOf rho hn).state p k).fg.toStore with
        blocks := Function.update ((nativeTrace S epochOf rho hn).state p k).fg.blocks
          X.root (some X)
        σ := Function.update ((nativeTrace S epochOf rho hn).state p k).fg.σ
          X.root t.toChainState } t.toChainState) X.fgPayload
  rw [he]
  have hσ := (Goldilocks.Store.updateFinality_spec
    { ((nativeTrace S epochOf rho hn).state p k).fg.toStore with
      blocks := Function.update ((nativeTrace S epochOf rho hn).state p k).fg.blocks X.root (some X)
      σ := Function.update ((nativeTrace S epochOf rho hn).state p k).fg.σ X.root t.toChainState }
    t.toChainState).2.1
  exact (congrFun hσ X.root).trans (Function.update_self ..) |>.symm

/-- Conditional round placement at an actual own acceptance. Warm-follow ancestry,
processed rows, shared stored views and the pre-step budget remain explicit inputs.
Only an equal-height parent needs row completeness and an entry-age bound. -/
theorem own_proposal_round {z p : Fin (Fintype.card V)} {kB q k u x follow : Nat}
    {B X : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) p q k X)
    (hBs : B.slot = u) (hXs : X.slot = x)
    (hux : u + follow ≤ x)
    (honest : Set (Fin (Fintype.card V)))
    (budget : Goldilocks.InstalledPair (Fintype.card V) → Prop)
    (hfollow : u + follow ≤ x → ∀ pr, X.parent = some pr →
      let st := ((nativeTrace S epochOf rho hn).state p k).fg
      ∃ H ∈ st.toStore.tree, H.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B H)
    (hshared : ∀ Y,
      Y ∈ ((nativeTrace S epochOf rho hn).state z (kB + 1)).fg.toStore.tree →
      Y ∈ ((nativeTrace S epochOf rho hn).state p k).fg.toStore.tree →
      ((nativeTrace S epochOf rho hn).state p k).fg.σ Y.root =
        ((nativeTrace S epochOf rho hn).state z (kB + 1)).fg.σ Y.root)
    (hBheld : B ∈ ((nativeTrace S epochOf rho hn).state z (kB + 1)).fg.toStore.tree)
    (hrows : ∀ pr, X.parent = some pr →
      let st := ((nativeTrace S epochOf rho hn).state p k).fg
      (st.σ B.root).h = (st.σ pr).h → ∀ v ∈ honest,
        ∃ a, a.val = v ∧ a.h = (st.σ pr).h ∧ a.T = (st.σ pr).Th ∧
          ∃ j < k, (projectedTrace S epochOf rho hn).ProcessAttAt p j a)
    (hbudget : ∀ pr, X.parent = some pr →
      let st := ((nativeTrace S epochOf rho hn).state p k).fg
      budget ((st.chainState pr).cfg.previous, (st.chainState pr).cfg.current)) :
    let st := ((nativeTrace S epochOf rho hn).state p k).fg
    let gp : FGParams := { (S.params (pubOf E) hn).toParams.fg with
      registry := canonicalRegistry (Fintype.card V) epochOf }
    ∃ pr t, X.parent = some pr ∧
      (FGExecution.dynasty gp).step (st.chainState pr)
        (Store.blockView AsChainShape.encodeAC X) = some t ∧
      t.toChainState = ((projectedTrace S epochOf rho hn).state p (k + 1)).fg.σ X.root ∧
      budget ((FGExecution.dynasty gp).index (st.chainState pr)) ∧
      (((projectedTrace S epochOf rho hn).state z (kB + 1)).fg.σ B.root).h ≤
        (st.chainState pr).h ∧
      ((((projectedTrace S epochOf rho hn).state z (kB + 1)).fg.σ B.root).h =
          (st.chainState pr).h →
        (∀ v ∈ honest, v ∈ (st.chainState pr).prog ∨
          ∃ a ∈ ((FGExecution.dynasty gp).block
            (Store.blockView AsChainShape.encodeAC X)).atts,
            a.val = v ∧ a.h = (st.chainState pr).h ∧ a.T = (st.chainState pr).Th) ∧
        (st.chainState pr).ThSlot ≤ u ∧
        ((FGExecution.dynasty gp).block (Store.blockView AsChainShape.encodeAC X)).slot = x) := by
  obtain ⟨pr, t, hp, hr, ht, hc⟩ := own_proposal_complete S epochOf rho hn ho
  obtain ⟨H, hH, hHr, hB, hBH⟩ := hfollow hux pr hp
  have hs := nativeTrace_store_reachable S epochOf rho hn p k
  have hσ := hshared B hBheld hB
  have hview : ((nativeTrace S epochOf rho hn).state p k).fg.σ B.root =
      ((projectedTrace S epochOf rho hn).state z (kB + 1)).fg.σ B.root := by
    rw [projectedTrace_state, project_eq]
    exact hσ
  have hheight := (ancestor_entry_slot hs hBH).1
  rw [hHr, hview] at hheight
  refine ⟨pr, t, hp, ht, own_proposal_post_view S epochOf rho hn ho hp ht,
    hbudget pr hp, hheight, ?_⟩
  intro heq
  have heq' : (((nativeTrace S epochOf rho hn).state p k).fg.σ B.root).h =
      (((nativeTrace S epochOf rho hn).state p k).fg.chainState pr).h := by rwa [hview]
  refine ⟨?_, ?_, hXs⟩
  · intro v hv
    obtain ⟨a, hav, hah, haT, ha⟩ := hrows pr hp heq' v hv
    rcases hc a ha hah haT with h | h
    · exact Or.inr ⟨a, h, hav, hah, haT⟩
    · exact Or.inl (hav ▸ h)
  · have hh : (((nativeTrace S epochOf rho hn).state p k).fg.σ B.root).h =
        (((nativeTrace S epochOf rho hn).state p k).fg.σ H.root).h := by rwa [hHr]
    have hage := ancestor_entry_age hs hB hBH hh
    rwa [hHr, hBs] at hage

end Consensus.Goldilocks.Dynasty

end
