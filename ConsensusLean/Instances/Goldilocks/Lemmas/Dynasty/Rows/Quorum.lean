module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Targets
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Chains
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.CountedReceipts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CacheQuorum
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Results
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Problem.Valset.Basic
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.QuorumStep

public section

namespace Consensus.Goldilocks.Dynasty

open ProtocolBlocks

variable {P : Params} {ACP : Type} {R : Registry P.n}
  {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}

/-- A successful generic test is one of the native transition's recorded tests.
The progress branch retains failure of the complete loose-BJ guard. -/
theorem tested_transitionTests (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) {Q : Finset (Fin gp.n)}
    (hq : FG.QuorumStep.Tested (dualQuorum s.cfg) (countingState s B) Q) :
    ∃ e ∈ transitionTests gp s B,
      e.previous = s.cfg.previous ∧ e.current = s.cfg.current ∧
        e.signers = Q ∧ e.passed = true := by
  have hpost := FG.Dynasty_finalizedCountingState_quorumStep s.cfg
    (countingState s B) inferInstance
  have hadmit := ((stateTransition_eq_some gp).mp ht).1
  have hbits : (finalizedCountingState s.cfg (countingState s B)).target =
      (countingState s B).target ∧
      (finalizedCountingState s.cfg (countingState s B)).prog =
        (countingState s B).prog := by
    rw [← hpost]
    exact FG.QuorumStep.finalizePrune_bits _ _
  simp only [transitionTests, ite_eq_left hadmit]
  rw [FG.QuorumStep.tested_iff] at hq
  rcases hq with ⟨p, hp, rfl, hQ⟩ | ⟨rfl, hQ⟩ | ⟨hn, rfl, hQ⟩
  · refine ⟨_, List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨p, hp, rfl⟩)), rfl, rfl, rfl, ?_⟩
    exact decide_eq_true hQ
  · refine ⟨_, List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _)), rfl, rfl, hbits.1, ?_⟩
    simpa only [hbits.1] using decide_eq_true hQ
  · have hn' : ¬ JustificationGuard s.cfg
        (finalizedCountingState s.cfg (countingState s B)) := by
      simpa only [hpost, FG.QuorumStep.justifies_iff, JustificationGuard] using hn
    refine ⟨⟨(finalizedCountingState s.cfg (countingState s B)).h,
      s.cfg.previous, s.cfg.current,
      (finalizedCountingState s.cfg (countingState s B)).prog,
      decide (dualQuorum s.cfg (finalizedCountingState s.cfg (countingState s B)).prog)⟩,
      List.mem_append_right _ ?_, rfl, rfl, hbits.2, ?_⟩
    · rw [ite_eq_right hn']
      exact List.mem_singleton_self _
    · simpa only [hbits.2] using decide_eq_true hQ

/-- Every admitted step consumes its pre-state pair even when its target test fails. -/
theorem transitionTests_pre_pair (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) :
    ∃ e ∈ transitionTests gp s B,
      e.previous = s.cfg.previous ∧ e.current = s.cfg.current := by
  have hadmit := ((stateTransition_eq_some gp).mp ht).1
  simp only [transitionTests, ite_eq_left hadmit]
  exact ⟨_, List.mem_append_left _
    (List.mem_append_right _ (List.mem_singleton_self _)), rfl, rfl⟩

/-- Actual held ancestry and replay instantiate the quorum-family execution interface. -/
noncomputable def store_execution (hr : Store.Reachable encode acp₀ st) :
    FGStoreExecution (FGExecution.dynasty { P.fg with registry := R }) acp₀ st.toStore := by
  have hs := store_local _ _ _ _ _ _ hr
  obtain ⟨_, _, _, _, hchains, _⟩ := hs
  exact {
    stateAt := st.chainState
    embed := Store.blockView encode
    block_view := fun _ => rfl
    view_stateAt := fun _ => rfl
    chains := st.chains
    held := fun B hB => (hchains B hB).1
    linked := fun B _ => Store.chains_linked hr B.root
    terminal := fun B hB => (hchains B hB).2.2.1
    replay := fun B hB => (FGExecution.dynasty_replay _ _).trans
      ((hchains B hB).2.2.2.1) }

theorem store_execution_chains (hr : Store.Reachable encode acp₀ st) :
    (store_execution hr).chains = st.chains := by rfl

theorem store_execution_embed (hr : Store.Reachable encode acp₀ st) :
    (store_execution hr).embed = Store.blockView encode := by rfl

theorem store_execution_stateAt (hr : Store.Reachable encode acp₀ st) :
    (store_execution hr).stateAt = st.chainState := by rfl

/-- Full replay states at adjacent held blocks execute the actual dynasty step. -/
theorem store_execution_step (hr : Store.Reachable encode acp₀ st)
    {Y Z : NodeBlock P ACP} (hY : Y ∈ st.tree) (hZ : Z ∈ st.tree)
    (hp : Z.parent = some Y.root) :
    (FGExecution.dynasty { P.fg with registry := R }).step
      ((store_execution hr).stateAt Y.root) ((store_execution hr).embed Z) =
        some ((store_execution hr).stateAt Z.root) := by
  have hz : Z ≠ P.genesisBlock acp₀ := by
    intro he
    rw [he] at hp
    cases hp
  obtain ⟨_, _, _, _, hc, _⟩ := store_local _ _ _ _ _ _ hr
  obtain ⟨pr, hpr, hchain, _⟩ := (hc Z hZ).2.2.2.2.2 hz
  have he : pr = Y.root := Option.some.inj (hpr.symm.trans hp)
  subst pr
  have hreplay := (hc Z hZ).2.2.2.1
  dsimp only [Params.fg] at hreplay
  rw [hchain, List.map_append, List.map_singleton] at hreplay
  have hyreplay := (hc Y hY).2.2.2.1
  dsimp only [Params.fg] at hyreplay
  simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil] at hreplay hyreplay
  rw [hyreplay, Option.bind_some] at hreplay
  exact hreplay

/-- A successful test at an actual held parent step is archived on its child,
with the parent's installed snapshots even when the child rotates the configuration. -/
theorem held_tested_receipt (hr : Store.Reachable encode acp₀ st)
    {Y Z : NodeBlock P ACP} (hY : Y ∈ st.tree) (hZ : Z ∈ st.tree)
    (hp : Z.parent = some Y.root) {Q : Finset (Fin P.n)}
    (hq : FG.QuorumStep.Tested (dualQuorum (st.chainState Y.root).cfg)
      (countingState (st.chainState Y.root) (Store.blockView encode Z)) Q) :
    ∃ e ∈ st.tests Z.root,
      e.previous = (st.chainState Y.root).cfg.previous ∧
      e.current = (st.chainState Y.root).cfg.current ∧ e.signers = Q ∧ e.passed = true := by
  have hz : Z ≠ P.genesisBlock acp₀ := by
    intro he
    rw [he] at hp
    cases hp
  obtain ⟨pr, hpr, _, htests⟩ := (Store.chain_local hr hZ).2.2.2.2.2 hz
  have he : pr = Y.root := Option.some.inj (hpr.symm.trans hp)
  subst pr
  rw [htests]
  exact tested_transitionTests { P.fg with registry := R }
    (store_execution_step hr hY hZ hp) hq

/-- A dynasty cache witness retains the actual accepted step's installed snapshot pair. -/
theorem held_cache_quorum (hr : Store.Reachable encode acp₀ st)
    {B : NodeBlock P ACP} (hB : B ∈ st.tree) {T : Nat}
    (hT : (st.σ B.root).J = T ∨ (st.σ B.root).F = T) :
    T = P.genesisRoot ∨
      ∃ pre b suf s t Q,
        (st.chains B.root).map (Store.blockView encode) = pre ++ b :: suf ∧
        (FGExecution.dynasty { P.fg with registry := R }).replay pre = some s ∧
        (FGExecution.dynasty { P.fg with registry := R }).step s b = some t ∧
        ((QuorumFamily.installed ({ P.fg with registry := R } : Dynasty.FGParams).n).model
          ((FGExecution.dynasty { P.fg with registry := R }).index s)).Q Q ∧
        ∀ v ∈ Q, ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = T := by
  rcases cache_quorum_of_execution (store_execution hr) hB hT with hg | hq
  · exact Or.inl hg
  · obtain ⟨pre, b, suf, s, t, Q, he, hs, ht, hQ, hv⟩ := hq
    refine Or.inr ⟨pre, b, suf, s, t, Q, ?_, hs, ht, ?_, hv⟩
    · simpa only [store_execution_chains, store_execution_embed, Params.fg] using he
    · exact hQ

/-- A two-thirds weighted quorum cannot be entirely faulty under a strict two-thirds budget. -/
theorem quorum_has_nonfaulty {n : Nat} {p : Snapshot (Fin n)}
    {Q F : Finset (Fin n)} (hQ : quorum p Q) (hF : Valset.Below p.weights F (2 / 3)) :
    ∃ v ∈ Q, v ∉ F := by
  by_contra hn
  have hsub : Q ⊆ F := by
    intro v hv
    by_contra hf
    exact hn ⟨v, hv, hf⟩
  have hm : mass p.weights Q ≤ mass p.weights F :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hq : (2 : ℚ) * total p.weights ≤ 3 * mass p.weights Q := by
    exact_mod_cast hQ.2
  have hm' : (mass p.weights Q : ℚ) ≤ mass p.weights F := by exact_mod_cast hm
  linarith [hF.2]

/-- Sleepy cache consumption needs only one frozen table below the two-thirds budget. -/
theorem dualQuorum_has_nonfaulty {n : Nat} {App : Type} {c : Cfg n App}
    {Q F : Finset (Fin n)} (hQ : dualQuorum c Q)
    (hF : Valset.Below c.previous.weights F (2 / 3) ∨
      Valset.Below c.current.weights F (2 / 3)) : ∃ v ∈ Q, v ∉ F := by
  rcases hF with hp | hc
  · exact quorum_has_nonfaulty hQ.1 hp
  · exact quorum_has_nonfaulty hQ.2 hc

/-- A selected non-genesis cache has a held naming row outside the faulty set,
charged to its actual counted configuration rather than the node's latest table. -/
theorem cache_has_nonfaulty (hr : Store.Reachable encode acp₀ st)
    {X : NodeBlock P ACP} (hX : X = st.F ∨ X = st.J)
    (F : Finset (Fin P.n))
    (hbudget : ∀ c Q, dualQuorum c Q →
      CountedOnStoreChain R encode st.toStore c Q X →
      Valset.Below c.previous.weights F (2 / 3) ∨
        Valset.Below c.current.weights F (2 / 3)) :
    X = P.genesisBlock acp₀ ∨
      ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val ∉ F ∧ a.T = X.root := by
  by_cases hg : X = P.genesisBlock acp₀
  · exact Or.inl hg
  have hs := store_local _ _ _ _ _ _ hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := hs
  obtain ⟨c, Q, hQ, hcount, hv⟩ := hc X hX hg
  obtain ⟨v, hvQ, hvF⟩ := dualQuorum_has_nonfaulty hQ (hbudget c Q hQ hcount)
  obtain ⟨Z, hZ, a, ha, hav, haT⟩ := hv v hvQ
  exact Or.inr ⟨Z, hZ, a, ha, hav ▸ hvF, haT⟩

end Consensus.Goldilocks.Dynasty

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape
open Goldilocks.AsChainShape
open Model (pubOf)

set_option backward.isDefEq.respectTransparency false in
/-- Every actual step prefix on a held chain has a consumed receipt for its
pre-state pair. Success of the recorded quorum test is not required. -/
theorem step_prefix_consumed {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    {chain pre : List (FGBlock (Fintype.card V))} {b : FGBlock (Fintype.card V)}
    {s t : ChainState (Fintype.card V) (policyRegistry (P _)).App}
    (hr : replay { (S.params (pubOf E) hn).toParams.fg with
      registry := policyRegistry (P _) } pre = some s)
    (ht : stateTransition { (S.params (pubOf E) hn).toParams.fg with
      registry := policyRegistry (P _) } s b = some t)
    (hprefix : pre ++ [b] <+: chain)
    (hl : ParentLinked S.genesisRoot chain)
    (held : ∀ b ∈ chain, ∃ B ∈ (stateAt S P rho hn v i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    ∃ k, k < i ∧ ∃ r ∈ (stateAt S P rho hn v (k + 1)).consumed.drop
      (stateAt S P rho hn v k).consumed.length,
      r.test.previous = s.cfg.previous ∧ r.test.current = s.cfg.current := by
  have hs := engine_reachable S P rho hn v i
  obtain ⟨B, hB, hview⟩ := held b (hprefix.subset (by simp))
  have hlpre : ParentLinked S.genesisRoot (pre ++ [b]) := by
    obtain ⟨suf, he⟩ := hprefix
    exact ((parentLinked_append _ _ _).mp (he ▸ hl)).1
  have htReplay : replay { (S.params (pubOf E) hn).toParams.fg with
      registry := policyRegistry (P _) } (pre ++ [b]) = some t := by
    rw [replay_append, hr, Option.bind_some, ht]
  have hchain := AsChainShape.held_replay_ancestry hs htReplay hlpre
    (fun x hx => held x (hprefix.subset hx))
  have hlast : t.L = B.root := (stateTransition_latest _ ht).1.trans
    (by rw [← hview]; rfl)
  rw [hlast] at hchain
  rcases Store.block_origin hs hB with ⟨hg, _⟩ | ⟨pr, _, _, hc, htests⟩
  · have hroot : B.root = (S.params (pubOf E) hn).toParams.genesisRoot :=
      congrArg (·.root) hg
    rw [hroot, (Store.genesis_tables hs).1, List.map_nil] at hchain
    exact (List.append_ne_nil_of_right_ne_nil pre (by simp) hchain).elim
  · rw [hc, List.map_append, List.map_singleton] at hchain
    obtain ⟨hpre, hblock⟩ := List.append_inj' hchain rfl
    have hstate : s = (stateAt S P rho hn v i).fg.chainState pr := by
      rw [hpre] at hr
      exact Option.some.inj (hr.symm.trans (Store.chains_replay hs pr))
    obtain ⟨test, htest, hp, hcur⟩ := transitionTests_pre_pair _ ht
    have he : test ∈ (stateAt S P rho hn v i).fg.tests B.root := by
      rw [htests, ← hstate, ← List.singleton_inj.mp hblock]
      exact htest
    obtain ⟨r, hrmem, _, hre⟩ := (AsChainShape.heldReceipts_iff _).mp
      (engine_heldReceipts S P rho hn v i) B.root test he
    obtain ⟨k, hk, hkr⟩ := consumed_at_transition S P rho hn v i r hrmem
    exact ⟨k, hk, r, hkr, hre ▸ hp, hre ▸ hcur⟩

/-- A successful generic test at a held parent step has an actual earlier consumed
receipt, preserving the pre-rotation snapshots and exactly the tested signer set. -/
theorem tested_consumed {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    {Y Z : AsChainShape.Blk (S.params (pubOf E) hn)}
    (hY : Y ∈ (stateAt S P rho hn v i).fg.tree)
    (hZ : Z ∈ (stateAt S P rho hn v i).fg.tree)
    (hp : Z.parent = some Y.root) {Q : Finset (Fin (Fintype.card V))}
    (hq : FG.QuorumStep.Tested
      (dualQuorum ((stateAt S P rho hn v i).fg.chainState Y.root).cfg)
      (countingState ((stateAt S P rho hn v i).fg.chainState Y.root)
        (Store.blockView AsChainShape.encodeAC Z)) Q) :
    ∃ k, k < i ∧ ∃ r ∈ (stateAt S P rho hn v (k + 1)).consumed.drop
      (stateAt S P rho hn v k).consumed.length,
      r.candidate = ((stateAt S P rho hn v i).fg.chains Z.root).map
        (Store.blockView AsChainShape.encodeAC) ∧
      r.test.previous = ((stateAt S P rho hn v i).fg.chainState Y.root).cfg.previous ∧
      r.test.current = ((stateAt S P rho hn v i).fg.chainState Y.root).cfg.current ∧
      r.test.signers = Q ∧ r.test.passed = true := by
  obtain ⟨e, he, hep, hec, heq, hepass⟩ :=
    held_tested_receipt (engine_reachable S P rho hn v i) hY hZ hp hq
  obtain ⟨r, hr, hc, ht⟩ := (AsChainShape.heldReceipts_iff _).mp
    (engine_heldReceipts S P rho hn v i) Z.root e he
  obtain ⟨k, hk, hkr⟩ := consumed_at_transition S P rho hn v i r hr
  exact ⟨k, hk, r, hkr, hc, ht ▸ hep, ht ▸ hec, ht ▸ heq, ht ▸ hepass⟩

/-- A selected generic certificate on a held linked chain is charged to its
actual consumed transition, not to an arbitrary quorum on the same snapshots. -/
theorem countedQuorum_consumed {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    {chain : List (FGBlock (Fintype.card V))} {idx : InstalledPair (Fintype.card V)}
    {Q : Finset (Fin (Fintype.card V))}
    (hq : (FGExecution.dynasty { (S.params (pubOf E) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)) }).CountedQuorum chain idx Q)
    (hl : ParentLinked (S.params (pubOf E) hn).genesisRoot chain)
    (hm : ∀ b ∈ chain, ∃ B ∈ (stateAt S P rho hn v i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    ∃ k, k < i ∧ ∃ r ∈ (stateAt S P rho hn v (k + 1)).consumed.drop
      (stateAt S P rho hn v k).consumed.length,
      r.test.previous = idx.1 ∧ r.test.current = idx.2 ∧
      r.test.signers = Q ∧ r.test.passed = true := by
  classical
  let gp : FGParams := { (S.params (pubOf E) hn).toParams.fg with
    registry := policyRegistry (P (Fintype.card V)) }
  obtain ⟨pre, b, suf, s, t, he, hp, ht, hi, htest, _⟩ :=
    (FGExecution.countedQuorum_iff _ _ _ _).mp hq
  rw [FGExecution.dynasty_replay] at hp
  change stateTransition gp s b = some t at ht
  change (s.cfg.previous, s.cfg.current) = idx at hi
  subst idx
  rw [QuorumFamily.installed_quorum] at htest
  have hnative : FG.QuorumStep.Tested (dualQuorum s.cfg) (countingState s b) Q := by
    apply (FG.QuorumStep.tested_decidable_iff _ _ _ _ _).mp htest
  obtain ⟨test, htest, hprev, hcur, hsign, hpass⟩ := tested_transitionTests gp ht hnative
  obtain ⟨B, hB, hview⟩ := hm b (by
    rw [he]
    exact List.mem_append_right _ List.mem_cons_self)
  have hprefix : (pre ++ [b]).IsPrefix chain :=
    ⟨suf, by rw [he, List.append_assoc]; rfl⟩
  have hlinked : ParentLinked gp.genesis (pre ++ [b]) := by
    apply ((parentLinked_append gp.genesis (pre ++ [b]) suf).mp _).1
    rw [List.append_assoc]
    exact he ▸ hl
  have hrep : replay gp (pre ++ [b]) = some t := by
    rw [replay_append, hp, Option.bind_some, ht]
  have hs := engine_reachable S P rho hn v i
  have hcan := AsChainShape.held_replay_ancestry hs hrep hlinked
    (fun x hx => hm x (hprefix.subset hx))
  have hlast : t.L = B.root := (stateTransition_latest gp ht).1.trans
    (by rw [← hview]; rfl)
  rw [hlast] at hcan
  rcases Store.block_origin hs hB with ⟨hg, _⟩ | ⟨pr, hpar, _, hchain, htests⟩
  · have hslot : b.slot = 0 := by rw [← hview, hg]; rfl
    have hpos := (Store.stateTransition_slot ht).2.2
    omega
  · have eq : pre ++ [b] =
        ((stateAt S P rho hn v i).fg.chains pr).map
          (Store.blockView AsChainShape.encodeAC) ++ [Store.blockView AsChainShape.encodeAC B] := by
      exact hcan.trans (by rw [hchain, List.map_append, List.map_singleton])
    obtain ⟨hpre, hblock⟩ := List.append_inj' eq (by rfl)
    have hstate : s = (stateAt S P rho hn v i).fg.chainState pr := by
      have replay := Store.chains_replay hs pr
      rw [hpre] at hp
      exact Option.some.inj (hp.symm.trans replay)
    have harch : test ∈ (stateAt S P rho hn v i).fg.tests B.root := by
      rw [htests]
      rw [hstate, List.singleton_inj.mp hblock] at htest
      exact htest
    obtain ⟨r, hr, _, hrt⟩ := (AsChainShape.heldReceipts_iff _).mp
      (engine_heldReceipts S P rho hn v i) B.root test harch
    obtain ⟨k, hk, hkr⟩ := consumed_at_transition S P rho hn v i r hr
    exact ⟨k, hk, r, hkr, hrt ▸ hprev, hrt ▸ hcur, hrt ▸ hsign, hrt ▸ hpass⟩

/-- Actual held ancestries of honest readers authenticate complete outer blocks
across forks, including the input and encoded AC payload. -/
theorem held_chains_outerAuthenticated {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (run : (WSys (AsChainShape.goldilocks S P) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (v w : V) (i j : Nat) (hi : i ≤ run.2.events.length) (hj : j ≤ run.2.events.length)
    (hhv : run.2.point.HonestAt v (run.2.cutTime i))
    (hhw : run.2.point.HonestAt w (run.2.cutTime j)) (r s : Nat) :
    OuterAuthenticated { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)) }
      (((stateAt S P run.2 hn v i).fg.chains r).map (Store.blockView AsChainShape.encodeAC))
      (((stateAt S P run.2 hn w j).fg.chains s).map (Store.blockView AsChainShape.encodeAC)) := by
  have hr := engine_reachable S P run.2 hn v i
  have hs := engine_reachable S P run.2 hn w j
  have mem : ∀ b ∈
      ((stateAt S P run.2 hn v i).fg.chains r).map (Store.blockView AsChainShape.encodeAC) ++
      ((stateAt S P run.2 hn w j).fg.chains s).map (Store.blockView AsChainShape.encodeAC),
      ∃ B ∈ HonestBlocks S P run.2 hn, Store.blockView AsChainShape.encodeAC B = b := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
      exact ⟨B, (honestBlocks_iff S P run.2 hn).mpr
        ⟨v, i, hi, hhv, Store.chains_mem hr r B hB⟩, rfl⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
      exact ⟨B, (honestBlocks_iff S P run.2 hn).mpr
        ⟨w, j, hj, hhw, Store.chains_mem hs s B hB⟩, rfl⟩
  refine ⟨Store.parentLinked_of_linked _ (Store.chains_linked hr r),
    Store.parentLinked_of_linked _ (Store.chains_linked hs s), ?_, ?_⟩
  · intro b hb hg
    obtain ⟨B, hB, he⟩ := mem b hb
    obtain ⟨u, k, hk, hhu, hBu⟩ := (honestBlocks_iff S P run.2 hn).mp hB
    have hgen := held_genesis_eq S P run.2 hn u k hBu
      (show B.root = (S.params (pubOf run.1) hn).genesisRoot from
        (congrArg (·.root) he).trans hg)
    have hslot : b.slot = 0 := by rw [← he, hgen]; rfl
    have positive : ∀ {chain : List (FGBlock (Fintype.card V))}
        {out : ChainState (Fintype.card V) (policyRegistry (P (Fintype.card V))).App},
        replay { (S.params (pubOf run.1) hn).toParams.fg with
          registry := policyRegistry (P (Fintype.card V)) } chain = some out →
        ∀ x ∈ chain, 0 < x.slot := by
      intro chain out hp
      apply replay_induction _ (P := fun chain _ => ∀ x ∈ chain, 0 < x.slot) ?_ ?_ hp
      · simp
      · intro pre u x t hp ih ht y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact ih y hy
        · have e := List.mem_singleton.mp hy
          subst y
          have h := (Store.stateTransition_slot ht).2.2
          omega
    rcases List.mem_append.mp hb with hb | hb
    · have hpos := positive (Store.chains_replay hr r) b hb
      omega
    · have hpos := positive (Store.chains_replay hs s) b hb
      omega
  · intro a ha b hb he
    obtain ⟨A, hA, rfl⟩ := mem a ha
    obtain ⟨B, hB, rfl⟩ := mem b hb
    have eq := honest_blocks_root_injective S P run.2 hn hv hcol hA hB he
    exact congrArg (Store.blockView AsChainShape.encodeAC) eq

/-- Honesty at an actual reader cut includes every preceding engine cut. -/
theorem honest_before {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (run : (WSys (AsChainShape.goldilocks S P) V).Run)
    (hv : run.2.ExecutionValid) (v : V) (i : Nat)
    (hi : i ≤ run.2.events.length)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (j : Nat) (hj : j ≤ i) : run.2.point.HonestAt v (run.2.cutTime j) := by
  have ht := ((Model.sysOf_laws AsChainShape.schema
    (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) V).trace run hv).cutTime_mono j i hj
        hi
  exact fun hf => hh (run.2.faultyAt_mono ht hf)

/-- Horizon budgets charge a selected generic certificate at the actual earlier
reader transition where it was consumed. -/
theorem countedQuorum_observation_budget {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    (hi : i ≤ run.2.events.length)
    (hv : run.2.ExecutionValid)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    {chain : List (FGBlock (Fintype.card V))} {idx : InstalledPair (Fintype.card V)}
    {Q : Finset (Fin (Fintype.card V))}
    (hq : (FGExecution.dynasty { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)).toFGPolicy }).CountedQuorum chain idx Q)
    (hl : ParentLinked (S.params (pubOf run.1) hn).genesisRoot chain)
    (hm : ∀ b ∈ chain, ∃ B ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    Valset.Below (idx.1.reindex run.2.key.symm).weights
      (run.2.faultyAt run.2.horizon) (1 / 3) ∧
    Valset.Below (idx.2.reindex run.2.key.symm).weights
      (run.2.faultyAt run.2.horizon) (1 / 3) := by
  obtain ⟨k, hk, r, hr, hp, hc, _, _⟩ :=
    countedQuorum_consumed S (fun n => (P n).toFGPolicy) run.2 hn v i hq hl hm
  have he := receipt_engine_event S (fun n => (P n).toFGPolicy) run hn v k r hr
  have hpair :
      ((AsChainShape.reindexEvent run.2.key (AsChainShape.testEvent _ (P _).toFGPolicy r)).previous,
        (AsChainShape.reindexEvent run.2.key
          (AsChainShape.testEvent _ (P _).toFGPolicy r)).current) ∈
      (AsChainShape.interface S P).tests run v (k + 1) := ⟨_, he, rfl⟩
  have hbound := hb v (k + 1) (by change k + 1 ≤ run.2.events.length; omega)
    (honest_before S (fun n => (P n).toFGPolicy) run hv v i hi hh (k + 1) (by omega))
    _ _ hpair
  change Valset.Below _ (run.2.faultyAt run.2.horizon) (1 / 3) ∧
    Valset.Below _ (run.2.faultyAt run.2.horizon) (1 / 3) at hbound
  simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
    AsChainShape.reindexSource, AsChainShape.source, hp, hc] using hbound

/-- Sleepy budgets retain the actual consumption index: their faulty set is
looked ahead from that cut, not from the later reader's current cache. -/
theorem countedQuorum_pair_budget {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat) (ahead : Time)
    (hi : i ≤ run.2.events.length)
    (hv : run.2.ExecutionValid)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {chain : List (FGBlock (Fintype.card V))} {idx : InstalledPair (Fintype.card V)}
    {Q : Finset (Fin (Fintype.card V))}
    (hq : (FGExecution.dynasty { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)).toFGPolicy }).CountedQuorum chain idx Q)
    (hl : ParentLinked (S.params (pubOf run.1) hn).genesisRoot chain)
    (hm : ∀ b ∈ chain, ∃ B ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    ∃ k, k < i ∧
      (Valset.Below (idx.1.reindex run.2.key.symm).weights
        (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) ∨
      Valset.Below (idx.2.reindex run.2.key.symm).weights
        (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3)) := by
  obtain ⟨k, hk, r, hr, hp, hc, _, _⟩ :=
    countedQuorum_consumed S (fun n => (P n).toFGPolicy) run.2 hn v i hq hl hm
  have he := receipt_engine_event S (fun n => (P n).toFGPolicy) run hn v k r hr
  have hpair :
      ((AsChainShape.reindexEvent run.2.key (AsChainShape.testEvent _ (P _).toFGPolicy r)).previous,
        (AsChainShape.reindexEvent run.2.key
          (AsChainShape.testEvent _ (P _).toFGPolicy r)).current) ∈
      (AsChainShape.interface S P).tests run v (k + 1) := ⟨_, he, rfl⟩
  have hbound := hb v (k + 1) (by change k + 1 ≤ run.2.events.length; omega)
    (honest_before S (fun n => (P n).toFGPolicy) run hv v i hi hh (k + 1) (by omega))
    _ _ hpair
  change Valset.Below _
    (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) ∨
    Valset.Below _
    (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) at hbound
  refine ⟨k, hk, ?_⟩
  simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
    AsChainShape.reindexSource, AsChainShape.source, hp, hc] using hbound

set_option backward.isDefEq.respectTransparency false in
/-- Actual step inputs inherit both horizon budgets from consumed tests,
including failed tests, without charging an unused terminal configuration. -/
theorem step_prefix_observation_budget {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    (hi : i ≤ run.2.events.length) (hv : run.2.ExecutionValid)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    {chain pre : List (FGBlock (Fintype.card V))} {b : FGBlock (Fintype.card V)}
    {s : ChainState (Fintype.card V) (policyRegistry (P _).toFGPolicy).App}
    (hchain : (replay { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } chain).isSome)
    (hr : replay { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } pre = some s)
    (hprefix : pre ++ [b] <+: chain)
    (hl : ParentLinked S.genesisRoot chain)
    (held : ∀ b ∈ chain, ∃ B ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    ((QuorumFamily.installed (Fintype.card V)).model
      (s.cfg.previous, s.cfg.current)).Ok
        ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) := by
  obtain ⟨last, hlast⟩ := Option.isSome_iff_exists.mp hchain
  obtain ⟨t, ht⟩ := replay_prefix_success _ hlast hprefix
  rw [replay_append, hr, Option.bind_some] at ht
  obtain ⟨k, hk, r, hreceipt, hp, hcur⟩ := step_prefix_consumed S
    (fun n => (P n).toFGPolicy) run.2 hn v i hr ht hprefix hl held
  have he := receipt_engine_event S (fun n => (P n).toFGPolicy) run hn v k r hreceipt
  have hpair :
      ((AsChainShape.reindexEvent run.2.key (AsChainShape.testEvent _ (P _).toFGPolicy r)).previous,
        (AsChainShape.reindexEvent run.2.key
          (AsChainShape.testEvent _ (P _).toFGPolicy r)).current) ∈
      (AsChainShape.interface S P).tests run v (k + 1) := ⟨_, he, rfl⟩
  have hbound := hb v (k + 1) (by change k + 1 ≤ run.2.events.length; omega)
    (honest_before S (fun n => (P n).toFGPolicy) run hv v i hi hh (k + 1) (by omega))
    _ _ hpair
  change Valset.Below _ (run.2.faultyAt run.2.horizon) (1 / 3) ∧
    Valset.Below _ (run.2.faultyAt run.2.horizon) (1 / 3) at hbound
  have bounds :
      Valset.Below (s.cfg.previous.reindex run.2.key.symm).weights
        (run.2.faultyAt run.2.horizon) (1 / 3) ∧
      Valset.Below (s.cfg.current.reindex run.2.key.symm).weights
        (run.2.faultyAt run.2.horizon) (1 / 3) := by
    simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
      AsChainShape.reindexSource, AsChainShape.source, hp, hcur] using hbound
  rw [QuorumFamily.installed_budget]
  have transport (p : Snapshot (Fin (Fintype.card V)))
      (hp : Valset.Below (p.reindex run.2.key.symm).weights
        (run.2.faultyAt run.2.horizon) (1 / 3)) :
      Valset.Below p.weights
        ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) (1 / 3) := by
    change Valset.Below (Valset.pull run.2.key p.weights) _ (1 / 3) at hp
    simpa only [Valset.Below, Valset.mass_pull, Valset.total_pull] using hp
  exact ⟨transport s.cfg.previous bounds.1, transport s.cfg.current bounds.2⟩

/-- A native counted certificate inherits the observation budget at its exact
consumption cut, reindexed to the native quorum-family key slots. -/
theorem countedAt_observation_budget {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    (hi : i ≤ run.2.events.length) (hv : run.2.ExecutionValid)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    {chain candidate : List (FGBlock (Fintype.card V))} {j : Nat}
    {c : Cfg (Fintype.card V) (policyRegistry (P (Fintype.card V)).toFGPolicy).App}
    {Q : Finset (Fin (Fintype.card V))}
    (hc : CountedAt { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)).toFGPolicy } chain j c Q candidate)
    (hl : ParentLinked (S.params (pubOf run.1) hn).genesisRoot chain)
    (hm : ∀ b ∈ chain, ∃ B ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    ((QuorumFamily.installed (Fintype.card V)).model (c.previous, c.current)).Ok
      ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) := by
  obtain ⟨k, hk, r, hr, _, _, hp, hcur, _, _⟩ :=
    countedAt_consumed S (fun n => (P n).toFGPolicy) run.2 hn v i hc hl hm
  have he := receipt_engine_event S (fun n => (P n).toFGPolicy) run hn v k r hr
  have hpair :
      ((AsChainShape.reindexEvent run.2.key (AsChainShape.testEvent _ (P _).toFGPolicy r)).previous,
        (AsChainShape.reindexEvent run.2.key
          (AsChainShape.testEvent _ (P _).toFGPolicy r)).current) ∈
      (AsChainShape.interface S P).tests run v (k + 1) := ⟨_, he, rfl⟩
  have hbound := hb v (k + 1) (by change k + 1 ≤ run.2.events.length; omega)
    (honest_before S (fun n => (P n).toFGPolicy) run hv v i hi hh (k + 1) (by omega))
    _ _ hpair
  change Valset.Below _ (run.2.faultyAt run.2.horizon) (1 / 3) ∧
    Valset.Below _ (run.2.faultyAt run.2.horizon) (1 / 3) at hbound
  have bounds :
      Valset.Below (c.previous.reindex run.2.key.symm).weights
        (run.2.faultyAt run.2.horizon) (1 / 3) ∧
      Valset.Below (c.current.reindex run.2.key.symm).weights
        (run.2.faultyAt run.2.horizon) (1 / 3) := by
    simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
      AsChainShape.reindexSource, AsChainShape.source, hp, hcur] using hbound
  rw [QuorumFamily.installed_budget]
  have transport (p : Snapshot (Fin (Fintype.card V)))
      (hp : Valset.Below (p.reindex run.2.key.symm).weights
        (run.2.faultyAt run.2.horizon) (1 / 3)) :
      Valset.Below p.weights
        ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) (1 / 3) := by
    change Valset.Below (Valset.pull run.2.key p.weights) _ (1 / 3) at hp
    simpa only [Valset.Below, Valset.mass_pull, Valset.total_pull] using hp
  exact ⟨transport c.previous bounds.1, transport c.current bounds.2⟩

/-- The native quorum-family budget for any selected certificate on an actual
held ancestry follows from that run's observation budget. -/
theorem held_countedQuorum_budget {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    (hi : i ≤ run.2.events.length) (hv : run.2.ExecutionValid)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    {B : AsChainShape.Blk (S.params (pubOf run.1) hn)}
    {idx : InstalledPair (Fintype.card V)} {Q : Finset (Fin (Fintype.card V))}
    (hq : (FGExecution.dynasty { (S.params (pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)).toFGPolicy }).CountedQuorum
        (((stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.chains B.root).map
          (Store.blockView AsChainShape.encodeAC)) idx Q) :
    ((QuorumFamily.installed (Fintype.card V)).model idx).Ok
      ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) := by
  have hr := engine_reachable S (fun n => (P n).toFGPolicy) run.2 hn v i
  have bounds := countedQuorum_observation_budget S P run hn v i hi hv hh hb hq
    (Store.parentLinked_of_linked _ (Store.chains_linked hr B.root)) (by
      intro b hm
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hm
      exact ⟨X, Store.chains_mem hr B.root X hX, rfl⟩)
  rw [QuorumFamily.installed_budget]
  have transport (p : Snapshot (Fin (Fintype.card V)))
      (hp : Valset.Below (p.reindex run.2.key.symm).weights
        (run.2.faultyAt run.2.horizon) (1 / 3)) :
      Valset.Below p.weights
        ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) (1 / 3) := by
    change Valset.Below (Valset.pull run.2.key p.weights) _ (1 / 3) at hp
    simpa only [Valset.Below, Valset.mass_pull, Valset.total_pull] using hp
  exact ⟨transport idx.1 bounds.1, transport idx.2 bounds.2⟩

/-- A selected native cache certificate is charged at its own consumed transition.
The nonfaulty naming signer is relative to that transition's look-ahead, not the
later reader cut. -/
theorem cache_nonfaulty_at_consumption {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat) (ahead : Time)
    (hi : i ≤ run.2.events.length) (hv : run.2.ExecutionValid)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {X : AsChainShape.Blk (S.params (pubOf run.1) hn)}
    (hX : X = (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.F ∨
      X = (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.J) :
    X = (S.params (pubOf run.1) hn).toParams.genesisBlock
        (goldilocksNode (S.params (pubOf run.1) hn)).genesisPayload ∨
    ∃ k, k < i ∧ ∃ Z ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree,
      ∃ a ∈ Z.fgPayload,
        run.2.key a.val ∉ run.2.faultyAt
          (run.2.point.lookAhead ahead (run.2.cutTime (k + 1))) ∧ a.T = X.root := by
  classical
  let policy := fun n => (P n).toFGPolicy
  have hr := engine_reachable S policy run.2 hn v i
  by_cases hg : X = (S.params (pubOf run.1) hn).toParams.genesisBlock
      (goldilocksNode (S.params (pubOf run.1) hn)).genesisPayload
  · exact Or.inl hg
  have hs := store_local _ _ _ _ _ _ hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := hs
  obtain ⟨c, Q, hQ, hcount, hnames⟩ := hc X hX hg
  obtain ⟨chain, hm, hl, _, pre, b, suf, s, t, j, _, _, _, _, hcount, _⟩ := hcount
  obtain ⟨k, hk, r, hreceipt, _, _, hp, hcur, _, _⟩ :=
    countedAt_consumed S policy run.2 hn v i hcount hl (by
      intro B hB
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hB
      exact ⟨Y, hm Y hY, rfl⟩)
  have he := receipt_engine_event S policy run hn v k r hreceipt
  have hpair :
      ((AsChainShape.reindexEvent run.2.key (AsChainShape.testEvent _ (P _).toFGPolicy r)).previous,
        (AsChainShape.reindexEvent run.2.key
          (AsChainShape.testEvent _ (P _).toFGPolicy r)).current) ∈
      (AsChainShape.interface S P).tests run v (k + 1) := ⟨_, he, rfl⟩
  have hbound := hb v (k + 1) (by change k + 1 ≤ run.2.events.length; omega)
    (honest_before S policy run hv v i hi hh (k + 1) (by omega)) _ _ hpair
  change Valset.Below _
    (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) ∨
    Valset.Below _
    (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) at hbound
  have transport (p : Snapshot (Fin (Fintype.card V)))
      (h : Valset.Below (p.reindex run.2.key.symm).weights
        (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3)) :
      Valset.Below p.weights
        ((run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))).map
          run.2.key.symm.toEmbedding) (2 / 3) := by
    change Valset.Below (Valset.pull run.2.key p.weights) _ (2 / 3) at h
    simpa only [Valset.Below, Valset.mass_pull, Valset.total_pull] using h
  have bounds :
      Valset.Below (c.previous.reindex run.2.key.symm).weights
        (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) ∨
      Valset.Below (c.current.reindex run.2.key.symm).weights
        (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) := by
    simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
      AsChainShape.reindexSource, AsChainShape.source, hp, hcur] using hbound
  obtain ⟨u, hu, huf⟩ := dualQuorum_has_nonfaulty hQ
    (bounds.imp (transport c.previous) (transport c.current))
  obtain ⟨Z, hZ, a, ha, hau, haT⟩ := hnames u hu
  refine Or.inr ⟨k, hk, Z, hZ, a, ha, ?_, haT⟩
  intro hf
  apply huf
  exact Finset.mem_map.mpr ⟨run.2.key u, by simpa only [hau] using hf, by simp⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
