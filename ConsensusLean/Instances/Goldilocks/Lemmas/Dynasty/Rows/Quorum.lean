module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Targets
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Chains
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CacheQuorum
import ConsensusLean.Lemmas.Tactic.Linarith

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
    (hpost : FG.QuorumStep.finalizePrune (dualQuorum s.cfg) (countingState s B) =
      finalizedCountingState s.cfg (countingState s B))
    (hq : FG.QuorumStep.Tested (dualQuorum s.cfg) (countingState s B) Q) :
    ∃ e ∈ transitionTests gp s B,
      e.previous = s.cfg.previous ∧ e.current = s.cfg.current ∧
        e.signers = Q ∧ e.passed = true := by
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

/-- Successful store admission records exactly the tests of the accepted native step. -/
theorem accepted_blockTests {st' : Store P ACP R} {B : NodeBlock P ACP}
    (ht : Store.onBlock encode st B = some st') :
    ∃ pr, B.parent = some pr ∧
      Store.blockTests encode st B =
        transitionTests { P.fg with registry := R } (st.chainState pr)
          (Store.blockView encode B) := by
  classical
  obtain ⟨pr, t, hp, hn, hpr, ha, _, _⟩ := Store.onBlock_eq_some ht
  refine ⟨pr, hp, ?_⟩
  obtain ⟨parent, hparent⟩ := Option.isSome_iff_exists.mp hpr
  simp [Store.blockTests, hp, hn, hparent, ha]
  rfl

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
    (hpost : FG.QuorumStep.finalizePrune (dualQuorum (st.chainState Y.root).cfg)
        (countingState (st.chainState Y.root) (Store.blockView encode Z)) =
      finalizedCountingState (st.chainState Y.root).cfg
        (countingState (st.chainState Y.root) (Store.blockView encode Z)))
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
    (store_execution_step hr hY hZ hp) hpost hq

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

end
