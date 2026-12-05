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
