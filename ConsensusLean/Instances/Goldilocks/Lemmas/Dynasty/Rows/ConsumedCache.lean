module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.ReceiptOrigins
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Signers
import ConsensusLean.Lemmas.Problem.Valset.Basic
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.CacheQuorum

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Model (pubOf)

set_option backward.isDefEq.respectTransparency false in
/-- A cache naming row is already held when its certificate is consumed.
The signer is charged at that receipt's look-ahead, not the later reader. -/
theorem cache_naming_at_consumption {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat) (ahead : Time)
    (hi : i ≤ run.2.events.length) (hv : run.2.ExecutionValid)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {st : Store (S.params (pubOf run.1) hn).toParams (AC.Payload (Fintype.card V))
      (policyRegistry ((P (Fintype.card V)).toFGPolicy))}
    (hs : Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (pubOf run.1) hn)).genesisPayload st)
    (held : st.toStore.tree ⊆
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree)
    {X : AsChainShape.Blk (S.params (pubOf run.1) hn)}
    (hX : X = st.F ∨ X = st.J) :
    X = (S.params (pubOf run.1) hn).toParams.genesisBlock
        (goldilocksNode (S.params (pubOf run.1) hn)).genesisPayload ∨
    ∃ k, k < i ∧ ∃ Z ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v (k + 1)).fg.tree,
      ∃ a ∈ Z.fgPayload,
        run.2.key a.val ∉ run.2.faultyAt
          (run.2.point.lookAhead ahead (run.2.cutTime (k + 1))) ∧ a.T = X.root ∧
        ∃ W ∈ st.toStore.tree, a ∈ W.fgPayload := by
  classical
  let policy := fun n => (P n).toFGPolicy
  by_cases hg : X = (S.params (pubOf run.1) hn).toParams.genesisBlock
      (goldilocksNode (S.params (pubOf run.1) hn)).genesisPayload
  · exact Or.inl hg
  obtain ⟨hF, hJ, _, hJo, _, _, hFo⟩ := Store.cache_invariants hs
  have hXm : X ∈ st.toStore.tree := by
    rcases hX with rfl | rfl
    · exact hF
    · exact hJ
  obtain ⟨Y, hY, hcache⟩ : ∃ Y ∈ st.toStore.tree,
      (st.σ Y.root).J = X.root ∨ (st.σ Y.root).F = X.root := by
    rcases hX with rfl | rfl
    · obtain ⟨Y, hY, he⟩ := hFo
      exact ⟨Y, hY, Or.inr he⟩
    · obtain ⟨Y, hY, he, _⟩ := hJo
      exact ⟨Y, hY, Or.inl he⟩
  let gp : FGParams := { (S.params (pubOf run.1) hn).toParams.fg with
    registry := policyRegistry (policy (Fintype.card V)) }
  rcases ProtocolBlocks.dynasty_replay_cache_quorum gp
      (Store.chains_replay hs Y.root) hcache with hgen |
      ⟨pre, B, suf, s, t, Q, hchain, hp, _, hc, hj, _⟩
  · exact (hg ((Store.tree_coherent hs).2.1.1 hXm
      (Store.tree_coherent hs).2.2 hgen)).elim
  obtain ⟨k, hk, r, hreceipt, hcandidate, _, hprev, hcur, _, _⟩ :=
    countedAt_consumed S policy run.2 hn v i hc (Store.chain_local hs hY).2.1
      (fun b hb => by
        obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hb
        exact ⟨Z, held (Store.chains_mem hs Y.root Z hZ), rfl⟩)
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
      Valset.Below (s.cfg.previous.reindex run.2.key.symm).weights
        (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) ∨
      Valset.Below (s.cfg.current.reindex run.2.key.symm).weights
        (run.2.faultyAt (run.2.point.lookAhead ahead (run.2.cutTime (k + 1)))) (2 / 3) := by
    simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
      AsChainShape.reindexSource, AsChainShape.source, hprev, hcur] using hbound
  obtain ⟨u, hu, huf⟩ := dualQuorum_has_nonfaulty hj.1.1
    (bounds.imp (transport s.cfg.previous) (transport s.cfg.current))
  have htarget : (finalizedCountingState s.cfg (countingState s B)).target =
      (countingState s B).target := by
    unfold finalizedCountingState
    cases bestFinal s.cfg (countingState s B) <;> rfl
  have hup : u ∈ (countingState s B).prog := by
    apply (counting_progress_signers s B (replay_progress_signers gp hp).1).1
    exact htarget ▸ hu
  obtain ⟨a, ha, hau, _, haT⟩ := counting_named_progress gp hp B u hup
  obtain ⟨b, hbmem, hab⟩ := List.mem_flatMap.mp ha
  have hbc : b ∈ r.candidate := hcandidate.symm ▸ hbmem
  obtain ⟨Z, hZ, hview⟩ := new_consumed_candidate_held S policy run.2 hn v k r
    hreceipt b hbc
  have haZ : a ∈ Z.fgPayload := by rw [← hview] at hab; exact hab
  refine Or.inr ⟨k, hk, Z, hZ, a, haZ, ?_, ?_, ?_⟩
  · intro hf
    apply huf
    rw [hau] at hf
    exact Finset.mem_map.mpr ⟨run.2.key u, hf, run.2.key.symm_apply_apply u⟩
  · exact haT.trans ((countingState_fields s B).2.1.symm.trans
      ((finalizedCountingState_fields s.cfg (countingState s B)).2.1.symm.trans hj.2.1))
  · have hbchain : b ∈ (st.chains Y.root).map
        (Store.blockView (AsChainShape.encodeAC (sp := S.params (pubOf run.1) hn))) := by
      rw [hchain]
      have hprefix : pre ++ [B] <+: pre ++ B :: suf := ⟨suf, by simp⟩
      exact hprefix.subset hbmem
    obtain ⟨W, hW, hWview⟩ := List.mem_map.mp hbchain
    refine ⟨W, Store.chains_mem hs Y.root W hW, ?_⟩
    rw [← hWview] at hab
    exact hab

end Consensus.Goldilocks.Dynasty.Simulation
end
