module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnPlacement

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- A held child's replay supplies the observation budget for its installed
predecessor pair, without requiring a counted certificate at that pair. -/
theorem final_predecessor_budget (Q : FinalQueryAt S A V cfg M)
    {y : Fin (Fintype.card V)} {i : Nat} {t b : Time} {B X : Blk Q.params}
    (ht : 0 ≤ t) (hprefix : ∀ q < i, Q.trace.time q ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hb : b ≤ Q.run.2.horizon)
    (hX : X ∈ (Q.trace.state y i).fg.tree) (hp : X.parent = some B.root) :
    let st := ((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
      Q.run.2 Q.hn).state y i).fg
    (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget).LiveBudget
        ((st.chainState B.root).cfg.previous, (st.chainState B.root).cfg.current) b := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let st := ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state y i).fg
  have reach := Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn y i
  have hXn : X ∈ st.toStore.tree := by
    rw [projectedTrace_state, Simulation.project_eq] at hX
    exact hX
  have hne : X ≠ Q.params.toParams.genesisBlock (goldilocksNode Q.params).genesisPayload := by
    intro he
    have hh := hp
    rw [he] at hh
    cases hh
  obtain ⟨pr, hpr, hc, _⟩ := (Store.chain_local reach hXn).2.2.2.2.2 hne
  have he : pr = B.root := Option.some.inj (hpr.symm.trans hp)
  subst pr
  have hx := Store.chain_local reach hXn
  have horizon := Simulation.step_prefix_observation_budget S (cfg.policies M) Q.run
    Q.hn
  dsimp only [Params.fg] at horizon
  obtain ⟨j, hj, hjt, sub⟩ := projectedTrace_tree_subset_engine_before S policy Q.run.2
    Q.hn Q.valid y i t ht (by simpa only [← projectedTrace_time] using hprefix)
  have budget := horizon (Q.run.2.key y) j hj Q.valid
    (fun hf => hy (Q.run.2.faultyAt_mono hjt hf)) Q.observationBudget.1
    (chain := (st.chains X.root).map (Store.blockView AsChainShape.encodeAC))
    (pre := (st.chains B.root).map (Store.blockView AsChainShape.encodeAC))
    (b := Store.blockView AsChainShape.encodeAC X)
    (s := st.chainState B.root)
    (by
      have hr := Store.chains_replay reach X.root
      dsimp only [Params.fg] at hr
      rw [hr]; rfl)
    (by simpa only [Params.fg] using Store.chains_replay reach B.root)
    (by rw [hc, List.map_append]; exact List.prefix_refl _)
    hx.2.1 (by
      intro block hblock
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hblock
      refine ⟨C, sub ?_, rfl⟩
      rw [projectedTrace_state, Simulation.project_eq]
      exact Store.chains_mem reach X.root C hC)
  rw [selectedQuorumFacts_liveBudget_iff]
  exact selectedBudget_mono Q.run.2 ((selectedBudget_iff _ _ _).mpr budget) hb

/-- An honest proposal observation has an earlier successful own source with
the same stored view, even when the observed caller refuses a duplicate. -/
theorem final_honest_proposal_source (Q : FinalQueryAt S A V cfg M)
    {u : Nat} {z : Fin (Fintype.card V)} {k : Nat} {B : Blk Q.params}
    (hp : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B) :
    ∃ q, q + 1 ≤ k ∧
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace z q (q + 1) B ∧
      Q.trace.time (q + 1) = Q.params.toParams.slotTime u ∧
      B ∈ (Q.trace.state z (q + 1 + 1)).fg.tree ∧
      B ∈ (Q.trace.state z (k + 1)).fg.tree ∧
      (Q.trace.state z (q + 1 + 1)).fg.σ B.root =
        (Q.trace.state z (k + 1)).fg.σ B.root := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts B.slot) := by
    intro hf
    apply hp.honest
    apply Q.run.2.faultyAt_mono (show Q.params.ts B.slot ≤
      Q.params.toParams.slotTime u + Q.params.Δ by
        rw [hp.slot]; exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  obtain ⟨q, hqk, ho, ht⟩ := Simulation.projectedTrace_proposes_ownProposalAt_before
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hp.proposes hz
  obtain ⟨_, _, _, _, _, _, _, _, _, hB, _⟩ :=
    ownProposalAt_placement S policy Q.run.2 Q.hn Q.valid Q.noCollision ho (ht ▸ hz)
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have ht' : Q.trace.time k = Q.params.ts B.slot := hp.proposes.2.2
  have ht0 := ht' ▸ Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid k
  have G := heldStoreGeometry S policy Q.run.2 Q.hn (Q.params.ts B.slot)
    Q.valid Q.noCollision
  have hb := G.tree_mono z (k + 1) (Q.params.ts B.slot) ht0 le_rfl
    (fun r hr => (hm (show r ≤ k by omega)).trans_eq ht') hz
    (q + 1 + 1) (by omega) hB
  refine ⟨q, hqk, ho, ?_, hB, hb, ?_⟩
  · change Q.trace.time (q + 1) = Q.params.ts u
    simpa only [hp.slot] using ht
  · exact G.shared_state z (q + 1 + 1) (Q.params.ts B.slot) z (k + 1)
      (Q.params.ts B.slot) ht0 le_rfl
      (fun r hr => (hm (show r ≤ k by omega)).trans_eq ht') hz ht0 le_rfl
      (fun r hr => (hm (show r ≤ k by omega)).trans_eq ht') hz B hB hb

end Consensus.Goldilocks.Dynasty.FinalProgress

end
