module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.RoundPlacement
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- A held child's replay supplies the observation budget for its installed
predecessor pair, without requiring a counted certificate at that pair. -/
theorem final_predecessor_budget (Q : HealthyQueryAt S A V cfg M cap)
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
theorem final_honest_proposal_source (Q : HealthyQueryAt S A V cfg M cap)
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

/-- Native own-round placement discharges shared replay views and predecessor
budget. Warm ancestry and the processed rows remain explicit suppliers. -/
theorem final_own_proposal_round (Q : HealthyQueryAt S A V cfg M cap)
    {z p : Fin (Fintype.card V)} {kB q k u x follow : Nat}
    {B X : Blk Q.params}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q k X)
    (hBs : B.slot = u) (hXs : X.slot = x)
    (hux : u + follow ≤ x)
    (tz : Time) (htz : 0 ≤ tz) (htzb : tz ≤ Q.deadline)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt tz)
    (hprefix : ∀ j < kB + 1, Q.trace.time j ≤ tz)
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hkb : Q.trace.time k ≤ Q.deadline)
    (hBheld : B ∈ (Q.trace.state z (kB + 1)).fg.tree)
    (hfollow : u + follow ≤ x → ∀ pr, X.parent = some pr →
      let st := ((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
        Q.run.2 Q.hn).state p k).fg
      ∃ H ∈ st.toStore.tree, H.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B H)
    (hrows : ∀ pr, X.parent = some pr →
      let st := ((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
        Q.run.2 Q.hn).state p k).fg
      (st.σ B.root).h = (st.σ pr).h →
      ∀ v, Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time k) →
        ∃ a, a.val = v ∧ a.h = (st.σ pr).h ∧ a.T = (st.σ pr).Th ∧
          ∃ j < k, Q.trace.ProcessAttAt p j a) :
    let st := ((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
      Q.run.2 Q.hn).state p k).fg
    let E := FGExecution.dynasty { Q.params.toParams.fg with
      registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }
    let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget
    ∃ pr s', X.parent = some pr ∧
      E.step (st.chainState pr) (Store.blockView AsChainShape.encodeAC X) = some s' ∧
      E.view s' = (Q.trace.state p (k + 1)).fg.σ X.root ∧
      facts.LiveBudget (E.index (st.chainState pr)) (Q.trace.time k) ∧
      ((Q.trace.state z (kB + 1)).fg.σ B.root).h ≤ (st.chainState pr).h ∧
      (((Q.trace.state z (kB + 1)).fg.σ B.root).h = (st.chainState pr).h →
        (∀ v, Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time k) →
          v ∈ (st.chainState pr).prog ∨
          ∃ a ∈ (E.block (Store.blockView AsChainShape.encodeAC X)).atts,
            a.val = v ∧ a.h = (st.chainState pr).h ∧ a.T = (st.chainState pr).Th) ∧
        (st.chainState pr).ThSlot ≤ u ∧ X.slot = x) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hb : B ∈
      ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state z (kB + 1)).fg.toStore.tree := by
    change B ∈ ((projectedTrace S policy Q.run.2 Q.hn).state z (kB + 1)).fg.tree at hBheld
    rwa [projectedTrace_state, Simulation.project_eq] at hBheld
  have shared : ∀ Y,
      Y ∈ ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state z (kB + 1)).fg.toStore.tree →
      Y ∈ ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p k).fg.toStore.tree →
      ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p k).fg.σ Y.root =
        ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state z (kB + 1)).fg.σ Y.root := by
    intro Y hYz hYp
    have he := G.shared_state p k (Q.trace.time k) z (kB + 1) tz
      (hr.time_nonneg k) hkb (fun _ hj => hr.time_mono hj.le) hp
      htz htzb hprefix hz Y
      (by rw [projectedTrace_state, Simulation.project_eq]; exact hYp)
      (by rw [projectedTrace_state, Simulation.project_eq]; exact hYz)
    rwa [projectedTrace_state, Simulation.project_eq,
      projectedTrace_state, Simulation.project_eq] at he
  obtain ⟨_, _, _, _, _, _, _, _, _, hX, _⟩ :=
    ownProposalAt_placement S policy Q.run.2 Q.hn Q.valid Q.noCollision ho hp
  have budget (pr : Nat) (hpr : X.parent = some pr) :
      (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
        Q.noCollision Q.observationBudget).LiveBudget
        ((((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p k).fg.chainState pr).cfg.previous,
          (((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p k).fg.chainState pr).cfg.current)
        (Q.trace.time k) := by
    obtain ⟨H, hHpre, hHr, _, _⟩ := hfollow hux pr hpr
    have hpar : X.parent = some H.root := hHr ▸ hpr
    have hbud := final_predecessor_budget Q (hr.time_nonneg k)
      (fun j (hj : j < k + 1) => hr.time_mono (by omega)) hp
      (hkb.trans Q.deadline_bounded) hX hpar
    have held (i : Nat) (hi : i ≤ k + 1) :
        ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p i).fg.tree ⊆
          Q.trace.HonestBlocksAt (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) := by
      intro Y hY
      refine ⟨p, i, Q.trace.time k, hr.time_nonneg k,
        fun j hj => hr.time_mono (by omega), hp, ?_⟩
      change Y ∈ ((projectedTrace S policy Q.run.2 Q.hn).state p i).fg.tree
      rw [projectedTrace_state, Simulation.project_eq]
      exact hY
    have hHpost : H ∈ ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (k + 1)).fg.tree := by
      have hm := G.tree_mono p (k + 1) (Q.trace.time k) (hr.time_nonneg k) hkb
        (fun j hj => hr.time_mono (by omega)) hp k (by omega)
      rw [projectedTrace_state, Simulation.project_eq,
        projectedTrace_state, Simulation.project_eq] at hm
      apply hm
      exact hHpre
    have hstate := stores_shared_state
      (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn p (k + 1))
      (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn p k)
      ((Simulation.projectedTrace_honest_blocks_root_injective S policy Q.run.2 Q.hn
        Q.valid Q.noCollision).mono
          (Set.union_subset (held (k + 1) le_rfl) (held k (by omega)))) hHpost hHpre
    rw [hHr] at hstate
    change (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget).LiveBudget
      ((((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (k + 1)).fg.chainState
          H.root).cfg.previous,
        (((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (k + 1)).fg.chainState
          H.root).cfg.current)
      (Q.trace.time k) at hbud
    rw [hHr, hstate] at hbud
    exact hbud
  exact own_proposal_round S policy Q.run.2 Q.hn ho hBs hXs hux
    {v | Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time k)}
    (fun pair => (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget).LiveBudget pair (Q.trace.time k))
    hfollow shared hb hrows budget

end Consensus.Goldilocks.Dynasty.FinalProgress

end
