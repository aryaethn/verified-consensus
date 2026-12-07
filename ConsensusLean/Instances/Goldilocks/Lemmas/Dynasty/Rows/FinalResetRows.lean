module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.FrontierRows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

/-! # Native boundary rows and store facts for the final reset -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}
theorem final_cutZ_le_deadline (Q : FinalQueryAt S A V cfg M) :
    Healing.cutZ Q.params.toParams Q.gst ≤ Q.deadline := by
  have hz := Healing.cutZ_le Q.params Q.gst
  have hs := final_query_after_ready Q
  have hd := Q.latency_bounded
  have hΔ := Q.run.1.ΔAC_pos
  have hb : Q.start ≤ Q.query := (le_max_left Q.start 0).trans hs
  have hq : Q.query ≤ Q.deadline := by
    have hn : (0 : Time) ≤
        ((goldilocksContract A (contract_coefficients S A)).params.latency .final Q.index : Nat) :=
      Nat.cast_nonneg _
    nlinarith
  change AC.gbar Q.gst + 19 * Q.run.1.ΔAC + 1 ≤ Q.query at hb
  change Healing.cutZ Q.params.toParams Q.gst ≤ AC.gbar Q.gst + 12 * Q.run.1.ΔAC at hz
  linarith

/-- The snapshot cut `c_z` precedes the query. -/
theorem final_cutZ_le_query (Q : FinalQueryAt S A V cfg M) :
    Healing.cutZ Q.params.toParams Q.gst ≤ Q.query := by
  have hz := Healing.cutZ_le Q.params Q.gst
  have hb : Q.start ≤ Q.query := (le_max_left Q.start 0).trans (final_query_after_ready Q)
  change AC.gbar Q.gst + 19 * Q.run.1.ΔAC + 1 ≤ Q.query at hb
  change Healing.cutZ Q.params.toParams Q.gst ≤ AC.gbar Q.gst + 12 * Q.run.1.ΔAC at hz
  linarith [Q.run.1.ΔAC_pos]

theorem native_honest_blocks_subset (Q : FinalQueryAt S A V cfg M) :
    Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) ⊆
      Q.trace.HonestBlocksAt Q.keys := by
  intro B hB
  obtain ⟨y, i, t, ht, hi, hy, hb⟩ := hB
  refine ⟨y, i, t, ht, hi, ?_, hb⟩
  rw [Q.mem_keys]
  exact fun hf => hy (Q.run.2.faultyAt_mono (min_le_left _ _) hf)

theorem keys_eq_native (Q : FinalQueryAt S A V cfg M) {t : Time}
    (ht : t ≤ Q.run.2.horizon) :
    Q.keys t = {y | Q.run.2.key y ∉ Q.run.2.faultyAt t} := by
  ext y
  rw [Q.mem_keys, min_eq_left ht]
  rfl

theorem final_signed_boundary (Q : FinalQueryAt S A V cfg M) {h : Nat}
    (hh : 1 ≤ h) {y : Fin (Fintype.card V)} {k : Nat}
    {a : FG.Att (Fintype.card V)}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time k)))
    (ha : Q.trace.SignAt y k a) (hlt : h < a.h) :
    ∃ B ∈ (Q.trace.state y k).fg.tree, ∃ c ∈ B.fgPayload,
      Q.run.2.key c.val ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time k)) ∧ c.h = h := by
  exact native_signed_boundary_row S (cfg.policies M) Q.run Q.hn Q.valid
    Q.observationBudget.1 _ ((final_cutZ_le_deadline Q).trans Q.deadline_bounded) hh hy ha hlt

theorem final_frontier_boundary (Q : FinalQueryAt S A V cfg M) {h : Nat}
    (hh : 1 ≤ h) {y : Fin (Fintype.card V)} {k : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hk : Q.trace.time k < Q.deadline)
    (hlt : h < (Q.trace.state y k).fg.hmax) :
    ∃ B ∈ (Q.trace.state y k).fg.tree, ∃ c ∈ B.fgPayload,
      Q.run.2.key c.val ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time k)) ∧ c.h = h := by
  exact native_frontier_boundary_row S (cfg.policies M) Q.run Q.hn Q.valid
    Q.observationBudget.1 _ ((final_cutZ_le_deadline Q).trans Q.deadline_bounded) hh hy
    (hk.le.trans Q.deadline_bounded) hlt

set_option backward.isDefEq.respectTransparency false in
theorem final_counted_budget (Q : FinalQueryAt S A V cfg M)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    {pair : InstalledPair (Fintype.card V)}
    {q : Finset (Fin (Fintype.card V))} {root j : Nat}
    (hc : (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget).Counted y i pair q root j) :
    (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget).LiveBudget pair Q.deadline := by
  rw [selectedQuorumFacts_liveBudget_iff]
  rw [selectedQuorumFacts_counted_iff] at hc
  apply selectedBudget_mono Q.run.2 (t := Q.run.2.horizon)
  · rw [selectedBudget_iff]
    rw [projectedTrace_time] at hy
    exact native_heldCounted_budget S (cfg.policies M) Q.run Q.hn Q.valid
      Q.observationBudget.1 y i
      ((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).time i)
      (Simulation.nativeTrace_time_nonneg S
        (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid i)
      (fun k hk => Simulation.nativeTrace_time_mono S
        (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid hk.le) hy hc
  · exact Q.deadline_bounded

theorem final_cache_entry (Q : FinalQueryAt S A V cfg M)
    (y : Fin (Fintype.card V)) (i : Nat) :
    (Q.trace.state y i).fg.J ∈ (Q.trace.state y i).fg.tree ∧
      ∃ B ∈ (Q.trace.state y i).fg.tree,
        ((Q.trace.state y i).fg.σ B.root).J = (Q.trace.state y i).fg.J.root ∧
        ((Q.trace.state y i).fg.σ B.root).hj = (Q.trace.state y i).fg.hj := by
  rw [projectedTrace_state, Simulation.project_eq]
  obtain ⟨_, hj, _, hc, _⟩ := Store.cache_invariants
    (Simulation.nativeTrace_store_reachable S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn y i)
  exact ⟨hj, hc⟩
end Consensus.Goldilocks.Dynasty.FinalProgress
end
