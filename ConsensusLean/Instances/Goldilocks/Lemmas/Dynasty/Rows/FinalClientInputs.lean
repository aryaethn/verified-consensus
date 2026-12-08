module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedWire
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

/-! # Native client and held-attestation inputs for the selected final reset -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- Native service covers any observation window after GST. Actual emitting
calls remain inside the run horizon even if the requested window extends it. -/
theorem final_syncACAt (Q : HealthyQueryAt S A V cfg M cap) {lo hi : Time}
    (hlo : Q.gst ≤ lo) :
    SyncACAt (goldilocksNode Q.params)
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
      lo hi Q.trace.projAC := by
  have hnet : Q.run.2.log.PSync Q.run.2.point Q.gst :=
    (Model.sysOf_delivers_iff Q.run.2 _ _ _).mp Q.healthy.1
  have hs := Simulation.nativeACTrace_syncACAt S _ Q.run.2 Q.hn Q.valid Q.noCollision hnet
  rw [← projectedTrace_projAC] at hs
  have hb (y i ell) (hc : Q.trace.projAC.CallAt y i ell) :
      Q.trace.time i ≤ Q.run.2.horizon := by
    have hw := Simulation.projectedTrace_awake_of_call S _ Q.run.2 Q.hn Q.valid
      ⟨_, Compose.projAC_callAt.mp hc⟩
    rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff] at hw
    exact hw.2.2
  constructor
  · intro y i msg hy hc ht _
    obtain ⟨ell, he, _⟩ := hc
    exact hs.1 y i msg hy ⟨ell, he, by assumption⟩ (hlo.trans ht) (hb y i ell he)
  · intro y i B hy hc ht _
    obtain ⟨ell, he, _⟩ := hc
    exact hs.2 y i B hy ⟨ell, he, by assumption⟩ (hlo.trans ht) (hb y i ell he)

/-- A counted certificate keeps its frozen budget at every earlier cut than
the final-query deadline; reader honesty is charged only at its own call. -/
theorem final_counted_budget_at (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    {pair : InstalledPair (Fintype.card V)}
    {q : Finset (Fin (Fintype.card V))} {root j : Nat} {t : Time}
    (hc : (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget).Counted y i pair q root j)
    (ht : t ≤ Q.deadline) :
    (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget).LiveBudget pair t := by
  have hb := final_counted_budget Q hy hc
  rw [selectedQuorumFacts_liveBudget_iff] at hb ⊢
  exact selectedBudget_mono Q.run.2 hb ht

/-- Actual native signing only emits a well-formed attestation, even before
restricting to honest clients. -/
theorem final_signed_wellFormed (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (ha : Q.trace.SignAt y k a) : a.WellFormed := by
  exact Simulation.projectedTrace_sign_wellFormed S _ Q.run.2 Q.hn ha

/-- The signing source comes from an actual report; its retained replay entry
has the source height, without assuming that arbitrary registry keys are held. -/
theorem final_attest_entry_height (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {k : Nat} {C : Blk Q.params}
    {signed : Option (FG.Att (Fintype.card V))}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hc : Q.trace.CallAt y k (.fg (.attest C signed))) :
    ((Q.trace.state y k).fg.σ ((Q.trace.state y k).fg.σ C.root).Th).h =
      ((Q.trace.state y k).fg.σ C.root).h := by
  let P := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  have G := heldStoreGeometry S P Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S P Q.run.2 Q.hn H Q.run.2.horizon
  have hw := Simulation.projectedTrace_awake_of_call S P Q.run.2 Q.hn Q.valid ⟨_, hc⟩
  rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff] at hw
  have hb := hw.2.2
  obtain ⟨j, hk, hr, ht, hfg⟩ := Simulation.projectedTrace_sign_source S P Q.run.2 Q.hn hc
  have hC := Generic.selected_report_held_of_geometry G src
    (Simulation.projectedTrace_time_nonneg S P Q.run.2 Q.hn Q.valid j)
    (ht.trans_le hb)
    (fun q hq => Simulation.projectedTrace_time_mono S P Q.run.2 Q.hn Q.valid hq.le)
    (ht ▸ hy) hr
  rw [← hfg] at hC
  obtain ⟨⟨E, _, he, _, hh, _⟩, _⟩ := G.entry y k (Q.trace.time k)
    (Simulation.projectedTrace_time_nonneg S P Q.run.2 Q.hn Q.valid k) hb
    (fun q hq => Simulation.projectedTrace_time_mono S P Q.run.2 Q.hn Q.valid hq.le) hy C hC
  rw [← he]
  exact hh

/-- Every actual native attestation reads an invariant-preserving replay entry.
The observation prefix ends at the client's own cut, not a later honesty cut. -/
theorem final_attest_input (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {k : Nat} {C : Blk Q.params}
    {a : FG.Att (Fintype.card V)}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k))
    (_hc : Q.trace.CallAt y k (.fg (.attest C (some a)))) :
    let σ := (Q.trace.state y k).fg.σ ((Q.trace.state y k).fg.σ C.root).Th
    1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
  have hi := Generic.projected_inputs_of_replay
    (FGExecution.dynasty { Q.params.toParams.fg with
      registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy })
    (tr := Q.trace) (H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
    (d := Q.trace.time k)
    (fun v _ j r => projectedFG_upTo_replay S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid (Q.trace.time k) v j r)
    y hy k ((Q.trace.state y k).fg.σ C.root).Th
  rw [RunTrace.upTo_projFG] at hi
  rw [Trace.upTo_state Q.trace.projFG y
    (fun j hj => Simulation.projectedTrace_time_mono S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid hj.le)] at hi
  rw [projectedTrace_projFG, Simulation.nativeFGTrace_state] at hi
  rw [projectedTrace_state, Simulation.project_eq] at hi
  rw [projectedTrace_state, Simulation.project_eq]
  exact hi

set_option backward.isDefEq.respectTransparency false in
/-- Native held replay supplies cross-reader signature safety. Local execution
is an intermediate supplier, not an extra final-query assumption. -/
theorem final_held_rows_safe (Q : HealthyQueryAt S A V cfg M cap) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) Q.trace ini ownOrigin)
    (y z : Fin (Fintype.card V)) (i k : Nat)
    (_ : y ∈ H (Q.trace.time i)) (_ : z ∈ H (Q.trace.time k))
    (_ : Q.trace.time i ≤ Q.deadline) (_ : Q.trace.time k ≤ Q.deadline)
    (a c : FG.Att (Fintype.card V))
    (_ : ∃ Y ∈ (Q.trace.state y i).fg.tree, a ∈ Y.fgPayload)
    (_ : ∃ Y ∈ (Q.trace.state z k).fg.tree, c ∈ Y.fgPayload)
    (_ : a.val ∈ H Q.deadline), ¬ FG.slashable a c := by
  intro H law labels proposer dg ini ownOrigin hrun y z i k hy hz hib hkb a c ha hc hav
  apply Generic.held_atts_safe_at_with hrun
    (Generic.projected_inputs_of_replay
      (FGExecution.dynasty { Q.params.toParams.fg with
        registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy })
      (fun v _ j r => projectedFG_upTo_replay S
        (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.deadline v j r))
    (hrun.time_nonneg i) (fun q hq => hrun.time_mono hq.le) hy
    (hrun.time_nonneg k) (fun q hq => hrun.time_mono hq.le) hz hib hkb a c ha hc hav

end Consensus.Goldilocks.Dynasty.FinalProgress
end
