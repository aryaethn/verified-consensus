module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves

public section

/-! # Native client and held-attestation inputs for the selected final reset -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- Actual native signing only emits a well-formed attestation, even before
restricting to honest clients. -/
theorem final_signed_wellFormed (Q : FinalQueryAt S A V cfg M)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (ha : Q.trace.SignAt y k a) : a.WellFormed := by
  obtain ⟨C, hc⟩ := ha
  have hl := (Simulation.projectedTrace_cutStepWith S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn hc).1
  rw [projectedTrace_state, Simulation.project_eq] at hl
  exact native_attest_wellFormed
    (Simulation.nativeTrace_store_reachable S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn y k) hl

/-- The signing source comes from an actual report; its retained replay entry
has the source height, without assuming that arbitrary registry keys are held. -/
theorem final_attest_entry_height (Q : FinalQueryAt S A V cfg M)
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

set_option backward.isDefEq.respectTransparency false in
/-- Native held replay supplies cross-reader signature safety. Local execution
is an intermediate supplier, not an extra final-query assumption. -/
theorem final_held_rows_safe (Q : FinalQueryAt S A V cfg M) :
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
