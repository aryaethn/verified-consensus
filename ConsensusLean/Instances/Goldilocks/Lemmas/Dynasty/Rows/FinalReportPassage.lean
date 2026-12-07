module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeNextVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Supply.Fields

public section

/-! # The final query's warm report passage

A warm report above a slot-`u` block lies below every later honest proposal head
before the query deadline. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- At the final query, an honest report `R` above a slot-`u` block, made before
`ts r`, lies below the head of every honest slot-`r` proposal up to the cutoff
`hi ≤ Q.deadline`. The query's health supplies the native regime up to `hi`;
the frame window and the warm margins stay inputs. -/
theorem final_report_later_proposal_head (Q : HealthyQueryAt S A V cfg M cap)
    {s₀ u N r m : Nat} {hi : Time} {top : Prop} {J : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u) (hN : Q.params.ts N + Q.params.Δ ≤ hi)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    {B R : Blk Q.params} (hrep : Generic.ReportAt Q.trace y i R) (hBs : B.slot = u)
    (hBR : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R)
    (hihi : Q.trace.time i ≤ hi) (ht : Q.trace.time i < Q.params.ts r) (hrN : r ≤ N)
    {z : Fin (Fintype.card V)} {c : Nat}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time c))
    {ellp : ACLabel (goldilocksNode Q.params)}
    (hcp : Q.trace.projAC.CallAt z c ellp) (hcall : ellp.call = .proposal)
    (hti : Q.trace.time c = Q.params.ts r)
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hd : (AC.acProposal Q.params (Q.trace.projAC.state z c) ellp.frame
      (Q.trace.time c)).2 = some (d, pay)) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
      R d.head := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn H facts
    (by funext y i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, hhorizon⟩ := final_native_regime Q hdl
  obtain ⟨ell, hto⟩ := (Generic.reportAt_iff_toFGAtWith hrun hy).mp hrep
  exact Simulation.projectedTrace_toFG_later_proposal_head S policy Q.run.2 Q.hn Q.valid
    Q.noCollision hnet hb hboot hawake hf hcs hnr facts crossing win hhorizon
    (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc hdl) hm hN hwarm
    hy hto hBs hBR hihi ht hrN hz hcp hcall hti hd

end Consensus.Goldilocks.Dynasty.FinalProgress

end
