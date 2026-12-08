module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedRowService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedRows

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Source agreement and justified-root safety give the fields of the exact
historical row used by placement. These safety suppliers remain explicit;
neither a replacement row nor a reset-dependent compatibility fact is used. -/
theorem selected_reset_row_fields (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    let tr := projectedTrace S epochOf rho hn
    let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
    ∀ {horizon : Time} {z y : Fin (Fintype.card V)} {j m : Nat} {t : Time}
      {a : FG.Att (Fintype.card V)} {C T : Blk (S.params (pubOf E) hn)},
    z ∈ H (tr.time j) → tr.time j ≤ horizon →
    tr.CallAt z j (.fg (.attest C (some a))) →
    0 ≤ t → t ≤ horizon → (∀ q < m, tr.time q ≤ t) → y ∈ H t →
    T ∈ (tr.state y m).fg.tree → ((tr.state y m).fg.σ T.root).Th = T.root →
    a.h = ((tr.state y m).fg.σ T.root).h →
    Compatible (tr.HonestBlocksAt H) C T →
    (∀ k < j, ∀ b, tr.SignAt z k b → b.h = a.h →
      ∀ B, tr.CallAt z k (.fg (.attest B (some b))) →
        Compatible (tr.HonestBlocksAt H) B C) →
    (∀ W ∈ (tr.state z j).fg.tree, ∀ D ∈ (tr.state z j).fg.tree,
      ((tr.state z j).fg.σ W.root).hj = ((tr.state z j).fg.σ D.root).hj →
        ((tr.state z j).fg.σ W.root).J = ((tr.state z j).fg.σ D.root).J) →
    (((tr.state y m).fg.σ T.root).previousHeightJustified →
      ∀ k < j, ∀ b, tr.SignAt z k b → b.h = ((tr.state y m).fg.σ T.root).hj →
        ∀ B, tr.CallAt z k (.fg (.attest B (some b))) →
          Compatible (tr.HonestBlocksAt H) B T) →
    (((tr.state y m).fg.σ T.root).previousHeightJustified →
      ∀ k < j, ∀ b, tr.SignAt z k b → b.h = ((tr.state y m).fg.σ T.root).hj →
        ∀ B, tr.CallAt z k (.fg (.attest B (some b))) →
          ∀ l < k, ∀ c, tr.SignAt z l c → c.h = b.h →
            ∀ D, tr.CallAt z l (.fg (.attest D (some c))) →
              Compatible (tr.HonestBlocksAt H) D B) →
    a.timeout = false ∧
      (((tr.state y m).fg.σ T.root).previousHeightJustified →
        (((tr.state y m).fg.σ T.root).hj, ((tr.state y m).fg.σ T.root).J) ∈
          ((tr.state y m).fg.σ T.root).pending →
        a.fin = some (((tr.state y m).fg.σ T.root).hj,
          ((tr.state y m).fg.σ T.root).J)) := by
  intro tr H horizon z y j m t a C T hz hjb hc ht htb hm hy hT hTe hah hCT
    hsources hjust hprev hpairs
  have fields := Healing.Growing.selected_row_of_sign
    (heldStoreGeometry S epochOf rho hn horizon hv hcol)
    (projectedTrace_sourceCalls S epochOf rho hn H horizon)
    (projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol)
    (projectedTrace_localRun S epochOf rho hn hv hcol)
    hz hjb hc ht htb hm hy hT hTe hah hCT hsources hjust hprev hpairs
  exact ⟨fields.2.2.1, fun hprev _ => fields.2.2.2 hprev⟩

end Consensus.Goldilocks.Dynasty.Simulation

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- Equal-height justifications at a bounded honest signing cut agree before
reset construction. Selected certificate budgets and held-row safety discharge
the accountable-safety kernel without any healed-source premise. -/
theorem final_signing_justified_roots_eq (Q : HealthyQueryAt S A V cfg M cap)
    {z : Fin (Fintype.card V)} {j : Nat}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j))
    (hjb : Q.trace.time j ≤ Q.deadline)
    {W D : Blk Q.params} (hW : W ∈ (Q.trace.state z j).fg.tree)
    (hD : D ∈ (Q.trace.state z j).fg.tree)
    (he : ((Q.trace.state z j).fg.σ W.root).hj =
      ((Q.trace.state z j).fg.σ D.root).hj) :
    ((Q.trace.state z j).fg.σ W.root).J = ((Q.trace.state z j).fg.σ D.root).J := by
  let policy := fun n => cfg.epochOf
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  let facts := selectedQuorumFacts S cfg.epochOf Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn H facts
    (by funext y i pair q root k
        exact propext (selectedQuorumFacts_counted_iff S cfg.epochOf Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root k))
  have hhorizon : ∀ horizon ∈ Q.trace.observationHorizon, Q.trace.time j ≤ horizon := by
    intro horizon hh
    have heq := congrArg (fun tr => tr.observationHorizon)
      (projectedTrace_projAC S policy Q.run.2 Q.hn)
    have hhor : Q.trace.observationHorizon = some Q.run.2.horizon := by
      simpa only [RunTrace.projAC, Simulation.nativeACTrace_observationHorizon_eq] using heq
    rw [hhor] at hh
    exact Option.some.inj (Option.mem_def.mp hh) ▸ hjb.trans Q.deadline_bounded
  have budget : ∀ pair q root k, facts.Counted z j pair q root k →
      facts.LiveBudget pair (max (Q.trace.time j) (Q.trace.time j)) := by
    intro pair q root k hc
    exact facts.live_mono pair Q.deadline _ (final_counted_budget Q hz hc)
      (max_le hjb hjb)
  apply Healing.Growing.selected_justified_roots_eq_obs facts crossing
    (hr.time_nonneg j) (fun q hq => hr.time_mono hq.le) hz
    (hr.time_nonneg j) (fun q hq => hr.time_mono hq.le) hz
    hhorizon hhorizon budget budget ?_ hW hD he
  apply Healing.Growing.selected_held_rows_safe_with hr ?_
    (hr.time_nonneg j) (fun q hq => hr.time_mono hq.le) hz
    (hr.time_nonneg j) (fun q hq => hr.time_mono hq.le) hz
  intro v k src a _ _
  have inv := store_chain_invariant
    (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn v k)
    (((Q.trace.state v k).fg.σ src.root).Th)
  rw [projectedTrace_state, Simulation.project_eq] at inv
  rw [projectedTrace_state, Simulation.project_eq]
  exact ⟨inv.one_le_h, inv.hj_lt_h,
    fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
