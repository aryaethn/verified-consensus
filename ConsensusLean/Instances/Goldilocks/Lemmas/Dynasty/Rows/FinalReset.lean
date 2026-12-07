module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalFrameBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalPlateauHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedFinalTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.VoteLatency
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution
public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- Native reset composition discharges execution and plateau height. Service,
timed report production and the later actual step remain independent inputs. -/
theorem final_reset_within_of_suppliers (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let E := FGExecution.dynasty { P.fg with
      registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }
    let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget
    let T := Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ)
    let lo := Q.start + 4 * P.Δ
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    ∀ ΔF hold, Generic.Service Q.trace H Q.gst ΔF Q.deadline hold →
    (∀ af bf m top J s₀ u z k B, lo ≤ af → bf < T →
      Generic.FrameWindow Q.trace H af bf m top J → af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u →
      P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z k B →
      ∃ y i R, y ∈ H (max (Healing.cutZ P Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace y i R ∧
        Q.trace.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ∧
        ((Q.trace.state z (k + 1)).fg.σ B.root).h ≤ ((Q.trace.state y i).fg.σ R.root).h) →
    (∀ af bf m top J s₀ u x z p kB kX B X,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X →
      ∃ s s' Y, E.step s Y = some s' ∧
        (E.view s').h = ((Q.trace.state p (kX + 1)).fg.σ X.root).h ∧
        facts.LiveBudget (E.index s) (Q.trace.time kX) ∧
        ((Q.trace.state z (kB + 1)).fg.σ B.root).h ≤ (E.view s).h ∧
        (((Q.trace.state z (kB + 1)).fg.σ B.root).h = (E.view s).h →
          (∀ v ∈ H (Q.trace.time kX), v ∈ (E.view s).prog ∨
            ∃ a ∈ (E.block Y).atts, a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th) ∧
          (E.view s).ThSlot ≤ u ∧ (E.block Y).slot = x)) →
    ∃ a, Healing.Growing.IsReset Q.trace H Q.gst a ∧ a ≤ T := by
  intro H P E facts T lo proposer ΔF hold svc
    hreport hstep
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  let law := OnBlockLaw.dynasty (P := Q.params.toParams)
    (policyRegistry (policy (Fintype.card V)))
    (AsChainShape.encodeAC (sp := Q.params))
  let dg := Goldilocks.Simulation.dgOf (n := Fintype.card V) Q.run.2.hash S.genesisRoot
  let labels := Simulation.nativeEventLabels S policy Q.run.2 Q.hn Q.trace proposer dg
  let ini := (Simulation.nativeACTrace S policy Q.run.2 Q.hn).init
  let ownOrigin := Q.trace.OwnBlockAt
  have hTq : T ≤ Q.query := by
    simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q)
  have hqb : Q.query ≤ Q.deadline := by
    have := Q.latency_bounded
    have hΔ := P.hΔ
    have hn : (0 : Time) ≤
        ((goldilocksContract A (contract_coefficients S A)).params.latency .final Q.index : Nat) :=
      Nat.cast_nonneg _
    change Q.query + _ * P.Δ ≤ Q.deadline at this
    nlinarith
  have hTb : T ≤ Q.deadline := hTq.trans hqb
  have hTb0 : Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
      4 * (0 + (A.signGap : Time) * P.Δ) ≤ Q.deadline := by
    simpa only [zero_add] using hTb
  have crossing := selectedCrossingFacts S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn H facts
    (by funext y i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
  have reset := Generic.selectedTimedReset (P := P) hrun facts crossing E
    Q.gst Q.start Q.deadline 0 ((A.signGap : Time) * P.Δ)
    (Q.index : Nat) (healthyDrainLen S Q.index) (2 * S.k)
    (by change 0 ≤ max Q.gst 0 + 19 * Q.run.1.ΔAC + 1
        linarith [le_max_right Q.gst 0, Q.run.1.ΔAC_pos])
    (by decide) (by exact mul_nonneg (Nat.cast_nonneg _) P.hΔ.le)
    Q.index.1.pos (by change 1 ≤ S.δt; have := A.six_le_δt; omega)
    (by rw [Obligations.healthyDrainLen_val]; omega)
    (by simpa only [zero_add] using hTb)
    (by intro horizon hh
        have heq := congrArg (fun tr => tr.observationHorizon)
          (projectedTrace_projAC S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn)
        have hhor : Q.trace.observationHorizon = some Q.run.2.horizon := by
          simpa only [RunTrace.projAC, Simulation.nativeACTrace_observationHorizon_eq] using heq
        rw [hhor] at hh
        have he := Option.some.inj (Option.mem_def.mp hh)
        exact he ▸ Q.deadline_bounded)
    (by intro s; rw [Q.params.slotTime_eq]; ring)
    (by have ht := Obligations.signGap_δt A
        have hg : (A.signGap : Time) ≤ 4 * ((A.signGap + 3) / 4 : Nat) := by
          exact_mod_cast (show A.signGap ≤ 4 * ((A.signGap + 3) / 4) by omega)
        have ht' : 3 + (((A.signGap + 3) / 4 : Nat) : Time) ≤ S.δt := by exact_mod_cast ht
        change 6 * P.Δ + 0 + (A.signGap : Time) * P.Δ ≤ 4 * P.Δ * (S.δt : Time)
        nlinarith [P.hΔ])
    (fun _ _ _ _ hs => final_signed_wellFormed Q hs)
    (fun _ _ _ hy hs hh => final_signed_boundary Q (by omega) hy hs hh)
    (fun _ _ _ _ hy hc => final_attest_entry_height Q hy hc)
    (Simulation.projectedTrace_voteLatency_zero S _ Q.run.2 Q.hn H)
    (Simulation.projectedTrace_honest_blocks_coherent S _ Q.run.2 Q.hn Q.valid Q.noCollision)
    (fun y i hy hlo hit => final_native_bounds Q law labels proposer dg ini ownOrigin
      hrun ΔF hold svc y i hy hlo (hit.le.trans hTb0))
    (fun _ _ hy _ hit hh => final_frontier_boundary Q (by omega) hy (hit.trans_le hTb0) hh)
    (fun x z i k hx hz hlo _ hik hkt => final_native_frame_lag Q
      law labels proposer dg ini ownOrigin hrun ΔF hold svc x z i k hx hz hlo hik
        (hkt.le.trans hTb0))
    (fun y i _ _ _ => final_cache_entry Q y i)
    (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget Q hy hc)
    (fun y z i k hy hz _ hit _ hkt a c ha hc hav => final_held_rows_safe Q
      law labels proposer dg ini ownOrigin hrun y z i k hy hz (hit.le.trans hTb0)
        (hkt.le.trans hTb0) a c ha hc hav)
    (by intro s₀ N hs hN
        exact final_reset_proposal_gap Q hs (by simpa only [add_zero, zero_add] using hN))
    (by intro af bf m top J u z k B _ _ win hlo hhi hp
        apply final_honest_proposal_window_height Q win hp hlo
        have hslot : P.slotTime u ≤ P.slotTime (u + 1) := by
          rw [Q.params.slotTime_eq, Q.params.slotTime_eq]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ u)
            (mul_nonneg (by norm_num) P.hΔ.le)
        have hg : (0 : Time) ≤ (A.signGap : Time) * P.Δ :=
          mul_nonneg (Nat.cast_nonneg _) P.hΔ.le
        simpa only [zero_add, add_zero] using
          (show P.slotTime u ≤ bf by linarith [P.hΔ]))
    (by simpa only [T, lo, add_zero, zero_add] using hreport)
    (by simpa only [T, lo, add_zero, zero_add] using hstep)
  simp only [zero_add] at reset
  obtain ⟨a, ha, hat⟩ := reset
  exact ⟨a, ha, hat⟩

/-- The reset before the query, from `final_reset_within_of_suppliers` and `T ≤ Q.query`. -/
theorem final_reset_of_suppliers (Q : FinalQueryAt S A V cfg M) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let P := Q.params.toParams
    let E := FGExecution.dynasty { P.fg with
      registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }
    let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget
    let T := Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ)
    let lo := Q.start + 4 * P.Δ
    let proposer := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
    ∀ ΔF hold, Generic.Service Q.trace H Q.gst ΔF Q.deadline hold →
    (∀ af bf m top J s₀ u z k B, lo ≤ af → bf < T →
      Generic.FrameWindow Q.trace H af bf m top J → af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u →
      P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z k B →
      ∃ y i R, y ∈ H (max (Healing.cutZ P Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace y i R ∧
        Q.trace.time i ≤ P.slotTime (u + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ∧
        ((Q.trace.state z (k + 1)).fg.σ B.root).h ≤ ((Q.trace.state y i).fg.σ R.root).h) →
    (∀ af bf m top J s₀ u x z p kB kX B X,
      lo ≤ af → bf < T → Generic.FrameWindow Q.trace H af bf m top J →
      af ≤ P.slotTime s₀ → s₀ + 2 * S.k ≤ u → u + P.δt ≤ x →
      P.slotTime (x + 1) + 2 * P.Δ + (A.signGap : Time) * P.Δ ≤ bf →
      Generic.HonestProposal Q.trace H proposer u z kB B →
      Generic.HonestProposal Q.trace H proposer x p kX X →
      ∃ s s' Y, E.step s Y = some s' ∧
        (E.view s').h = ((Q.trace.state p (kX + 1)).fg.σ X.root).h ∧
        facts.LiveBudget (E.index s) (Q.trace.time kX) ∧
        ((Q.trace.state z (kB + 1)).fg.σ B.root).h ≤ (E.view s).h ∧
        (((Q.trace.state z (kB + 1)).fg.σ B.root).h = (E.view s).h →
          (∀ v ∈ H (Q.trace.time kX), v ∈ (E.view s).prog ∨
            ∃ a ∈ (E.block Y).atts, a.val = v ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th) ∧
          (E.view s).ThSlot ≤ u ∧ (E.block Y).slot = x)) →
    ∃ a, Healing.Growing.IsReset Q.trace H Q.gst a ∧ a ≤ Q.query := by
  intro H P E facts T lo proposer ΔF hold svc hreport hstep
  obtain ⟨a, ha, hat⟩ := final_reset_within_of_suppliers Q ΔF hold svc hreport hstep
  exact ⟨a, ha, hat.trans (by
    simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q))⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
