module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedFinalTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetNative
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Reset minimality and the final cover's drain budget -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
open Goldilocks.Obligations

variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- Minimality transfers the native reset producer's construction envelope
to the reset consumed by the cover. -/
theorem final_reset_envelope (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a) :
    a ≤ Q.start + (healthyResetCoeff S Q.index.1 : Time) * Q.params.Δ +
      4 * (A.signGap : Time) * Q.params.Δ := by
  obtain ⟨a', ha', hbound⟩ := final_reset_native_within Q
  obtain ⟨y, k, att, hy, hs, hh, ht⟩ := ha'.1
  have haa' : a ≤ a' := ht ▸ ha.2 y k att hy hs hh
  exact haa'.trans (hbound.trans (by simpa only [mul_assoc] using final_reset_budget Q))

/-- Contract admission pays for draining every actual final-query reset. -/
theorem final_drain_le_of_reset (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a) :
    ∀ D, Q.params.deepDepth = some D → Healing.drainTime Q.params a + 4 * Q.params.Δ ≤
      Healing.cutZ Q.params.toParams Q.gst + 4 * D * Q.params.Δ := by
  obtain ⟨_, k, _, _, _, _, ht⟩ := ha.1
  have ha0 : 0 ≤ a := ht ▸ Simulation.projectedTrace_time_nonneg S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid k
  exact Generic.selected_drain_le_of_admitted_reset A rfl A.six_le_δt Q.index.2
    Q.run.1.ΔAC_pos ha0 (final_reset_envelope Q ha)

/-- Admission keeps the drain and its final slot inside deep quarantine.
This bounds the seed interval, not the whole final-query horizon. -/
theorem final_quarantine_through_drain (Q : HealthyQueryAt S A V cfg M cap) {a t : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (ht : t ≤ Healing.drainTime Q.params a + 4 * Q.params.Δ) :
    Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst t :=
  fun D hD => ht.trans (final_drain_le_of_reset Q ha D hD)

end Consensus.Goldilocks.Dynasty.FinalProgress
end
