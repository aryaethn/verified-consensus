module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedFinalTiming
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
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- Minimality transfers the construction envelope from any reset witness to
the reset consumed by the cover. The witness is produced separately. -/
theorem final_reset_envelope_of_witness (Q : FinalQueryAt S A V cfg M) {a a' : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (ha' : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a')
    (hbound : a' ≤ Q.start +
      (16 * (healthyDrainLen S Q.index.1 : Time) +
        24 * ((Q.params.toParams.δt + (Q.index.1 : Nat) - 1 : Nat) : Time) + 52) *
          Q.params.Δ + 4 * (A.signGap : Time) * Q.params.Δ) :
    a ≤ Q.start + (healthyResetCoeff S Q.index.1 : Time) * Q.params.Δ +
      4 * (A.signGap : Time) * Q.params.Δ := by
  obtain ⟨y, k, att, hy, hs, hh, ht⟩ := ha'.1
  have haa' : a ≤ a' := ht ▸ ha.2 y k att hy hs hh
  exact haa'.trans (hbound.trans (final_reset_budget Q))

/-- Contract admission pays for draining the reset once its construction
envelope has been supplied by the reset producer. -/
theorem final_drain_le_of_reset_envelope (Q : FinalQueryAt S A V cfg M) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hbound : a ≤ Q.start + (healthyResetCoeff S Q.index.1 : Time) * Q.params.Δ +
      4 * (A.signGap : Time) * Q.params.Δ) :
    ∀ D, Q.params.deepDepth = some D → Healing.drainTime Q.params a + 4 * Q.params.Δ ≤
      Healing.cutZ Q.params.toParams Q.gst + 4 * D * Q.params.Δ := by
  obtain ⟨_, k, _, _, _, _, ht⟩ := ha.1
  have ha0 : 0 ≤ a := ht ▸ Simulation.projectedTrace_time_nonneg S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid k
  exact Generic.selected_drain_le_of_admitted_reset A rfl A.six_le_δt Q.index.2
    Q.run.1.ΔAC_pos ha0 hbound

end Consensus.Goldilocks.Dynasty.FinalProgress
end
