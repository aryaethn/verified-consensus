module
public import ConsensusLean.Spec.Problem.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Obligations/NonfinalSuppliers.lean`
-/

public section

/-! # Readiness under shorter catch-up durations -/

namespace Consensus.ProtocolBlocks

variable (V : Type) [Fintype V]

/-- Shortening the readiness duration preserves a strict half-ready population. -/
theorem half_ready_of_duration (p : EnvPoint V) {c d t : Time} (hd : c ≤ d)
    (hh : p.ReadyAbove (1 / 2) d t) : p.ReadyAbove (1 / 2) c t := by
  classical
  have hsub : p.readyAt d t ⊆ p.readyAt c t := by
    intro v hv
    obtain ⟨hhon, hr⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hhon, hr.1, ?_⟩
    intro u hu hut
    exact hr.2 u ((max_le_max_left 0 (by linarith)).trans hu) hut
  have hc := Finset.card_le_card hsub
  unfold EnvPoint.ReadyAbove at hh ⊢
  have hc' : ((p.readyAt d t).card : ℚ) ≤ (p.readyAt c t).card := by exact_mod_cast hc
  linarith

end Consensus.ProtocolBlocks

end
