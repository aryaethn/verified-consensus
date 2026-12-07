module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- The signing deadline after a warm proposal leaves enough delivery time
before a proposal separated by the timeout, including the release hold. -/
theorem final_row_delivery_slack (Q : FinalQueryAt S A V cfg M)
    {u x : Nat} {t : Time} (hux : u + S.δt ≤ x)
    (ht : t ≤ Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) :
    t + (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) ≤
      Q.params.toParams.slotTime x := by
  have hfg := Q.healthy.2.2.1
  change Q.run.1.ΔFG ≤ (A.fgDelay : Time) * Q.run.1.ΔAC at hfg
  have hdel := Obligations.release_final_delivery (f := A.fgSlots)
    (R := A.releaseGap) (G := A.signGap) Q.run.1.ΔAC_pos
    (by simpa only [A.fgDelay_val] using hfg)
  have htime : 4 * (A.finalSlots : Time) ≤ 4 * (S.δt : Time) := by
    exact_mod_cast (show 4 * A.finalSlots ≤ 4 * S.δt by
      have h := A.timeout_releaseFinalSlots
      rw [← A.finalSlots_eq] at h
      omega)
  have hslots : (u : Time) + S.δt ≤ x := by exact_mod_cast hux
  change t ≤ 4 * Q.run.1.ΔAC * ((u + 1 : Nat) : Time) +
    2 * Q.run.1.ΔAC + (A.signGap : Time) * Q.run.1.ΔAC at ht
  change t + _ ≤ 4 * Q.run.1.ΔAC * (x : Time)
  rw [← A.finalSlots_eq] at hdel
  push_cast at ht
  nlinarith [Q.run.1.ΔAC_pos]

end Consensus.Goldilocks.Dynasty.FinalProgress

end
