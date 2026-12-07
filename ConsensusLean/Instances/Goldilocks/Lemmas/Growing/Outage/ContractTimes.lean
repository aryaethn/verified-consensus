module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The Goldilocks contract's outage times in node units

`goldilocksContract_outage_times`: the outage times of the Goldilocks contract
(`OutageTimes`, lag `4k + 6`, budget `4k − 5`, in `ΔAC`) in the node parameters' units, with the
budget written without Nat subtraction. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams)
open AsChainShape (Setup)

/-- **The contract's outage times in node units**: for node parameters with `Δ = ΔAC` and the
setup's `k`, the lag is `(4k + 6)Δ` and the budget `(4k − 5)Δ`. -/
theorem goldilocksContract_outage_times {S : Setup} {A : ContractAssumptions S}
    {Cc : ContractCoefficients} {sp : ACParams} {ΔAC T b₀ b₁ : Time}
    (hΔ : sp.Δ = ΔAC) (hk : sp.k = S.k)
    (h : OutageTimes (goldilocksContract A Cc).params ΔAC T b₀ b₁) :
    0 ≤ T ∧ T + (4 * sp.k + 6) * sp.Δ ≤ b₀ ∧ b₀ ≤ b₁ ∧
      b₁ ≤ b₀ + (4 * (sp.k : Time) - 5) * sp.Δ := by
  obtain ⟨hT, hlag, hb, hbud⟩ := h
  subst hΔ
  have hk2 : (2 : Int) ≤ S.k := by exact_mod_cast S.two_le_k
  have hbcast : ((4 * S.k - 5 : Nat) : Int) = 4 * (S.k : Int) - 5 := by omega
  change T + ((4 * S.k + 6 : Nat) : Int) * sp.Δ ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * S.k - 5 : Nat) : Int) * sp.Δ at hbud
  rw [hbcast] at hbud
  push_cast at hlag
  rw [hk]
  exact ⟨hT, hlag, hb, hbud⟩

end Consensus.Goldilocks.Compose.Growing
end
