module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements

public section

/-! # Realizability targets

`dynamic_premises_realizable`: the dynamic premises hold at the handoff bound, for a one-slot
epoch clock and the canonical slot verifier. The witness rows and the deposit run are proved
from the run facts they consume (`Realizable.witness_rows_of`, `Realizable.deposit_run_of`). -/

namespace Consensus.Goldilocks.Dynasty

theorem dynamic_premises_realizable : DynamicPremisesRealizable := by
  intro S A V _ _ _
  let K : DynamicContract S A :=
    { service := ⟨1, Nat.one_pos, fun idx => 1 + 3 * handoffBound S A idx⟩
      handoffInterval := handoffBound S A
      handoffInterval_pos := fun idx => by
        change 0 < 4 * (contract_latency S A .final idx.val + 1)
        omega }
  let cfg : AsChainShape.AdapterConfig V :=
    ⟨fun s => 4 * s / 1, fun x k =>
      ∃ q, Valset.Request.decode (Fintype.card V) x = some q ∧ k = some q.owner⟩
  exact ⟨cfg, K, ⟨fun _ => le_rfl, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩,
    fun _ => rfl⟩

end Consensus.Goldilocks.Dynasty

end
