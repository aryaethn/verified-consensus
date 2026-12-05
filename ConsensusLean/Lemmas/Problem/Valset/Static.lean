module
public import ConsensusLean.Spec.Problem.Valset.Correctness

public section
namespace Consensus.Valset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem default_unitWeights (S : System V)
    (h : ∀ r v i, S.weights r v i = {}) : UnitWeights S := by
  refine ⟨unitSnapshot V, rfl, ?_⟩
  intro r v i
  rw [h]
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro g p hp
    have he : p = unitSnapshot V := hp
    subst p
    rfl
  · intro p q hpq
    have he : (p, q) = (unitSnapshot V, unitSnapshot V) := hpq
    cases he
    exact ⟨rfl, rfl⟩

theorem static_iff {Prog : Type} (S : System V) (X : Progress S Prog) (K : Contract Prog)
    (D : Service) (h : UnitWeights S) :
    CorrectProtocol ⟨K, D, fun _ => none, by intros; contradiction⟩ (.static S X) ↔
      Consensus.CorrectProtocol S X K := by
  change (none = none ∧ UnitWeights S ∧ Consensus.CorrectProtocol S X K) ↔ _
  simp only [true_and, h, eq_self]

theorem static_on_iff {Prog : Type} (S : System V) (X : Progress S Prog)
    (K : CapabilityContract Prog) (R : EnvPoint V → Prop) (h : UnitWeights S) :
    CorrectProtocolOn K R (.static S X) ↔
      K.advertisement V = none ∧ Consensus.CorrectProtocolOn S X K.base R := by
  simp only [CorrectProtocolOn, h, true_and]


end
end Consensus.Valset
end
