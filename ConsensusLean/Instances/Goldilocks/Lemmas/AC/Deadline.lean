module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Trace

public section

/-! # The restart behind an AC delivery deadline -/

namespace Consensus.Goldilocks.ACTrace

variable {P : Params} {FGP : Type} {A : ACInterface P FGP} {tr : ACTrace A}

/-- A finite latest wake is the time of a restart through the observation cut. -/
theorem lastWake_eq_coe {y : Fin P.n} {w : Time} {c : Nat}
    (h : tr.lastWake y c = (w : WithBot Time)) : ∃ k ≤ c, tr.RestartAt y k ∧ tr.time k = w := by
  induction c with
  | zero =>
    unfold lastWake at h
    split_ifs at h with hr
    · exact ⟨0, le_rfl, hr, WithBot.coe_injective h⟩
    · simp at h
  | succ c ih =>
    unfold lastWake at h
    split_ifs at h with hr
    · exact ⟨_, le_rfl, hr, WithBot.coe_injective h⟩
    · obtain ⟨k, hk, h'⟩ := ih h
      exact ⟨k, hk.trans (Nat.le_succ c), h'⟩

end Consensus.Goldilocks.ACTrace
