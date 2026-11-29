module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields

public section

/-! # Stable laws of the AC tick handler -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- A tick preserves the installed permission. -/
theorem acOnTick_mayVote_eq (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acOnTick sp self A Φ t).1.mayVote = A.mayVote :=
  step_mayVote self A Φ t .tick

/-- Any vote emitted at a tick passes the input permission gate. -/
theorem acOnTick_emission_permitted (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : ∀ e ∈ (acOnTick sp self A Φ t).2, A.mayVote e.msg.slot = true :=
  emits_mayVote self A Φ t .tick

end Consensus.Goldilocks.AC

end
