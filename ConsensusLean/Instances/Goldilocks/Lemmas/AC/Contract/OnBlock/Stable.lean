module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields

public section

/-! # Stable laws of the AC block handler -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- Receiving a block preserves the installed permission. -/
theorem acOnBlock_mayVote_eq (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) (B : Blk sp.n FGP) : (acOnBlock sp self A Φ t B).1.mayVote = A.mayVote :=
  step_mayVote self A Φ t (.block B)

/-- Any vote emitted on block receipt passes the input permission gate. -/
theorem acOnBlock_emission_permitted (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) (B : Blk sp.n FGP) :
    ∀ e ∈ (acOnBlock sp self A Φ t B).2, A.mayVote e.msg.slot = true :=
  emits_mayVote self A Φ t (.block B)

end Consensus.Goldilocks.AC

end
