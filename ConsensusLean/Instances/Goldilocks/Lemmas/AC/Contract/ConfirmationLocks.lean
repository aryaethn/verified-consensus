module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.WriteModes.Writes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WriteMode

public section

/-! # Stock confirmation lock writes -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

private theorem updateConfirmationM_parent (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (s : Nat) :
    updateConfirmationM sp (WriteMode.parent sp) A Φ t s = updateConfirmation sp A Φ t s := rfl

theorem updateConfirmation_locks_of_none {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {s : Nat} (h : getConfirmation sp A Φ s = none) :
    (updateConfirmation sp A Φ t s).locks = A.locks := by
  rw [← updateConfirmationM_parent]
  exact updateConfirmationM_locks_of_none h

theorem updateConfirmation_locks_of_some {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {s : Nat} {C : Blk sp.n FGP} (h : getConfirmation sp A Φ s = some C) :
    (updateConfirmation sp A Φ t s).locks = addLocks sp A.locks Φ t s
      (newLocksM sp (WriteMode.parent sp) A Φ t s C
        (Function.update A.saved s (some C.root)) A.locks) := by
  rw [← updateConfirmationM_parent]
  exact updateConfirmationM_locks_of_some h

end Consensus.Goldilocks.AC

end
