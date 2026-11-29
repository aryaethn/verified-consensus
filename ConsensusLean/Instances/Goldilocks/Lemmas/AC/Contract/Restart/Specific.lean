module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart.Stable

public section

/-! # Bulk stamping at restart -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

open Classical in
/-- Restart stamps held non-genesis roots at the restart time. -/
theorem acRestart_blockStamp_eq (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) (q : Nat) : (acRestart sp self A Φ t).1.blockStamp q =
      if q = sp.genesisRoot then ⊥ else if InTree Φ q then ETime.of t else ⊤ := by
  rfl

end Consensus.Goldilocks.AC

end
