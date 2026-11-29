module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Restart

public section

/-! # The restart write footprint and emissions -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- Restart resets vote history, re-stamps the blocks and records the restart time. -/
theorem acRestart_state (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acRestart sp self A Φ t).1 = { A with
      pool := fun _ => [], voteStamp := fun _ => ⊤, saved := fun _ => none,
      votedSlot := -1, restartTime := (t : WithBot Time),
      blockStamp := (acRestart sp self A Φ t).1.blockStamp } := by
  rfl

/-- The restart does not send a vote. -/
theorem acRestart_emissions_eq (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acRestart sp self A Φ t).2 = [] := by
  rfl

end Consensus.Goldilocks.AC

end
