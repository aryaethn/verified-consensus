module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Restart

public section

/-! # The restart write footprint and emissions -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-! ## Stock restart rule

The reset values below describe the stock restart policy, not every possible restart handler.
The separate untouched-field guarantee does not prescribe those values. -/

/-- Restart resets vote history, re-stamps the blocks and records the restart time.
The reset values are explicit because the reset field list is fixed by the restart rule. -/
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

/-! ## Untouched fields -/

/-- Restart preserves the locks, latest confirmation and installed permission. -/
theorem acRestart_keeps (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acRestart sp self A Φ t).1.locks = A.locks ∧
      (acRestart sp self A Φ t).1.latestConfirmed = A.latestConfirmed ∧
      (acRestart sp self A Φ t).1.mayVote = A.mayVote := by
  rw [acRestart_state]
  exact ⟨rfl, rfl, rfl⟩

end Consensus.Goldilocks.AC

end
