import ConsensusLean.Actions

theorem specific : Example.AC.acProposal 1 = 2 := by
  simp [Example.AC.acProposal]

theorem Example.AC.proposal_state (x : Nat) : x = x := rfl
