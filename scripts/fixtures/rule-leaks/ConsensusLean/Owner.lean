import ConsensusLean.Contract.Proposal.Specific

theorem owner : Example.AC.acProposal 0 = 1 := by
  delta Example.AC.acProposal
  rfl
