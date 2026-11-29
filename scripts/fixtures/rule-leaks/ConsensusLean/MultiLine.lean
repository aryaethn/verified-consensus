module
public import
  ConsensusLean.Contract.Proposal.Specific

theorem multiline : Example.AC.acProposal 0 = 1 := by
  simp only [
    -- This is a comment, not a second rewrite: Example.Node.acProposal,
    Example.AC.acProposal,
    Nat.zero_add]
