namespace Example.AC
def acProposal (n : Nat) := n + 1

theorem localProof : acProposal 0 = 1 := by
  unfold acProposal
  rfl
end Example.AC
