import ConsensusLean.Node

namespace Example

open Node in
theorem scopedWrapper : acProposal 0 = 2 := by
  have h : acProposal 0 = 2 := by rfl
  rw [acProposal.eq_def]

end Example
