import ConsensusLean.MultiLine

namespace Example
open AC (acProposal)
theorem concrete : acProposal 0 = 1 := by
  simp_all [acProposal]
end Example
