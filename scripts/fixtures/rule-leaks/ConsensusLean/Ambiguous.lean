import ConsensusLean.Actions
import ConsensusLean.Node

namespace Example
open AC Node
-- Deliberately ambiguous input: this fixture is scanned, not built.
theorem ambiguous : True := by
  simp [acProposal]
end Example
