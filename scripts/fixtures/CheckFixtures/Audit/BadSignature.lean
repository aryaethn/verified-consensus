module

import CheckFixtures.Audit.PrivateType

public section

namespace CheckFixtures.Audit.BadSignature

-- The type is available locally, but not in an exported signature.
variable (h : PrivateType.P)
include h in
theorem t : True := by
  have _ := h
  trivial

end CheckFixtures.Audit.BadSignature
