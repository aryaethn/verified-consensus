module

public import CheckFixtures.Audit.PrivateType

public section

namespace CheckFixtures.Audit.GoodSignature

variable (h : PrivateType.P)
include h in
theorem t : True := by
  have _ := h
  trivial

end CheckFixtures.Audit.GoodSignature
