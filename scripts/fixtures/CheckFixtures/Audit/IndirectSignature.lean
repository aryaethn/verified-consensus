module

public import CheckFixtures.SorryPlace.Lemmas.A

public section

namespace CheckFixtures.Audit.IndirectSignature

-- The type contains no placeholder itself; it mentions an unfinished lemma instead.
theorem t : SorryPlace.Lemmas.A.t = SorryPlace.Lemmas.A.t := rfl

end CheckFixtures.Audit.IndirectSignature
