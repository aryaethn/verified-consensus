module
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Frames
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Interface

public section

namespace Consensus.EpbsGoldilocks

namespace Singleton

/-- The slot-1 child with a matching bid but nonempty evidence cannot be an AC block call. -/
theorem paidChild_not_callOK :
    let B : Blk := {G1 with root := 1, parent := some 0, slot := 1, acPayload :=
      {G1.acPayload with bid := {G1.acPayload.bid with slot := 1}, paymentEvidence := [⟨0, ∅⟩]}}
    ¬ ac1.CallOK {G1, B} ⟨{G1}, G1, {G1}⟩ 4 (.block B) ⟨{B}, B, {B}⟩ := by
  intro B h
  have he := h.2.2.1.2
  cases he

end Singleton
end Consensus.EpbsGoldilocks
