module
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Frames
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Interface
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineSteps

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

/-- Both self-builds and external offers produce consensus-valid headers. -/
theorem reqPayload_epbsAC (sp : Goldilocks.AC.ACParams) : (epbsAC sp).ReqPayload := by
  classical
  intro _ _ _ A Φ _ _ s _ d p h B hs hp
  have hslot : sp.slot (sp.toParams.slotTime s) = s := Simulation.slotOf_slotTime _ s
  change (AC.proposal sp (eraseState A) (eraseFrame Φ) (sp.toParams.slotTime s)).2 = _ at h
  unfold AC.proposal at h
  split at h
  · contradiction
  dsimp only at h
  rw [hslot] at h
  cases h
  change B.slot = B.acPayload.bid.slot ∧ B.acPayload.paymentEvidence = []
  rw [hs, hp]
  refine ⟨?_, rfl⟩
  dsimp only
  split
  · rfl
  · generalize he : ((eraseState A).offers.filter fun b =>
      b.slot = s ∧ b.builder ≠ (eraseState A).proposerKey).head? = o
    cases o with
    | none => rfl
    | some b => exact ((List.mem_filter.mp (List.mem_of_head? he)).2 |> of_decide_eq_true).1.symm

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
