module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset

public section

/-! # Suppliers of the HEAD-target inputs

The run-level named inputs of `honest_heads_target_proposal` from their owners' lemmas: an early
cast targets a block of its own slot (`EarlyCastSlot`, from the AC-level `tryHead_early_slot` on
the cast's actual walk input), and a target on a block of the HEAD's own slot is PENDING
(`CurrentSlotPending`, C-rows' `emitted_target_pending`). Both hold on every valid run. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An early cast targets a block of its slot**, on every valid run: the emitted HEAD's target
names a block of the cast frame (`tryHead_target_root`, the frame holding its root), and before
the deadline that block is of the current slot (`tryHead_early_slot`, the frame root-injective). -/
theorem earlyCastSlot_of_valid (hv : (epbsSystem ep V).Valid r) : EarlyCastSlot r := by
  refine earlyCastSlot_iff.mpr fun v j q h hq hqh hlt => ?_
  obtain ⟨A, -, -, -, -, hroot, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqh
  obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self (cast_frame_F_mem r hv hq hqh)
    e he h hm
  exact ⟨B, hB, hBr, tryHead_early_slot A q.frame q.time self hroot hlt he hm hB hBr⟩

/-- **A target on a block of the HEAD's own slot is PENDING**, on every valid run (C-rows'
`emitted_target_pending`). -/
theorem currentSlotPending_of_valid (hv : (epbsSystem ep V).Valid r) : CurrentSlotPending r :=
  currentSlotPending_iff.mpr fun _ _ hE _ hT hTr hs => emitted_target_pending hv hE hT hTr hs

/-- **Honest HEADs of an honest proposal's slot target it**, on a valid run, from the deadline
input alone. -/
theorem honest_heads_target_proposal_of_deadline (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    (hdl : DeadlineCastsTarget r Q) : HeadsTargetProposal r Q :=
  honest_heads_target_proposal hv hQ hpos (earlyCastSlot_of_valid hv)
    (currentSlotPending_of_valid hv) hdl

/-- **Deadline casts target the proposal** from the subset-form deadline replay inputs. -/
theorem deadlineCastsTarget_of_inputs (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hin : DeadlineCastInputsSubset r i Q) : DeadlineCastsTarget r Q :=
  deadlineCastsTarget_iff.mpr fun _ _ _ _ hq hh hs hy ht => by
    obtain ⟨e, he, het⟩ := cast_event r hv hq hh
    have hz : e.time ≤ r.2.horizon := (hv.in_horizon _ (List.mem_of_getElem? he)).2
    exact (deadline_cast_target_of_subset hv hQ hin hq hh hs ht
      fun hf => hy (r.2.point.faultyAt_mono (het ▸ hz) hf)).1

/-- **Honest HEADs of an honest proposal's slot target it**, on a valid run, from the
subset-form deadline replay inputs. -/
theorem honest_heads_target_proposal_of_inputs (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    (hin : DeadlineCastInputsSubset r i Q) : HeadsTargetProposal r Q :=
  honest_heads_target_proposal_of_deadline hv hQ hpos (deadlineCastsTarget_of_inputs hv hQ hin)

end Consensus.EpbsGoldilocks

end
