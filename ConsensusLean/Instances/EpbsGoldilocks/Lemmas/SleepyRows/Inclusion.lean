module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy

/-! # Sleepy inclusion with the proposer honest through its hold

`SleepyLayer1.ProposalCoverage` asks for inclusion from a proposer that is only ready at
its slot start. The rows need less: their proposer stays honest one delay longer
(`heldProposalCoverage`). The inputs proved by other lanes are collected in
`SleepyRowInputs`: the two fields of the Sleepy invariant, the anchored frames and the
sleepy service. -/

public section

namespace Consensus.EpbsGoldilocks

variable (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V]

/-- What the sleepy rows take from other lanes, each field verbatim: the `frames`,
`EventSafety` and `Extension` fields of `SleepyLayer1` and `RegimeService.sleepy`. -/
structure SleepyRowInputs : Prop where
  frames : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → AnchoredFrames r
  service : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r → (∃ avail, Admissible ep r avail) →
    (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r →
    ACServiceBefore r r.2.horizon
  EventSafety : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
    EventWithin r i x → EventWithin r i y → CompatibleNodes r x y
  Extension : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
    RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j)

variable {ep V}

theorem SleepyRowInputs.of_layer1 (h : SleepyLayer1 ep V) (s : RegimeService ep V) :
    SleepyRowInputs ep V :=
  ⟨h.frames, s.sleepy, h.EventSafety, h.Extension⟩

/-- **Sleepy inclusion under hold**: `ProposalCoverage` for a proposer also honest one
delay after its slot start. -/
theorem heldProposalCoverage (h : SleepyRowInputs ep V) (r : (epbsSystem ep V).Run)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hu : evtTime r i + 6 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y u) := by
  sorry

end Consensus.EpbsGoldilocks

end
