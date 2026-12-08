module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotFullCoverProof
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry

/-! # Sleepy layer 1 from its remaining fields

`SleepyLayer1`'s event safety and directional read extension are the Sleepy invariant
(`sleepyInvariant_of_sleepy`); the fields left as inputs are the anchored frames, output and
source provenance and proposal coverage (`SleepyLayer1Rest`). -/

public section

namespace Consensus.EpbsGoldilocks

variable (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V]

/-- **`SleepyLayer1` without event safety and read extension.** -/
structure SleepyLayer1Rest : Prop where
  frames : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → AnchoredFrames r
  OutputProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i, HonestCut r y i →
    let c := confirmedReadAtCut r y i
    let L := Reads.atCut r y i
    (∃ B ∈ L.node.fg.tree, B.root = c.root) ∧
      (Anchored r i c ∨ RunExtends r c ⟨L.node.fg.F.root,.pending⟩)
  SourceProvenance : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ y i p Φ B,
    r.2.point.HonestAt y (evtTime r i) → ReportEntry r y i p Φ B →
    ∃ R ∈ Φ.tree, eraseBlock R = B ∧ (R.root = ep.genesisRoot ∨ Φ.Anc R Φ.F ∨
      ∃ j q x, Earlier j q i p ∧ r.2.point.HonestAt y (evtTime r j) ∧ ConfirmedEvent r y j q x ∧
        RunExtends r ⟨R.root,.pending⟩ x)
  ProposalCoverage : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i B, Proposed ep r i B →
    let t := evtTime r i
    ReadyRead ep r (r.2.key B.proposer) t → r.2.point.HonestAt (r.2.key B.proposer) (t + r.1.ΔAC) →
    ∀ y u, t + 6*r.1.ΔAC ≤ u →
    ReadyRead ep r y u → RunExtends r ⟨B.root,.pending⟩ (confirmedRead r y u)

variable {ep V}

/-- **`SleepyLayer1` from its remaining fields**: event safety is `sleepy_eventSafety` and read
extension is the Sleepy invariant's (`sleepyInvariant_of_sleepy`). -/
theorem sleepyLayer1_of_rest (h : SleepyLayer1Rest ep V) : SleepyLayer1 ep V where
  frames := h.frames
  EventSafety := fun _ hrun hsvc hfr => sleepy_eventSafety hrun hsvc hfr
  OutputProvenance := h.OutputProvenance
  Extension := fun _ hrun hsvc hfr => (sleepyInvariant_of_sleepy hrun hsvc hfr).extension
  SourceProvenance := h.SourceProvenance
  ProposalCoverage := h.ProposalCoverage

end Consensus.EpbsGoldilocks

end
