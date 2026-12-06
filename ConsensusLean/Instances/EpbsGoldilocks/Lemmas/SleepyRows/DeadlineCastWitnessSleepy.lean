module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal

/-! # The cast witness of a Sleepy deadline cast

The Sleepy supplier of `DeadlineCastWitness` (`deadlineCastWitness_sleepy`): `castWitness_of_ready`
with the proposal in the cast frame (`DeadlineCastMem`) and the FULL ancestors of the proposal
ready in every input keeping the cut's payload receipts (`deadline_full_line_ready_sleepy`, the
Sleepy analogue of `cast_fullLine_ready_of_floor_at`: the proposal's line is stored by the caster
before the deadline, and accepting its ancestry supplied the samples, as
`cast_full_line_ready_svc` for an earlier slot). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **FULL ancestors of the proposal are ready at a Sleepy deadline cast**, in every input that
keeps the cut's envelopes and payload observations. -/
theorem deadline_full_line_ready_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hsl : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hc : ∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩)
    (hMem : B ∈ q.frame.tree) :
    let L := (Reads.atCut r y j).node.ac
    ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ L.observations, x ∈ A.observations) →
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  sorry

/-- **The Sleepy supplier of `DeadlineCastWitness`**, from the membership family. -/
theorem deadlineCastWitness_sleepy (mem : SleepyDeadlineFamily ep V DeadlineCastMem) :
    SleepyDeadlineFamily ep V DeadlineCastWitness := by
  refine sleepyDeadlineFamily_iff.mpr fun r hrun hsvc hfr i B hB hready hhold => ?_
  have hm := deadlineCastMem_iff.mp (sleepyDeadlineFamily_iff.mp mem r hrun hsvc hfr hB hready
    hhold)
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hB]
    exact hhold
  refine deadlineCastWitness_iff.mpr fun y j q h hq hh hsl ht hy hc => ?_
  have hMem := hm y j q h hq hh hsl ht hy hc
  exact castWitness_of_ready hrun.1.1 hHP hq hh hsl ht hy hMem
    (deadline_full_line_ready_sleepy hrun hsvc hfr hB hready hhold hq hh hsl ht hy hc hMem)

end Consensus.EpbsGoldilocks

end
