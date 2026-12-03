module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs

/-! # A later regular update adopts a held proposal

A reader ready at `u ≥ t + 6Δ` ran the regular update of slot `m = slot(u − 6Δ) ≥ slot(B)`
at `t_m + 6Δ ≤ u`. Right after it, its record or its finalized root extends the PENDING node
of a proposal `B` whose proposer was ready at `t` and honest through `t + Δ`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The slot-`m` regular update adopts the proposal.** -/
theorem slot_update_adopts (h : SleepyRowInputs ep V) (r : (epbsSystem ep V).Run)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hu : evtTime r i + 6 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    ∃ k ≤ ((epbsSystem ep V).trace r).endCut u,
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r y k).node.ac.latestConfirmed ∨
        RunExtends r ⟨B.root, .pending⟩ ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := by
  sorry

end Consensus.EpbsGoldilocks

end
