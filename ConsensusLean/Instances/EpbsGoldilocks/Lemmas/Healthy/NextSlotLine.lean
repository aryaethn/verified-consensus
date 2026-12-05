module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier

/-! # Honest next-slot ballots are on the candidate's line (V2 consumer form)

G4(b) conjunct 1 at slot `s + 1`: under the Healthy batch premise for the candidate
`⟨b, PENDING⟩`, the FG drain to `ts(s) + 6Δ` and an honest proposal of `b`, every slot-`(s+1)`
HEAD ballot emitted by a seat honest at the horizon names a node comparable with `⟨b, PENDING⟩`
in the honest refined tree.

The FG side of the proof is the voter's walk domain at the cast: (H1) `LineAboveReset` and (H2)
`HighEntriesBelow` for `W = b` at the voter's store (`AC.highEntriesBelow_of_slots`, with the
comparability of high left entries from the honest targets on `b`'s line), then
`AC.tryHead_target_extends_of_reset`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Honest slot-`(s+1)` ballots are comparable with the candidate** (V2, consumer form). -/
theorem nextSlotBallot_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)} {s den : Nat}
    {full : Option (Beacon (Fintype.card V))} (hs : b.slot = s)
    (hB : HealthyBatch ep r s den ⟨b.root, .pending⟩ full)
    (hD : FGDrained ep r s (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) {i : Nat} (hP : Proposed ep r i b)
    (hPh : r.2.point.HonestAt (r.2.key b.proposer) (4 * r.1.ΔAC * s + r.1.ΔAC))
    (hb : b ∈ HonestBlocks r) (hH : 4 * r.1.ΔAC * (s + 1) + 2 * r.1.ΔAC ≤ r.2.horizon) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.slot = s + 1 → NodesComparable r ⟨b.root, .pending⟩ a.target := by
  sorry

end Consensus.EpbsGoldilocks

end
