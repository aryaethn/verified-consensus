module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks

public section

/-! # Selected execution source calls

Actual AC frames and the preceding report call of a successful attestation.
These call correspondences do not assume source coverage or healing conclusions.
-/

namespace Consensus.Goldilocks.Generic

/-- Bounded call correspondences for honest selected executions. -/
structure SelectedSourceCalls {sp : AC.ACParams} (tr : GoldilocksTrace sp)
    (H : Time → Set (Fin sp.n)) (horizon : Time) : Prop where
  frame : ∀ y i ell, y ∈ H (tr.time i) → tr.time i ≤ horizon →
    tr.CallAt y i (.ac ell) → ell.frame = Node.frame (tr.state y i)
  source : ∀ y k C att, y ∈ H (tr.time k) → tr.time k ≤ horizon →
    tr.CallAt y k (.fg (.attest C (some att))) →
    ∃ i, k = i + 1 ∧ ReportAt tr y i C ∧ tr.time i = tr.time k ∧
      (tr.state y k).fg = (tr.state y i).fg

end Consensus.Goldilocks.Generic

end
