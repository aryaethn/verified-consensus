module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection

public section

/-! # Selected engine-event provenance for held-row timing

These laws constrain the origins of actual calls, not outage or healing
conclusions. The signing witness keeps one group start for all prefix facts.
-/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload Vote)

/-- Primitive event provenance shared by selected healing and outage kernels. -/
structure SelectedEventLaws {sp : ACParams} (tr : GoldilocksTrace sp)
    (H : Time → Set (Fin sp.n))
    (labels : RunTrace.EventLabels (goldilocksNode sp)) : Prop where
  signing : ∀ y d a, y ∈ H (tr.time d) → tr.SignAt y d a →
    ∃ j x due,
      tr.InGroupWith labels y j d (tr.time d) (.tick x due) ∧
      (∀ q, j ≤ q → q ≤ d → ∀ ℓ, tr.projAC.CallAt y q ℓ →
        ∀ m, ℓ.call ≠ .message m) ∧
      ∀ q < j, ∀ ℓ, tr.projAC.CallAt y q ℓ → tr.time q = tr.time d →
        ℓ.call = .restart
  accepted : ∀ y j t tag (off : Nat) (W : (goldilocksNode sp).Blk),
    y ∈ H t → tr.GroupAtWith labels y j t tag →
    (labels y j t tag)[off]? = some (.fg (.block W true)) →
    tag.phase = 2 ∨ t = sp.ts (sp.slot t)
  restart : ∀ y j t tag (off : Nat) (ℓ : ACLabel (goldilocksNode sp)),
    y ∈ H t → tr.GroupAtWith labels y j t tag →
    (labels y j t tag)[off]? = some (.ac ℓ) → ℓ.call = .restart →
    tag = .restart

end Consensus.Goldilocks.Compose

end
