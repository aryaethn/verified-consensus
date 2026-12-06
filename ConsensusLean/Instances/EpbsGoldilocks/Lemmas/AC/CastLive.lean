module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # The cast anchor from the post-unlock live locks

The recorded cast anchor is the anchor of the walk input unlocked against the cast views at the
cast's batch (`walkInput_anchor`): the finalized root's PENDING node or the target of a live lock
of the unlocked state. So it is below `y` once every such live target is (`CastLiveBelow`,
`walk_anchor_below_live`). -/

public section

namespace Consensus.EpbsGoldilocks

/-- **The cast's post-unlock live locks lie below `y`**: every lock of the live set the cast
anchor reads (the walk input unlocked against the cast views at the cast's batch, then clipped
by `live`) has its target below `y`. -/
def CastLiveBelow {sp : Goldilocks.AC.ACParams} (A : State sp.n) (q : Tally sp.n)
    (y : Node) : Prop :=
  ∀ k ∈ AC.live sp (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
    (sp.slot q.time - 1)) q.frame q.time, Extends q.frame k.target y

theorem castLiveBelow_iff {sp : Goldilocks.AC.ACParams} {A : State sp.n} {q : Tally sp.n}
    {y : Node} : CastLiveBelow A q y ↔
      ∀ k ∈ AC.live sp (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
        (sp.slot q.time - 1)) q.frame q.time, Extends q.frame k.target y := Iff.rfl

/-- **The recorded cast anchor is below `y` when the post-unlock live locks are**
(`CastLiveBelow`; the anchor is the finalized root's PENDING node or a live target). -/
theorem walk_anchor_below_live {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) {y : Node}
    (hFy : Extends q.frame ⟨q.frame.F.root, .pending⟩ y) (h : CastLiveBelow A q y) :
    Extends q.frame aq y := by
  rw [walkInput_anchor hA hq]
  rcases AC.anchor_cases with ha | ⟨k, hk, ha⟩
  · rw [ha]; exact hFy
  · rw [← ha]; exact castLiveBelow_iff.mp h k hk

end Consensus.EpbsGoldilocks

end
