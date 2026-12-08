module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.DrainedAnchorSlot

public section

/-! # Goldilocks Obligations: the slot of an anchor after the drain

An anchor of the route-A window is a proposal at a slot `s` whose time is after the drain of a
reset `a`. The reset is after the reset cut `c_z` of GST `g`, so `s` is placed by the slot schedule
alone, for constant and growing faults alike:

* `drained_anchor_slot`: from `c_z(g) < a` and `drainTime a ≤ t_s`, `slot a + 2k + 5 ≤ s` and
  `ḡ + 4Δ ≤ t_s`. -/

namespace Consensus.Goldilocks.Obligations

open AC (ACParams gbar)

variable {sp : ACParams}

/-- **The slot of an anchor after the drain.** With the reset after the reset cut,
`c_z(g) < a`, and the drain of `a` by the anchor's slot time, `drainTime a ≤ t_s`:
`slot a + 2k + 5 ≤ s` and `ḡ + 4Δ ≤ t_s`. -/
theorem drained_anchor_slot {g a : Time} {s : Nat} (hca : Healing.cutZ sp.toParams g < a)
    (hR : Healing.drainTime sp a ≤ sp.ts s) :
    sp.slot a + 2 * sp.k + 5 ≤ s ∧ gbar g + 4 * sp.Δ ≤ sp.ts s := by
  exact Consensus.ProtocolBlocks.drained_anchor_slot hca (Healing.drainTime_eq_copy a ▸ hR)

end Consensus.Goldilocks.Obligations

end
