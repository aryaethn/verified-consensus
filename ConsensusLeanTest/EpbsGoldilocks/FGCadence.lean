module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty

public section

/-! # The FG update runs only at public times

At `Δ_AC = 2` a node ticks at every integer time, but the FG update duty (`act L .attest`) runs only
at the public times, the multiples of `Δ`. The run shape it rules out: a block delivered after the
tick of time `2` raises the node's chain state, so at the tick of time `3` its record has a new
height pair; the node must not sign then, and signs at the tick of time `4`.

* `attest_skipped_off_grid`: at time `3`, whatever the state (even one whose FG update would sign),
  the duty leaves the node unchanged and emits nothing; the AC source is not read.
* `attest_at_public_time`: at time `4`, a state whose FG update signs `a` emits `a`. -/

namespace Consensus.EpbsGoldilocks.FGCadence

open Goldilocks

/-- Two validators, `Δ_AC = 2`. -/
def pubC : Model.Public := ⟨2, 2, by decide, 1, one_pos⟩

variable {ep : EpbsParams}

/-- **No FG update off the grid.** At time `3` the duty is a no-op with no emission, even when
the FG update would sign. -/
theorem attest_skipped_off_grid (L : Family.Local ep pubC) (ht : L.time = 3) :
    Family.act L .attest = (L, []) := by
  refine Family.act_attest_of_not_public L ?_
  rw [ht]
  change ¬ (2 : Int) ∣ 3
  decide

/-- **The FG update at a public time.** At time `4`, if the AC gives a source `B` and the record
signs `a` for it, the duty emits `a`. -/
theorem attest_at_public_time (L : Family.Local ep pubC) (ht : L.time = 4)
    {B : Beacon pubC.n} (hB : (Node.acToFG L.node L.time).2.2 = some B)
    {a : FG.Att pubC.n} {rec : FG.Record}
    (ha : (Node.acToFG L.node L.time).1.fg.attest (Node.acToFG L.node L.time).1.record L.key B =
      some (a, rec)) :
    (Family.act L .attest).2 = [(.data (.fg a), [])] := by
  rw [Family.act_attest_of_public L (by rw [ht]; exact ⟨2, rfl⟩)]
  dsimp only
  rw [hB]
  dsimp only
  rw [ha]

end Consensus.EpbsGoldilocks.FGCadence

end
