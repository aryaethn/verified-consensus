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

/-- Neither recording an own object nor observing its own envelope runs the retry queue
at a tick. Compare to the queue after ingestion: ingest may itself defer the object. -/
theorem tick_record_keeps_queue (L : Family.Local ep pubC) (o : Wire.Object pubC.n) (ds) :
    let T := (epbsFamily ep pubC).clock L 8 []
    let I := Family.ingest (Family.noteProposals T [o] ds) o ds
    (Family.recordOwn T o ds).pending = I.pending := by
  classical
  intro T I
  have hr : (Family.release I).pending = I.pending := by
    simp only [Family.release]; split <;> rfl
  have ht : T.atTick = true := rfl
  unfold Family.recordOwn
  simp only [ht, ite_true, Family.retry.eq_1]
  split
  · have branches (c : Prop) [Decidable c] (A B : Family.Local ep pubC)
        (ha : A.pending = I.pending) (hb : B.pending = I.pending) :
        (if c then A else B).pending = I.pending := by split <;> assumption
    exact branches _ _ _ hr hr
  · exact hr

/-- At the proposal tick, even a ready singleton waits for the final duty. That duty
dequeues the entry and processes the object with its original digests. -/
theorem trailing_retry_processes_ready (L : Family.Local ep pubC) (o : Wire.Object pubC.n) (ds)
    (hq : L.pending = [(o, ds)]) (hr : ¬ Family.missingDependency L o) :
    (epbsFamily ep pubC).duties 8 = [.tick 8, .propose 1, .receive 8, .release, .attest, .retry] ∧
    (let U := Family.release (Family.ingest {L with pending := []} o ds)
     Family.act L .retry = ({U with outbox := [], forwards := []},
       U.outbox ++ U.forwards.map Family.forwardCandidate)) := by
  classical
  refine ⟨rfl, ?_⟩
  have he : Family.retry L.pending.length L =
      Family.release (Family.ingest {L with pending := []} o ds) := by
    simp [hq, Family.retry, hr]
  exact congrArg (fun U : Family.Local ep pubC => ({U with outbox := [], forwards := []},
    U.outbox ++ U.forwards.map Family.forwardCandidate)) he

end Consensus.EpbsGoldilocks.FGCadence

end
