module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HLHmax

@[expose] public section

/-! # Healthy kit: the decided facts of the HL bundles

`B13Facts` collects what `HL13.lean` reads of HL at B13, checked in one kernel evaluation. The
check has its own module because a module's kernel evaluations add up in memory. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model
open Consensus.EpbsGoldilocks.Batch (BeaconAtSix AwakeJoined)

/-- `v0`'s tick at `56`. -/
noncomputable def W56 : Wd := (stepE (worldH 55) (.tick v0 56)).1

/-- `v1`'s tick at `56`, after proposing `C14`. -/
noncomputable def W56' : Wd := (stepE W56 (.tick v1 56)).1

/-- Everything the bundles read at the proposal of `x` (B13). -/
def B13P (x : Wire.Item N × Fin N × Nat) : Prop :=
  x.1.slot = x.2.2 ∧ x.2.2 = 13 ∧ x.2.1.val = 0 ∧ (beaconOf x).acPayload.bid.builder.val = 1 ∧
    (∀ v : VH, (beaconOf x, Status.pending) ∈ chainC (worldH 52 v).S) ∧
    (∀ v : VH, (beaconOf x, Status.full) ∈ chainC (worldH 56 v).S) ∧
    (∀ v : VH, (beaconOf x, Status.full) ∈ chainC (worldH 58 v).S) ∧
    (∀ v : VH, (beaconOf x, Status.full) ∈ chainC (worldH 62 v).S) ∧
    VoteOk (worldH 51) (.tick v0 52) v0 2 13 52 52
      (fun y => decide (y = ⟨(beaconOf x).root, .pending⟩)) (fun _ => true) ∧
    VoteOk (simW (worldH 51) ((evs 51).take 2)) (evAt 51 2) v1 1 13 52 52
      (fun y => decide (y = ⟨(beaconOf x).root, .pending⟩)) (fun _ => true) ∧
    VoteOk W56 (.tick v1 56) v1 2 14 56 56 (fun y => decide (Ext (W56' v1).S.c
      ⟨(beaconOf x).root, .full⟩ y))
      (ptB (beaconOf x).root (beaconOf x).acPayload.bid.digest) ∧
    VoteOk (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2) v0 1 14 56 56
      (fun y => decide (Ext
        ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.c
          ⟨(beaconOf x).root, .full⟩ y))
      (ptB (beaconOf x).root (beaconOf x).acPayload.bid.digest) ∧
    sendsB v1 52 (evAt 51 3) = true ∧
    ∃ o ∈ (stepE (simW (worldH 51) ((evs 51).take 3)) (evAt 51 3)).2, (envOf o).any (fun P =>
      decide (o.auth = .signed P.signer .builder ∧ P.Binds (beaconOf x) id)) = true

noncomputable instance (x : Wire.Item N × Fin N × Nat) : Decidable (B13P x) := by
  unfold B13P; infer_instance

/-- The decided facts of the HL bundles. -/
def B13Facts : Prop :=
  3 < (evs 51).length ∧ 2 < (evs 55).length ∧
  (∀ d ∈ [52, 53, 54, 56, 57, 58], ∀ v : VH, (worldH d v).S.ac.restartTime = ⊥) ∧
  AlignFacts 50 ∧ AlignFacts 54 ∧ (∀ v : VH, (worldH 12 v).S.fg.hmax = 3) ∧
  ∃ o ∈ (stepE (worldH 51) (.tick v0 52)).2, (itemData o).any (fun x => decide (B13P x)) = true

noncomputable instance : Decidable B13Facts := by unfold B13Facts; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- One kernel evaluation of HL up to time `62`.
theorem b13Facts : B13Facts := by decide +kernel

end Consensus.EpbsGoldilocks.Healthy

end
