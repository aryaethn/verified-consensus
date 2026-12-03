module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Reads2

@[expose] public section

/-! # Healthy kit: the G1 bundle

B1 is built by `v1`, a waiting external builder (it offered its bid at `2`, and `eager = false`).
At `4`, `v1`'s release checks of B1 reach two exact signers at event `cutH 3 + 3`; the first that
qualifies, check `19` of that event, fires, and `v1` releases B1's envelope at that event. Every
earlier check of `v1` is short of signers. B1 stays viable in every node's frame through `14`,
both PTC members release their slot-1 votes at `6`, and both nodes hold B1, its envelope, their
sample of it and both exact HEAD signers at `4` (`FastHop`). Every node reads `(B1, FULL)` at `8`
and at every time from `14` to the horizon, where B1's bid is paid. `(B1, FULL)` stays on the
confirmed chain after the finalized block moves on, because its FULL child `C2` is on the chain. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model
open Consensus.EpbsGoldilocks.Batch (AwakeJoined)

/-- G1's qualifying release check for B, at Δ = 1, `builderDelay = 0` and two C1 seats. -/
def QualN (q : Family.ReleaseCheck N) : Prop :=
  q.slot = 1 ∧ (4 : Time) ≤ q.time ∧ q.time ≤ 5 ∧ 2 ≤ q.signers.card

instance (q : Family.ReleaseCheck N) : Decidable (QualN q) := by unfold QualN; infer_instance

/-- The bid an object carries. -/
def bidMsg (o : PH.Object) : Option (Bid N) := match o.msg with
  | .data (.ac (.bid b)) => some b
  | _ => none

theorem bidMsg_some {o : PH.Object} {b : Bid N} (h : bidMsg o = some b) :
    o.msg = .data (.ac (.bid b)) := by
  unfold bidMsg at h; split at h
  · cases h; assumption
  · cases h

/-- The PTC vote an object carries. -/
def ptcOf (o : PH.Object) : Option (PtcVote N) := match o.msg with
  | .data (.ac (.ptc a)) => some a
  | _ => none

theorem ptcOf_some {o : PH.Object} {a : PtcVote N} (h : ptcOf o = some a) :
    o.msg = .data (.ac (.ptc a)) := by
  unfold ptcOf at h; split at h
  · cases h; assumption
  · cases h

/-- The world before `v1`'s tick at `2`, and before `v1`'s tick at `6`. -/
noncomputable def W2 : Wd := (stepE (worldH 1) (.tick v0 2)).1
noncomputable def W6 : Wd := (stepE (worldH 5) (.tick v0 6)).1

/-- `v`'s slot-1 PTC vote, released at event `e` from `W`. -/
def PtcOk (W : Wd) (e : Ev) (v : VH) : Prop :=
  ∃ o ∈ (stepE W e).2, (ptcOf o).any (fun a => decide (a.slot = 1 ∧ a.signer.val = v.val ∧
    o.auth = .signed a.signer (.ptc 1))) = true

noncomputable instance (W : Wd) (e : Ev) (v : VH) : Decidable (PtcOk W e v) := by
  unfold PtcOk; infer_instance

/-- What G1 reads of B, beyond `BatchP`. -/
def G1P (x : Wire.Item N × Fin N × Nat) : Prop :=
  (beaconOf x).slot = (beaconOf x).acPayload.bid.slot ∧
  (∃ o ∈ (stepE W2 (.tick v1 2)).2, (bidMsg o).any (fun b' =>
    decide (b' = (beaconOf x).acPayload.bid ∧ o.auth = .signed b'.builder .builder)) = true) ∧
  ((rcW (simW (worldH 3) ((evs 3).take 3)) (evAt 3 3) v1)[19]?).any (fun q =>
    decide (q.root = (beaconOf x).root ∧ QualN q ∧ q.fired = true)) = true ∧
  (∀ j < 19, ((rcW (simW (worldH 3) ((evs 3).take 3)) (evAt 3 3) v1)[j]?).all
    (fun c => !decide (QualN c)) = true) ∧
  (∀ u ∈ List.range' 4 11, ∀ v : VH,
    vtP ((worldH u v).S.cc.drop (worldH u v).S.fi) (worldH u v).S.hr (fun _ => True) (beaconOf x)) ∧
  (∀ v : VH, (beaconOf x) ∈ (worldH 4 v).S.cc.drop (worldH 4 v).S.fi ∧
    (∃ e ∈ (worldH 4 v).S.ac.envelopes, e.1.Binds (beaconOf x) id ∧
      ∃ o ∈ (worldH 4 v).S.ac.observations, o.1 = ⟨e.1.slot, e.1.root, e.1.payload⟩) ∧
    heldC (worldH 4 v).S (beaconOf x).slot (beaconOf x) k0 ∧
    heldC (worldH 4 v).S (beaconOf x).slot (beaconOf x) k1) ∧
  (∀ u ∈ List.range' 14 5, ∀ v : VH, (beaconOf x, Status.full) ∈ chainC (worldH u v).S ∧
    ∃ e ∈ (worldH u v).S.ac.envelopes, e.1.Binds (beaconOf x) id)

noncomputable instance (x : Wire.Item N × Fin N × Nat) : Decidable (G1P x) := by
  unfold G1P; infer_instance

/-- The decided facts of the G1 bundle. -/
def G1Facts : Prop :=
  epH.eager 1 = false ∧ PtcOk (worldH 5) (.tick v0 6) v0 ∧ PtcOk W6 (.tick v1 6) v1 ∧
  NoCheck v1 (fun c => decide (QualN c)) w0 (esH.take (cutH 3 + 3)) ∧
  ∃ o ∈ (stepE (worldH 3) (.tick v0 4)).2,
    (itemData o).any (fun x => decide (BatchP x ∧ G1P x)) = true

noncomputable instance : Decidable G1Facts := by unfold G1Facts; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- One kernel evaluation of HK to its horizon.
theorem g1Facts : G1Facts := by decide +kernel

end Consensus.EpbsGoldilocks.Healthy

end
