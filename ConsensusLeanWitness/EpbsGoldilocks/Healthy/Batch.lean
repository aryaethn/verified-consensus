module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Votes
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch

@[expose] public section

/-! # Healthy kit: the G4(b) bundles on HK

`v0` proposes B1 at `4` (event `cutH 3`). Both nodes vote B1 PENDING at `4`: `v0` in its tick,
`v1` when B1 reaches it (event `cutH 3 + 2`). `v1`, B1's builder, releases B1's envelope at `4`
(event `cutH 3 + 3`). At `8` both vote `C2`, which binds B1 FULL: `v1` in its tick after proposing
`C2` (event `cutH 7 + 1`), `v0` when `C2` reaches it (event `cutH 7 + 2`); both see a strict slot-1
PTC YES majority for B1. Every node reads B1 PENDING at `4`, B1 FULL at `8`, and B1 at `10` and
FULL at `14`.

So every premise of each row of `Milestones/Statements/Batch.lean` holds at B1, including
recovery from GST `0` for both optimistic reads, and so does each row's conclusion:
`g4b_healthyBatch_beacon` (HealthyBeacon, SleepyBeacon, OptimisticBeacon)
and `g4b_healthyBatch_full` (OptimisticFull, RegularFull). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model
open Consensus.EpbsGoldilocks.Batch (BeaconAtSix AwakeJoined)

/-- The envelope an object carries. -/
def envOf (o : PH.Object) : Option (Envelope N) := match o.msg with
  | .data (.ac (.envelope P)) => some P
  | _ => none

theorem envOf_some {o : PH.Object} {P : Envelope N} (h : envOf o = some P) :
    o.msg = .data (.ac (.envelope P)) := by
  unfold envOf at h; split at h
  · cases h; assumption
  · cases h

/-- A strict slot PTC YES majority for the payload `(r, d)`. -/
def ptB (r d : Nat) (p? : Option (PtcCount N)) : Bool :=
  p?.any fun p => decide (p.participants.card < 2 * (if p.target = ⟨r, d, true⟩ then p.yes else 0))

/-- Everything the bundles read at the proposal of `x`. -/
def BatchP (x : Wire.Item N × Fin N × Nat) : Prop :=
  (x.1.slot = x.2.2 ∧ x.2.2 = 1 ∧ x.2.1.val = 0 ∧ (beaconOf x).acPayload.bid.builder.val = 1 ∧
    (∀ v : VH, (beaconOf x, Status.pending) ∈ chainC (worldH 4 v).S) ∧
    (∀ v : VH, (beaconOf x, Status.full) ∈ chainC (worldH 8 v).S) ∧
    (∀ v : VH, (beaconOf x, Status.full) ∈ chainC (worldH 10 v).S) ∧
    (∀ v : VH, (beaconOf x, Status.full) ∈ chainC (worldH 14 v).S) ∧
    VoteOk (worldH 3) (.tick v0 4) v0 2 1 4 4 (fun y => decide (y = ⟨(beaconOf x).root, .pending⟩))
      (fun _ => true) ∧
    VoteOk (simW (worldH 3) ((evs 3).take 2)) (evAt 3 2) v1 1 1 4 4
      (fun y => decide (y = ⟨(beaconOf x).root, .pending⟩)) (fun _ => true) ∧
    VoteOk W8 (.tick v1 8) v1 2 2 8 8 (fun y => decide (Ext (W8' v1).S.c
      ⟨(beaconOf x).root, .full⟩ y))
      (ptB (beaconOf x).root (beaconOf x).acPayload.bid.digest) ∧
    VoteOk (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2) v0 1 2 8 8
      (fun y => decide (Ext
        ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.c
          ⟨(beaconOf x).root, .full⟩ y))
      (ptB (beaconOf x).root (beaconOf x).acPayload.bid.digest) ∧
    sendsB v1 4 (evAt 3 3) = true ∧
    ∃ o ∈ (stepE (simW (worldH 3) ((evs 3).take 3)) (evAt 3 3)).2, (envOf o).any (fun P =>
      decide (o.auth = .signed P.signer .builder ∧ P.Binds (beaconOf x) id)) = true)

noncomputable instance (x : Wire.Item N × Fin N × Nat) : Decidable (BatchP x) := by
  unfold BatchP; infer_instance

/-- The decided facts of the G4(b) bundles. -/
def BatchFacts : Prop :=
  3 < (evs 3).length ∧ 2 < (evs 7).length ∧
  (∀ d ∈ [4, 5, 6, 8, 9, 10], ∀ v : VH, (worldH d v).S.ac.restartTime = ⊥) ∧
  AlignFacts 2 ∧ AlignFacts 6 ∧
  ∃ o ∈ (stepE (worldH 3) (.tick v0 4)).2, (itemData o).any (fun x => decide (BatchP x)) = true

noncomputable instance : Decidable BatchFacts := by unfold BatchFacts; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- One kernel evaluation of HK up to time `14`.
theorem batchFacts : BatchFacts := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- `v0`'s HEAD walk tally at its receipt of `C2` has its chain frame after the event.
theorem headFrame56 : (talW (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2) v0)[1]?.map (·.frame) =
    some (chainFrame ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.c
      ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.F
      ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.hr) := by
  kernel_rfl

/-! ## From the facts -/

theorem esH_B1 : esH[cutH 3]? = some (.tick v0 4) := esH_tick0 (hz := 18) (z := 3) (by decide)

theorem headFault_H {hz : Nat} (s den : Nat) :
    HeadFaultBound epH (RHof hz) s den (RHof hz).2.horizon := by
  unfold HeadFaultBound
  dsimp only
  rw [show (RHof hz).2.point.faultyAt (RHof hz).2.horizon = ∅ from rfl, Finset.inter_empty,
    Finset.card_empty,
    Nat.mul_zero]
  exact Finset.card_pos.2 ⟨_, Finset.mem_map_of_mem _ (sel_univ (fun _ h => by cases h) k0)⟩

theorem fin2_cases (k : Fin N) : k = k0 ∨ k = k1 := by
  rcases k with ⟨_ | _ | n, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hk (by change ¬ (n + 2 < 2); omega)

theorem awakeJoined_of {hz : Nat} (h : HKOkOf hz) (he : EndOkOf hz) {ds : List Nat}
    (hr : ∀ d ∈ ds, ∀ v : VH, (worldH d v).S.ac.restartTime = ⊥)
    {a z : Nat} (hz19 : z < hz + 1) (hl : ∀ d, a ≤ d → d ≤ z → d ∈ ds) (v : VH) :
    AwakeJoined epH (RHof hz) v (a : Time) (z : Time) := by
  intro d had hdz
  have hd0 : 0 ≤ d := le_trans (Int.natCast_nonneg _) had
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  have hmz : m ≤ z := by exact_mod_cast hdz
  have hm := hl m (by exact_mod_cast had) hmz
  have hm19 : m < hz + 1 := by omega
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [localAt_eq h he hm19, loc_ac]
  unfold AC.joined
  rw [hr m hm v]
  exact bot_le

theorem onChain_H {hz : Nat} (h : HKOkOf hz) (he : EndOkOf hz) {z : Nat} (hzz : z < hz + 1)
    {v : VH} {b : Blk} {s : Status} (hm : (b, s) ∈ chainC (worldH z v).S) :
    OnChain epH (RHof hz) .confirmed v (z : Time) b s :=
  (onChain_iff h he hzz v b s).2 hm

/-- The facts at the proposal: `x` is B1's item data and `batchB x` holds. -/
theorem proposal_facts :
    ∃ o ∈ (stepE (worldH 3) (.tick v0 4)).2, ∃ x, itemData o = some x ∧ BatchP x := by
  obtain ⟨-, -, -, -, -, o, ho, hx⟩ := batchFacts
  obtain ⟨x, hxo, hb⟩ := opt_any hx
  exact ⟨o, ho, x, hxo, of_decide_eq_true hb⟩

theorem proposed_B1 (h : HKOk) {o : PH.Object} (ho : o ∈ (stepE (worldH 3) (.tick v0 4)).2)
    {x : Wire.Item N × Fin N × Nat} (hxo : itemData o = some x) (hs : x.1.slot = x.2.2)
    (hs1 : x.2.2 = 1) (hk : x.2.1.val = 0) :
    Proposed epH RH (cutH 3) (beaconOf x) ∧ RH.2.key (beaconOf x).proposer = v0 ∧
      (4 * RH.1.ΔAC * (beaconOf x).slot : Time) = 4 ∧ (beaconOf x).slot = 1 := by
  have hkey : RH.2.key (beaconOf x).proposer = v0 := Fin.ext hk
  have hsl : (beaconOf x).slot = 1 := by change x.1.slot = 1; rw [hs, hs1]
  have hslot : (4 * RH.1.ΔAC * (beaconOf x).slot : Time) = 4 := by rw [hsl]; rfl
  refine ⟨⟨?_, o, ?_, signedProposal_of hxo hs⟩, hkey, hslot, hsl⟩
  · rw [hkey, hslot, events_RH]; exact esH_B1
  · change o ∈ (runH esH).releasesAt _
    rw [releasesAt_sim h.1 esH_B1, simW_cutH (by decide)]; exact ho

end Consensus.EpbsGoldilocks.Healthy

end
