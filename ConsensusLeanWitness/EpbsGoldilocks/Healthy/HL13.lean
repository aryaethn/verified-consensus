module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HLLog
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Drain

@[expose] public section

/-! # Healthy kit: the G4(b) rows on HL at B13

On HL (the Healthy run to `62`) slot 13 repeats slot 1 of HK forty-eight time units later, after
the FG reset. The drains take GST `5`, so catch-up covers the blocks accepted at times `0, …, 4`
(slot 1's proposal is at `4`): the reset cut is `c_z = 16`, both nodes have `h_max = 3` there, and the first signature
at height `4` is at `17` (`hlResetFacts`), so the drain `slot(17) + 2k + 5 = 13` protects slots
`13` and `14`. `v0` proposes B13 at `52` (event `cutH 51`); both nodes vote B13 PENDING at `52`,
`v1` releases its envelope at `52` (event `cutH 51 + 3`), both vote `C14` binding B13 FULL at
`56`, and every node reads B13 PENDING at `52`, FULL at `56`, `58` and `62`.

`g4b_hl_beacon` states every premise of HealthyBeacon (with `FGDrained` at `58`) and
OptimisticBeacon (with `RecoveredDrained` at `54`), both with the proposer honest at `53`, and
their conclusions; `g4b_hl_full` does the same for OptimisticFull (`RecoveredDrained` at slot 14
and `58`) and RegularFull (`FGDrained` at slot 14 and `62`). HL's log and reset facts are decided
in `HLLog.lean`. -/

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

-- The checks run one after another: in parallel their peaks add up.
set_option Elab.async false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- One kernel evaluation of HL up to time `62`.
theorem b13Facts : B13Facts := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- `v0`'s HEAD walk tally at its receipt of `C14` has its chain frame after the event.
theorem headFrame55 :
    (talW (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2) v0)[1]?.map (·.frame) =
    some (chainFrame ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.c
      ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.F
      ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.hr) := by
  kernel_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- `v1`'s HEAD walk tally at its tick at `56` has its chain frame after proposing `C14`.
theorem headFrame56' : (talW W56 (.tick v1 56) v1)[2]?.map (·.frame) =
    some (chainFrame (W56' v1).S.c (W56' v1).S.F (W56' v1).S.hr) := by
  kernel_rfl

/-! ## From the facts -/

theorem good_postL {hz : Nat} (h : HKOkOf hz) {i : Nat} {e : Ev} (hev : (esOf hz)[i]? = some e)
    {W : Wd}
    (hW : simW w0 ((esOf hz).take i) = W) (v : VH) : Good ((stepE W e).1 v) := by
  have := good_sim (es := esOf hz) h.1 (i + 1) v
  rwa [simW_take_succ hev, hW] at this

theorem esL_B13 : (esOf 62)[cutH 51]? = some (.tick v0 52) :=
  esH_tick0 (hz := 62) (z := 51) (by decide)

theorem esL_C14 : (esOf 62)[cutH 55 + 1]? = some (.tick v1 56) :=
  esH_tick1 (hz := 62) (z := 55) (by decide)

theorem W56_eq : simW w0 ((esOf 62).take (cutH 55 + 1)) = W56 :=
  simW_tick0 (hz := 62) (z := 55) (by decide)

/-- The facts at B13, unpacked. -/
theorem b13_facts : ∃ o ∈ (stepE (worldH 51) (.tick v0 52)).2, ∃ x, itemData o = some x ∧
    B13P x := by
  obtain ⟨-, -, -, -, -, -, o, ho, hx⟩ := b13Facts
  obtain ⟨x, hxo, hb⟩ := opt_any hx
  exact ⟨o, ho, x, hxo, of_decide_eq_true hb⟩

theorem proposed_B13 {o : PH.Object} (ho : o ∈ (stepE (worldH 51) (.tick v0 52)).2)
    {x : Wire.Item N × Fin N × Nat} (hxo : itemData o = some x) (hs : x.1.slot = x.2.2)
    (hs1 : x.2.2 = 13) (hk : x.2.1.val = 0) :
    Proposed epH (RHof 62) (cutH 51) (beaconOf x) ∧ (RHof 62).2.key (beaconOf x).proposer = v0 ∧
      (4 * (RHof 62).1.ΔAC * (beaconOf x).slot : Time) = 52 ∧ (beaconOf x).slot = 13 := by
  have hkey : (RHof 62).2.key (beaconOf x).proposer = v0 := Fin.ext hk
  have hsl : (beaconOf x).slot = 13 := by change x.1.slot = 13; rw [hs, hs1]
  have hslot : (4 * (RHof 62).1.ΔAC * (beaconOf x).slot : Time) = 52 := by rw [hsl]; rfl
  refine ⟨⟨?_, o, ?_, signedProposal_of hxo hs⟩, hkey, hslot, hsl⟩
  · rw [hkey, hslot, events_RH]; exact esL_B13
  · change o ∈ (runH (esOf 62) 62).releasesAt _
    rw [releasesAt_sim hlOk.1 esL_B13, simW_cutH (by decide)]; exact ho

/-- `PromptHeads` at slot 13 for B13 PENDING. -/
theorem promptHeads13 {r : Nat}
    (h0 : VoteOk (worldH 51) (.tick v0 52) v0 2 13 52 52 (fun y => decide (y = ⟨r, .pending⟩))
      (fun _ => true))
    (h1 : VoteOk (simW (worldH 51) ((evs 51).take 2)) (evAt 51 2) v1 1 13 52 52
      (fun y => decide (y = ⟨r, .pending⟩)) (fun _ => true)) :
    PromptHeads epH (RHof 62) 13 ⟨r, .pending⟩ none := by
  have hext : ∀ (W : Wd) (e : Ev) (v : VH) (j : Nat) (q : Tally spH.n),
      (talW W e v)[j]? = some q → ∀ y, decide (y = (⟨r, .pending⟩ : Node)) = true →
        Extends q.frame ⟨r, .pending⟩ y := fun _ _ _ _ _ _ y hy => by
    rw [of_decide_eq_true hy]
  have hpt : ∀ (W : Wd) (e : Ev) (v : VH) (j : Nat) (q : Tally spH.n),
      (talW W e v)[j]? = some q → (fun _ => true) q.ptc = true →
        ∀ b : Blk, (none : Option Blk) = some b → ∃ p, q.ptc = some p ∧ directMajority b p :=
    fun _ _ _ _ _ _ _ _ hb => by cases hb
  have hk : 2 < (evs 51).length := by have := b13Facts.1; omega
  apply promptHeads_of
  intro k
  rcases fin2_cases k with rfl | rfl
  · exact seat_of hlOk hlEnd (k := k0) (v := v0) rfl esL_B13 (simW_cutH (by decide)) h0
      (by decide) (by decide) (by decide) (hext _ _ _ _) (hpt _ _ _ _)
  · exact seat_of hlOk hlEnd (k := k1) (v := v1) rfl (esH_at (hz := 62) (z := 51) (by decide) hk)
      (simW_at (hz := 62) (by decide) hk.le)
      h1 (by decide) (by decide) (by decide) (hext _ _ _ _) (hpt _ _ _ _)

/-- `PromptHeads` at slot 14 for B13 FULL, with the slot-13 PTC majority for B13. -/
theorem promptHeads14 {b : Blk}
    (h1 : VoteOk W56 (.tick v1 56) v1 2 14 56 56
      (fun y => decide (Ext (W56' v1).S.c ⟨b.root, .full⟩ y)) (ptB b.root b.acPayload.bid.digest))
    (h0 : VoteOk (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2) v0 1 14 56 56
      (fun y => decide (Ext
        ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.c ⟨b.root, .full⟩ y))
      (ptB b.root b.acPayload.bid.digest)) :
    PromptHeads epH (RHof 62) 14 ⟨b.root, .full⟩ (some b) := by
  have hpt : ∀ (W : Wd) (e : Ev) (v : VH) (j : Nat) (q : Tally spH.n),
      (talW W e v)[j]? = some q → ptB b.root b.acPayload.bid.digest q.ptc = true →
        ∀ b' : Blk, some b = some b' → ∃ p, q.ptc = some p ∧ directMajority b' p :=
    fun _ _ _ _ _ _ hp b' hb => by cases hb; exact majority_of (b := b) hp
  apply promptHeads_of
  intro k
  rcases fin2_cases k with rfl | rfl
  · have hk : 2 < (evs 55).length := b13Facts.2.1
    have hev := esH_at (hz := 62) (z := 55) (by decide) hk
    have hW : simW w0 ((esOf 62).take (cutH 55 + 2)) = (simW (worldH 55) ((evs 55).take 2)) :=
      simW_at (hz := 62) (by decide) hk.le
    have hg : Good ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0) :=
      good_postL hlOk hev hW v0
    have hC : Chain ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.c :=
      hg.ok.rooted.chain
    refine seat_of hlOk hlEnd (k := k0) (v := v0) rfl hev hW h0 (by decide) (by decide)
      (by decide) (fun q hq y hy => ?_) (hpt _ _ _ _)
    have hf : q.frame = chainFrame
      ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.c
        ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.F
        ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.hr := by
      have := headFrame55; rw [hq] at this; exact Option.some.inj this
    rw [hf]; exact ext_target hC hy
  · have hg : Good (W56' v1) := good_postL hlOk esL_C14 W56_eq v1
    have hC : Chain (W56' v1).S.c := hg.ok.rooted.chain
    refine seat_of hlOk hlEnd (k := k1) (v := v1) rfl esL_C14 W56_eq h1 (by decide) (by decide)
      (by decide) (fun q hq y hy => ?_) (hpt _ _ _ _)
    have hf : q.frame = chainFrame (W56' v1).S.c (W56' v1).S.F (W56' v1).S.hr := by
      have := headFrame56'; rw [hq] at this; exact Option.some.inj this
    rw [hf]; exact ext_target hC hy

/-! ## The drain on HL -/

/-- The snapshot event: the first event of time `17`. -/
theorem snap62 {z : Time} (hz : 17 ≤ z) :
    ∃ k < (esOf 62).length, (16 : Nat) < evtTime (RHof 62) k ∧ evtTime (RHof 62) k ≤ z := by
  have he := esH_tick0 (hz := 62) (z := 16) (by decide)
  have hk : cutH 16 < (esOf 62).length := (List.getElem?_eq_some_iff.1 he).1
  have ht : evtTime (RHof 62) (cutH 16) = 17 := by
    rw [evtTime_lt hk]
    have := (List.getElem?_eq_some_iff.1 he).2
    rw [this]; rfl
  exact ⟨cutH 16, hk, by rw [ht]; decide, by rw [ht]; exact hz⟩

/-- The drain on HL at GST `5`: the reset cut is `16`, where both nodes have `h_max = 3`. -/
theorem drained62 {u : Nat} {z : Time}
    (hu : 13 ≤ u) (hz : 17 ≤ z) (hz62 : z ≤ 62) : DrainedAt epH (RHof 62) 5 17 u z :=
  drainedAt_of_g hlOk hlEnd hlLogFacts (c := 16) rfl (by decide)
    hmax16 hlResetFacts (snap62 hz) hz
    (show (5 : Int) ≤ 4 * 1 * (u : Int) - 1 by omega)
    (by rw [show drainTime epH (RHof 62) 17 = 13 by decide]; exact hu) hz62

theorem recovered62 {u : Nat} {z : Time}
    (hu : 13 ≤ u) (hz : 17 ≤ z) (hz62 : z ≤ 62) : RecoveredDrained epH (RHof 62) u z := by
  refine ⟨5, 17, drained62 hu hz hz62, le_trans (le_of_eq (max_eq_left (by decide)))
    (le_trans ?_ (le_max_right _ _))⟩
  change (5 : Int) ≤ 4 * 1 * (u : Int) - (19 : Nat) * 1 - 1
  omega

/-! ## The bundles -/

/-- **G4(b) beacon rows on HL.** B13 is `Proposed` by a ready proposer, honest at `53`, in a valid,
excuse-free, admissible run. Given HL's call-log facts, every premise of HealthyBeacon
(`HealthyBatch` at den `3`, `FGDrained` at `58`) and OptimisticBeacon (`HealthyBatch` at den `4`,
`RecoveredDrained` at `54`, readers ready at `52` and `54`, awake and joined throughout) holds,
and so do their conclusions. -/
theorem g4b_hl_beacon :
    (epbsSystem epH VH).Valid (RHof 62) ∧ ¬ (epbsSystem epH VH).Excuse (RHof 62) ∧
    Admissible epH (RHof 62) (availOf 62) ∧ ∃ (i : Nat) (b : Blk), Proposed epH (RHof 62) i b ∧
    ReadyRead epH (RHof 62) ((RHof 62).2.key b.proposer) (4 * (RHof 62).1.ΔAC * b.slot) ∧
    (RHof 62).2.point.HonestAt ((RHof 62).2.key b.proposer)
      (4 * (RHof 62).1.ΔAC * b.slot + (RHof 62).1.ΔAC) ∧
    HealthyBatch epH (RHof 62) b.slot 3 ⟨b.root, .pending⟩ ∧
    FGDrained epH (RHof 62) b.slot (4 * (RHof 62).1.ΔAC * b.slot + 6 * (RHof 62).1.ΔAC) ∧
    HealthyBatch epH (RHof 62) b.slot 4 ⟨b.root, .pending⟩ ∧
    RecoveredDrained epH (RHof 62) b.slot (4 * (RHof 62).1.ΔAC * b.slot + 2 * (RHof 62).1.ΔAC) ∧
    BeaconAtSix epH (RHof 62) b ∧
    ∀ v, ReadyRead epH (RHof 62) v (4 * (RHof 62).1.ΔAC * b.slot) ∧
      ReadyRead epH (RHof 62) v (4 * (RHof 62).1.ΔAC * b.slot + 2 * (RHof 62).1.ΔAC) ∧
      AwakeJoined epH (RHof 62) v (4 * (RHof 62).1.ΔAC * b.slot)
        (4 * (RHof 62).1.ΔAC * b.slot + 2 * (RHof 62).1.ΔAC) ∧
      ∃ u, 4 * (RHof 62).1.ΔAC * b.slot ≤ u ∧
        u < 4 * (RHof 62).1.ΔAC * b.slot + 2 * (RHof 62).1.ΔAC ∧
        HonestRead (RHof 62) v u ∧ ∃ status, OnChain epH (RHof 62) .confirmed v u b status := by
  obtain ⟨o, ho, x, hxo, hs, hs1, hk, -, h52, -, h58, -, hv0, hv1, -, -, -, -⟩ := b13_facts
  obtain ⟨hprop, -, hslot, hsl⟩ := proposed_B13 ho hxo hs hs1 hk
  obtain ⟨-, -, hrst, ha50, -, -⟩ := b13Facts
  refine ⟨hl_valid.1, hl_valid.2.1, hl_valid.2.2, cutH 51, beaconOf x, hprop, ?_, honest_H _ _,
    ?_, ?_, ?_, ?_, ?_, fun v => ⟨?_, ?_, ?_, 52, ?_, ?_, ?_, .pending, ?_⟩⟩
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hsl]
    exact ⟨alignedStart_of hlOk hlEnd (s := 13) (z := 50) rfl rfl rfl (by decide) (by decide)
      (by decide) ha50, headFault_H 13 3, promptHeads13 hv0 hv1⟩
  · rw [hslot, hsl]; exact ⟨5, 17, drained62 le_rfl (by decide) (by decide)⟩
  · rw [hsl]
    exact ⟨alignedStart_of hlOk hlEnd (s := 13) (z := 50) rfl rfl rfl (by decide) (by decide)
      (by decide) ha50, headFault_H 13 4, promptHeads13 hv0 hv1⟩
  · rw [hslot, hsl]; exact recovered62 le_rfl (by decide) (by decide)
  · intro v _
    rw [hslot]
    exact ⟨.full, onChain_H hlOk hlEnd (z := 58) (by decide) (h58 v)⟩
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hslot]
    exact awakeJoined_of hlOk hlEnd hrst (a := 52) (z := 54) (by decide)
      (fun d h1 h2 => by simp only [List.mem_cons, List.not_mem_nil]; omega) v
  · rw [hslot]
  · rw [hslot]; decide
  · exact honestRead_H' (by decide) (by decide)
  · exact onChain_H hlOk hlEnd (z := 52) (by decide) (h52 v)

/-- **G4(b) FULL rows on HL.** B13 is `Proposed` by a ready proposer, honest at `53`, in a valid,
excuse-free, admissible run; its builder `v1` released the binding envelope at `52`; and the next
batch is Healthy for `(B13, FULL)` at den `4` and `3` with the PTC majority for B13. Given HL's
call-log facts, slot 14 is drained (`RecoveredDrained` at `58`, `FGDrained` at `62`), so every
premise of OptimisticFull and RegularFull holds, and so do their conclusions. -/
theorem g4b_hl_full :
    (epbsSystem epH VH).Valid (RHof 62) ∧ ¬ (epbsSystem epH VH).Excuse (RHof 62) ∧
    Admissible epH (RHof 62) (availOf 62) ∧ ∃ (i : Nat) (b : Blk), Proposed epH (RHof 62) i b ∧
    ReadyRead epH (RHof 62) ((RHof 62).2.key b.proposer) (4 * (RHof 62).1.ΔAC * b.slot) ∧
    (RHof 62).2.point.HonestAt ((RHof 62).2.key b.proposer)
      (4 * (RHof 62).1.ΔAC * b.slot + (RHof 62).1.ΔAC) ∧
    PromptRelease epH (RHof 62) b ∧
    HealthyBatch epH (RHof 62) (b.slot + 1) 4 ⟨b.root, .full⟩ (some b) ∧
    RecoveredDrained epH (RHof 62) (b.slot + 1)
      (4 * (RHof 62).1.ΔAC * b.slot + 6 * (RHof 62).1.ΔAC) ∧
    HealthyBatch epH (RHof 62) (b.slot + 1) 3 ⟨b.root, .full⟩ (some b) ∧
    FGDrained epH (RHof 62) (b.slot + 1) (4 * (RHof 62).1.ΔAC * b.slot + 10 * (RHof 62).1.ΔAC) ∧
    ∀ v, ReadyRead epH (RHof 62) v (4 * (RHof 62).1.ΔAC * b.slot + 4 * (RHof 62).1.ΔAC) ∧
      ReadyRead epH (RHof 62) v (4 * (RHof 62).1.ΔAC * b.slot + 6 * (RHof 62).1.ΔAC) ∧
      AwakeJoined epH (RHof 62) v (4 * (RHof 62).1.ΔAC * b.slot + 4 * (RHof 62).1.ΔAC)
        (4 * (RHof 62).1.ΔAC * b.slot + 6 * (RHof 62).1.ΔAC) ∧
      (∃ u, 4 * (RHof 62).1.ΔAC * b.slot + 4 * (RHof 62).1.ΔAC ≤ u ∧
        u < 4 * (RHof 62).1.ΔAC * b.slot + 6 * (RHof 62).1.ΔAC ∧
        HonestRead (RHof 62) v u ∧ OnChain epH (RHof 62) .confirmed v u b .full) ∧
      ReadyRead epH (RHof 62) v (4 * (RHof 62).1.ΔAC * b.slot + 10 * (RHof 62).1.ΔAC) ∧
      OnChain epH (RHof 62) .confirmed v (4 * (RHof 62).1.ΔAC * b.slot + 10 * (RHof 62).1.ΔAC)
        b .full := by
  obtain ⟨o, ho, x, hxo, hs, hs1, hk, hbld, -, h56, -, h62, -, -, hv1, hv0, hsend, oe, hoe, he⟩ :=
    b13_facts
  obtain ⟨hprop, -, hslot, hsl⟩ := proposed_B13 ho hxo hs hs1 hk
  obtain ⟨hk3, -, hrst, -, ha54, -, -⟩ := b13Facts
  obtain ⟨P, hP, hPb⟩ := opt_any he
  simp only [decide_eq_true_eq] at hPb
  have hb14 : HealthyBatch epH (RHof 62) 14 4 ⟨(beaconOf x).root, .full⟩ (some (beaconOf x)) ∧
      HealthyBatch epH (RHof 62) 14 3 ⟨(beaconOf x).root, .full⟩ (some (beaconOf x)) := by
    have al := alignedStart_of hlOk hlEnd (s := 14) (z := 54) rfl rfl rfl (by decide) (by decide)
      (by decide) ha54
    exact ⟨⟨al, headFault_H 14 4, promptHeads14 hv1 hv0⟩, ⟨al, headFault_H 14 3,
      promptHeads14 hv1 hv0⟩⟩
  refine ⟨hl_valid.1, hl_valid.2.1, hl_valid.2.2, cutH 51, beaconOf x, hprop, ?_, honest_H _ _,
    ?_, ?_, ?_, ?_, ?_, fun v => ⟨?_, ?_, ?_, ⟨56, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · have hb1 : (RHof 62).2.key (beaconOf x).acPayload.bid.builder = v1 := Fin.ext hbld
    refine ⟨P, oe, 52, by rw [hslot], by rw [hslot]; decide, honest_H _ _, ?_, envOf_some hP,
      ?_, hPb.2⟩
    · rw [hb1]
      exact ⟨cutH 51 + 3, sendsAt_of (esH_at (by decide) hk3) hsend,
        by rw [releasesAt_at hlOk (by decide) hk3]; exact hoe⟩
    · change oe.auth = _; rw [hPb.1]; rfl
  · rw [hsl]; exact hb14.1
  · rw [hslot, hsl]; exact recovered62 (by decide) (by decide) (by decide)
  · rw [hsl]; exact hb14.2
  · rw [hslot, hsl]; exact ⟨5, 17, drained62 (by decide) (by decide) (by decide)⟩
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hslot]
    exact awakeJoined_of hlOk hlEnd hrst (a := 56) (z := 58) (by decide)
      (fun d h1 h2 => by simp only [List.mem_cons, List.not_mem_nil]; omega) v
  · rw [hslot]; decide
  · rw [hslot]; decide
  · exact honestRead_H' (by decide) (by decide)
  · exact onChain_H hlOk hlEnd (z := 56) (by decide) (h56 v)
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hslot]; exact onChain_H hlOk hlEnd (z := 62) (by decide) (h62 v)

end Consensus.EpbsGoldilocks.Healthy

end
