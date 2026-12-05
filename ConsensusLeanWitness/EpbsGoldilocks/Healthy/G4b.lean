module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Batch

@[expose] public section

/-! # Healthy kit: the G4(b) bundles

See `Batch.lean` for the run. `g4b_healthyBatch_beacon` covers the beacon rows (HealthyBeacon,
SleepyBeacon and OptimisticBeacon), `g4b_healthyBatch_full` the FULL
rows (OptimisticFull and RegularFull): each states every premise of the
rows at B1 and each row's conclusion. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model
open Consensus.EpbsGoldilocks.Batch (BeaconAtSix AwakeJoined)

theorem good_post (h : HKOk) {i : Nat} {e : Ev} (hev : esH[i]? = some e) {W : Wd}
    (hW : simW w0 (esH.take i) = W) (v : VH) : Good ((stepE W e).1 v) := by
  have := good_sim h.1 (i + 1) v
  rwa [simW_take_succ hev, hW] at this

theorem ext_target {c : List Blk} {F : Blk} {hr : List Nat} (hc : Chain c) {x y : Node}
    (h : decide (Ext c x y) = true) : Extends (chainFrame c F hr) x y :=
  hc.extends_iff.2 (of_decide_eq_true h)

theorem majority_of {b : Blk} {p? : Option (PtcCount N)}
    (h : ptB b.root b.acPayload.bid.digest p? = true) : ∃ p, p? = some p ∧ directMajority b p := by
  obtain ⟨p, rfl, hp⟩ := opt_any h
  refine ⟨p, rfl, ?_⟩
  apply (directMajority_iff b p).2
  have hp' := of_decide_eq_true hp
  exact hp'

/-- The facts at B1, unpacked. -/
theorem b1_facts : ∃ o ∈ (stepE (worldH 3) (.tick v0 4)).2, ∃ x, itemData o = some x ∧
    x.1.slot = x.2.2 ∧ x.2.2 = 1 ∧ x.2.1.val = 0 ∧ (beaconOf x).acPayload.bid.builder.val = 1 ∧
    (∀ v : VH, ((beaconOf x), Status.pending) ∈ chainC (worldH 4 v).S) ∧
    (∀ v : VH, ((beaconOf x), Status.full) ∈ chainC (worldH 8 v).S) ∧
    (∀ v : VH, ((beaconOf x), Status.full) ∈ chainC (worldH 10 v).S) ∧
    (∀ v : VH, ((beaconOf x), Status.full) ∈ chainC (worldH 14 v).S) ∧
    VoteOk (worldH 3) (.tick v0 4) v0 2 1 4 4
      (fun y => decide (y = ⟨(beaconOf x).root, .pending⟩)) (fun _ => true) ∧
    VoteOk (simW (worldH 3) ((evs 3).take 2)) (evAt 3 2) v1 1 1 4 4
      (fun y => decide (y = ⟨(beaconOf x).root, .pending⟩))
      (fun _ => true) ∧
    VoteOk W8 (.tick v1 8) v1 2 2 8 8
      (fun y => decide (Ext (W8' v1).S.c ⟨(beaconOf x).root, .full⟩ y))
      (ptB (beaconOf x).root (beaconOf x).acPayload.bid.digest) ∧
    VoteOk (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2) v0 1 2 8 8
      (fun y => decide (Ext
        ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.c
          ⟨(beaconOf x).root, .full⟩ y))
      (ptB (beaconOf x).root (beaconOf x).acPayload.bid.digest) ∧
    sendsB v1 4 (evAt 3 3) = true ∧
    ∃ o ∈ (stepE (simW (worldH 3) ((evs 3).take 3)) (evAt 3 3)).2, (envOf o).any (fun P =>
      decide (o.auth = .signed P.signer .builder ∧ P.Binds (beaconOf x) id)) = true := by
  obtain ⟨o, ho, x, hxo, hb⟩ := proposal_facts
  exact ⟨o, ho, x, hxo, hb⟩

theorem lens : 3 < (evs 3).length ∧ 2 < (evs 7).length ∧
    ∀ d ∈ [4, 5, 6, 8, 9, 10], ∀ v : VH, (worldH d v).S.ac.restartTime = ⊥ :=
  ⟨batchFacts.1, batchFacts.2.1, batchFacts.2.2.1⟩

/-- `PromptHeads` at slot 1 for B1 PENDING. -/
theorem promptHeads1 (h : HKOk) (he : EndOk) {r : Nat}
    (h0 : VoteOk (worldH 3) (.tick v0 4) v0 2 1 4 4 (fun y => decide (y = ⟨r, .pending⟩))
      (fun _ => true))
    (h1 : VoteOk (simW (worldH 3) ((evs 3).take 2)) (evAt 3 2) v1 1 1 4 4
      (fun y => decide (y = ⟨r, .pending⟩)) (fun _ => true)) :
    PromptHeads epH RH 1 ⟨r, .pending⟩ none := by
  have hext : ∀ (W : Wd) (e : Ev) (v : VH) (j : Nat) (q : Tally spH.n),
      (talW W e v)[j]? = some q → ∀ y, decide (y = (⟨r, .pending⟩ : Node)) = true →
        Extends q.frame ⟨r, .pending⟩ y := fun _ _ _ _ _ _ y hy => by
    rw [of_decide_eq_true hy]
  have hpt : ∀ (W : Wd) (e : Ev) (v : VH) (j : Nat) (q : Tally spH.n),
      (talW W e v)[j]? = some q → (fun _ => true) q.ptc = true →
        ∀ b : Blk, (none : Option Blk) = some b → ∃ p, q.ptc = some p ∧ directMajority b p :=
    fun _ _ _ _ _ _ _ _ hb => by cases hb
  apply promptHeads_of
  intro k
  rcases fin2_cases k with rfl | rfl
  · exact seat_of h he (k := k0) (v := v0) rfl esH_B1 (simW_cutH (by decide)) h0
      (by decide) (by decide)
      (by decide) (hext _ _ _ _) (hpt _ _ _ _)
  · have hk : 2 < (evs 3).length := by have := lens.1; omega
    exact seat_of h he (k := k1) (v := v1) rfl (esH_at (hz := 18) (z := 3) (by decide) hk)
      (simW_at (hz := 18) (by decide) hk.le)
      h1 (by decide) (by decide) (by decide) (hext _ _ _ _) (hpt _ _ _ _)

/-- `PromptHeads` at slot 2 for B1 FULL, with the slot-1 PTC majority for B1. -/
theorem promptHeads2 (h : HKOk) (he : EndOk) {b : Blk}
    (h1 : VoteOk W8 (.tick v1 8) v1 2 2 8 8
      (fun y => decide (Ext (W8' v1).S.c ⟨b.root, .full⟩ y)) (ptB b.root b.acPayload.bid.digest))
    (h0 : VoteOk (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2) v0 1 2 8 8
      (fun y => decide (Ext
        ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.c ⟨b.root, .full⟩ y))
      (ptB b.root b.acPayload.bid.digest)) :
    PromptHeads epH RH 2 ⟨b.root, .full⟩ (some b) := by
  have hpt : ∀ (W : Wd) (e : Ev) (v : VH) (j : Nat) (q : Tally spH.n),
      (talW W e v)[j]? = some q → ptB b.root b.acPayload.bid.digest q.ptc = true →
        ∀ b' : Blk, some b = some b' → ∃ p, q.ptc = some p ∧ directMajority b' p :=
    fun _ _ _ _ _ _ hp b' hb => by cases hb; exact majority_of hp
  apply promptHeads_of
  intro k
  rcases fin2_cases k with rfl | rfl
  · have hk : 2 < (evs 7).length := lens.2.1
    have hev := esH_at (hz := 18) (z := 7) (by decide) hk
    have hW : simW w0 (esH.take (cutH 7 + 2)) = (simW (worldH 7) ((evs 7).take 2)) :=
      simW_at (hz := 18) (by decide) hk.le
    have hg : Good
      ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0) := good_post h hev hW v0
    have hC : Chain
      ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.c := hg.ok.rooted.chain
    refine seat_of h he (k := k0) (v := v0) rfl hev hW h0 (by decide) (by decide) (by decide)
      (fun q hq y hy => ?_) (hpt _ _ _ _)
    have hf : q.frame = chainFrame
      ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.c
        ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.F
        ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.hr := by
      have := headFrame56; rw [hq] at this; exact Option.some.inj this
    rw [hf]; exact ext_target hC hy
  · have hg : Good (W8' v1) := good_post h esH_C2 W8_eq v1
    have hC : Chain (W8' v1).S.c := hg.ok.rooted.chain
    refine seat_of h he (k := k1) (v := v1) rfl esH_C2 W8_eq h1 (by decide) (by decide) (by decide)
      (fun q hq y hy => ?_) (hpt _ _ _ _)
    have hf : q.frame = chainFrame (W8' v1).S.c (W8' v1).S.F (W8' v1).S.hr := by
      have := headFrame8; rw [hq] at this; exact Option.some.inj this
    rw [hf]; exact ext_target hC hy

theorem healthyBatch1 (h : HKOk) (he : EndOk) (den : Nat) {r : Nat}
    (h0 : VoteOk (worldH 3) (.tick v0 4) v0 2 1 4 4 (fun y => decide (y = ⟨r, .pending⟩))
      (fun _ => true))
    (h1 : VoteOk (simW (worldH 3) ((evs 3).take 2)) (evAt 3 2) v1 1 1 4 4
      (fun y => decide (y = ⟨r, .pending⟩)) (fun _ => true)) :
    HealthyBatch epH RH 1 den ⟨r, .pending⟩ :=
  ⟨alignedStart_of h he (s := 1) (z := 2) rfl rfl rfl (by decide) (by decide) (by decide)
    batchFacts.2.2.2.1, headFault_H 1 den, promptHeads1 h he h0 h1⟩

theorem healthyBatch2 (h : HKOk) (he : EndOk) (den : Nat) {b : Blk}
    (h1 : VoteOk W8 (.tick v1 8) v1 2 2 8 8
      (fun y => decide (Ext (W8' v1).S.c ⟨b.root, .full⟩ y)) (ptB b.root b.acPayload.bid.digest))
    (h0 : VoteOk (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2) v0 1 2 8 8
      (fun y => decide (Ext
        ((stepE (simW (worldH 7) ((evs 7).take 2)) (evAt 7 2)).1 v0).S.c ⟨b.root, .full⟩ y))
      (ptB b.root b.acPayload.bid.digest)) :
    HealthyBatch epH RH 2 den ⟨b.root, .full⟩ (some b) :=
  ⟨alignedStart_of h he (s := 2) (z := 6) rfl rfl rfl (by decide) (by decide) (by decide)
    batchFacts.2.2.2.2.1, headFault_H 2 den, promptHeads2 h he h1 h0⟩

/-! ## The bundles -/

theorem recoveredBatchStart1 : RecoveredBatchStart epH RH 1 :=
  ⟨0, by decide, healthy_H hkOk, le_max_left _ _⟩

theorem recoveredBatchStart2 : RecoveredBatchStart epH RH 2 :=
  ⟨0, by decide, healthy_H hkOk, le_max_left _ _⟩

/-- **G4(b) beacon rows on HK.** B1 is `Proposed` by a ready proposer in a valid, excuse-free,
admissible run, and every premise of HealthyBeacon (`HealthyBatch` at den `3`), SleepyBeacon
(`Sleepy` and proposer honesty at `t + Δ`) and OptimisticBeacon (recovered `HealthyBatch` at
den `4`, readers ready at batch start and at `t + 2Δ`, awake and joined throughout) holds. So do the
conclusions: every reader has B1 on its confirmed chain at `t + 6Δ` and, honestly, at `t`. -/
theorem g4b_healthyBatch_beacon : (epbsSystem epH VH).Valid RH ∧ ¬ (epbsSystem epH VH).Excuse RH ∧
    Admissible epH RH availH ∧ ∃ (i : Nat) (b : Blk), Proposed epH RH i b ∧
    ReadyRead epH RH (RH.2.key b.proposer) (4 * RH.1.ΔAC * b.slot) ∧
    HealthyBatch epH RH b.slot 3 ⟨b.root, .pending⟩ ∧
    HealthyBatch epH RH b.slot 4 ⟨b.root, .pending⟩ ∧
    RecoveredBatchStart epH RH b.slot ∧
    (epbsSystem epH VH).Sleepy (epbsProgress epH VH).toExternal (epbsContract epH) RH ∧
    RH.2.point.HonestAt (RH.2.key b.proposer) (4 * RH.1.ΔAC * b.slot + RH.1.ΔAC) ∧
    BeaconAtSix epH RH b ∧
    ∀ v, ReadyRead epH RH v (4 * RH.1.ΔAC * b.slot) ∧
      ReadyRead epH RH v (4 * RH.1.ΔAC * b.slot + 2 * RH.1.ΔAC) ∧
      AwakeJoined epH RH v (4 * RH.1.ΔAC * b.slot) (4 * RH.1.ΔAC * b.slot + 2 * RH.1.ΔAC) ∧
      ∃ u, 4 * RH.1.ΔAC * b.slot ≤ u ∧ u < 4 * RH.1.ΔAC * b.slot + 2 * RH.1.ΔAC ∧
        HonestRead RH v u ∧ ∃ status, OnChain epH RH .confirmed v u b status := by
  obtain ⟨o, ho, x, hxo, hs, hs1, hk, -, h4, -, h10, -, hv0, hv1, -, -, -, -⟩ := b1_facts
  obtain ⟨hprop, hkey, hslot, hsl⟩ := proposed_B1 hkOk ho hxo hs hs1 hk
  refine ⟨hk_valid', hk_noExcuse', hk_admissible', cutH 3, beaconOf x, hprop, ?_, ?_, ?_,
    ?_, sleepy_H hkOk, honest_H _ _, ?_, fun v => ⟨?_, ?_, ?_, 4, ?_, ?_, ?_, .pending, ?_⟩⟩
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hsl]; exact healthyBatch1 hkOk endOk 3 hv0 hv1
  · rw [hsl]; exact healthyBatch1 hkOk endOk 4 hv0 hv1
  · rw [hsl]; exact recoveredBatchStart1
  · intro v _
    rw [hslot]
    exact ⟨.full, onChain_H hkOk endOk (z := 10) (by decide) (h10 v)⟩
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hslot]
    exact awakeJoined_of hkOk endOk lens.2.2 (a := 4) (z := 6) (by decide)
      (fun d h1 h2 => by simp only [List.mem_cons, List.not_mem_nil]; omega) v
  · rw [hslot]
  · rw [hslot]; decide
  · exact honestRead_H' (by decide) (by decide)
  · exact onChain_H hkOk endOk (z := 4) (by decide) (h4 v)

/-- **G4(b) FULL rows on HK.** B1 is `Proposed` by a ready proposer in a valid, excuse-free,
admissible run; its builder `v1` released the binding envelope at `4` (`PromptRelease`); and the
next batch is Healthy for `(B1, FULL)` at den `4` and `3` with the PTC majority for B1. Every
premise of OptimisticFull and RegularFull holds, and so do their
conclusions: every reader reads `(B1, FULL)` honestly in `[t + 4Δ, t + 6Δ)`, and at `t + 10Δ`. -/
theorem g4b_healthyBatch_full : (epbsSystem epH VH).Valid RH ∧ ¬ (epbsSystem epH VH).Excuse RH ∧
    Admissible epH RH availH ∧ ∃ (i : Nat) (b : Blk), Proposed epH RH i b ∧
    ReadyRead epH RH (RH.2.key b.proposer) (4 * RH.1.ΔAC * b.slot) ∧
    PromptRelease epH RH b ∧
    HealthyBatch epH RH (b.slot + 1) 4 ⟨b.root, .full⟩ (some b) ∧
    RecoveredBatchStart epH RH (b.slot + 1) ∧
    HealthyBatch epH RH (b.slot + 1) 3 ⟨b.root, .full⟩ (some b) ∧
    ∀ v, ReadyRead epH RH v (4 * RH.1.ΔAC * b.slot + 4 * RH.1.ΔAC) ∧
      ReadyRead epH RH v (4 * RH.1.ΔAC * b.slot + 6 * RH.1.ΔAC) ∧
      AwakeJoined epH RH v (4 * RH.1.ΔAC * b.slot + 4 * RH.1.ΔAC)
        (4 * RH.1.ΔAC * b.slot + 6 * RH.1.ΔAC) ∧
      (∃ u, 4 * RH.1.ΔAC * b.slot + 4 * RH.1.ΔAC ≤ u ∧ u < 4 * RH.1.ΔAC * b.slot + 6 * RH.1.ΔAC ∧
        HonestRead RH v u ∧ OnChain epH RH .confirmed v u b .full) ∧
      ReadyRead epH RH v (4 * RH.1.ΔAC * b.slot + 10 * RH.1.ΔAC) ∧
      OnChain epH RH .confirmed v (4 * RH.1.ΔAC * b.slot + 10 * RH.1.ΔAC) b .full := by
  obtain ⟨o, ho, x, hxo, hs, hs1, hk, hbld, -, h8, -, h14, -, -, hv1, hv0, hsend, oe, hoe, he⟩ :=
    b1_facts
  obtain ⟨hprop, hkey, hslot, hsl⟩ := proposed_B1 hkOk ho hxo hs hs1 hk
  obtain ⟨P, hP, hPb⟩ := opt_any he
  simp only [decide_eq_true_eq] at hPb
  have hk3 : 3 < (evs 3).length := lens.1
  refine ⟨hk_valid', hk_noExcuse', hk_admissible', cutH 3, beaconOf x, hprop, ?_, ?_, ?_, ?_,
    ?_, fun v => ⟨?_, ?_, ?_, ⟨8, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · have hb1 : RH.2.key (beaconOf x).acPayload.bid.builder = v1 := Fin.ext hbld
    refine ⟨P, oe, 4, by rw [hslot], by rw [hslot]; decide, honest_H _ _, ?_, envOf_some hP,
      ?_, hPb.2⟩
    · rw [hb1]
      exact ⟨cutH 3 + 3, sendsAt_of (esH_at (hz := 18) (by decide) hk3) hsend,
        by rw [releasesAt_at hkOk (by decide) hk3]; exact hoe⟩
    · change oe.auth = _; rw [hPb.1]; rfl
  · rw [hsl]; exact healthyBatch2 hkOk endOk 4 hv1 hv0
  · rw [hsl]; exact recoveredBatchStart2
  · rw [hsl]; exact healthyBatch2 hkOk endOk 3 hv1 hv0
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hslot]
    exact awakeJoined_of hkOk endOk lens.2.2 (a := 8) (z := 10) (by decide)
      (fun d h1 h2 => by simp only [List.mem_cons, List.not_mem_nil]; omega) v
  · rw [hslot]; decide
  · rw [hslot]; decide
  · exact honestRead_H' (by decide) (by decide)
  · exact onChain_H hkOk endOk (z := 8) (by decide) (h8 v)
  · rw [hslot]; exact readyRead_H (by decide) (by decide)
  · rw [hslot]; exact onChain_H hkOk endOk (z := 14) (by decide) (h14 v)

end Consensus.EpbsGoldilocks.Healthy

end
