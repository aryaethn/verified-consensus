module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import Mathlib.Tactic.Push

/-! # Witnesses for the healthy HEAD walk -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- An early HEAD's own beacon is viable: it has a viable descendant in its cast store,
and the early gate puts its target in the last slot represented in that store. -/
theorem early_emitted_target_viable {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hW : FrameWindow r lo hi M top J)
    {a : HeadVote (Fintype.card V)} {i : Nat} (ha : EmittedAt r a i)
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    (hearly : evtTime r i < slotStart r a.slot + r.1.ΔAC) :
    ∃ p < (eventLog r (r.2.key a.signer) i).length,
      ∃ B ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree,
        B.root = a.target.root ∧ B.slot = a.slot ∧
          (fgBeforeCall r (r.2.key a.signer) i p).IsViable B := by
  have hv := hh.1.1
  have hi := emittedAt_lt_length hv ha
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp ha
  have ht := (head_cast_sends hv hq hqa).2.1
  have hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) := ht ▸ hhon
  obtain ⟨X, hX, hXr, hXs⟩ := early_cast_target_slot hv hq hqa (ht ▸ hearly)
  obtain ⟨B, hB, hBX⟩ := (tally_frame_retained r.2 hv _ i hi q hq).2 hX
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hy
  have hBs : B.slot = a.slot := (congrArg Block.slot hBX).trans hXs
  have hBr : B.root = a.target.root := (congrArg Block.root hBX).trans hXr
  obtain ⟨p, hp, W, hWt, hWV, hBW⟩ := emitted_target_viable_descendant hW hh.1 ha hy hil hih
    (horizon_faults_below_intersection hh.2.2.2.1.1) (hsub hB) hBr
  have hWle : W.slot ≤ a.slot := by
    by_contra! h
    have h' : (a.slot : Int) + 1 ≤ W.slot := by exact_mod_cast h
    have hΔ := r.1.ΔAC_pos
    have hm := mul_le_mul_of_nonneg_left h' (show 0 ≤ 4 * r.1.ΔAC by linarith)
    have hb := slotStart_le_of_held hv hi hWt
    unfold slotStart at hearly
    rw [mul_add, mul_one] at hm
    linarith only [hm, hb, hearly, hΔ]
  have he : B = W := by
    by_contra hn
    have hlt := (Anc.slot_le (honestBlocks_coherent hh.1) hBW).2 hn
    omega
  subst W
  exact ⟨p, hp, B, hWt, hBr, hBs, hWV⟩

/-- **A held viable witness transfers into the cast frame.** At the cast's actual indexed call,
the witness is either already rooted there or inherited from the cast event's pre-cut store. -/
theorem viable_witness_in_window_cast {g lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hW : FrameWindow r lo hi M top J)
    {x y : V} {i j p : Nat} (hp : p < (eventLog r x i).length)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    (hWt : W ∈ (fgBeforeCall r x i p).tree) (hWV : (fgBeforeCall r x i p).IsViable W)
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hheld : (∃ B ∈ q.frame.tree, B.root = W.root) ∨ W ∈ (Reads.atCut r y j).node.fg.tree) :
    eraseBlock W ∈ q.frame.viableHeads := by
  have hv := hh.1.1
  obtain ⟨hSend, hjt, -, -⟩ := head_cast_sends hv hq hqa
  have hy' : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  obtain ⟨e, he, ℓ, hc, -, hframe⟩ := Family.mem_talliesAt_frame hv hq hqa
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  rw [acCall_frame_eq_replay hk hc] at hframe
  have hsub := fgBeforeCall_honestBlocks (p := k) hv hSend.2.1 hy'
  have hco := honestBlocks_coherent hh.1
  have hkeep : W ∈ (fgBeforeCall r y j k).toFrame.tree := by
    rcases hheld with hroot | hpre
    · rw [hframe] at hroot
      obtain ⟨_, ⟨B, hB, rfl⟩, hBW⟩ := hroot
      have he := hco.1 (hsub hB.1)
        (fgBeforeCall_honestBlocks hv (isCall_of_log_index hp).1 hx hWt) hBW
      exact he ▸ hB
    · have htree := (fgBeforeCall_tree_bounds y j k).1 hpre
      have hF := floor_anc_of_frameWindow hW hh.1 hp hkl hx hy' hil hih hjl hjh hWt hWV
        (horizon_faults_below_intersection hh.2.2.2.1.1)
      exact ⟨htree, ProtocolBlocks.anc_of_anc_universe (reachable_fgBeforeCall y j k) hco
        hsub hF htree⟩
  rw [hframe]
  exact ⟨W, ⟨hkeep.1, hkeep.2, isViable_transfer_of_frameWindow hW hh.1 hp hkl hx hy'
    hil hih hjl hjh hWt hkeep.1 hWV⟩, rfl⟩

/-- A same-slot earlier supporter lies in the same slot-aligned frame window as the cast. -/
theorem sameSlot_support_in_frameWindow (hv : (epbsSystem ep V).Valid r)
    {a b : HeadVote (Fintype.card V)} {i j s : Nat} {hi : Time}
    (ha : EmittedAt r a j) (hb : EmittedAt r b i) (hij : i < j) (hs : b.slot = a.slot)
    (hlo : slotStart r s ≤ evtTime r j) (hhi : evtTime r j ≤ hi) :
    slotStart r s ≤ evtTime r i ∧ evtTime r i ≤ hi := by
  have hj := emittedAt_lt_length hv ha
  refine ⟨?_, (Family.evtTime_le_evtTime hv hij.le hj).trans hhi⟩
  have ha' := (emittedAt_time hv ha).2
  have hb' := (emittedAt_time hv hb).1
  change evtTime r j ≤ _ at ha'
  change _ ≤ evtTime r i at hb'
  rw [hs] at hb'
  have hΔ := r.1.ΔAC_pos
  have hsa : s ≤ a.slot := by
    by_contra! h
    have h' : (a.slot : Int) + 1 ≤ s := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left h' (show 0 ≤ 4 * r.1.ΔAC by positivity)
    rw [mul_add, mul_one] at hm
    unfold slotStart at hlo
    linarith only [hm, hlo, ha', hΔ]
  exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hsa)
    (show 0 ≤ 4 * r.1.ΔAC by positivity)).trans hb'

/-- **A rooted early same-slot support target is a current viable head of the cast.** -/
theorem sameSlot_support_viable_in_cast {g hi : Time} {s M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r (slotStart r s) hi M top J)
    {j i : Nat} {a b : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hb : EmittedAt r b i)
    (hij : i < j) (hs : b.slot = a.slot) (he : evtTime r i < slotStart r b.slot + r.1.ΔAC)
    (hjl : slotStart r s ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (hr : ∃ W ∈ q.frame.tree, W.root = b.target.root) :
    ∃ W ∈ q.frame.viableHeads, W.root = b.target.root ∧ W.slot = a.slot := by
  have hv := hh.1.1
  obtain ⟨hil, hih⟩ := sameSlot_support_in_frameWindow hv ha hb hij hs hjl hjh
  obtain ⟨p, hp, W, hWt, hWr, hWs, hWV⟩ := early_emitted_target_viable hh hW hb hil hih he
  obtain ⟨q', hq', hqb, hx⟩ := emittedAt_iff.mp hb
  have hix := (head_cast_sends hv hq' hqb).2.1
  exact ⟨eraseBlock W, viable_witness_in_window_cast hh hW hp (hix ▸ hx) hil hih hWt hWV
    hq hqa hy hjl hjh (Or.inl (hWr.symm ▸ hr)), hWr, hWs.trans hs⟩

/-- A same-slot support target seen in an earlier local read is viable at the cast. The
earlier read's frame can be pruned, but its blocks stay in the local FG tree. -/
theorem sameSlot_support_viable_of_prior_read {g hi : Time} {s M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r (slotStart r s) hi M top J)
    {y : V} {j i k : Nat} {a b : HeadVote (Fintype.card V)}
    (hb : EmittedAt r b k) (hkj : k < j) (hs : b.slot = a.slot)
    (he : evtTime r k < slotStart r b.slot + r.1.ΔAC)
    (hjl : slotStart r s ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    {q p : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt y q.time)
    (hij : i < j) (hp : p ∈ Reads.talliesAt r y i)
    (hr : ∃ B ∈ p.frame.tree, B.root = b.target.root) :
    ∃ W ∈ q.frame.viableHeads, W.root = b.target.root ∧ W.slot = a.slot := by
  have hv := hh.1.1
  have hky := emitted_signer_key hv hq hqa
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨q, hky.symm ▸ hq, hqa, hky.symm ▸ hy⟩
  obtain ⟨hkl, hkh⟩ := sameSlot_support_in_frameWindow hv ha hb hkj hs hjl hjh
  obtain ⟨m, hm, W, hWt, hWr, hWs, hWV⟩ := early_emitted_target_viable hh hW hb hkl hkh he
  obtain ⟨u, hu, hub, hx⟩ := emittedAt_iff.mp hb
  have hkt := (head_cast_sends hv hu hub).2.1
  have hj := emittedAt_lt_length hv ha
  have hi := hij.trans hj
  have hjt := (head_cast_sends hv hq hqa).2.1
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    (hjt ▸ hy) (r.2.point.faultyAt_mono (Family.evtTime_le_evtTime hv hij.le hj) hf)
  obtain ⟨B, hB, hBr⟩ := hr
  obtain ⟨D, hD, hDB⟩ := (tally_frame_retained r.2 hv y i hi p hp).2 hB
  have hDr : D.root = W.root := (congrArg Block.root hDB).trans (hBr.trans hWr.symm)
  have hDW := (honestBlocks_coherent hh.1).1
    (store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hyi hD)
    (fgBeforeCall_honestBlocks hv (isCall_of_log_index hm).1 (hkt ▸ hx) hWt) hDr
  have hpre : W ∈ (Reads.atCut r y j).node.fg.tree :=
    hDW ▸ Family.fg_blocks_mono hv y (Nat.succ_le_of_lt hij) hD
  exact ⟨eraseBlock W, viable_witness_in_window_cast hh hW hm (hkt ▸ hx) hkl hkh hWt hWV
    hq hqa hy hjl hjh (Or.inr hpre), hWr, hWs.trans hs⟩

/-- Before the HEAD deadline the ballot already presents a viable current-slot beacon.
Presentation preserves its root, so no anchor case is needed for these casts. -/
theorem early_cast_walk_beacon_viable {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hW : FrameWindow r lo hi M top J)
    {y : V} {j : Nat} {a : HeadVote (Fintype.card V)} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (he : evtTime r j < slotStart r a.slot + r.1.ΔAC) :
    let sp := Family.params (Reads.atCut r y j)
    ∀ A : State sp.n,
      let x := (AC.walk sp A q.frame q.time false).2.1
      a.target = AC.present x ((AC.beacon sp q.frame x).slot == sp.slot q.time) →
        AC.beacon sp q.frame x ∈ q.frame.viableHeads := by
  intro sp A x hp
  have hv := hh.1.1
  have hky := emitted_signer_key hv hq hqa
  have hjt := (head_cast_sends hv hq hqa).2.1
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨q, hky.symm ▸ hq, hqa, hky.symm ▸ hy⟩
  obtain ⟨m, hm, W, hWt, hWr, -, hWV⟩ := early_emitted_target_viable hh hW ha hjl hjh he
  obtain ⟨B, hB, hBr, -⟩ := early_cast_target_slot hv hq hqa (hjt ▸ he)
  have hWy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hky.symm ▸ (hjt ▸ hy)
  have hV := viable_witness_in_window_cast hh hW hm hWy hjl hjh hWt hWV hq hqa hy hjl hjh
    (Or.inl ⟨B, hB, hBr.trans hWr.symm⟩)
  have hr : W.root = x.root := by
    rw [hWr, hp]
    unfold AC.present
    split <;> rfl
  have hΦ := deadline_cast_frame_ok hv hq hqa
  rw [beacon_of_root sp hΦ.coherent.1 (hΦ.viableHeads_subset hV) hr]
  exact hV

open FGProjection.RunCuts in
/-- A foreign honest HEAD held before a tick was emitted strictly before the tick's time.
It reached the reader in a delivery, and the event order puts same-time deliveries after ticks. -/
theorem foreign_pool_head_before_tick (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} (htick : r.2.events[j]? = some (.tick y t))
    {a : HeadVote (Fintype.card V)} {u : Time} (hforeign : r.2.key a.signer ≠ y)
    (hpool : (a, u) ∈ (Reads.atCut r y j).node.ac.heads)
    (hhon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j)) :
    ∃ i < j, EmittedAt r a i ∧ evtTime r i < t := by
  have hj := (List.getElem?_eq_some_iff.mp htick).1
  rcases head_pool_backed_atCut r y j hpool with hb | hkey
  · obtain ⟨x, hx, hm, hauth⟩ := hb
    have hauth' : x.auth = .signed a.signer (.c1 a.slot) := hauth
    have hsrc := (FGProjection.Calls.held_iff.mp (held_stateBefore r.2 j y)).1 x hx |>.self
    rcases (src_iff r.2).mp hsrc with ⟨k, hkj, O, τ, hd, hxO⟩ | ⟨k, _, τ, hs, hx'⟩
    · have hk := (List.getElem?_eq_some_iff.mp hd).1
      have horder := List.pairwise_iff_getElem.mp hv.sorted k j hk hj hkj
      rw [(List.getElem?_eq_some_iff.mp hd).2, (List.getElem?_eq_some_iff.mp htick).2] at horder
      have hτt : τ < t := horder.resolve_right (by simp [Model.Event.phase])
      have hkt : evtTime r k = τ := Family.evtTime_of hd
      have hτ : τ ≤ r.2.cutTime j := by
        have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
          (k + 1) j hkj hj.le
        change r.2.cutTime (k + 1) ≤ r.2.cutTime j at hmono
        exact hkt ▸ hmono
      obtain ⟨l, hl, τ', hs, hx'⟩ := signed_part_released r.2 hv (Or.inr hd) hxO hauth'
        (fun hf => hhon (r.2.faultyAt_mono hτ hf))
      obtain ⟨i, hi, he⟩ := emittedAt_of_release hv hs hx' hm
      refine ⟨i, (hi.trans hl).trans_lt hkj, he, ?_⟩
      have htime := Family.evtTime_le_evtTime hv (hi.trans hl) hk
      exact htime.trans_lt (hkt.symm ▸ hτt)
    · exact (hforeign (releasesAt_signed r.2 hs hx' hauth')).elim
  · apply (hforeign _).elim
    rw [hkey]
    change r.2.key (r.2.stateBefore j y).st.key = y
    rw [(Family.key_time_queuedHeads r hv y hj.le).1]
    exact r.2.key.apply_symm_apply y

/-- A same-slot honest HEAD in the actual pool of a tick cast is strictly earlier than the
tick. The voting guard excludes an own ballot, and a tick cannot have a delivery source. -/
theorem tick_cast_pool_head_before_deadline (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} (htick : r.2.events[j]? = some (.tick y t))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧ ∀ (b : HeadVote (Fintype.card V)) (u : Time),
      b.slot = a.slot → (b, u) ∈ A.heads →
      r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime j) →
      ∃ i < j, EmittedAt r b i ∧ evtTime r i < t := by
  intro sp
  obtain ⟨A, hA, hlo, hhi, hsrc⟩ := walkInput_of_head_cast_fresh r hv hq ha
  obtain ⟨-, -, hs, -, -, -, hW, -, -, -, -, -, -, -, -, -, hne, -, -⟩ := hA
  have hlt : A.voted < (a.slot : Int) := hs.symm ▸ lt_of_le_of_ne hhi hne
  refine ⟨A, hW, fun b u hbs hpool hhon => ?_⟩
  rcases hsrc (b, u) hpool with hpool | ⟨o, x, he, -⟩ | hguard
  · apply foreign_pool_head_before_tick hv htick _ hpool hhon
    intro hk
    have hj := (List.getElem?_eq_some_iff.mp htick).1
    obtain ⟨i, hi, he⟩ := pool_ballot_emitted hv hj.le hpool hhon
    obtain ⟨p, hp, hp', -⟩ := emittedAt_iff.mp he
    rw [hk] at hp
    have hstart : p ∈ (Reads.atCut r y (i + 1)).node.ac.tallies := by
      unfold Reads.talliesAt at hp
      exact List.mem_of_mem_take (List.mem_reverse.mp hp)
    have grow (k : Nat) (hm : i + 1 ≤ k) : p ∈ (Reads.atCut r y k).node.ac.tallies := by
      induction k, hm using Nat.le_induction with
      | base => exact hstart
      | succ k _ ih =>
        obtain ⟨qs, hqs, -⟩ := Compat.wMoved_iff.mp (wMoved_atCut_succ (r := r) y (j := k))
        rw [hqs]
        exact List.mem_append_right qs ih
    have hguard := (Compat.emitOnce_iff.mp (emitOnce_atCut hv y j hj.le)).2.1
      p (grow j (by omega)) b hp'
    exact (hbs ▸ hguard.trans hlo).not_gt hlt
  · rw [htick] at he
    cases he
  · exact (hbs ▸ hguard).not_gt hlt |>.elim

/-- A tally already recorded by the tick's reader came from a strictly earlier clock.
Restarts record no tallies, the tick is unique, and same-clock deliveries follow ticks. -/
theorem prior_reader_tally_before_tick (hv : (epbsSystem ep V).Valid r)
    {y : V} {i j : Nat} {t : Time} (hij : i < j)
    (htick : r.2.events[j]? = some (.tick y t))
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r y i) : evtTime r i < t := by
  have hj := (List.getElem?_eq_some_iff.mp htick).1
  have hi := hij.trans hj
  have he := List.getElem?_eq_getElem hi
  have hn := talliesAt_node hp _ he
  have ho := List.pairwise_iff_getElem.mp hv.sorted i j hi hj hij
  rw [(List.getElem?_eq_some_iff.mp htick).2] at ho
  rw [Family.evtTime_of he]
  cases hw : r.2.events[i] with
  | tick v w =>
    rw [hw] at hn ho
    change v = y at hn
    subst v
    rcases ho with h | ⟨h, -⟩
    · exact h
    · change w = t at h
      subst w
      have heq := hw.trans (List.getElem?_eq_some_iff.mp htick).2.symm
      exact (hij.ne ((List.Nodup.getElem_inj_iff hv.nodup).mp heq)).elim
  | deliver v o w =>
    rw [hw] at ho
    exact ho.resolve_right (by simp [Model.Event.phase])
  | restart v w =>
    rw [hw] at hn
    change v = y at hn
    subst v
    have h := Family.atCut_succ_restart_tallies y (he.trans (congrArg some hw))
    unfold Reads.talliesAt at hp
    dsimp only at hp
    rw [h, Nat.sub_self, List.take_zero, List.reverse_nil] at hp
    exact (List.not_mem_nil hp).elim

open Classical in
/-- A prior optimistic writer supplies an honest HEAD at a resolved root before the cast tick.
Only the writer's event must precede the cast tick; its supporter may be emitted at that event. -/
theorem prior_optimistic_support_before_tick (hv : (epbsSystem ep V).Valid r)
    {y : V} {i j : Nat} {t : Time} (hij : i < j)
    (htick : r.2.events[j]? = some (.tick y t))
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r y i) (hk : p.kind = .optimistic)
    (hy : r.2.point.HonestAt y (r.2.cutTime (i + 1)))
    (hF : 2 * ((r.2.sel (.c1 p.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats)
    {x : Node} (hx : Compat.Confirms (Family.params (Reads.atCut r y i)) p x) :
    ∃ b m, m ≤ i ∧ EmittedAt r b m ∧ b.slot = p.slot ∧ evtTime r m < t ∧
      RunExtends r x b.target ∧ ∃ B ∈ p.frame.tree, B.root = b.target.root := by
  have hi := hij.trans (List.getElem?_eq_some_iff.mp htick).1
  have he := List.getElem?_eq_getElem hi
  have hih : r.2.cutTime (i + 1) ≤ r.2.horizon := by
    rw [show r.2.cutTime (i + 1) = evtTime r i from rfl, Family.evtTime_of he]
    exact (hv.in_horizon _ (List.mem_of_getElem? he)).2
  obtain ⟨hQ, hS⟩ := optimistic_quorum hk hx
  obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv y hp hk)
  let S := (optimisticSupporters p x).image Ballot.signer
  let F := (r.2.sel (.c1 p.slot)).filter
    (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hseat : S ⊆ r.2.sel (.c1 p.slot) := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    obtain ⟨u, hu, hs⟩ := hpool b (hS b hb).1
    exact hs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv y (i + 1))).2 _ hu
  have hF' : 2 * (r.2.sel (.c1 p.slot) ∩ F).card < min (Fintype.card V) ep.headSeats := by
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact hF
  obtain ⟨k, hk', hkF⟩ := Compat.half_quorum_honest hseat (by
    change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card at hQ
    omega) hF'
  have hhon : r.2.point.HonestAt (r.2.key k) (r.2.cutTime (i + 1)) := fun hf =>
    hkF (Finset.mem_filter.mpr ⟨hseat hk', fun h => h (r.2.point.faultyAt_mono hih hf)⟩)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
  obtain ⟨u, hu, hs⟩ := hpool b (hS b hb).1
  obtain ⟨m, hm, hbe⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hi) hu hhon
  exact ⟨b, m, by omega, hbe, hs,
    (Family.evtTime_le_evtTime hv (by omega) hi).trans_lt
      (prior_reader_tally_before_tick hv hij htick hp),
    runExtends_of_tally hv hi hy hp (hS b hb).2, (mem_optimisticSupporters.mp hb).2.2⟩

open Goldilocks.AC (ACParams) in
/-- A retained unlocked lock is below its whole-frame domain clip, unless it fell to the floor. -/
theorem unlocked_lock_domain_clip {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}
    {V : Declaration sp.n Node} {batch : Nat} {l : Lock}
    (hl : l ∈ (AC.unlock sp A Φ t V batch).locks) :
    l.target = ⟨Φ.F.root, .pending⟩ ∨ ∃ x, AC.domain sp A Φ Φ.tree x ∧ Extends Φ l.target x := by
  obtain ⟨k, hk, -, -, -, hkeep, hmove⟩ := AC.unlock_locks hl
  obtain ⟨-, -, -, -, -, -, -, hx, -⟩ := AC.mem_live hk
  rcases lt_or_ge k.slot batch with h | h
  · rcases hmove h with hf | ⟨x, rfl, -, hpath, -⟩
    · exact Or.inl hf
    · exact Or.inr ⟨k.target, hx, hpath⟩
  · exact Or.inr ⟨k.target, hx, hkeep h ▸ .refl⟩

end Consensus.EpbsGoldilocks

end
