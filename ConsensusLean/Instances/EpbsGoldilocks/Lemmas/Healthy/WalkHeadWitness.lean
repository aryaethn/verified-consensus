module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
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

end Consensus.EpbsGoldilocks

end
