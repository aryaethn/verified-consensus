module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowPendingAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalAboveVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks Family in
/-- The warm slow-lock carry over effective targets. The later-ballot premise is X1Eff.
A demoted target uses beacon ancestry from a counted ballot; a resolved target uses the
held status witness, which relays the actual chooser when one exists. -/
theorem olderSlowCarryEff_of_window_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : HonestProposal r i C)
    (hwarm : s₀ + 2 * ep.k ≤ C.slot) (hCN : C.slot ≤ N)
    (hCarry : ∀ l n, WrittenAnyHeld r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC →
        l.slot < a.slot → RunExtends r (effTarget r l) a.target) : OlderSlowCarryEff r C := by
  let z := slotStart r N + 2 * r.1.ΔAC
  let s := C.slot - 1
  let y := r.2.key C.proposer
  let _ : Nonempty V := ⟨y⟩
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  have hCz : slotStart r C.slot ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [mono hCN, hΔ]
  have hpos : 0 < C.slot := by omega
  have htime : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1.1]; rfl
  have hy : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    hC.2 (r.2.point.faultyAt_mono (htime.trans_le (le_add_of_nonneg_right hΔ.le)) hf)
  obtain ⟨p, _, he, -⟩ := proposal_call_logged hC.1 hpos
  have hi := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hcut : HonestCut r y i := ⟨hi.le, fun hf =>
    hy (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ i) hi) hf)⟩
  obtain ⟨hσ, hgσ, hgσ', hCH⟩ := windowFloor_at hh hg (Nat.le_add_right s₀ ep.k)
  have hstep : slotStart r C.slot = slotStart r s + 4 * r.1.ΔAC := by
    conv_lhs => rw [show C.slot = s + 1 by dsimp [s]; omega]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hsz : slotStart r s + 3 * r.1.ΔAC ≤ z := by linarith only [hstep, hCz, hΔ]
  have hsh : slotStart r s ≤ r.2.horizon := by linarith only [hsz, hb, hΔ]
  have hs : s₀ + ep.k ≤ s := by dsimp [s]; omega
  obtain ⟨k, hk, hkh⟩ := exists_honest_seat hv hCH hs hsh Fintype.card_pos
  obtain ⟨c, jc, hc, -, hcs⟩ := honest_seat_casts hv hb hh.2.2.2.1.2 s
    (hσ.trans hs) (hgσ'.trans (mono (by dsimp [s]; omega))) hsz k hk hkh
  have hcz : r.2.cutTime (jc + 1) ≤ z := by
    have ht := (emittedAt_time hv hc).2
    rw [hcs] at ht
    change r.2.cutTime (jc + 1) ≤ slotStart r s + r.1.ΔAC at ht
    linarith only [ht, hsz, hΔ]
  refine olderSlowCarryEff_iff.mpr ?_
  intro v n hn hvn hnt l hl hslow hkl hl2
  change C.slot - ep.k ≤ l.slot at hkl
  obtain ⟨w, j, q, x, hw, hk, -⟩ := slowLock_regular_writer hv hn hvn hl hslow
  have hWritten : WrittenAny r (s₀ + ep.k) z l n :=
    ⟨⟨w, j, q, x, hw, fun h => absurd (hk.symm.trans h) (by decide),
      fastWriter_iff.mpr fun _ hf => absurd hf (by simp [hslow])⟩,
      by omega, hn, hnt.le.trans hCz⟩
  obtain ⟨⟨P, hP, hPr⟩, a, ja, hja, ha, has, -, habove, -⟩ :=
    writtenAny_counted hv hh.1.2 hnet hb hh.2.2 hCH hσ hgσ hWritten
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp habove
  have hcoh := honestBlocks_coherent hh.1
  have hRP : R = P := hcoh.1 hR hP (hRr.trans hPr.symm)
  subst R
  have hPr' : P.root = (effTarget r l).root := hPr.trans effTarget_root.symm
  have hAge : P.slot + 1 < C.slot := by
    have ht := (honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hh.1.2) a ja ha T hT hTr).1
    have slotLe {X Y : Beacon (Fintype.card V)} (h : Anc (HonestBlocks r) X Y) :
        X.slot ≤ Y.slot := by
      induction h with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans (hcoh.2 _ h.1 _ h.2.1 h.2.2).le
    have hle := slotLe hRT
    omega
  have hwitness : ∃ W, W ∈ (fgBeforeCall r y i 0).toFrame.viableHeads ∧
      Anc (HonestBlocks r) P W ∧ ((effTarget r l).status ≠ .pending →
        W = P ∨ RunExtends r (effTarget r l) ⟨W.root, .pending⟩) := by
    by_cases hst : (effTarget r l).status = .pending
    · have hAz : evtTime r ja ≤ z :=
        (cutTime_le hv (Nat.succ_le_of_lt hja) hn).trans (hnt.le.trans hCz)
      obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp ha
      have hay := (head_cast_sends hv hq hqa).2.1 ▸ hhon
      have hAl := (mono (show s₀ ≤ a.slot by have := hWritten.2.1; omega)).trans
        (emittedAt_time hv ha).1
      have hm := horizon_faults_below_intersection hh.2.2.2.1.1
      obtain ⟨p', hp', W, hW', hWV, hTW⟩ :=
        emitted_target_viable_descendant hW hh.1 ha hay hAl hAz hm hT hTr
      have hLine := lineHeight_of_viable hW hh.1 hp' hay hAl hAz hW' hWV
      exact ⟨W, proposal_holds_cast_witness hh hnet hW hg hC hCN ha (by omega)
        (by have := hWritten.2.1; omega) hLine hp' hW', hRT.trans hTW, fun h => (h hst).elim⟩
    obtain ⟨W, hLine, -, ⟨k', hkj, hHeld, -⟩, href⟩ :=
      olderSlowHeldWitness_of_window_warm hh hnet hb hW hg hWritten hst hP hPr' hc hcz
        (by dsimp [s] at hcs; omega)
    obtain ⟨q, hq, hqc, _⟩ := emittedAt_iff.mp hc
    obtain ⟨u, _, _, hu, -, -, -⟩ := cast_call_store hv hq hqc
    have hu0 := (Nat.zero_le u).trans_lt (List.getElem?_eq_some_iff.mp hu).1
    have hV := proposal_holds_cast_witness hh hnet hW hg hC hCN hc
      (by dsimp [s] at hcs; omega) (by dsimp [s] at hcs; omega) hLine hu0
      (held_atCut_mono _ hkj hHeld)
    refine ⟨W, hV, ?_, fun _ => href⟩
    rcases href with rfl | hpath
    · exact .refl
    have hWh := store_subset_honestBlocks hv hcut.1 hcut.2 hV.1
    obtain ⟨G, -, hE⟩ := runExtends_iff.mp hpath
    have hx : effTarget r l = ⟨P.root, (effTarget r l).status⟩ := by rw [hPr']
    rw [hx] at hE
    obtain ⟨W', hW', hWr, hPW'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hcoh.1 hP hE
    exact hcoh.1 hW' hWh hWr ▸ hPW'
  obtain ⟨W, hV, hPW, hRef⟩ := hwitness
  exact proposal_above_of_prevSlot_votes_warm hh hnet hb hW hg hC hwarm hCN
    (fun a j ha hs hj => hCarry l n ⟨hWritten, fun _ => heldLock_iff.mpr ⟨v, hn, hvn, hl⟩⟩
      a j ha (hj.trans hCz) (by omega))
    (proposal_frame_or_floor_of_viable_witness hh.1 hpos hcut hP hPr' hAge hPW hRef hV)

end Consensus.EpbsGoldilocks

end
