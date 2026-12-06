module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowPendingAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalAboveVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowProposerSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- In a served warm window, later honest ballots carry the beacon line of every
written lock whose slow case has a holding cut. No early seed or status carry is needed. -/
theorem ballotAbove_writtenAnyHeld_warm {g z : Time} {s₀ M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g z)
    (hzH : z ≤ r.2.horizon) (hW : FrameWindow r (slotStart r s₀) z M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) :
    ∀ l n, WrittenAnyHeld r (s₀ + ep.k) z l n → ∀ a j, EmittedAt r a j →
      r.2.cutTime (j + 1) ≤ z → l.slot < a.slot → BallotAbove r l.target.root a := by
  intro l n hl a j ha hjz hs
  let _ : Nonempty V := ⟨r.2.key a.signer⟩
  let σ := s₀ + ep.k
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  have hmono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by positivity)
  have hσ1 : 1 ≤ σ := by dsimp [σ]; omega
  have hlo : slotStart r s₀ ≤ slotStart r σ := hmono (Nat.le_add_right _ _)
  have hg₀ : g ≤ slotStart r s₀ := by linarith only [hg, hΔ, le_max_left g 0]
  have hgσ : g ≤ slotStart r (σ - 1) := hg₀.trans (hmono (by dsimp [σ]; omega))
  have hCH := committeeHonestHalf_of_healthy_gst hh.1.1 hh.2.2 (hg₀.trans hlo)
  have hQ : ∀ l n, WrittenAnyHeld r σ z l n → WrittenAny r σ z l n := fun _ _ h => h.1
  exact ballotAbove_of_writtenAny_pendingAnchor hh.1.1 hh.1.2 hn hzH hh.2.2 hCH hσ1 hgσ hQ
    (fgAtCast_of_writtenAny hh.1.1 hh.1.2 hW hh.1
      (horizon_faults_below_intersection hh.2.2.2.1.1) hn hzH hh.2.2 hCH hσ1 hgσ hlo le_rfl hQ)
    (confWalkDomainPending_of_writtenAny_warm hh hn hzH hW hCH hσ1 hgσ hlo le_rfl hQ)
    (fun _ _ h _ hP hPr _ _ he hj hlt hp _ hq hqa _ _ hd hF =>
      pendingAnchor_of_writtenAnyHeld hh hn hzH hg h hP hPr he hj hlt hp hq hqa hd hF)
    l n hl a j ha hjz hs

/-- Later honest ballots extend the fixed effective target of every written lock
whose slow case has saved rows at an honest holding cut. -/
abbrev X1Eff (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) : Prop :=
  ∀ l n, WrittenAnyHeld r σ z l n → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
    l.slot < a.slot → RunExtends r (effTarget r l) a.target

/-- Demoted and genuine PENDING targets need only beacon ancestry. The status step
is used only when the effective target keeps a non-PENDING raw target. -/
theorem x1Eff_of_beacon_and_status (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} {z : Time}
    (hBeacon : ∀ l n, WrittenAnyHeld r σ z l n → ∀ a j, EmittedAt r a j →
      r.2.cutTime (j + 1) ≤ z → l.slot < a.slot → BallotAbove r l.target.root a)
    (hStatus : ∀ l n, WrittenAnyHeld r σ z l n → SupportersChoseTarget r l →
      l.target.status ≠ .pending → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
        l.slot < a.slot → RunExtends r l.target a.target) : X1Eff r σ z := by
  classical
  intro l n hl a j ha hjz hs
  have hp := ballotAbove_pending hv hnc (hBeacon l n hl a j ha hjz hs)
  by_cases hChosen : SupportersChoseTarget r l
  · rw [effTarget_eq_of_chosen hChosen]
    by_cases hst : l.target.status = .pending
    · rwa [← hst] at hp
    · exact hStatus l n hl hChosen hst a j ha hjz hs
  · rw [effTarget_def, ite_eq_right hChosen]
    exact hp

/-- An older fast lock in a served warm window lies on the proposal's beacon line. -/
theorem olderFastBeaconCarry_of_window_warm {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r k Q)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot ≤ N) : OlderFastBeaconCarry r Q := by
  let z := slotStart r N + 2 * r.1.ΔAC
  let σ := s₀ + ep.k
  let w := r.2.key Q.proposer
  let _ : Nonempty V := ⟨w⟩
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  have hmono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by positivity)
  have hQz : slotStart r Q.slot ≤ z := by dsimp [z]; linarith only [hmono hQN, hΔ]
  have hσ1 : 1 ≤ σ := by dsimp [σ]; omega
  have hgσ : g ≤ slotStart r (σ - 1) := by
    have h := hmono (show s₀ ≤ σ - 1 by dsimp [σ]; omega)
    linarith only [h, hg, le_max_left g 0, hΔ]
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.2.2 (hgσ.trans (hmono (Nat.sub_le σ 1)))
  have hz := hNb.trans hb
  have hn' : NetService r g z :=
    ⟨hn.deltaF, fun x i m hx hm y j hy hc hj => hn.message x i m hx hm y j hy hc (hj.trans hNb),
      fun x i B hx hB y j hy hc hj => hn.block x i B hx hB y j hy hc (hj.trans hNb),
      fun x i a hx ha y j hy hc hj => hn.signedRow x i a hx ha y j hy hc (hj.trans hNb)⟩
  have hpos : 0 < Q.slot := by omega
  have htime := Proposed.evtTime_eq_slotStart hQ.1
  have hw : r.2.point.HonestAt w (evtTime r k) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (htime.trans_le (le_add_of_nonneg_right hΔ.le)) hf)
  obtain ⟨p, _, he, -⟩ := proposal_call_logged hQ.1 hpos
  have hklen := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hcut : HonestCut r w k := ⟨hklen.le, fun hf =>
    hw (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ k) hklen) hf)⟩
  have hcoh := honestBlocks_coherent hh.1
  rw [olderFastBeaconCarry_iff]
  intro v n hnlen hvn hnt l hl hf hrecent hgap
  change Q.slot - ep.k ≤ l.slot at hrecent
  obtain ⟨v₀, i₀, q₀, x₀, hW₀, hko, hfw⟩ := lock_writer_atCut_fast hv hnlen hvn hl
  have hWritten : WrittenAnyHeld r σ z l n :=
    ⟨⟨⟨v₀, i₀, q₀, x₀, hW₀, hko, hfw⟩, by dsimp [σ]; omega, hnlen, hnt.le.trans hQz⟩,
      fun hs => by simp [hf] at hs⟩
  obtain ⟨-, a, j, hjn, ha, has, -, hab, -⟩ :=
    writtenAny_counted hv hnc hn' hz hh.2.2 hCH hσ1 hgσ hWritten.1
  obtain ⟨P, hP, hPr, T, hT, hTr, hPT⟩ := ballotAbove_iff.mp hab
  have hAge : P.slot + 1 < Q.slot := by
    have ht := (honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j ha T hT hTr).1
    have slotLe {X Y : Beacon (Fintype.card V)} (h : Anc (HonestBlocks r) X Y) :
        X.slot ≤ Y.slot := by
      induction h with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans (hcoh.2 _ h.1 _ h.2.1 h.2.2).le
    have := slotLe hPT
    omega
  have hjz : evtTime r j ≤ z :=
    (cutTime_le hv (Nat.succ_le_of_lt hjn) hnlen).trans (hnt.le.trans hQz)
  have hlo : s₀ ≤ a.slot := by
    have := hWritten.1.2.1
    dsimp [σ] at this
    omega
  have hjlo := (hmono hlo).trans (emittedAt_time hv ha).1
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp ha
  have haj := (head_cast_sends hv hq hqa).2.1 ▸ hhon
  have hm := horizon_faults_below_intersection hh.2.2.2.1.1
  obtain ⟨p', hp', W, hW', hWV, hTW⟩ :=
    emitted_target_viable_descendant hW hh.1 ha haj hjlo hjz hm hT hTr
  have hLine := lineHeight_of_viable hW hh.1 hp' haj hjlo hjz hW' hWV
  have hV := proposal_holds_cast_witness hh hn' hW hg hQ hQN ha (by omega) hlo hLine hp' hW'
  have hRun : RunExtends r ⟨l.target.root, .pending⟩ ⟨Q.root, .pending⟩ :=
    proposal_above_of_prevSlot_votes_warm hh hn' hz hW hg hQ hwarm hQN
      (fun c i hc hcs hic => ballotAbove_pending hv hnc
        (ballotAbove_writtenAnyHeld_warm hh hn' hz hW hg l n hWritten c i hc
          (hic.trans hQz) (by omega)))
      (proposal_frame_or_floor_of_viable_witness hh.1 hpos hcut hP hPr hAge
        (hPT.trans hTW) (fun h => (h rfl).elim) hV)
  obtain ⟨B, -, hext⟩ := runExtends_iff.mp hRun
  rw [← hPr] at hext
  obtain ⟨Q', hQ', hQr, hPQ'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hcoh.1 hP hext
  exact ⟨P, hP, hPr, (hcoh.1 hQ' (honestProposal_mem_honestBlocks hv hnc hQ hpos) hQr) ▸ hPQ'⟩

/-- Fast lock carry from an honest logged pre-state in a served warm window, without a seed. -/
theorem windowFastCarry_of_window_warm {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} : WindowFastCarry r g b s₀ N M top J := by
  apply windowFastCarry_of_proposerCover
  apply windowProposerCoverSupply_of_ballotAncestry
  intro hh hn _ hb hW hg hNb y j p e hy he hjw hjhi l hl hf hs
    P hP hPr w k q e' ℓ hw he' hcut hcall hk hkN _ hviable s hslot
  let z := slotStart r N + 2 * r.1.ΔAC
  let sj := (Family.params (Reads.atCut r y j)).slot (evtTime r j)
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hjlen := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hj0 : 0 ≤ evtTime r j := by
    rw [Family.evtTime_of (List.getElem?_eq_getElem hjlen)]
    exact (hv.in_horizon _ (List.getElem_mem hjlen)).1
  have hsj : s₀ + 2 * ep.k ≤ sj := by
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j))
      hj0 (↑(s₀ + 2 * ep.k) : Int)).mp hjw
  obtain ⟨_, ht0, _, _, _⟩ := proposal_call_read he' hcut hcall
  have hsk : sj + 2 ≤ s + 1 := by
    rw [← hslot]
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w k))
      ht0.le (↑(sj + 2) : Int)).mp hk
  obtain ⟨v, i, t, x, hwr, _⟩ := entry_fastLock_writer hv hy he hl hf
  have hlts := slotStart_le_of_writtenBy hv hwr
  have hij := (writtenBy_iff.mp hwr).1
  have hlj : l.slot ≤ sj := by
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j))
      hj0 (l.slot : Int)).mp (hlts.trans (cutTime_le hv (by omega) hjlen))
  change sj ≤ l.slot + 2 at hs
  have hKz : evtTime r k ≤ z := by dsimp [z]; linarith only [hkN, hΔ]
  have hn' : NetService r g z :=
    ⟨hn.deltaF, fun x i m hx hm y j hy hc hj => hn.message x i m hx hm y j hy hc (hj.trans hNb),
      fun x i B hx hB y j hy hc hj => hn.block x i B hx hB y j hy hc (hj.trans hNb),
      fun x i a hx ha y j hy hc hj => hn.signedRow x i a hx ha y j hy hc (hj.trans hNb)⟩
  have hWritten : WrittenAnyHeld r (s₀ + ep.k) z l (j + 1) :=
    ⟨writtenAny_of_writtenLock (writtenLock_of_entry hv hy he hl hf (by omega) hjhi),
      fun h => by simp [hf] at h⟩
  have hAbove : ∀ a i, EmittedAt r a i → a.slot = s → r.2.cutTime (i + 1) ≤ z →
      RunExtends r ⟨P.root, .pending⟩ a.target := by
    intro a i ha has hi
    rw [hPr]
    exact ballotAbove_pending hv hnc
      (ballotAbove_writtenAnyHeld_warm hh hn' (hNb.trans hb) hW hg l (j + 1) hWritten
        a i ha hi (by omega))
  refine ⟨fun a i ha has hi => hAbove a i ha has (hi.trans hKz), ?_⟩
  intro a i ha has _ D hD hDr
  have hti : evtTime r i ≤ z := by
    have ht := (emittedAt_time hv ha).2
    rw [has] at ht
    have hstart : slotStart r (s + 1) ≤ evtTime r k :=
      (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w k)) ht0.le
        (↑(s + 1) : Int)).mpr (by exact_mod_cast hslot.ge)
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hstart
    change evtTime r i ≤ 4 * r.1.ΔAC * s + r.1.ΔAC at ht
    linarith only [hstart, ht, hKz, hΔ]
  have hcoh := honestBlocks_coherent hh.1
  obtain ⟨B, -, hE⟩ := runExtends_iff.mp (hAbove a i ha has hti)
  obtain ⟨D', hD', hr, hPD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hcoh.1 hP hE
  obtain rfl : D' = D := hcoh.1 hD' hD (hr.trans hDr.symm)
  have hframe := acCall_frame_eq_replay he' hcut
  have hq := (List.getElem?_eq_some_iff.mp he').1
  have hsub := fgBeforeCall_honestBlocks hv (isCall_of_log_index hq).1 hw (p := q)
  have hFP := hframe ▸ hviable.2.1
  have hF := (fgBeforeCall_mono (r := r) w k (Nat.zero_le q)).2
  have hF' : Anc (HonestBlocks r) (Reads.atCut r w k).node.fg.F (fgBeforeCall r w k q).F :=
    Anc.mono hsub hF
  exact hF'.trans ((Anc.mono (fun _ h => hsub h.1) hFP).trans hPD)

end Consensus.EpbsGoldilocks

end
