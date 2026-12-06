module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.EarlySeed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusParts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.PreFloorLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerCoverVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerFloorVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem entry_fastLock_slot_le (hv : (epbsSystem ep V).Valid r)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (hy : r.2.point.HonestAt y (evtTime r j)) (he : (eventLog r y j)[p]? = some e)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true) (hj0 : 0 ≤ evtTime r j) :
    l.slot ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) := by
  obtain ⟨_, k, _, _, hW, _⟩ := entry_fastLock_writer hv hy he hl hf
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hkj := (writtenBy_iff.mp hW).1
  exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j))
    hj0 (l.slot : Int)).mp ((slotStart_le_of_writtenBy hv hW).trans
      (cutTime_le hv (show k + 1 ≤ j + 1 by omega) hj))

private theorem runExtends_votes_of_window {g b : Time} {s₀ N M : Nat}
    {top : Prop} {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {iB : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r iB B)
    (hB₀ : s₀ ≤ B.slot) (hheads : HeadsTargetProposal r B)
    (hD : StatusDomainInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    {l : Lock} {n : Nat} (hl : WrittenLock r B.slot (slotStart r N + 2 * r.1.ΔAC) l n)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root) :
    ∀ a i, EmittedAt r a i → r.2.cutTime (i + 1) ≤ slotStart r N + 2 * r.1.ΔAC →
      l.slot < a.slot → RunExtends r ⟨P.root, .pending⟩ a.target := by
  have hv := hh.1.1
  have hn' : NetService r g (slotStart r N + 2 * r.1.ΔAC) :=
    ⟨hn.deltaF, fun x i m hx hm y j hy hc hj => hn.message x i m hx hm y j hy hc (hj.trans hNb),
      fun x i B hx hB y j hy hc hj => hn.block x i B hx hB y j hy hc (hj.trans hNb),
      fun x i a hx ha y j hy hc hj => hn.signedRow x i a hx ha y j hy hc (hj.trans hNb)⟩
  let _ : Nonempty V := ⟨r.2.key B.proposer⟩
  obtain ⟨hσ1, hgσ, _, hCH⟩ := seedFloor_of_window hh hg hB₀
  have hz := hNb.trans hb
  have hlo : slotStart r s₀ ≤ slotStart r B.slot :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hB₀) (by linarith only [r.1.ΔAC_pos])
  have hFG := fgAtCast_writtenAny hv hh.1.2 hW hh.1
    (horizon_faults_below_intersection hh.2.2.2.1.1) hn' hz hh.2.2 hCH hσ1 hgσ hlo le_rfl
  have hDom := confWalkDomainPending_writtenAny hh hn' hz hCH hW hg le_rfl
    ⟨iB, B, hB, hheads, hB₀, le_rfl⟩
  have hAnc := confAnchorPendingNode_writtenAny hh hn' hz hCH hσ1 hgσ
    (preFloorCasterLocks_of_frameWindow hh hn hb le_rfl hW hg hNb hB hB₀ hheads)
  have hSt := statusCarryStepIH_writtenAny hh hn' hz hW hg hB hB₀ hheads hD
    (statusReadyInput_writtenAny hh hn' hz hCH hσ1 hgσ)
  intro a i ha hi hlt
  obtain ⟨R, hR, hRr, T, _, hTr, hRT⟩ := ballotAbove_iff.mp
    (runExtends_writtenAnyIH hv hh.1.2 hn' hz hh.2.2 hCH hσ1 hgσ hFG hDom hAnc hSt
      l n (writtenAny_of_writtenLock hl) a i ha hi hlt).1
  have hc := heldBlocks_coherent hv hh.1.2
  obtain rfl : R = P := hc.1 (honestBlocks_subset_held hR) (honestBlocks_subset_held hP)
    (hRr.trans hPr.symm)
  have h := runExtends_pending_of_anc (honestChildBinds hv hh.1.2) hR hRT a.target.status
  rw [hTr] at h
  exact h

private theorem proposerCover_of_votes {g b : Time} (hh : HealthyRun r g) (hn : NetService r g b)
    (hb : b ≤ r.2.horizon) {w : V} {k q s : Nat}
    {e : LogEntry (Family.params (Reads.atCut r w k))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r w k)))}
    (he : (eventLog r w k)[q]? = some e) (hcut : e.cut = .ac ℓ) (hcall : ℓ.call = .proposal)
    (hw : r.2.point.HonestAt w (evtTime r k)) (hz : evtTime r k ≤ b)
    (ht : evtTime r k = slotStart r (s + 1))
    (hslot : (Family.params (Reads.atCut r w k)).slot (evtTime r k) = s + 1)
    (hs : 0 < s) (hgs : g ≤ slotStart r (s - 1))
    {P : Beacon (Fintype.card V)} (hP : P ∈ ℓ.frame.tree)
    (habove : ∀ a i, EmittedAt r a i → a.slot = s → r.2.cutTime (i + 1) ≤ evtTime r k →
      RunExtends r ⟨P.root, .pending⟩ a.target)
    (hFB : ∀ a i, EmittedAt r a i → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Anc (HonestBlocks r) (Reads.atCut r w k).node.fg.F B) :
    ∃ seats honest, WindowProposerCover (sp := Family.params (Reads.atCut r w k))
      (eraseState e.acPre) (eraseFrame ℓ.frame) (evtTime r k) (eraseBlock P) seats honest := by
  let _ : Nonempty V := ⟨w⟩
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hbefore {a i} (ha : EmittedAt r a i) (has : a.slot = s) :
      r.2.cutTime (i + 1) ≤ evtTime r k := by
    have ht' := (emittedAt_time hv ha).2
    rw [has] at ht'
    rw [ht, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [ht', hΔ]
  have hg' := hgs.trans (show slotStart r (s - 1) ≤ slotStart r s from
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le s 1)) (by linarith only [hΔ]))
  have hdeadline : slotStart r s + r.1.ΔAC ≤ r.2.horizon := by
    have hts : slotStart r (s + 1) = slotStart r s + 4 * r.1.ΔAC := by
      simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [ht, hts, hz, hb, hΔ]
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := s) hg'
  have hrs := restarts_le_of_healthy hv hh.2.2 hg' w k
  have hPΦ : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = P.root :=
    ⟨eraseBlock P, ⟨P, hP, rfl⟩, rfl⟩
  obtain ⟨hsub, hmaj, hsize, hpart, hvotes⟩ := proposerCover_committee_of_votes hv hh.1.2 hn
    he hcut hcall hw hz hslot hrs hg' hF
    (fun m hm hmh => by
      obtain ⟨a, i, ha, ham, has, -⟩ := honest_seat_casts_by hv hh.2.2.2.1.2 hs hgs
        hdeadline hm hmh
      exact ⟨a, i, ha, ham, has⟩)
    hFB (fun _ _ ha _ _ _ => emitted_target_shape hv hh.1.2 ha) hPΦ
    (fun a i ha has _ => habove a i ha has (hbefore ha has))
  have hprefix := proposal_prefix_slot_lt hv he hcut hcall hslot hP
  exact ⟨_, _, windowProposerCover_iff.mpr ⟨hprefix, hsub, hmaj, hsize, hpart, hvotes,
    proposerCover_liveLocks_of_votes hv hh.1.2 he hcut hcall hw hslot hF hPΦ habove⟩⟩

/-- Supply the logged proposer cover from the previous-slot ballot ancestry: each such ballot
by the proposal extends the warm fast lock's PENDING prefix, and every horizon-honest such
ballot targets a descendant of the proposer's at-cut floor. The votes, committee cover,
strict slot bound, and recent live-lock comparisons are derived from those inputs. -/
theorem windowProposerCoverSupply_of_ballotAncestry {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)}
    (ancestry : HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ y j (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
        r.2.point.HonestAt y (evtTime r j) → (eventLog r y j)[p]? = some e →
        slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
        ∀ l ∈ e.acPre.locks, l.fast →
          (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2 →
          ∀ P ∈ HonestBlocks r, P.root = l.target.root →
            ∀ (w : V) (k q : Nat) (e' : LogEntry (Family.params (Reads.atCut r w k)))
              (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r w k)))),
              r.2.point.HonestAt w (evtTime r k) →
              (eventLog r w k)[q]? = some e' → e'.cut = .ac ℓ → ℓ.call = .proposal →
              slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤
                evtTime r k →
              evtTime r k ≤ slotStart r N → ¬ Anc (HonestBlocks r) P ℓ.frame.F →
              P ∈ ℓ.frame.viableTree ℓ.frame.tree →
              ∀ s, (Family.params (Reads.atCut r w k)).slot (evtTime r k) = s + 1 →
                (∀ a i, EmittedAt r a i → a.slot = s → r.2.cutTime (i + 1) ≤ evtTime r k →
                    RunExtends r ⟨P.root, .pending⟩ a.target) ∧
                (∀ a i, EmittedAt r a i → a.slot = s →
                  r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
                  ∀ B ∈ HonestBlocks r, B.root = a.target.root →
                    Anc (HonestBlocks r) (Reads.atCut r w k).node.fg.F B)) :
    WindowProposerCoverSupply r g b s₀ N M top J := by
  classical
  apply windowProposerCoverSupply_iff.mpr
  intro hh hn hc hb hW hg hNb y j p e hy he hjw hjhi l hl hf hs P hP hPr
    w k q e' ℓ hw he' hcut hcall _ d h _ hk hkN hfloor hviable
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [hΔ])
  obtain ⟨_, ht0, htm, -, -⟩ := proposal_call_read he' hcut hcall
  let sj := (Family.params (Reads.atCut r y j)).slot (evtTime r j)
  let sk := (Family.params (Reads.atCut r w k)).slot (evtTime r k)
  have hj0 : 0 ≤ evtTime r j := by
    have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
    rw [Family.evtTime_of (List.getElem?_eq_getElem hj)]
    exact (hv.in_horizon _ (List.getElem_mem hj)).1
  have hsj : s₀ ≤ sj := by
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j)) hj0 s₀).mp
      ((hmono (show s₀ ≤ s₀ + 2 * ep.k by omega)).trans hjw)
  have hsk : sj + 2 ≤ sk := by
    have hgap : (Family.params (Reads.atCut r w k)).ts ((sj + 2 : Nat) : Int) ≤ evtTime r k := hk
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w k)) ht0.le
      ((sj + 2 : Nat) : Int)).mp hgap
  let s := sk - 1
  have hslot : sk = s + 1 := by dsimp [s]; omega
  have ht : evtTime r k = slotStart r (s + 1) := by
    have hdiv := ProtocolBlocks.slot_eq (Family.params (Reads.atCut r w k)) ht0.le
    change (sk : Int) = evtTime r k / (4 * r.1.ΔAC) at hdiv
    change _ = 4 * r.1.ΔAC * (s + 1 : Nat)
    rw [← hslot, hdiv]
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero htm)).symm
  have hgs : g ≤ slotStart r (s - 1) := by
    have hs₀ := hmono (show s₀ ≤ s - 1 by omega)
    linarith only [hs₀, hg, le_max_left g 0, hΔ]
  have hz : evtTime r k ≤ b := by linarith only [hkN, hNb, hΔ]
  obtain ⟨habove, hFB⟩ := ancestry hh hn hc hb hW hg hNb y j p e hy he hjw hjhi l hl hf hs
    P hP hPr w k q e' ℓ hw he' hcut hcall hk hkN hfloor hviable s hslot
  exact proposerCover_of_votes hh hn hb he' hcut hcall hw hz ht hslot (by omega) hgs hviable.1
    habove hFB

/-- A seed supplies both the induction floor for written-lock vote carry and the bound on
the proposer's finalized block. Only the status walk domain remains a carry input. -/
theorem windowProposerCoverSupply_of_earlySeed {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)}
    (hseed : EarlySeed r s₀)
    (hStatusDomain : ∀ i B, HonestProposal r i B → HeadsTargetProposal r B → s₀ ≤ B.slot →
      B.slot ≤ s₀ + ep.k →
        StatusDomainInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
          (slotStart r N + 2 * r.1.ΔAC)) :
    WindowProposerCoverSupply r g b s₀ N M top J := by
  obtain ⟨iB, B, hB, hheads, hB₀, hBwarm⟩ := earlySeed_iff.mp hseed
  have hD := hStatusDomain iB B hB hheads hB₀ hBwarm
  apply windowProposerCoverSupply_of_ballotAncestry
  intro hh hn _ hb hW hg hNb y j p e hy he hjw hjhi l hl hf hs P hP hPr
    w k q e' ℓ hw he' hcut hcall hk hkN _ _ s hslot
  let _ : Nonempty V := ⟨w⟩
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [hΔ])
  let sj := (Family.params (Reads.atCut r y j)).slot (evtTime r j)
  have hj0 : 0 ≤ evtTime r j := by
    have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
    rw [Family.evtTime_of (List.getElem?_eq_getElem hj)]
    exact (hv.in_horizon _ (List.getElem_mem hj)).1
  have hsj : s₀ + 2 * ep.k ≤ sj := by
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j))
      hj0 (↑(s₀ + 2 * ep.k) : Int)).mp hjw
  obtain ⟨_, ht0, _, _, _⟩ := proposal_call_read he' hcut hcall
  have hsk : sj + 2 ≤ s + 1 := by
    rw [← hslot]
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w k))
      ht0.le (↑(sj + 2) : Int)).mp hk
  have hsN : s ≤ N := by
    have hstart : slotStart r (s + 1) ≤ evtTime r k :=
      (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w k)) ht0.le
        (↑(s + 1) : Int)).mpr (by exact_mod_cast hslot.ge)
    have hle : s + 1 ≤ N := by
      exact_mod_cast (ProtocolBlocks.ts_le_iff (sp := Family.params (Reads.atCut r w k))).mp
        (hstart.trans hkN : slotStart r (s + 1) ≤ slotStart r N)
    omega
  have hlle : l.slot ≤ sj := entry_fastLock_slot_le hv hy he hl hf hj0
  change sj ≤ l.slot + 2 at hs
  have hBLock : B.slot ≤ l.slot := by have := ep.two_le_k; omega
  have hBs : B.slot ≤ s := by omega
  have hklo := (hmono (show s₀ ≤ sj + 2 by omega)).trans hk
  have hkhi : evtTime r k ≤ slotStart r N + 2 * r.1.ΔAC := by linarith only [hkN, hΔ]
  refine ⟨?_, proposerFloor_below_prevSlot_votes hh hn hb hW hg hNb hB hB₀ hheads hBs hsN
    (List.getElem?_eq_some_iff.mp he').1 hw hklo hkhi⟩
  have hlw := writtenLock_of_entry hv hy he hl hf hBLock hjhi
  intro a i ha has hi
  exact runExtends_votes_of_window hh hn hb hW hg hNb hB hB₀ hheads hD hlw hP hPr a i ha
    (hi.trans hkhi) (by omega)

/-- D1's older fast beacon carry uses the same vote carry at the seed floor. Here the
holding cut need not be a logged entry, and the two-slot gap is measured from the lock. -/
theorem olderFastBeaconCarry_of_earlySeed {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    (hseed : EarlySeed r s₀)
    (hStatusDomain : ∀ i B, HonestProposal r i B → HeadsTargetProposal r B → s₀ ≤ B.slot →
      B.slot ≤ s₀ + ep.k →
        StatusDomainInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
          (slotStart r N + 2 * r.1.ΔAC))
    {k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r k Q)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot ≤ N) : OlderFastBeaconCarry r Q := by
  obtain ⟨iB, B, hB, hheads, hB₀, hBwarm⟩ := earlySeed_iff.mp hseed
  have hD := hStatusDomain iB B hB hheads hB₀ hBwarm
  apply olderFastBeaconCarry_of_proposerCover hh hn hb hW hg hNb hQ hwarm hQN
  apply olderFastProposerCover_iff.mpr
  intro w v n hnlen hvn hbefore l hl hf hrecent hgap P hP hPr q e ℓ he hcut hcall _ _ hviable
  let _ : Nonempty V := ⟨w⟩
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [hΔ])
  let s := Q.slot - 1
  have hS : Q.slot = s + 1 := by dsimp [s]; omega
  have hk : evtTime r k = slotStart r Q.slot := by
    simp [evtTime, Model.Run.cutTime, hQ.1.1, Model.Event.time, slotStart]
  have ht : evtTime r k = slotStart r (s + 1) := hk.trans (congrArg (slotStart r) hS)
  have hw : r.2.point.HonestAt w (evtTime r k) := fun hfault =>
    hQ.2 (r.2.faultyAt_mono (by rw [hk]; linarith only [hΔ]) hfault)
  obtain ⟨_, ht0, _, _, _⟩ := proposal_call_read he hcut hcall
  have hslot : (Family.params (Reads.atCut r w k)).slot (evtTime r k) = s + 1 := by
    have hdiv := ProtocolBlocks.slot_eq (Family.params (Reads.atCut r w k)) ht0.le
    change (↑((Family.params (Reads.atCut r w k)).slot (evtTime r k)) : Int) =
      evtTime r k / (4 * r.1.ΔAC) at hdiv
    have htime := calc
      evtTime r k / (4 * r.1.ΔAC) = slotStart r (s + 1) / (4 * r.1.ΔAC) := by rw [ht]
      _ = ((s + 1 : Nat) : Int) := Int.mul_ediv_cancel_left _ (by positivity)
    exact_mod_cast hdiv.trans htime
  have hklo := (hmono (show s₀ ≤ Q.slot by omega)).trans (le_of_eq hk.symm)
  have hkhi : evtTime r k ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [hk, hmono hQN, hΔ]
  have hgs : g ≤ slotStart r (s - 1) := by
    linarith only [hg, hmono (show s₀ ≤ s - 1 by have := ep.two_le_k; omega), le_max_left g 0, hΔ]
  change Q.slot - ep.k ≤ l.slot at hrecent
  have hBLock : B.slot ≤ l.slot := by omega
  have hlw := writtenLock_of_jointHeld hv
    (show JointHeld r B.slot (slotStart r N + 2 * r.1.ΔAC) l n from
      ⟨jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr ⟨hnlen, v, hvn, hl, hf, hBLock⟩)),
        hnlen, (lt_of_lt_of_le hbefore (hk.symm ▸ hkhi)).le⟩)
  have hFB := proposerFloor_below_prevSlot_votes hh hn hb hW hg hNb hB hB₀ hheads
    (show B.slot ≤ s by omega) (show s ≤ N by omega)
    (List.getElem?_eq_some_iff.mp he).1 hw hklo hkhi
  refine proposerCover_of_votes hh hn hb he hcut hcall hw (hkhi.trans hNb) ht hslot
    (by omega) hgs hviable.1 (fun a i ha has hi => ?_) hFB
  exact runExtends_votes_of_window hh hn hb hW hg hNb hB hB₀ hheads hD hlw hP hPr a i ha
    (hi.trans hkhi) (by omega)

private theorem statusDomainInput_of_servedWindow {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b) :
    ∀ i B, HonestProposal r i B → HeadsTargetProposal r B → s₀ ≤ B.slot → B.slot ≤ s₀ + ep.k →
      StatusDomainInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
        (slotStart r N + 2 * r.1.ΔAC) :=
  statusDomainInput_writtenAny hh
    ⟨hn.deltaF, fun x i m hx hm y j hy hc hj => hn.message x i m hx hm y j hy hc (hj.trans hNb),
      fun x i B hx hB y j hy hc hj => hn.block x i B hx hB y j hy hc (hj.trans hNb),
      fun x i a hx ha y j hy hc hj => hn.signedRow x i a hx ha y j hy hc (hj.trans hNb)⟩
    (hNb.trans hb) hW hg

/-- In a served frame window an early seed supplies the proposer cover without a separate
status-domain assumption. -/
theorem windowProposerCoverSupply_of_window {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hseed : EarlySeed r s₀) :
    WindowProposerCoverSupply r g b s₀ N M top J := by
  apply windowProposerCoverSupply_iff.mpr
  intro hh hn hc hb hW hg hNb
  exact windowProposerCoverSupply_iff.mp
    (windowProposerCoverSupply_of_earlySeed hseed
      (statusDomainInput_of_servedWindow hh hn hb hW hg hNb))
    hh hn hc hb hW hg hNb

/-- An early seed suffices for fast carry under the frame window's premises. -/
theorem windowFastCarry_of_window {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hseed : EarlySeed r s₀) :
    WindowFastCarry r g b s₀ N M top J :=
  windowFastCarry_of_proposerCover (windowProposerCoverSupply_of_window hseed)

/-- Supply fast carry when the early seed is derived from the same window premises. -/
theorem windowFastCarry_of_seed {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)}
    (seed : HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      EarlySeed r s₀) : WindowFastCarry r g b s₀ N M top J := by
  apply windowFastCarry_of_proposerCover
  apply windowProposerCoverSupply_iff.mpr
  intro hh hn hc hb hW hg hNb
  exact windowProposerCoverSupply_iff.mp
    (windowProposerCoverSupply_of_window (seed hh hn hc hb hW hg hNb)) hh hn hc hb hW hg hNb

/-- The served frame window also supplies the status domain for older fast beacon carry. -/
theorem olderFastBeaconCarry_of_window {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    (hseed : EarlySeed r s₀) {k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r k Q)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot ≤ N) : OlderFastBeaconCarry r Q :=
  olderFastBeaconCarry_of_earlySeed hh hn hb hW hg hNb hseed
    (statusDomainInput_of_servedWindow hh hn hb hW hg hNb) hQ hwarm hQN

end Consensus.EpbsGoldilocks
