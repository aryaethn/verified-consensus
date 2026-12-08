module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

set_option backward.isDefEq.respectTransparency false in
/-- Directional HEADs through the slot before a proposal put the earlier honest proposal on
its walked line. The signed admission supplies viability of the PENDING root; predecessor
HEADs supply the support and readiness in the actual unfrozen proposer read. -/
theorem warmLine_of_frameWindow {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i k : Nat} {L Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hL : HonestProposal r k L) (hs₀ : s₀ ≤ L.slot) (hLQ : L.slot < Q.slot) (hQN : Q.slot ≤ N)
    (hcasts : HeadsTargetProposal r L) : Goldilocks.Anc (HonestBlocks r) L Q := by
  classical
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  let _ : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hmono {u v : Nat} (h : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  have hstep (u : Nat) : slotStart r (u + 1) = slotStart r u + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hspos : 0 < s₀ := by
    by_contra! h
    have hzero : s₀ = 0 := by omega
    have hz : slotStart r s₀ = 0 := by simp [hzero, slotStart]
    linarith only [hg, hz, le_max_right g 0, hΔ]
  set s := Q.slot - 1
  have hs : Q.slot = s + 1 := by omega
  have hpos : 0 < Q.slot := by omega
  have hgs : g ≤ slotStart r s := by
    linarith only [hg, hmono (show s₀ ≤ s by omega), le_max_left g 0, hΔ]
  have hgprev : g ≤ slotStart r (s - 1) := by
    have h := hmono (show s₀ ≤ s by omega)
    rw [show s = s - 1 + 1 by omega, hstep] at h
    linarith only [hg, h, le_max_left g 0]
  have hserv : slotStart r s + 3 * r.1.ΔAC ≤ b := by
    have h := hmono hQN
    rw [hs, hstep] at h
    linarith only [h, hNb, hΔ]
  let y := r.2.key Q.proposer
  let R := proposalRead ep r i y (slotStart r Q.slot)
  let Φ := eraseFrame (Goldilocks.Node.frame R.node)
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hnow : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    hQ.2 (r.2.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  obtain ⟨p, e, he, -, -, hfg⟩ := proposal_call_logged hQ.1 hpos
  have hp := (List.getElem?_eq_some_iff.mp he).1
  have hcall := isCall_of_log_index hp
  have hcut : HonestCut r y i := ⟨hcall.1.le, fun hf =>
    hnow (r.2.faultyAt_mono (cutTime_le hv (Nat.le_succ i) (Nat.succ_le_of_lt hcall.1)) hf)⟩
  have hilo : slotStart r s₀ ≤ evtTime r i := hit ▸ hmono (by omega)
  have hihi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by
    rw [hit]; linarith only [hmono hQN, hΔ]
  have hiz := hihi.trans hNb
  have hRfg : R.node.fg = (Reads.atCut r y i).node.fg := by
    change (proposalRead ep r i y (slotStart r Q.slot)).node.fg = _
    rw [show slotStart r Q.slot = slotStart r (s + 1) from congrArg (slotStart r) hs]
    exact proposalRead_fg_eq_atCut r y i s
  obtain ⟨q, f, hkt, hf, hblock, hq, hpred, hstrict⟩ := own_proposal_height_index_of_healthy hh hL
  have hLnow : r.2.point.HonestAt (r.2.key L.proposer) (evtTime r k) := fun hbad =>
    hL.2 (r.2.faultyAt_mono (by rw [hkt]; linarith only [hΔ]) hbad)
  have hklo : slotStart r s₀ ≤ evtTime r k := hkt ▸ hmono hs₀
  have hkhi : evtTime r k ≤ slotStart r N + 2 * r.1.ΔAC := by
    rw [hkt]; linarith only [hmono (show L.slot ≤ N by omega), hΔ]
  have hdelay : max (evtTime r k) (max g 0) + r.1.ΔAC ≤ evtTime r i := by
    have hGST : max g 0 ≤ evtTime r k := by linarith only [hg, hklo, hΔ]
    rw [max_eq_left hGST, hit, hkt]
    have h := hmono (show L.slot + 1 ≤ Q.slot by omega)
    rw [hstep] at h
    linarith only [h, hΔ]
  have hV := rooted_viable_at_close_of_signed_admission hW hh hf hblock hq hLnow hp hnow
    hklo hkhi hilo hihi hpred hstrict hnet hiz hdelay
  have hLΦ : eraseBlock L ∈ Φ.viableHeads := by
    change eraseBlock L ∈ (eraseFrame R.node.fg.toFrame).viableHeads
    rw [← hfg]
    exact ⟨L, hV, rfl⟩
  have hLT : eraseBlock L ∈ Φ.tree := by
    change eraseBlock L ∈ (eraseFrame R.node.fg.toFrame).tree
    rw [← hfg]
    exact ⟨L, ⟨hV.1, hV.2.1⟩, rfl⟩
  have hLrooted : R.node.fg.toFrame.Anc R.node.fg.toFrame.F L := by
    rw [← hfg]
    exact Goldilocks.Anc.restrict .refl hV.2.1
  have hLV : eraseBlock L ∈ Φ.viableTree Φ.tree :=
    ⟨hLT, anc_erase hLrooted, _, hLT, hLΦ, .refl⟩
  have hF := store_subset_honestBlocks hv hcut.1 hcut.2
  have hFL : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F L := by
    rw [← hRfg]
    exact hLrooted.mono (fun _ h => hF (hRfg ▸ h.1))
  have hLH := honestProposal_mem_honestBlocks hv hnc hL (by omega)
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
  -- The adjacent predecessor votes are exact; a wider gap uses the cast induction.
  have hBallots : ∀ a j, EmittedAt r a j → L.slot ≤ a.slot → a.slot ≤ Q.slot →
      RunExtends r ⟨L.root, .pending⟩ a.target := by
    intro a j ha haL haQ
    rcases Nat.eq_or_lt_of_le haL with h | h
    · rw [headsTargetProposal_iff.mp hcasts a j ha h.symm]
      exact ⟨L, hLH, .refl⟩
    · exact emittedGapBallotsAbove_of_frameWindow hh hnet hb hW hg hNb hL hs₀ hcasts a j ha h
        (haQ.trans hQN)
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F B := by
    intro a j ha has _ B hB hBr
    obtain ⟨F₀, -, hrun⟩ := runExtends_iff.mp (hBallots a j ha (by omega) (by omega))
    obtain ⟨T, hT, hTr, hLT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F₀, ∅⟩) hinj hLH hrun
    exact (hinj hB hT (hBr.trans hTr.symm)) ▸ hFL.trans hLT
  have hcast := honest_seat_casts hv hb hh.2.2.2.1.2 s (by omega) hgprev hserv
  have hhalf := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgs
  have hsH : slotStart r s ≤ r.2.horizon := by linarith only [hserv, hb, hΔ]
  let K := r.2.sel (.c1 s)
  have hcard : K.card = min ep.headSeats (Fintype.card V) :=
    (show r.2.ExecutionValid from hv).selValid (.c1 s)
  have hbad := committeeHonestHalf_iff.mp hhalf s le_rfl hsH
  have hnonempty : ∃ a ∈ K, r.2.point.HonestAt (r.2.key a) r.2.horizon := by
    by_contra! h
    have hsub : K ⊆ K.filter (fun a => ¬ r.2.point.HonestAt (r.2.key a) r.2.horizon) :=
      fun a ha => Finset.mem_filter.mpr ⟨ha, h a ha⟩
    have hle := Finset.card_le_card hsub
    change 2 * (K.filter _).card < min (Fintype.card V) ep.headSeats at hbad
    rw [min_comm, ← hcard] at hbad
    omega
  obtain ⟨m, hm, hmH⟩ := hnonempty
  obtain ⟨a, j, ha, -, has⟩ := hcast m hm hmH
  obtain ⟨avail, hadm⟩ := hh.2.1
  have hDom := proposerDomain_of_viable hv hnc hadm.2.2.1 hadm.2.2.2 hnet hh.2.2
    hQ.1 hpos hnow hcall hiz hgs ha (show a.slot = Q.slot - 1 from has)
    (hBallots a j ha (by omega) (by omega)) hLV rfl (fun h => (h rfl).elim)
  have hP := proposerStatusCover_of_casts hv hnc hnet hQ.1 hs hnow hcall hiz
    (restarts_le_of_healthy hv hh.2.2 hgs y i) hgs hhalf hcast hFB
    (fun _ _ hc _ _ _ hT hTr => emitted_target_shape hv hnc hc hT hTr)
    (x := ⟨L.root, .pending⟩) ⟨eraseBlock L, hLT, rfl, hLQ, fun h => (h rfl).elim⟩
    (fun a j ha hlo ht => hBallots a j ha (by omega) (by
      have h' := (emittedAt_time hv ha).1
      change slotStart r a.slot ≤ r.2.cutTime (j + 1) at h'
      by_contra! h
      have h'' := hmono (show Q.slot + 1 ≤ a.slot by omega)
      rw [hstep] at h''
      change r.2.cutTime (j + 1) ≤ slotStart r Q.slot at ht
      linarith only [h', h'', ht, hΔ])) hDom
  have hrun := runExtends_of_proposerStatusCover hv hnc hQ.1 hpos hQH hcut hP
  obtain ⟨F₀, -, hrun⟩ := runExtends_iff.mp hrun
  obtain ⟨T, hT, hTr, hLT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F₀, ∅⟩) hinj hLH hrun
  exact (hinj hT hQH hTr) ▸ hLT

end Consensus.EpbsGoldilocks

end
