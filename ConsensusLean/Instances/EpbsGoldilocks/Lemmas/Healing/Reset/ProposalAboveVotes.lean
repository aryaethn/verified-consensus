module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerFloorVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Honest proposals above the previous slot's votes -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- When the previous-slot votes extend a rooted `x` of admissible age, so does the next
honest proposal. The seed both bounds the proposer floor and supplies a viable point on
the line shared by `x` and the previous-slot votes. -/
theorem proposal_above_of_prevSlot_votes {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hs : C.slot = s + 1) (hCN : C.slot ≤ N) (hBs : B.slot ≤ s)
    {x : Node} (hx : let L := proposalRead ep r i (r.2.key C.proposer) (slotStart r C.slot)
      ∃ D ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, D.root = x.root ∧ D.slot < C.slot ∧
        (x.status ≠ .pending → D.slot + 1 < C.slot))
    (habove : ∀ a j, EmittedAt r a j → s ≤ a.slot →
      r.2.cutTime (j + 1) ≤ slotStart r C.slot → RunExtends r x a.target) :
    RunExtends r x ⟨C.root, .pending⟩ := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  let v := r.2.key C.proposer
  let _ : Nonempty V := ⟨v⟩
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hs₀ : 0 < s₀ := by
    by_contra! h
    rw [show s₀ = 0 by omega, slotStart, Nat.cast_zero, mul_zero] at hg
    linarith only [hg, le_max_right g 0, hΔ]
  have hs1 : 1 ≤ s := by omega
  have hg1 : g ≤ slotStart r (s - 1) := by
    have h := hmono (show s₀ ≤ s by omega)
    have hstep : slotStart r s = slotStart r (s - 1) + 4 * r.1.ΔAC := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega]
      simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [hg, h, hstep, le_max_left g 0]
  have hgs := hg1.trans (hmono (Nat.sub_le s 1))
  have hpos : 0 < C.slot := by omega
  have hit : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1.1]
    rfl
  have hstep : slotStart r C.slot = slotStart r s + 4 * r.1.ΔAC := by
    rw [hs, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rfl
  have hlo : slotStart r s₀ ≤ evtTime r i := by rw [hit]; exact hmono (by omega)
  have hhi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by
    rw [hit]; linarith only [hmono hCN, hΔ]
  have hdeadline : slotStart r s + 3 * r.1.ΔAC ≤ b := by
    linarith only [hstep, hit, hhi.trans hNb, hΔ]
  have hv' : r.2.point.HonestAt v (evtTime r i) := fun hf =>
    hC.2 (r.2.point.faultyAt_mono (hit.trans_le (le_add_of_nonneg_right hΔ.le)) hf)
  obtain ⟨p, e, he, -⟩ := proposal_call_logged hC.1 hpos
  have hp := (List.getElem?_eq_some_iff.mp he).1
  have hcall := isCall_of_log_index hp
  have hcut : HonestCut r v i := ⟨hcall.1.le, fun hf => hv' (r.2.point.faultyAt_mono
    (cutTime_le hv (Nat.le_succ i) hcall.1) hf)⟩
  have hFB := proposerFloor_below_prevSlot_votes hh hnet hb hW hg hNb hB hBs₀ hcasts hBs
    (show s ≤ N by omega) hp hv' hlo hhi
  have hcast := honest_seat_casts hv hb hh.2.2.2.1.2 s hs1 hg1 hdeadline
  have hhalf := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgs
  -- The healthy committee gives a timely common upper bound for the seed and `x`.
  have hsh : slotStart r s ≤ r.2.horizon := by linarith only [hdeadline, hb, hΔ]
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    rw [min_comm]; exact (show r.2.ExecutionValid from hv).selValid (.c1 s)
  have hbad := committeeHonestHalf_iff.mp hhalf s le_rfl hsh
  obtain ⟨k, hk, hkh⟩ : ∃ k ∈ r.2.sel (.c1 s),
      r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra! h
    have heq : ((r.2.sel (.c1 s)).filter fun k =>
        ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) = r.2.sel (.c1 s) :=
      Finset.filter_eq_self.mpr h
    rw [heq, ← hcard] at hbad
    omega
  obtain ⟨a, j, ha, -, has⟩ := hcast k hk hkh
  have haj : r.2.cutTime (j + 1) ≤ slotStart r C.slot := by
    have ht := (emittedAt_time hv ha).2
    rw [has] at ht
    change r.2.cutTime (j + 1) ≤ slotStart r s + r.1.ΔAC at ht
    linarith only [ht, hstep, hΔ]
  have hxa := habove a j ha has.ge haj
  have hBpos : 0 < B.slot := by omega
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hBpos
  have hBa : RunExtends r ⟨B.root, .pending⟩ a.target := by
    rcases Nat.lt_or_eq_of_le hBs with hlt | heq
    · exact emittedGapBallotsAbove_of_frameWindow hh hnet hb hW hg hNb hB hBs₀ hcasts a j ha
        (by omega) (by omega)
    · rw [headsTargetProposal_iff.mp hcasts a j ha (by omega)]
      exact runExtends_iff.mpr ⟨B, hBH, .refl⟩
  -- At the proposal's cut the served seed still lies above the floor and is viable.
  let S := (Reads.atCut r v i).node.fg
  let L := proposalRead ep r i v (slotStart r C.slot)
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  have h0 := lt_of_le_of_lt (Nat.zero_le p) hp
  have hBlo := hmono hBs₀
  have hBhi : slotStart r B.slot ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [hmono (show B.slot ≤ N by omega), hΔ]
  have hSeedFloor : Anc (HonestBlocks r) S.F B :=
    proposal_floor_of_window hW hh hB hBlo hBhi h0 hv' hlo hhi
  have htB : evtTime r i' = slotStart r B.slot := by
    simp only [evtTime, Model.Run.cutTime, hB.1.1]
    rfl
  have hyB : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i') := fun hf =>
    hB.2 (r.2.point.faultyAt_mono (htB.trans_le (le_add_of_nonneg_right hΔ.le)) hf)
  have hdl : deadline r v i (max (evtTime r i') g) r.1.ΔAC ≤ evtTime r i := by
    have h := deadline_le (r := r) (y := v) (k := i) (τ := max (evtTime r i') g)
      (δ := r.1.ΔAC) (S := slotStart r s) (restarts_le_of_healthy hv hh.2.2 hgs v i)
    rw [htB, max_assoc, max_eq_right hgs, max_eq_right (hmono hBs)] at h
    rw [htB, hit]
    linarith only [h, hstep, hΔ]
  have hBS : B ∈ S.tree := held_at_close_of_served_block hnet hyB
    (Or.inl (proposal_own_accept hv hnc hB hBpos).1) hv' h0 (hhi.trans hNb) hdl hSeedFloor
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hsub := store_subset_honestBlocks hv hcut.1 hcut.2
  have hcoh := honestBlocks_coherent hh.1
  have hFBS := store_anc_of_honest_anc hcoh hsub hSeedFloor hBS
  have hBv : S.IsViable B := by
    have hLine := proposal_lineHeight hW hh hB hBlo hBhi
    obtain ⟨hHeight, hTop⟩ := lineHeight_iff.mp hLine v i 0 h0 hv' hlo hhi hBS
    exact isViable_of_frameWindow hW hh.1 h0 hv' hlo hhi hBS hHeight hTop
  have hΦ : Φ = eraseFrame S.toFrame := by
    change eraseFrame L.node.fg.toFrame = _
    have hfg : L.node.fg = S := by
      change (proposalRead ep r i v (slotStart r C.slot)).node.fg = S
      rw [hs]; exact proposalRead_fg_eq_atCut r v i s
    rw [hfg]
  obtain ⟨D, hD, hDr, hDs, hDst⟩ := hx
  change D ∈ Φ.tree at hD
  rw [hΦ] at hD
  obtain ⟨R, ⟨hR, hFR⟩, rfl⟩ := hD
  have hRr : R.root = x.root := hDr
  have frameAnc {X Y : Beacon (Fintype.card V)} (hFX : S.Anc S.F X) (hXY : S.Anc X Y) :
      S.toFrame.Anc X Y := by
    induction hXY with
    | refl => exact .refl
    | tail hXY hYZ ih =>
      exact ih.tail ⟨⟨hYZ.1, hFX.trans hXY⟩, ⟨hYZ.2.1, (hFX.trans hXY).tail hYZ⟩, hYZ.2.2⟩
  have inViable {X Y : Beacon (Fintype.card V)} (hX : X ∈ S.tree) (hFX : S.Anc S.F X)
      (hY : Y ∈ S.tree) (hXY : S.Anc X Y) (hYv : S.IsViable Y) :
      eraseBlock X ∈ (eraseFrame S.toFrame).viableTree (eraseFrame S.toFrame).tree :=
    ⟨⟨X, ⟨hX, hFX⟩, rfl⟩, anc_erase (frameAnc .refl hFX), eraseBlock Y,
      ⟨Y, ⟨hY, hFX.trans hXY⟩, rfl⟩, ⟨Y, ⟨hY, hFX.trans hXY, hYv⟩, rfl⟩,
      anc_erase (frameAnc hFX hXY)⟩
  have hRV : eraseBlock R ∈ (eraseFrame S.toFrame).viableTree (eraseFrame S.toFrame).tree ∧
      (x.status ≠ .pending → eraseBlock R ∈ (eraseFrame S.toFrame).viableHeads ∨
        ∃ D ∈ (eraseFrame S.toFrame).viableTree (eraseFrame S.toFrame).tree,
          ChildBinds (eraseBlock R) D x.status) := by
    rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hBa hxa) with hBR | hRB
    · obtain ⟨F, _, hpath⟩ := runExtends_iff.mp hBR
      obtain ⟨R', hR', hR'r, hBR'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
        hcoh.1 hBH hpath
      have hBRS : S.Anc B R := store_anc_of_honest_anc hcoh hsub
        ((hcoh.1 hR' (hsub hR) (hR'r.trans hRr.symm)) ▸ hBR') hR
      have hRv : S.IsViable R := by
        have hle : (S.σ B.root).h ≤ (S.σ R.root).h :=
          Goldilocks.Healing.h_le_of_store_anc hr hBRS
        rcases hBv with h | ⟨h, hJ⟩
        · exact Or.inl (h.trans hle)
        · by_cases hm : S.hmax ≤ (S.σ R.root).h
          · exact Or.inl hm
          · exact Or.inr ⟨by omega, hJ.imp_right fun h => h.trans hBRS⟩
      exact ⟨inViable hR hFR hR .refl hRv, fun _ => Or.inl ⟨R, ⟨hR, hFR, hRv⟩, rfl⟩⟩
    · obtain ⟨F, _, hpath⟩ := runExtends_iff.mp hRB
      have hxe : x = ⟨R.root, x.status⟩ := by cases x; simp only at hRr ⊢; rw [hRr]
      rw [hxe] at hpath
      obtain ⟨B', hB', hB'r, hRB'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
        hcoh.1 (hsub hR) hpath
      have hRBS : S.Anc R B := store_anc_of_honest_anc hcoh hsub
        ((hcoh.1 hB' hBH hB'r) ▸ hRB') hBS
      refine ⟨inViable hR hFR hBS hRBS hBv, fun hst => Or.inr ?_⟩
      rcases hpath.cases_head with heq |
        ⟨y, ⟨X, hX, hXr, hPend | ⟨_, T, hT, hTr, hbind⟩⟩, htail⟩
      · exact absurd (congrArg Node.status heq) hst
      · exact absurd hPend.1 hst
      obtain rfl : X = R := hcoh.1 hX (hsub hR) hXr
      have hTBS : S.Anc T B := by
        have hy : y = ⟨T.root, y.status⟩ := by cases y; simp only at hTr ⊢; rw [hTr]
        rw [hy] at htail
        obtain ⟨D, hD, hDr, hTD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hcoh.1 hT htail
        exact store_anc_of_honest_anc hcoh hsub ((hcoh.1 hD hBH hDr) ▸ hTD) hBS
      have hTS := anc_mem_left hTBS hBS
      have hFT := hFR.tail ⟨hR, hTS, hbind.1⟩
      exact ⟨eraseBlock T, inViable hTS hFT hBS hTBS hBv, hbind⟩
  have hRV' : eraseBlock R ∈ Φ.viableTree Φ.tree ∧ (x.status ≠ .pending →
      eraseBlock R ∈ Φ.viableHeads ∨
        ∃ D ∈ Φ.viableTree Φ.tree, ChildBinds (eraseBlock R) D x.status) :=
    hΦ.symm ▸ hRV
  have hRm : eraseBlock R ∈ Φ.tree := hΦ.symm ▸ ⟨R, ⟨hR, hFR⟩, rfl⟩
  obtain ⟨avail, hAdm⟩ := hh.2.1
  have hDom := proposerDomain_of_viable hv hnc hAdm.2.2.1 hAdm.2.2.2 hnet hh.2.2
    hC.1 hpos hv' hcall (hhi.trans hNb) (show g ≤ slotStart r (C.slot - 1) by
      rwa [show C.slot - 1 = s by omega]) ha (show a.slot = C.slot - 1 by omega) hxa
    hRV'.1 hDr.symm hRV'.2
  exact runExtends_of_proposerStatusCover hv hnc hC.1 hpos
    (honestProposal_mem_honestBlocks hv hnc hC hpos) hcut
    (proposerStatusCover_of_casts hv hnc hnet hC.1 hs hv' hcall (hhi.trans hNb)
      (restarts_le_of_healthy hv hh.2.2 hgs v i) hgs hhalf hcast hFB
      (fun _ _ ha _ _ _ => emitted_target_shape hv hnc ha)
      ⟨eraseBlock R, hRm, hDr, hDs, hDst⟩ habove hDom)

end Consensus.EpbsGoldilocks
