module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchorNode
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderWindowNode
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.RestartBound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.GapLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.GapCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover

/-! # Honest HEADs over a gap after a warm honest proposal

The frame-window carry of a warm honest proposal `B` with `HeadsTargetProposal r B` to every later
seated horizon-honest HEAD up to the window's last slot, through slots whose proposers are faulty
or absent (adversarial checks §28): the next-slot step of `nextBallotsAbove_of_frameWindow` with
the previous slot's honest ballots above `B` instead of on it. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

theorem gap_cast_window_line {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (has : B.slot < a.slot) (haN : a.slot ≤ N) (hy : r.2.point.HonestAt v (evtTime r j)) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B ∧
      (∃ k ≤ j, B ∈ (Reads.atCut r v k).node.fg.tree ∧
        r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
          ((Family.params (Reads.atCut r v j)).slot q.time)) ∧
      eraseBlock B ∈ q.frame.tree ∧ eraseBlock B ∈ q.frame.viableHeads ∧
      ∃ m, q.frame = eraseFrame (fgBeforeCall r v j m).toFrame ∧
        B ∈ (fgBeforeCall r v j m).toFrame.viableHeads := by
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  obtain ⟨hsend, -, hjlo, hjhi⟩ := head_cast_sends hv hq ha
  have hjl := hsend.2.1
  rw [← slotStart] at hjlo hjhi
  have hBa := hmono (show B.slot + 1 ≤ a.slot by omega)
  have hjlo' : slotStart r s₀ ≤ evtTime r j := by linarith only [hmono hs, hstep, hBa, hjlo, hΔ]
  have hjhi' : evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC :=
    by linarith only [hmono haN, hjhi, hΔ]
  obtain ⟨p, e, hit, he, hc, hp, hpred, hstrict⟩ := own_proposal_height_index_of_healthy hh hB
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := by
    refine fun hf => hB.2 (r.2.point.faultyAt_mono ?_ hf)
    rw [hit]; linarith only [hΔ]
  have hil := (isCall_of_log_index (r := r)
    (show p < (eventLog r (r.2.key B.proposer) i).length by omega)).1
  have hB' : B ∈ (fgBeforeCall r (r.2.key B.proposer) i (p + 1)).tree := by
    obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ :=
      Goldilocks.Store.onBlock_fields (fgBeforeCall_of_accepted_block he hc)
    change (fgBeforeCall r (r.2.key B.proposer) i (p + 1)).blocks B.root = some B
    rw [hblocks, Function.update_self]
    rfl
  have hilo : slotStart r s₀ ≤ evtTime r i := hit ▸ hmono hs
  have hihi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC :=
    by rw [hit]; linarith only [hmono (show B.slot ≤ N by omega), hΔ]
  obtain ⟨hmax, htop, -⟩ := hW _ i p (by omega) hx hilo hihi
  have hpost := closePostFloor_of_frameWindow hh hW hp hx hB' (by omega)
    (fun ht => by have := htop.mpr ht; omega) (by omega) hjl hy hjlo' hjhi'
    (by linarith only [hg, hΔ])
  have hpre := ((Family.F_anc_le hv v (Nat.le_succ j)).mono
    (store_subset_honestBlocks hv (show j + 1 ≤ r.2.events.length by omega) hy)).trans hpost
  have hseed : ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
      B ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC := by
    refine ⟨_, i + 1, by omega, hx, (fgBeforeCall_tree_bounds (r := r) _ i (p + 1)).2 hB', ?_⟩
    change evtTime r i ≤ _
    rw [hit]; exact le_add_of_nonneg_right hΔ.le
  have hGST : max g 0 ≤ slotStart r B.slot := by linarith only [hg, hmono hs, hΔ]
  obtain ⟨k, hkj, hkB, hkt⟩ := line_stored_before_cast_freeze hv hnet hy (hjhi'.trans hNb)
    hq ha ((le_max_left g 0).trans (hGST.trans (hmono (show B.slot ≤ a.slot - 1 by omega))))
    (show B.slot < a.slot by omega) hseed hpre
  obtain ⟨-, hfreeze, -⟩ := cast_times hv hq ha (by omega)
  obtain ⟨m, _, _, hm, -, -, hf⟩ := cast_call_store hv hq ha
  have hd : max (evtTime r i) (max g 0) + r.1.ΔAC ≤ evtTime r j := by
    rw [hit, max_eq_left hGST]; linarith only [hjlo, hstep, hBa, hΔ]
  have hV := rooted_viable_at_close_of_signed_admission hW hh he hc hp hx
    (List.getElem?_eq_some_iff.mp hm).1 hy hilo hihi hjlo' hjhi' hpred hstrict hnet
    (hjhi'.trans hNb) hd
  exact ⟨hpost, ⟨k, hkj, hkB, hfreeze.symm ▸ hkt⟩,
    (hf.symm ▸ ⟨⟨B, ⟨hV.1, hV.2.1⟩, rfl⟩, ⟨B, hV, rfl⟩⟩ :
      eraseBlock B ∈ q.frame.tree ∧ eraseBlock B ∈ q.frame.viableHeads).1,
    (hf.symm ▸ ⟨⟨B, ⟨hV.1, hV.2.1⟩, rfl⟩, ⟨B, hV, rfl⟩⟩ :
      eraseBlock B ∈ q.frame.tree ∧ eraseBlock B ∈ q.frame.viableHeads).2, m, hf, hV⟩

/-- **Honest HEADs stay above a warm honest proposal through the window** (adversarial checks
§28, the frame-window form). Let `B` be an honest proposal of a warm-window slot all of whose own
slot's honest HEADs target it (`HeadsTargetProposal`). Then every HEAD emitted while honest in a
later slot up to `N` targets a node above `⟨B, PENDING⟩`, whatever the proposers in between. Each
cast of slot `s + 1` reads the horizon-honest seats of slot `s` above `B` (induction on events,
`voter_view_supports_honest_cast`), so its anchor (`castLocks_comparable_gap`,
`castAnchor_comparable_node`) and walk (`gap_cast_above_status`, with `B` itself the viable witness:
the window keeps it viable) stay above `B`. -/
theorem emittedGapBallotsAbove_of_frameWindow {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B) :
    ∀ a j, EmittedAt r a j → B.slot < a.slot → a.slot ≤ N →
      RunExtends r ⟨B.root, .pending⟩ a.target := by
  classical
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hsucc (u : Nat) : slotStart r (u + 1) = slotStart r u + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hs₀ : 0 < s₀ := by
    by_contra! h
    have hzero : s₀ = 0 := by omega
    have hts : slotStart r s₀ = 0 := by simp [hzero, slotStart]
    linarith only [hg, hts, le_max_right g 0, hΔ]
  have hpos : 0 < B.slot := by omega
  have hGST : max g 0 ≤ slotStart r B.slot := by linarith only [hg, hmono hs, hΔ]
  let _ : Nonempty V := ⟨r.2.key B.proposer⟩
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := B.slot)
    ((le_max_left g 0).trans hGST)
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hOwnSlot : ∀ c jc, EmittedAt r c jc → c.slot = B.slot →
      RunExtends r ⟨B.root, .pending⟩ c.target := fun c jc hc hcs => by
    rw [headsTargetProposal_iff.mp hcasts c jc hc hcs]
    exact ⟨B, hBH, .refl⟩
  intro a j
  induction j using Nat.strong_induction_on generalizing a with
  | _ j ih =>
  intro ha hBa haN
  set s := a.slot - 1 with hsdef
  have has : a.slot = s + 1 := by omega
  have hBs : B.slot ≤ s := by omega
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  have hjl := emittedAt_lt_length hv ha
  have hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) :=
    (head_cast_sends hv hq hqa).2.1 ▸ hqh
  obtain ⟨-, -, hjlo, -⟩ := head_cast_sends hv hq hqa
  have hGSTs : max g 0 ≤ slotStart r s := hGST.trans (hmono hBs)
  have hservice : slotStart r s + 3 * r.1.ΔAC ≤ b := by
    have := hmono (show s + 1 ≤ N by omega)
    rw [hsucc] at this
    linarith only [this, hNb, hΔ]
  have hg' : g ≤ slotStart r (s - 1) := by
    have he : slotStart r s = slotStart r (s - 1) + 4 * r.1.ΔAC := by
      rw [← hsucc]; congr 1; omega
    have := hmono (show s₀ ≤ s by omega)
    linarith only [hg, this, he, le_max_left g 0]
  -- the honest seats of slot `s`
  let K := r.2.sel (.c1 s)
  let H := K.filter (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hcard : K.card = min ep.headSeats (Fintype.card V) :=
    (show r.2.ExecutionValid from hv).selValid (.c1 s)
  have hne : K.Nonempty := Finset.card_pos.mp (hcard ▸ lt_min ep.headSeats_pos Fintype.card_pos)
  have hbad := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hh.2.2 (s := s)
    (show max g 0 ≤ slotStart r s + r.1.ΔAC by linarith only [hGSTs, hΔ])
    (show slotStart r s + r.1.ΔAC ≤ r.2.horizon by linarith only [hservice, hb, hΔ])) hne
  have hsplit := Finset.card_filter_add_card_filter_not (s := K)
    (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hlarge : K.card < 2 * H.card := by
    change 2 * (K.filter _).card < K.card at hbad
    dsimp only [H]; omega
  have hcomm : min (Fintype.card V) ep.headSeats ≤ 2 * H.card := by
    rw [min_comm, ← hcard]; exact hlarge.le
  -- an earlier honest ballot of slot in `[B.slot, N]` is above `B`
  have hBefore : ∀ c jc, jc < j → EmittedAt r c jc →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.signer ∈ r.2.sel (.c1 c.slot) →
      B.slot ≤ c.slot → c.slot ≤ N → RunExtends r ⟨B.root, .pending⟩ c.target := by
    intro c jc hjc hc _ _ hlo hhi
    rcases Nat.lt_or_ge B.slot c.slot with h | h
    · exact ih jc hjc c hc h hhi
    · exact hOwnSlot c jc hc (by omega)
  obtain ⟨hpost, ⟨k, hkj, hkB, hkf⟩, hBt, hV, -⟩ := gap_cast_window_line hh hnet hW hg hNb
    hB hs hq hqa hBa haN hy
  have hBj := Family.fg_blocks_mono hv _ hkj hkB
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (j + 1))).1
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := store_subset_honestBlocks hv (show j + 1 ≤ r.2.events.length by omega) hy
  have hBpost := Family.fg_blocks_mono hv _ (Nat.le_succ j) hBj
  have hFpost := ProtocolBlocks.anc_of_anc_universe hreach (hcoh.mono honestBlocks_subset_held)
    hsub hpost hBpost
  obtain ⟨A, hOwn, hKeep, hkind, hslot, hdl, hJoin, hRoot, hWI, hHeads, hPtc, hBlocks,
    hKeyed, hEmit, hReceipts, hEnv, hObs, hDecl, -, hLocks, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq hqa hy
  have hA : CastState r (r.2.key a.signer) j q a A := castState_iff.mpr
    ⟨hKeep, hkind, hslot, hdl, hJoin, hRoot, hWI, hHeads, hPtc, hBlocks,
      hKeyed, hEmit, hReceipts, hEnv, hObs, hDecl⟩
  let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
  have hview : AC.views sp A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hqslot : q.slot = s := by
    obtain ⟨-, -, -, -, W, hVT, -⟩ := Family.voter_event hv _ hq hkind
    rw [(AC.voterTally_iff.mp hVT).2.1, ← hslot, has, Nat.add_sub_cancel]
  have hK : q.heads.participants ⊆ K := by
    intro n hn
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hn
    rw [← hview] at hc
    obtain ⟨hcs, hc⟩ := AC.views_held_counts hc
    have hcs' : c.slot = s := by rwa [← hslot, has, Nat.add_sub_cancel] at hcs
    have seated {d : HeadVote (Fintype.card V)} {u : Time} (hd : (d, u) ∈ A.heads) :=
      (Compat.seated_iff.mp (Compat.seated_atCut hv (r.2.key a.signer) (j + 1))).2 _ (hHeads hd)
    rcases hc with h | ⟨_, hd, _, _, _, hds, _, hdk, _⟩
    · obtain ⟨⟨d, u⟩, hu, rfl⟩ := List.mem_map.mp h
      change d.slot = s at hcs'
      have hd := seated hu
      rw [hcs'] at hd
      exact hd
    · obtain ⟨⟨d, u⟩, hu, rfl⟩ := List.mem_map.mp hd
      change d.slot = c.slot at hds
      change d.signer = c.signer at hdk
      have hd := seated hu
      rw [hdk, hds, hcs'] at hd
      exact hd
  have hjH : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
    exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)).2
  have hyc : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    have h3 : r.2.cutTime (j + 1) = evtTime r j := by
      simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl]
    exact h3 ▸ hy
  have hVotes : ∀ n ∈ H, ∃ c ∈ q.heads.held, c.signer = n ∧ c ∈ q.heads.support ∧
      Extends q.frame ⟨B.root, .pending⟩ c.target ∧ ∀ d ∈ q.heads.held, d.signer = n → d = c := by
    intro n hn
    obtain ⟨hns, hnH⟩ := Finset.mem_filter.mp hn
    obtain ⟨c, jc, hc, hcn, hcs⟩ := honest_seat_casts hv hb hh.2.2.2.1.2
      s (by omega) hg' hservice n hns hnH
    have hcH : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon := hcn ▸ hnH
    have hjc : jc < j := by
      by_contra hn'
      have hjcl := emittedAt_lt_length hv hc
      have h1 := (emittedAt_time hv hc).2
      have h3 : r.2.cutTime (jc + 1) = evtTime r jc := by
        simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjcl]
      have h2 := Family.evtTime_le_evtTime hv (show j ≤ jc by omega) hjcl
      have h4 := hsucc s
      rw [← has] at h4
      rw [hcs] at h1
      simp only [slotStart] at h4
      linarith only [h1, h2, h3, h4, hjlo, hΔ]
    have hrun : RunExtends r ⟨B.root, .pending⟩ c.target :=
      hBefore c jc hjc hc hcH (by rw [hcs]; exact hcn ▸ hns) (by omega) (by omega)
    obtain ⟨F₀, -, hrun'⟩ := runExtends_iff.mp hrun
    obtain ⟨T, hT, hTr, hBT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F₀, ∅⟩) hinj hBH hrun'
    have heq : ∀ C ∈ HonestBlocks r, C.root = c.target.root → C = T := fun C hC hCr =>
      hinj hC hT (hCr.trans hTr.symm)
    obtain ⟨hheld, hsup, X, hX, hXr⟩ := voter_view_supports_honest_cast hv hnc hnet hc
      hcH (by omega) hcs (hg'.trans (hmono (show s - 1 ≤ s by omega))) hq hkind hqslot hy
      hservice
      (fun C hC hCr => heq C hC hCr ▸ hpost.trans hBT)
      (fun C hC hCr => emitted_target_shape hv hnc hc hC hCr)
    have hext := runExtends_in_cast hv hnc hq hqa (by omega) hyc hrun ⟨eraseBlock B, hBt, rfl⟩
      ⟨X, hX, hXr⟩
    refine ⟨c, hheld, hcn, hsup, hext, ?_⟩
    intro d hd hdn
    exact views_honest_unique hv ha hA (hview.symm ▸ hheld) (hview.symm ▸ hd)
      (hdn.trans hcn.symm) hcH
  have hGap : GapLineBefore r B s j := gapLineBefore_iff.mpr fun c jc hjc hc hcH hseat hlo hhi =>
    hBefore c jc hjc hc hcH hseat hlo (by omega)
  have hRun : ∀ l ∈ A.locks, sp.slot q.time - 1 ≤ l.slot →
      (∃ X ∈ q.frame.tree, X.root = l.target.root) →
      NodesComparable r ⟨B.root, .pending⟩ l.target := by
    intro l hl hls _
    have hls' : s ≤ l.slot := by simpa only [sp, ← hslot, has, Nat.add_sub_cancel] using hls
    refine castLocks_comparable_gap hv hnc hF hjl hyc hq hqa has rfl hBs hGap
      (fun c jc hjc hc hcH hseat hcs => nodesComparable_iff.mpr
        (Or.inl (hBefore c jc hjc hc hcH hseat (by omega) (by omega)))) ?_ hLocks hOwn l hl hls'
    intro q' hq' hk hlo
    have hle : q'.slot ≤ s + 1 := by
      have := optimistic_slot_le_cast hv hq hqa hq' hk
      omega
    exact (committeeHonestHalf_iff.mp hF) q'.slot (by omega) (by
      change slotStart r q'.slot ≤ r.2.horizon
      linarith only [hmono hle, hmono (show s + 1 ≤ N by omega), hNb, hb, hΔ])
  have hAnchor := castAnchor_comparable_node hv hnc hjl hyc hq hqa (P := ⟨B.root, .pending⟩)
    rfl hBj hFpost hWI H hcomm (fun n hn => by
      obtain ⟨c, hhc, hcn, hsup, hct, -⟩ := hVotes n hn
      exact ⟨c, hsup, hhc, hcn, hct⟩) hRun
  obtain ⟨aq, dq, hqd⟩ : ∃ aq dq, q.walkDomain = some (aq, dq) := by
    have hw := congrArg (fun l : List (Tally _) => l.head?.bind Tally.walkDomain) hWI
    unfold AC.walk at hw
    simp only [List.head?_cons, Option.bind_some] at hw
    exact ⟨_, _, hw.symm⟩
  have hext := gap_cast_above_status hv hq hqa hqd hkj hkB hkf hBt rfl
    (show (eraseBlock B).slot + 1 ≤ a.slot by change B.slot + 1 ≤ a.slot; omega) hBa .refl
    (Or.symm (hAnchor aq dq hqd)) H K (Finset.filter_subset _ _) hK hlarge hVotes hV
  exact nextSlot_cast_above_run hv hjl hyc hq hqa ⟨eraseBlock B, hBt, rfl⟩ hext

/-- The gap carry restricted to seated, horizon-honest HEAD voters. -/
theorem gapBallotsAbove_of_frameWindow {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → B.slot < a.slot → a.slot ≤ N →
      RunExtends r ⟨B.root, .pending⟩ a.target :=
  fun a j ha _ _ => emittedGapBallotsAbove_of_frameWindow hh hnet hb hW hg hNb hB hs hcasts a j ha

end Consensus.EpbsGoldilocks

end
