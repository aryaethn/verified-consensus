module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderWindowNode
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchorNode
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Slot unanimity propagates to the next slot's honest casts, given the cast line

Every honest HEAD of slot `B.slot + 1` emitted by a seat honest at the horizon extends
`⟨B, PENDING⟩` (the unfolded `NextBallotsAbove r B.root (B.slot + 1)`), when every honest HEAD of
`B.slot` targets `⟨B, PENDING⟩` (`HeadsTargetProposal`) and at each such cast the proposal is on the
caster's line (`castLine`): above the post-cast finalized block, stored before the cast's freeze,
and in the viable tree of the cast frame. The seat majority of the cast view comes from service; the
cast anchor is comparable with `⟨B, PENDING⟩` through the earlier casts, by induction on the
emitting event (`nextSlot_cast_above`). This is the frame-window argument with the window's line
supplier replaced by `castLine`, so it applies in a drained run without a frame window. -/

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Named input: the proposal is on every honest next-slot caster's line**: at an honest HEAD
cast of slot `B.slot + 1`, given that the earlier such casts extend `⟨B, PENDING⟩`, either this
cast does too, or `B` is above the post-cast finalized block, stored before the cast's freeze, and
in the viable tree of the cast frame. -/
def NextCastLine (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∀ {v : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)},
    q ∈ Reads.talliesAt r v j → q.emittedHead = some a → a.slot = B.slot + 1 →
    r.2.point.HonestAt v (evtTime r j) →
    (∀ c jc, jc < j → EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 (B.slot + 1)) → c.slot = B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ c.target) →
    RunExtends r ⟨B.root, .pending⟩ a.target ∨
    (Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B ∧
      (∃ k ≤ j, B ∈ (Reads.atCut r v k).node.fg.tree ∧
        r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
          ((Family.params (Reads.atCut r v j)).slot q.time)) ∧
      eraseBlock B ∈ q.frame.viableTree q.frame.tree)

theorem nextCastLine_iff {B : Beacon (Fintype.card V)} : NextCastLine r B ↔
    ∀ {v : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)},
      q ∈ Reads.talliesAt r v j → q.emittedHead = some a → a.slot = B.slot + 1 →
      r.2.point.HonestAt v (evtTime r j) →
      (∀ c jc, jc < j → EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
        c.signer ∈ r.2.sel (.c1 (B.slot + 1)) → c.slot = B.slot + 1 →
        RunExtends r ⟨B.root, .pending⟩ c.target) →
      RunExtends r ⟨B.root, .pending⟩ a.target ∨
      (Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B ∧
        (∃ k ≤ j, B ∈ (Reads.atCut r v k).node.fg.tree ∧
          r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
            ((Family.params (Reads.atCut r v j)).slot q.time)) ∧
        eraseBlock B ∈ q.frame.viableTree q.frame.tree) := Iff.rfl

/-- **Slot unanimity propagates through the next slot's honest casts**, given the proposal on the
casters' lines (`NextCastLine`), GST before the previous slot and service through the next slot's
regular close. -/
theorem nextBallots_of_castLine {g b : Time} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon) {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hpos : 0 < B.slot) (hg' : g ≤ slotStart r (B.slot - 1))
    (hservice : slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ b)
    (hcasts : HeadsTargetProposal r B) (castLine : NextCastLine r B) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 (B.slot + 1)) → a.slot = B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ a.target := by
  classical
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hprev : slotStart r B.slot = slotStart r (B.slot - 1) + 4 * r.1.ΔAC := by
    conv_lhs => rw [show B.slot = (B.slot - 1) + 1 by omega]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hGST : max g 0 ≤ slotStart r B.slot := by
    have h0 : (0 : Time) ≤ slotStart r (B.slot - 1) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
    exact max_le (by linarith only [hg', hprev, hΔ]) (by linarith only [h0, hprev, hΔ])
  have hservice' : slotStart r B.slot + 3 * r.1.ΔAC ≤ b := by
    linarith only [hservice, hstep, hΔ]
  let _ : Nonempty V := ⟨r.2.key B.proposer⟩
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := B.slot)
    ((le_max_left g 0).trans hGST)
  let K := r.2.sel (.c1 B.slot)
  let H := K.filter (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hcard : K.card = min ep.headSeats (Fintype.card V) :=
    (show r.2.ExecutionValid from hv).selValid (.c1 B.slot)
  have hne : K.Nonempty := Finset.card_pos.mp (hcard ▸ lt_min ep.headSeats_pos Fintype.card_pos)
  have hbad := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hh.2.2 (s := B.slot)
    (show max g 0 ≤ slotStart r B.slot + r.1.ΔAC by linarith only [hGST, hΔ])
    (show slotStart r B.slot + r.1.ΔAC ≤ r.2.horizon by linarith only [hservice', hb, hΔ])) hne
  have hsplit := Finset.card_filter_add_card_filter_not (s := K)
    (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hlarge : K.card < 2 * H.card := by
    change 2 * (K.filter _).card < K.card at hbad
    dsimp only [H]; omega
  have hcomm : min (Fintype.card V) ep.headSeats ≤ 2 * H.card := by
    rw [min_comm, ← hcard]; exact hlarge.le
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  intro a j
  induction j using Nat.strong_induction_on generalizing a with
  | _ j ih =>
  intro ha _ _ has
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  have hjl := emittedAt_lt_length hv ha
  have hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) :=
    (head_cast_sends hv hq hqa).2.1 ▸ hqh
  rcases castLine hq hqa has hy (fun c jc hjc hc hcH hseat hcs => ih jc hjc c hc hcH hseat hcs)
    with hdone | ⟨hpost, ⟨k, hkj, hkB, hkf⟩, hVT⟩
  · exact hdone
  obtain ⟨hBt, -, W, hW, hWv, hBW⟩ := hVT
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
  have hqslot : q.slot = B.slot := by
    obtain ⟨-, -, -, -, W, hVT, -⟩ := Family.voter_event hv _ hq hkind
    rw [(AC.voterTally_iff.mp hVT).2.1, ← hslot, has, Nat.add_sub_cancel]
  have hK : q.heads.participants ⊆ K := by
    intro n hn
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hn
    rw [← hview] at hc
    obtain ⟨hcs, hc⟩ := AC.views_held_counts hc
    have hcs' : c.slot = B.slot := by rwa [← hslot, has, Nat.add_sub_cancel] at hcs
    have seated {d : HeadVote (Fintype.card V)} {u : Time} (hd : (d, u) ∈ A.heads) :=
      (Compat.seated_iff.mp (Compat.seated_atCut hv (r.2.key a.signer) (j + 1))).2 _ (hHeads hd)
    rcases hc with h | ⟨_, hd, _, _, _, hds, _, hdk, _⟩
    · obtain ⟨⟨d, u⟩, hu, rfl⟩ := List.mem_map.mp h
      change d.slot = B.slot at hcs'
      have hd := seated hu
      rw [hcs'] at hd
      exact hd
    · obtain ⟨⟨d, u⟩, hu, rfl⟩ := List.mem_map.mp hd
      change d.slot = c.slot at hds
      change d.signer = c.signer at hdk
      have hd := seated hu
      rw [hdk, hds, hcs'] at hd
      exact hd
  have hVotes : ∀ n ∈ H, ∃ c ∈ q.heads.held, c.signer = n ∧ c ∈ q.heads.support ∧
      c.target = ⟨B.root, .pending⟩ ∧ ∀ d ∈ q.heads.held, d.signer = n → d = c := by
    intro n hn
    obtain ⟨hns, hnH⟩ := Finset.mem_filter.mp hn
    obtain ⟨c, jc, hc, hcn, hcs⟩ := honest_seat_casts hv hb hh.2.2.2.1.2
      B.slot hpos hg' hservice' n hns hnH
    have hct := headsTargetProposal_iff.mp hcasts c jc hc hcs
    have hroot := congrArg Node.root hct
    have heq : ∀ C ∈ HonestBlocks r, C.root = c.target.root → C = B := fun C hC hCr =>
      hinj hC hBH (hCr.trans hroot)
    obtain ⟨hheld, hsup, -⟩ := voter_view_supports_honest_cast hv hnc hnet hc
      (hcn ▸ hnH) hpos hcs ((le_max_left g 0).trans hGST) hq hkind hqslot hy hservice'
      (fun C hC hCr => heq C hC hCr ▸ hpost)
      (fun C hC hCr => (heq C hC hCr).symm ▸ ⟨hcs.ge, fun _ => congrArg Node.status hct⟩)
    refine ⟨c, hheld, hcn, hsup, hct, ?_⟩
    intro d hd hdn
    exact views_honest_unique hv ha hA (hview.symm ▸ hheld) (hview.symm ▸ hd)
      (hdn.trans hcn.symm) (hcn ▸ hnH)
  have hEarlier : NextLineBefore r B j := nextLineBefore_iff.mpr <| by
    intro c jc hjc hc hcH hcs hlo hhi
    rcases (by omega : c.slot = B.slot ∨ c.slot = B.slot + 1) with h | h
    · rw [headsTargetProposal_iff.mp hcasts c jc hc h]
      exact ⟨B, hBH, .refl⟩
    · exact ih jc hjc c hc hcH (h ▸ hcs) h
  have hRun : ∀ l ∈ A.locks, sp.slot q.time - 1 ≤ l.slot →
      (∃ X ∈ q.frame.tree, X.root = l.target.root) →
      NodesComparable r ⟨B.root, .pending⟩ l.target := by
    intro l hl hls _
    have hls' : B.slot ≤ l.slot := by simpa only [sp, ← hslot, has, Nat.add_sub_cancel] using hls
    refine castLocks_comparable hv hnc hF hjl hy hq hqa has rfl hEarlier ?_ hLocks hOwn l hl hls'
    intro q' hq' hk hlo
    have hle : q'.slot ≤ B.slot + 1 := by
      have := optimistic_slot_le_cast hv hq hqa hq' hk
      omega
    exact (committeeHonestHalf_iff.mp hF) q'.slot hlo (by
      change slotStart r q'.slot ≤ r.2.horizon
      linarith only [hmono hle, hservice, hb, hΔ])
  have hAnchor := castAnchor_comparable_node hv hnc hjl hy hq hqa (P := ⟨B.root, .pending⟩)
    rfl hBj hFpost hWI H hcomm (fun n hn => by
      obtain ⟨c, hhc, hcn, hsup, hct, -⟩ := hVotes n hn
      exact ⟨c, hsup, hhc, hcn, hct ▸ .refl⟩) hRun
  obtain ⟨aq, dq, hqd⟩ : ∃ aq dq, q.walkDomain = some (aq, dq) := by
    have hw := congrArg (fun l : List (Tally _) => l.head?.bind Tally.walkDomain) hWI
    unfold AC.walk at hw
    simp only [List.head?_cons, Option.bind_some] at hw
    exact ⟨_, _, hw.symm⟩
  have hext := nextSlot_cast_above hv hq hqa hqd hkj hkB hkf hBt rfl
    (show B.slot + 1 = a.slot from has.symm) (by omega) (Or.symm (hAnchor aq dq hqd))
    H K (Finset.filter_subset _ _) hK hlarge
    (fun n hn => by
      obtain ⟨c, hc, hcn, hsup, hct, huniq⟩ := hVotes n hn
      exact ⟨c, hc, hcn, hsup, hct ▸ .refl, huniq⟩) hW hWv hBW
  exact nextSlot_cast_above_run hv hjl hy hq hqa ⟨eraseBlock B, hBt, rfl⟩ hext

/-- **Named input: the proposal is on every honest close reader's line**: at an honest tick at
`B`'s regular close `ts(B.slot + 1) + 2Δ`, `B` is rooted in the reader's frame and above the
post-tick finalized block. -/
def CloseLine (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∀ y j, r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
    r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    B ∈ (Reads.atCut r y j).node.fg.toFrame.tree ∧
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F B

theorem closeLine_iff {B : Beacon (Fintype.card V)} : CloseLine r B ↔
    ∀ y j, r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
      r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      B ∈ (Reads.atCut r y j).node.fg.toFrame.tree ∧
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F B := Iff.rfl

/-- **The close reader's live locks are comparable with a unanimous proposal**, given the next
casters' lines (`nextBallots_of_castLine`) and the close readers' lines (`CloseLine`): the HEADs of
`B.slot` and `B.slot + 1` extend `⟨B, PENDING⟩`, and the deadline tally's unlock quorum comes from
the honest seats' casts (`readerLocks_at_tick_node`). The frame-window argument with the window's
line suppliers replaced by the named inputs. -/
theorem closeStoredLocks_of_lines {g b : Time} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon) {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hpos : 0 < B.slot) (hg' : g ≤ slotStart r (B.slot - 1))
    (hservice₂ : slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ b)
    (hcasts : HeadsTargetProposal r B) (castLine : NextCastLine r B) (closeLine : CloseLine r B) :
    CloseStoredLocks r B := by
  classical
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hprev : slotStart r B.slot = slotStart r (B.slot - 1) + 4 * r.1.ΔAC := by
    conv_lhs => rw [show B.slot = (B.slot - 1) + 1 by omega]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hGST : max g 0 ≤ slotStart r B.slot := by
    have h0 : (0 : Time) ≤ slotStart r (B.slot - 1) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
    exact max_le (by linarith only [hg', hprev, hΔ]) (by linarith only [h0, hprev, hΔ])
  have hservice : slotStart r B.slot + 3 * r.1.ΔAC ≤ b := by
    linarith only [hservice₂, hstep, hΔ]
  let _ : Nonempty V := ⟨r.2.key B.proposer⟩
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := B.slot)
    ((le_max_left g 0).trans hGST)
  have hNext := nextBallots_of_castLine hh hnet hb hB hpos hg' hservice₂ hcasts castLine
  have hline : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → B.slot ≤ a.slot → a.slot ≤ B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ a.target := by
    intro a j ha hH hseat hlo hhi
    rcases (by omega : a.slot = B.slot ∨ B.slot + 1 = a.slot) with h | h
    · rw [headsTargetProposal_iff.mp hcasts a j ha h]
      exact ⟨B, hBH, .refl⟩
    · exact hNext a j ha hH (h ▸ hseat) h.symm
  refine closeStoredLocks_iff.mpr fun y j hj hy => ?_
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hjt := Family.evtTime_of hj
  obtain ⟨hmem, hpost⟩ := closeLine y j hj hy
  let t := slotStart r (B.slot + 1) + r.1.ΔAC
  have htj : t < evtTime r j := by rw [hjt]; dsimp only [t, Model.Event.time]; linarith only [hΔ]
  have htz : t ≤ r.2.horizon := htj.le.trans
    (hjt.symm ▸ (hv.in_horizon _ (List.mem_of_getElem? hj)).2)
  have hgt : max g 0 ≤ t := by dsimp only [t]; linarith only [hstep, hGST, hΔ]
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hyt : r.2.point.HonestAt y t := fun h => hyj (r.2.point.faultyAt_mono htj.le h)
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total y t ((le_max_right g 0).trans hgt) htz hyt (hh.2.2.2.1.2 y t hgt htz hyt))
  have hdl := (List.getElem?_eq_some_iff.mp hd).1
  have hdt : evtTime r d = t := Family.evtTime_of hd
  have hdj : d < j := by
    by_contra! h
    exact htj.not_ge (hdt ▸ Family.evtTime_le_evtTime hv h hdl)
  refine close_stored_locks_of_nodesComparable hh.1 hjl hyj hmem fun l hl _ _ => ?_
  refine readerLocks_at_tick_node hv hnc hh.2.2 hBH rfl hF hGST hd hj hy hline ?_ l hl
  intro q k hk hq hkind hslot st _ _ hframe hsub
  have hky : r.2.point.HonestAt y (r.2.cutTime (k + 1)) :=
    fun h => hyj (r.2.point.faultyAt_mono (cutTime_le hv (by omega : k + 1 ≤ j + 1) hjl) h)
  have hfloor := ((Family.F_anc_le hv y (show k + 1 ≤ j + 1 by omega)).mono
    (store_subset_honestBlocks hv (show j + 1 ≤ r.2.events.length by omega) hyj)).trans hpost
  have hcard : (r.2.sel (.c1 B.slot)).card = min ep.headSeats (Fintype.card V) :=
    (show r.2.ExecutionValid from hv).selValid (.c1 B.slot)
  have hne : (r.2.sel (.c1 B.slot)).Nonempty :=
    Finset.card_pos.mp (hcard ▸ lt_min ep.headSeats_pos Fintype.card_pos)
  let H := (r.2.sel (.c1 B.slot)).filter (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have htime : slotStart r B.slot + r.1.ΔAC ≤ b := by linarith only [hservice, hΔ]
  have hbad := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hh.2.2 (s := B.slot)
    (show max g 0 ≤ slotStart r B.slot + r.1.ΔAC by linarith only [hGST, hΔ])
    (htime.trans hb)) hne
  have hsplit := Finset.card_filter_add_card_filter_not (s := r.2.sel (.c1 B.slot))
    (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hlarge : (r.2.sel (.c1 B.slot)).card < 2 * H.card := by dsimp only [H]; omega
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hvotes : ∀ n ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = n ∧
      c.target = ⟨B.root, .pending⟩ ∧ ∃ X ∈ q.frame.tree, X.root = B.root := by
    intro n hn
    obtain ⟨hns, hnH⟩ := Finset.mem_filter.mp hn
    obtain ⟨c, m, hc, hcn, hcs⟩ := honest_seat_casts hv hb hh.2.2.2.1.2
      B.slot hpos hg' hservice n hns hnH
    have hct := headsTargetProposal_iff.mp hcasts c m hc hcs
    have hroot := congrArg Node.root hct
    have heq : ∀ C ∈ HonestBlocks r, C.root = c.target.root → C = B := fun C hC hCr =>
      hinj hC hBH (hCr.trans hroot)
    obtain ⟨hheld, hsup, X, hX, hXr⟩ := voter_view_supports_honest_cast hv hnc hnet hc
      (hcn ▸ hnH) hpos hcs ((le_max_left g 0).trans hGST) hq hkind hslot hky hservice
      (fun C hC hCr => heq C hC hCr ▸ hfloor)
      (fun C hC hCr => (heq C hC hCr).symm ▸ ⟨hcs.ge, fun _ => congrArg Node.status hct⟩)
    exact ⟨c, hsup, hheld, hcn, hct, X, hX, hXr.trans hroot⟩
  obtain ⟨n, hn⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨_, _, _, _, _, X, hX, hXr⟩ := hvotes n hn
  rw [hframe] at hX
  obtain ⟨C, ⟨hC, hFC⟩, hCe⟩ := hX
  have hCr : C.root = B.root := (congrArg Goldilocks.Block.root hCe).trans hXr
  have hyd : r.2.point.HonestAt y (r.2.cutTime (d + 1)) := by
    change r.2.point.HonestAt y (evtTime r d)
    exact hdt.symm ▸ hyt
  obtain rfl : C = B := hinj (store_subset_honestBlocks hv (by omega) hyd (hsub hC)) hBH hCr
  refine ⟨hC, hFC, H, ?_, fun n hn => ?_⟩
  · change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [min_comm, ← hcard]
    exact hlarge.le
  · obtain ⟨c, hsup, hheld, hcn, hct, -⟩ := hvotes n hn
    exact ⟨c, hsup, hheld, hcn, hct ▸ .refl⟩

end Consensus.EpbsGoldilocks

end
