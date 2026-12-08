module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedWalk
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The opening is covered at every healed ready read

`healedHeadCovers_opening_at_update` covers a drained honest opening `B` with HEAD unanimity at
any honest cut `k` by `z` after the reader's tick at the update time `ts(m) + 6Δ` of a slot
`m ≥ B.slot`, with its clock in `[ts(m) + 6Δ, ts(m + 1) + 6Δ)`; `healedOpeningCovers_of_drained`
applies it at the end cut of a ready read (`HealedOpeningCovers`). With
`d = ts(B.slot) + 6Δ ≤ ts(m) + 6Δ`:

* the reader's finalized tip is comparable with `B` (`voterFinalized_comparable`; every high
  lock is on `B`'s line, since every horizon-honest ballot after the opening extends it,
  `opening_carried`). If `B` is below it, the floor covers `B`;
* otherwise the block row relays `B` to the reader's update tick, and `B`'s line is viable in
  the read store (`fg_line_viable_step`, `honestTargetsOnLine_of_drained'`,
  `hHigh_of_drained`);
* the raw anchor is comparable with `B` (`opening_anchor_comparable`). Below the anchor, `B` is
  covered (`healedHeadCovers_of_anchor`); above it, the raw walk passes `B`
  (`headReadAtCut_extends_of_drained_tick`, with the walk's domain and splits from
  `walk_line_of_viable` and the score slot's horizon-honest casts above `B` from
  `opening_carried`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The opening is covered at every ready read.** For a drained honest opening
`B` with `d = ts(B.slot) + 6Δ`: a reader ready at `t ∈ [d, z]` has its raw head at the end cut of
`t` covering `⟨B, PENDING⟩` (`HealedHeadCovers`). -/
def HealedOpeningCovers (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (z : Time) :
    Prop :=
  ∀ y t, slotStart r B.slot + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
    HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩

theorem healedOpeningCovers_iff {B : Beacon (Fintype.card V)} {z : Time} :
    HealedOpeningCovers r B z ↔
    ∀ y t, slotStart r B.slot + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩ :=
  Iff.rfl

private theorem slot_zero_of_initial' {y : V} {D : Beacon (Fintype.card V)}
    (h : D ∈ (Reads.atCut r y 0).node.fg.tree) : D.slot = 0 := by
  have h0 : (Reads.atCut r y 0).node.fg =
      Goldilocks.Store.init (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload := rfl
  change (Reads.atCut r y 0).node.fg.blocks D.root = some D at h
  rw [h0] at h
  unfold Goldilocks.Store.init at h
  dsimp only at h
  split_ifs at h
  obtain rfl := (Option.some.inj h).symm
  simp [Goldilocks.Params.genesisBlock]

private theorem anc_toFrame' {y : V} {K : Nat} {X : Beacon (Fintype.card V)}
    (h : (Reads.atCut r y K).node.fg.Anc (Reads.atCut r y K).node.fg.F X) :
    (Goldilocks.Node.frame (Reads.atCut r y K).node).Anc
      (Goldilocks.Node.frame (Reads.atCut r y K).node).F X := by
  induction h with
  | refl => exact .refl
  | @tail P Q hFP hp ih => exact ih.tail ⟨⟨hp.1, hFP⟩, ⟨hp.2.1, hFP.tail hp⟩, hp.2.2⟩

/-- **The opening is covered at a healed cut after an update tick.** At an honest cut `k` by
`z` of a reader that ticked at the update time `ts(m) + 6Δ` of a slot `m ≥ B.slot` before `k`,
with its clock in `[ts(m) + 6Δ, ts(m + 1) + 6Δ)`, the raw head covers `⟨B, PENDING⟩`. -/
theorem healedHeadCovers_opening_at_update (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} {k : Nat} (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z) {m jt : Nat}
    (hBm : B.slot ≤ m) (hjt : r.2.events[jt]? = some (.tick y (updateTime r m))) (hjtk : jt < k)
    (hlo : updateTime r m ≤ (Reads.atCut r y k).time)
    (hhi : (Reads.atCut r y k).time < updateTime r m + 4 * r.1.ΔAC) :
    HealedHeadCovers r y k ⟨B.root, .pending⟩ := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have htime := proposed_evtTime hB.1
  have margin' : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := htime ▸ margin
  have deadline' : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := htime ▸ deadline
  have hs := proposed_slot_pos hB.1
  have hss : slotStart r B.slot = 4 * r.1.ΔAC * B.slot := rfl
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hs
  have hzH := hD.2.2.2.2.2
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hCB := honestChildBinds hv hnc
  -- the update tick
  have hjtl : jt < r.2.events.length := (List.getElem?_eq_some_iff.mp hjt).1
  have hjtt : evtTime r jt = updateTime r m := Family.evtTime_of hjt
  have hjtc : evtTime r jt ≤ r.2.cutTime k := cutTime_le hv hjtk hk.1
  have hyt : r.2.point.HonestAt y (evtTime r jt) :=
    fun hf => hk.2 (r.2.point.faultyAt_mono hjtc hf)
  have hBmI : (B.slot : Int) ≤ m := by exact_mod_cast hBm
  have hdτ : slotStart r B.slot + 6 * r.1.ΔAC ≤ updateTime r m := by
    change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (m : Int) + 6 * r.1.ΔAC
    nlinarith
  -- the drained run's committee bound, carry step and seed ballot on `B`
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g (4 * r.1.ΔAC)
    (by linarith))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hdr _ => castRowSources_of_drained hv hnc hdr)
  have hgk := gstSlot_add_le_of_drained hD
  have hσ0 : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ B.slot := by
    have h0 : (g / (4 * r.1.ΔAC)).toNat ≤ (max g 0 / (4 * r.1.ΔAC)).toNat :=
      Int.toNat_le_toNat (Int.ediv_le_ediv (by linarith) (le_max_left g 0))
    omega
  have hsH : 4 * r.1.ΔAC * B.slot ≤ r.2.horizon := by
    change slotStart r B.slot ≤ _; linarith
  obtain ⟨k₀, hk₀, hk₀h⟩ := exists_honest_seat hv hF hσ0 hsH Fintype.card_pos
  have hmin : slotStart r (B.slot - 1) = slotStart r B.slot - 4 * r.1.ΔAC := by
    have hc : ((B.slot - 1 : Nat) : Int) = (B.slot : Int) - 1 := by omega
    simp only [slotStart, hc, mul_sub, mul_one]
  have hgp : g ≤ slotStart r (B.slot - 1) := by linarith [le_max_left g 0]
  obtain ⟨j₀, ha₀⟩ := openingCasts_of_unanimous hv hD.2.2.1 hzH hs hgp (by linarith)
    ((openingHeadUnanimous_iff r B z).mp unanimous) k₀ hk₀ hk₀h
  have ha₀z := (emittedAt_time hv ha₀).2
  have ha₀z' : r.2.cutTime (j₀ + 1) ≤ z := by
    change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC at ha₀z
    change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC ≤ z at deadline'
    linarith
  have hVoted : LineVotedBy r B z :=
    lineVotedBy_iff.mpr ⟨_, j₀, ha₀, ha₀z', le_rfl,
      ballotAbove_iff.mpr ⟨B, hBH, rfl, B, hBH, rfl, .refl⟩⟩
  -- every horizon-honest ballot from the opening's slot on is on `B`'s line
  have hLine : LineKeptByHonest r B z := by
    refine lineKeptByHonest_iff.mpr fun a j ha _ hjz hle T hT hTr => ?_
    have hjl := emittedAt_lt_length hv ha
    have hcut : r.2.cutTime (j + 1) = evtTime r j := by
      simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl]
    rcases Nat.lt_or_ge B.slot a.slot with hlt | hge
    · obtain ⟨B', -, hext⟩ :=
        opening_carried hclean hB margin deadline hD hAdm unanimous a j ha hlt hjz
      obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B', ∅⟩) hinj hBH hext
      obtain rfl : C = T := hinj hC hT (hCr.trans hTr.symm)
      exact Or.inr hBC
    · have hat := emitted_opening_target hv unanimous ha (by omega) (hcut ▸ hjz)
      rw [hat] at hTr
      obtain rfl : T = B := hinj hT hBH hTr
      exact Or.inl .refl
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD)
    (highSourceFloor_of hv hnc hD hF)
  have hlines : ∀ n, n ≤ r.2.events.length → r.2.cutTime n ≤ z → ∀ l n', n' ≤ n →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n' →
      RootsComparable r l.target.root B.root := by
    intro n hn hnz l n' hn' hl
    have hn'z := (cutTime_le hv hn' hn).trans hnz
    refine rootsComparable_high hv hnc hD hBH hF hK hVoted hl (hn'.trans hn) hn'z
      fun c jc hc hcH hjc hcs => ?_
    exact lineKeptByHonest_iff.mp hLine c jc hc hcH
      ((cutTime_le hv (by omega) (hn'.trans hn)).trans hn'z) hcs
  have hHigh : ∀ w K, B ∈ (Reads.atCut r w K).node.fg.tree →
      resetHeight r g + 1 ≤ ((Reads.atCut r w K).node.fg.σ B.root).h := fun w K hbk =>
    hHigh_of_drained hv hnc hD hF hK ha₀ ha₀z' le_rfl hBH rfl hbk
  -- the seed's voter holds `B` after its cast and accepted it by `ts(B.slot) + Δ`
  obtain ⟨q, hq, hem, hqh⟩ := emittedAt_iff.mp ha₀
  obtain ⟨e₀, he₀, he₀t⟩ := cast_event r hv hq hem
  have hj₀l : j₀ < r.2.events.length := (List.getElem?_eq_some_iff.mp he₀).1
  have hj₀t : r.2.cutTime (j₀ + 1) = q.time := by
    simpa only [Model.Run.cutTime, he₀] using he₀t
  have hxj : r.2.point.HonestAt (r.2.key k₀) (r.2.cutTime (j₀ + 1)) := hj₀t ▸ hqh
  obtain ⟨T₀, hT₀, hT₀r⟩ := emitted_target_held hv hq hem
  have hbx : B ∈ (Reads.atCut r (r.2.key k₀) (j₀ + 1)).node.fg.tree := by
    have hTB : T₀ = B := hinj (store_subset_honestBlocks hv hj₀l hxj hT₀) hBH hT₀r
    exact hTB ▸ hT₀
  obtain ⟨i₀, hij, hacc⟩ : ∃ i₀ < j₀ + 1, AcceptAt r (r.2.key k₀) i₀ B := by
    rcases Family.tree_first (r.2.key k₀) hbx with h0 | ⟨i₀, hi, hn, hp⟩
    · have := slot_zero_of_initial' h0; omega
    · exact ⟨i₀, hi, (Family.new_block hv (r.2.key k₀) hn hp).1⟩
  have hit : evtTime r i₀ ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC :=
    (cutTime_le hv (by omega : i₀ + 1 ≤ j₀ + 1) hj₀l).trans ha₀z
  have hxi : r.2.point.HonestAt (r.2.key k₀) (evtTime r i₀) :=
    fun hf => hxj (r.2.point.faultyAt_mono (cutTime_le hv (by omega) hj₀l) hf)
  -- the reader's finalized tip is comparable with `B`; below `B`, the floor covers it
  rcases voterFinalized_comparable hv hnc hD hA hj₀l hxj hbx (Nat.lt_of_succ_le (hHigh _ _ hbx))
      hk.1 hk.2 (hlines k hk.1 hkz) with hBF | hFB
  · exact healedHeadCovers_iff.mpr (Or.inl (runExtends_pending_of_anc hCB hBH hBF .pending))
  refine healedHeadCovers_iff.mpr (Or.inr ?_)
  -- the block row relays `B` to the reader's update tick
  have hFjt : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y jt).node.fg.F B :=
    ((Family.F_anc_le hv y hjtk.le).mono (store_subset_honestBlocks hv hk.1 hk.2)).trans hFB
  have hrs : ∀ j < k, RestartAt r y j → evtTime r j ≤ max g 0 := by
    intro j hj hR
    have hjk : evtTime r j ≤ r.2.cutTime k := cutTime_le hv hj hk.1
    exact hD.2.2.2.1.2.2.2.2.2 y j (fun hf => hk.2 (r.2.point.faultyAt_mono hjk hf)) hR
      (hjk.trans hkz)
  have hdl : EpbsGoldilocks.deadline r y jt (max (evtTime r i₀) g) r.1.ΔAC ≤ evtTime r jt := by
    refine (Family.deadline_le (S := max g 0) fun j hj hR => hrs j (by omega) hR).trans ?_
    rw [hjtt]
    have : max (max (evtTime r i₀) g) (max g 0) ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC :=
      max_le (max_le hit (by linarith [le_max_left g 0]))
        (max_le (by linarith [le_max_left g 0]) (by linarith [le_max_right g 0]))
    linarith
  obtain ⟨k', hk', hacc', hlt⟩ := hD.2.2.2.1.1.block (r.2.key k₀) i₀ B hxi (Or.inl hacc)
    y jt hyt (Family.tick_isCall hv hjt) (hjtc.trans hkz) hdl
    hFjt
  have hk'T : evtTime r k' < evtTime r jt :=
    hlt.trans_le ((Family.deadline_mono hv hk' _ _).trans hdl)
  have hk'j : k' < jt := by
    rcases hk'.lt_or_eq with h | rfl
    · exact h
    · exact absurd hk'T (lt_irrefl _)
  have hbk : B ∈ (Reads.atCut r y k).node.fg.tree :=
    Family.fg_blocks_mono hv y (by omega) (Family.accept_tree hv hacc')
  have hFbK : (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F B :=
    store_anc_of_held_anc hcoh (hFB.mono honestBlocks_subset_held) hbk
  -- `B`'s line is viable in the read store
  have hTL := honestTargetsOnLine_of_drained' hv hnc hD hBH hF hK hVoted hLine hk.1 hkz
  have hbv := fg_line_viable_step hv hD hBH k hk.1 hTL y hk.2 B hbk hFbK .refl (hHigh y k hbk)
  set L := Reads.atCut r y k with hLdef
  set Φ := Goldilocks.Node.frame L.node with hΦdef
  have hBΦ : B ∈ Φ.tree := ⟨hbk, hFbK⟩
  have hBv : B ∈ Φ.viableTree Φ.tree := by
    obtain ⟨-, -, W, -, hWv, hBW⟩ := hbv
    exact ⟨hBΦ, anc_toFrame' hFbK, W, ⟨hWv.1, hWv.2.1⟩, hWv, hBW⟩
  -- the score window of the read: `ts(m + 1) + 2Δ ≤ L.time < ts(m + 2) + 2Δ`
  set sp := Family.params L with hspdef
  have hts : ∀ a : Int, sp.ts a = 4 * r.1.ΔAC * a := fun _ => rfl
  have hupd : updateTime r m = 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC := by
    change 4 * r.1.ΔAC * (m : Int) + 6 * r.1.ΔAC = _; push_cast; ring
  have ht0 : 0 ≤ L.time := by
    have : (0 : Time) ≤ 4 * r.1.ΔAC * (m : Int) := mul_nonneg (by linarith) (by positivity)
    change 4 * r.1.ΔAC * (m : Int) + 6 * r.1.ΔAC ≤ _ at hlo
    linarith
  have hσ : ((B.slot + 1 : Nat) : Int) ≤ sp.slot L.time := by
    refine (ProtocolBlocks.ts_le_iff_le_slot sp ht0 _).mp ?_
    rw [hts]; push_cast
    change 4 * r.1.ΔAC * (m : Int) + 6 * r.1.ΔAC ≤ _ at hlo
    nlinarith
  have hFH : (Reads.atCut r y k).node.fg.F ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hk.1 hk.2
      (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2
  rcases opening_anchor_comparable hclean hB margin deadline hD hAdm unanimous hk hkz
      (by exact_mod_cast hσ) ⟨B, hBΦ, rfl⟩ with hbelow | habove
  · obtain ⟨-, -, hFr, -⟩ := rawFrame_wellFormed r y k
    exact hbelow.trans (outputHead_extends_anchor hFr)
  refine headReadAtCut_extends_of_drained_tick hclean hD
    (show g ≤ 4 * r.1.ΔAC * (m : Int) by
      have : 4 * r.1.ΔAC * (B.slot : Int) ≤ 4 * r.1.ΔAC * (m : Int) :=
        mul_le_mul_of_nonneg_left hBmI (by linarith)
      linarith [le_max_left g 0])
    (hupd ▸ hjt) le_rfl hjtk hk hkz (runExtends_pending_of_anc hCB hFH hFB .pending)
    ⟨B, hBΦ, rfl⟩
    (fun a j he has _ => ?_) ⟨?_, ?_, Or.inr habove,
      walk_line_of_viable hv hk.1 hBΦ hBv (Nat.le_of_succ_le (by exact_mod_cast hσ)) _⟩
  · have hat := (emittedAt_time hv he).2
    rw [has] at hat
    refine opening_carried hclean hB margin deadline hD hAdm unanimous a j he (by omega) ?_
    have := hjtc.trans hkz
    rw [hjtt, hupd] at this
    push_cast at hat this ⊢
    linarith
  · change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ _
    rw [← hupd]; exact hlo
  · change _ < 4 * r.1.ΔAC * ((m + 2 : Nat) : Int) + 2 * r.1.ΔAC
    have : updateTime r m + 4 * r.1.ΔAC = 4 * r.1.ΔAC * ((m + 2 : Nat) : Int) + 2 * r.1.ΔAC := by
      rw [hupd]; push_cast; ring
    rw [← this]; exact hhi

/-- **The opening is covered at every healed ready read** (`HealedOpeningCovers`): at the end
cut of a ready read, at its clock, after the reader's tick at the update time of its score slot
(`healedHeadCovers_opening_at_update`). -/
theorem healedOpeningCovers_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) (unanimous : OpeningHeadUnanimous r B z) :
    HealedOpeningCovers r B z := by
  refine healedOpeningCovers_iff.mpr fun y t hdt htz ready => ?_
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have htime := proposed_evtTime hB.1
  have margin' : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := htime ▸ margin
  have hss : slotStart r B.slot = 4 * r.1.ΔAC * B.slot := rfl
  -- the read cut and its clock
  set k := ((epbsSystem ep V).trace r).endCut t with hkdef
  obtain ⟨hct, -⟩ := ready.readyCut_endCut hv
  have hk : HonestCut r y k := (honestCut_endCut_of_readyRead ready).1
  have hyt : r.2.point.HonestAt y t := ready.2.2.1
  have hawake := hD.2.2.1.2.1.2
  have hgt : max g 0 ≤ t := by linarith
  obtain ⟨jt, hjt⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total y t (by linarith [le_max_right g 0]) ready.2.1 hyt
      (hawake y t hgt ready.2.1 hyt))
  have hjtl : jt < r.2.events.length := (List.getElem?_eq_some_iff.mp hjt).1
  have hjtk : jt < k := event_lt_endCut hjtl (Family.evtTime_of hjt).le
  have hLt : (Reads.atCut r y k).time = t := by
    refine le_antisymm ?_ ?_
    · exact hct ▸ (Family.key_time_queuedHeads r hv y hk.1).2.2.1
    · exact clock_ge_of_event hv hjt rfl hjtk
  -- the score window: `ts(m) + 6Δ ≤ t < ts(m + 1) + 6Δ`, with `B.slot ≤ m`
  set sp := Family.params (Reads.atCut r y k) with hspdef
  have hts : ∀ a : Int, sp.ts a = 4 * r.1.ΔAC * a := fun _ => rfl
  obtain ⟨m, hBm, hlo, hhi⟩ : ∃ m : Nat, B.slot ≤ m ∧ updateTime r m ≤ t ∧
      t < updateTime r m + 4 * r.1.ΔAC := by
    have ht2 : 0 ≤ t - 2 * r.1.ΔAC := by linarith [hss ▸ (show (0 : Time) ≤ slotStart r B.slot
      from mul_nonneg (by linarith) (by positivity))]
    have hlo' : ((B.slot + 1 : Nat) : Int) ≤ sp.slot (t - 2 * r.1.ΔAC) :=
      (ProtocolBlocks.ts_le_iff_le_slot sp ht2 _).mp (by rw [hts]; push_cast; linarith)
    have hself : sp.ts (sp.slot (t - 2 * r.1.ΔAC)) ≤ t - 2 * r.1.ΔAC :=
      (ProtocolBlocks.ts_le_iff_le_slot sp ht2 _).mpr le_rfl
    have hnext : ¬ sp.ts (sp.slot (t - 2 * r.1.ΔAC) + 1) ≤ t - 2 * r.1.ΔAC := fun h => by
      have := (ProtocolBlocks.ts_le_iff_le_slot sp ht2 _).mp h; omega
    refine ⟨sp.slot (t - 2 * r.1.ΔAC) - 1, by omega, ?_, ?_⟩
    · have hc : ((sp.slot (t - 2 * r.1.ΔAC) - 1 : Nat) : Int) =
          sp.slot (t - 2 * r.1.ΔAC) - 1 := by omega
      change 4 * r.1.ΔAC * ((sp.slot (t - 2 * r.1.ΔAC) - 1 : Nat) : Int) + 6 * r.1.ΔAC ≤ t
      rw [hc]; rw [hts] at hself; linarith
    · have hc : ((sp.slot (t - 2 * r.1.ΔAC) - 1 : Nat) : Int) =
          sp.slot (t - 2 * r.1.ΔAC) - 1 := by omega
      change t < 4 * r.1.ΔAC * ((sp.slot (t - 2 * r.1.ΔAC) - 1 : Nat) : Int) + 6 * r.1.ΔAC +
        4 * r.1.ΔAC
      rw [hc]; rw [hts] at hnext; push Not at hnext; linarith
  -- the reader's tick at the update time
  have hBmI : (B.slot : Int) ≤ m := by exact_mod_cast hBm
  have hgτ : max g 0 ≤ updateTime r m := by
    change max g 0 ≤ 4 * r.1.ΔAC * (m : Int) + 6 * r.1.ΔAC
    nlinarith
  have hyτ : r.2.point.HonestAt y (updateTime r m) :=
    fun hf => hyt (r.2.point.faultyAt_mono hlo hf)
  obtain ⟨iτ, hiτ⟩ := List.mem_iff_getElem?.mp (hv.tick_total y (updateTime r m)
    (le_trans (le_max_right g 0) hgτ) (hlo.trans ready.2.1) hyτ
    (hawake y _ hgτ (hlo.trans ready.2.1) hyτ))
  have hiτl : iτ < r.2.events.length := (List.getElem?_eq_some_iff.mp hiτ).1
  have hiτk : iτ < k := event_lt_endCut hiτl ((Family.evtTime_of hiτ).trans_le hlo)
  exact healedHeadCovers_opening_at_update hclean hB margin deadline hD hAdm unanimous hk
    (hct ▸ htz) hBm hiτ hiτk (hLt ▸ hlo) (hLt ▸ hhi)

end Consensus.EpbsGoldilocks

end
