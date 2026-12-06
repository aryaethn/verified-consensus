module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedReadOld
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedWalk
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarryPrior
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A later ready cut has an actual update tick from the opening's slot or later.
The cut may end at the next update before the reader's tick, but none of the reader's own
events in the prefix can then be at that update. -/
private theorem healed_read_window (hv : (epbsSystem ep V).Valid r) {B : Beacon (Fintype.card V)}
    (hB : 0 < B.slot) {y : V} {k : Nat} (hk : ReadyCut r y k)
    (hdk : slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime k) :
    ∃ m i, B.slot ≤ m ∧ i < k ∧ r.2.events[i]? = some (.tick y (updateTime r m)) ∧
      r.2.cutTime k ≤ updateTime r m + 4 * r.1.ΔAC ∧
      updateTime r m ≤ (Reads.atCut r y k).time ∧
      (Reads.atCut r y k).time < updateTime r m + 4 * r.1.ΔAC ∧
      ∀ j < k, ∀ e, r.2.events[j]? = some e → e.node = y →
        e.time < updateTime r m + 4 * r.1.ΔAC := by
  have hΔ := r.1.ΔAC_pos
  have hB' : (1 : Int) ≤ B.slot := by exact_mod_cast hB
  change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC < _ at hdk
  have hT : 10 * r.1.ΔAC ≤ r.2.cutTime k := by
    nlinarith only [hdk, mul_nonneg hΔ.le (sub_nonneg.mpr hB')]
  obtain ⟨m, i, hi, hik, _, _, hcut, _, hlo, hhi, hbefore⟩ := readWindow_of_readyCut hv hk hT
  refine ⟨m, i, ?_, hik, hi, hcut, hlo, hhi, hbefore⟩
  by_contra! h
  have hm : (m : Int) + 1 ≤ B.slot := by omega
  change r.2.cutTime k ≤ 4 * r.1.ΔAC * (m : Int) + 6 * r.1.ΔAC + 4 * r.1.ΔAC at hcut
  nlinarith only [hcut, hdk, mul_nonneg hΔ.le (sub_nonneg.mpr hm)]

/-- The recent optimistic writer supplies a stored seed of its own slot. The read and
every intervening AC call where finality has not already covered the tip must have the
tip in their refined domains. -/
def RecentHealedLockDomain (r : (epbsSystem ep V).Run) (y : V) (e k m : Nat) (x : Node) : Prop :=
  ∃ seed ∈ (Reads.atCut r y (e + 1)).node.ac.locks, seed.slot = m ∧ m + 1 ≤ seed.expiry ∧
    RunExtends r x seed.target ∧
    (∀ j, e + 1 ≤ j → j < k →
      ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
      ∀ (p : Nat) (en : LogEntry (params (Reads.atCut r y j))), (eventLog r y j)[p]? = some en →
      ∀ ℓ : ACLabel (epbsAC (params (Reads.atCut r y j))), en.cut = .ac ℓ →
      ∀ w, { seed with target := w } ∈ en.acPre.locks → RunExtends r x w →
        let Φ := eraseFrame ℓ.frame
        AC.domain (params (Reads.atCut r y j)) en.acPre Φ Φ.tree x) ∧
    (let L := Reads.atCut r y k
     let Φ := Goldilocks.Node.frame L.node
     ∀ w, { seed with target := w } ∈ L.node.ac.locks → RunExtends r x w →
       AC.domain (params L) L.node.ac Φ Φ.tree x)

private theorem healedHeadCovers_of_recent_domain (clean : CleanRun r) {y : V} {e k m : Nat}
    {x : Node} (hek : e < k) (hk : HonestCut r y k)
    (hbatch : (params (Reads.atCut r y k)).slot (r.2.cutTime k) ≤ m + 1)
    (hd : RecentHealedLockDomain r y e k m x) : HealedHeadCovers r y k x := by
  obtain ⟨seed, hs, hslot, hExpiry, hx, hcalls, hread⟩ := hd
  exact healedHeadCovers_of_recent_lock clean (Nat.succ_le_of_lt hek) hk hs hx
    (hbatch.trans hExpiry) (hslot ▸ hbatch) hcalls hread

/-- Viability at the later ready cut, in the raw frame and with a refined path from the
earlier tip. Beacon ancestry alone would not retain a FULL or EMPTY prefix. -/
def LaterHealedReadViable (r : (epbsSystem ep V).Run) (y : V) (k : Nat) (x : Node) : Prop :=
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  ∃ b ∈ Φ.viableTree Φ.tree,
    b.slot ≤ (params L).slot L.time ∧ Extends Φ x ⟨b.root, .pending⟩

private theorem opening_slot_le_of_confirmed_descendant (clean : CleanRun r)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    {y : V} {e p m : Nat} {q : Node} (write : ConfirmedEventAt r y e p q m)
    (hon : r.2.point.HonestAt y (evtTime r e))
    (path : RunExtends r ⟨B.root, .pending⟩ q) : slotStart r B.slot ≤ evtTime r e := by
  obtain ⟨he, t, ht, _, hc⟩ := write.read clean.1
  have root : ∃ C ∈ t.frame.tree, C.root = q.root := by
    rcases Compat.confirms_iff.mp hc with ⟨_, hs⟩ | ⟨_, jn, ve, hs⟩
    · obtain ⟨C, hC, _, hr, _⟩ := (Confirmation.deepest_spec hs).1.1
      exact ⟨C, hC, hr⟩
    · unfold Confirmation.optimisticSelect at hs
      dsimp only at hs
      split at hs
      · obtain ⟨C, hC, _, hr, _⟩ := (Confirmation.deepest_spec hs).1.1
        exact ⟨C, hC, hr⟩
      · cases hs
  obtain ⟨C, hC, hCr⟩ := root
  obtain ⟨X, hX, rfl⟩ := (tally_frame_retained r.2 clean.1 y e he t ht).2 hC
  have hXH := store_subset_honestBlocks clean.1 (Nat.succ_le_of_lt he) hon hX
  obtain ⟨F, _, hpath⟩ := path
  have hinj := (heldBlocks_coherent clean.1 clean.2).1.mono (honestBlocks_subset_held (r := r))
  obtain ⟨Z, hZ, hZr, hBZ⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hB hpath
  rw [hinj hZ hXH (hZr.trans hCr.symm)] at hBZ
  have hs := slot_le_of_frame_anc (fun hp => by
    rcases honestChildBinds_iff.mp (honestChildBinds clean.1 clean.2) _ hp.1 _ hp.2.1 hp.2.2
      with h | h <;> exact h.2.1) hBZ
  have h0 := (clean.1.in_horizon _ (List.getElem_mem he)).1.trans_eq
    (Family.evtTime_of (List.getElem?_eq_getElem he)).symm
  exact (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y (e + 1))) h0 (B.slot : Int)).mpr
    (by exact_mod_cast hs.trans (store_slot_le clean.1 y he le_rfl hX))

/-- Assemble the later read's cover from its viable line and the recent writer's own domain.
An older post-base write is carried directly; an older pre-base write is below the opening,
so the opening's carry supplies those same score-slot ballots. -/
theorem healedReadCovers_of_window_inputs (clean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (drained : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (adm : Admissible ep r avail)
    (line : ∀ y j k, j ≤ k → slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      let x := confirmedReadAtCut r y j
      ¬ RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ →
        LaterHealedReadViable r y k x)
    (recent : ∀ y (j k e p m : Nat), j ≤ k → e < j →
      slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      let q := (Reads.atCut r y j).node.ac.latestConfirmed
      let x := confirmedReadAtCut r y j
      ¬ RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ → RunExtends r x q →
      (params (Reads.atCut r y k)).slot (r.2.cutTime k) ≤ m + 1 →
      ∀ (en : LogEntry (params (Reads.atCut r y e)))
        (ℓ : ACLabel (epbsAC (params (Reads.atCut r y e))))
        (U : State (Fintype.card V)),
      (eventLog r y e)[p]? = some en → en.cut = .ac ℓ →
      let sp := params (Reads.atCut r y e)
      let t := evtTime r e
      sp.slot t = m → OptimisticInput en ℓ t U →
      Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
        (AC.veto sp U (eraseFrame ℓ.frame) t)
        (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤) = some q →
      RecentHealedLockDomain r y e k m x) : HealedReadCovers r B z := by
  refine healedReadCovers_iff.mpr fun y j k hjk hd hkz hj hk hne => ?_
  have : Nonempty V := ⟨y⟩
  have hhonj : HonestCut r y j := ⟨hj.1, hj.2.1⟩
  have hhonk : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  let x := confirmedReadAtCut r y j
  by_cases hfloor : RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩
  · exact healedHeadCovers_iff.mpr (Or.inl hfloor)
  have hdk := hd.trans_le (cutTime_le clean.1 hjk hk.1)
  obtain ⟨s, a, hBs, hak, htick, hcut, hlo, hhi, hbefore⟩ :=
    healed_read_window clean.1 (proposed_slot_pos hB.1) hk hdk
  have hΔ := r.1.ΔAC_pos
  have hcut' : r.2.cutTime k ≤ 4 * r.1.ΔAC * (s + 1 + 1 : Nat) + 2 * r.1.ΔAC := by
    unfold updateTime at hcut
    push_cast
    linarith
  have ht0 : 0 ≤ r.2.cutTime k := by
    change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC < _ at hdk
    linarith only [hdk, hΔ, mul_nonneg hΔ.le (Int.natCast_nonneg B.slot)]
  obtain ⟨e, hej, p, m, hehon, hwrite, hxq⟩ := confirmed_read_writer clean.1 hhonj hne
  have hek := hej.trans_le hjk
  rcases healed_writer_in_score_window (s := s + 1) clean.1 hek hwrite hcut' ht0 (by
      intro f hf ev hev hnode
      have h := hbefore f hf ev hev hnode
      unfold updateTime at h
      push_cast
      linarith) with hm | ⟨hbatch, en, ℓ, U, he, hc, hslot, hU, hsel⟩
  · have unanimous := openingHeadUnanimous_of_drained clean hB margin deadline drained adm
    have hBH := honestProposal_mem_honestBlocks clean.1 clean.2 hB (proposed_slot_pos hB.1)
    have batch := healed_opening_batch_heads clean hB margin deadline drained unanimous
      fun _ ready => openingBatchInputHeads_of_drained clean hB margin deadline drained adm
        unanimous ready
        (liveLockOrigins_of_drained clean hB margin deadline drained adm unanimous ready)
    have readyAt := readyAtOpening_of_drained drained
    have pre := preBaseTipCovered_of_drained clean drained hBH batch readyAt
    have hbase := Int.le_sub_one_of_lt (gst_margin_of_drained drained)
    have hbu : 4 * r.1.ΔAC * B.slot ≤ slotStart r B.slot - 1 + 1 := by
      rw [sub_add_cancel]; rfl
    have hmargin : g + 6 * r.1.ΔAC ≤ slotStart r B.slot - 1 := by
      linarith only [hbase, le_max_left g 0, hΔ]
    have hcarry := carriedOn_confLock_drained clean.1 clean.2 drained adm hbase hbu
    have hsame := sameSlotConfirmationsComparable_of_drained clean.1 clean.2 drained hmargin
      (fun _ _ => True)
    have hslotRead : B.slot + 1 ≤ (params (Reads.atCut r y k)).slot (Reads.atCut r y k).time := by
      have h0 : 0 ≤ (Reads.atCut r y k).time := (by unfold updateTime; positivity :
        0 ≤ updateTime r s).trans hlo
      have h := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k)) h0
        ((B.slot + 1 : Nat) : Int)).mp (by
          change 4 * r.1.ΔAC * ((B.slot + 1 : Nat) : Int) ≤ _
          unfold updateTime at hlo
          have hBs' : (B.slot : Int) ≤ s := by exact_mod_cast hBs
          push_cast
          nlinarith only [hlo, hΔ, mul_nonneg hΔ.le (sub_nonneg.mpr hBs')])
      exact_mod_cast h
    obtain ⟨b, hb, hbs, hxb⟩ := line y j k hjk hd hkz hj hk hfloor
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    have hx : ∃ X ∈ Φ.tree, X.root = x.root := root_of_extends_left ⟨b, hb.1, rfl⟩ hxb
    obtain ⟨_, _, _, hanchored⟩ := rawFrame_wellFormed r y k
    have hFx := runExtends_of_honestCut clean.1 hhonk (hanchored x hx)
    have hcmp := anchor_comparable_of_locks clean hhonk hx L.time fun l hl hexp _ => by
      obtain ⟨f, hfk, p', w, hw, hlw, hold⟩ := prebaseLock_carrier_of_drained
        clean hB margin deadline drained adm unanimous hk hdk hkz hl (hslotRead.trans hexp)
      exact readTip_comparable_of_lock_origin clean drained
        (effStatusCarried_of_drained clean.1 clean.2 drained adm) hcarry hsame pre
        hjk hj hhonk hd hkz hne hfk hw hlw hold
    obtain ⟨hdom, hsplit⟩ := walk_line_of_viable clean.1 hk.1 hb.1 hb hbs
      (AC.anchor (params L) L.node.ac Φ L.time)
    have hg : g ≤ 4 * r.1.ΔAC * s := by
      have hBs' : (B.slot : Int) ≤ s := by exact_mod_cast hBs
      change max g 0 + 10 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (B.slot : Int) - 1 at hbase
      nlinarith only [hbase, hΔ, le_max_left g 0, mul_nonneg hΔ.le (sub_nonneg.mpr hBs')]
    refine healedHeadCovers_iff.mpr (Or.inr (headReadAtCut_extends_of_drained_tick clean drained hg
      htick ?_ hak hhonk hkz hFx hx (fun c f hc hs _ => ?_) ⟨?_, ?_, hcmp,
        fun w haw hwx => hdom w haw (hwx.trans hxb),
        fun C hC st hst haC hCx => hsplit C hC st hst haC (hCx.trans hxb)⟩))
    · unfold updateTime; push_cast; linarith
    · have hft := (emittedAt_time clean.1 hc).2
      rw [hs] at hft
      have hat := (evtTime_of htick).symm.trans_le ((cutTime_le clean.1 hak hk.1).trans hkz)
      change updateTime r s ≤ z at hat
      have hfz : r.2.cutTime (f + 1) ≤ z := by
        unfold updateTime at hat
        push_cast at hft
        linarith only [hat, hft, hΔ]
      have hjz := (cutTime_le clean.1 hjk hk.1).trans hkz
      by_cases he : slotStart r B.slot - 1 < evtTime r e
      · have hez := (cutTime_le clean.1 (Nat.succ_le_of_lt hej) hj.1).trans hjz
        exact runExtends_trans hxq ((carriedOn_iff.mp hcarry _ _ _ _ _ hwrite he hez hehon
          trivial).2.1 c f hc (hs ▸ hm) hfz)
      · have ready := readyAtOpening_iff.mp readyAt y j hj hd hjz
        have hdz := (proposed_evtTime hB.1) ▸ deadline
        obtain ⟨q, hq, hxq'⟩ := healedQ_of_nonfloor_read clean.1 pre hj hd hjz hne
        obtain ⟨Q, hQ, hBQ⟩ := opening_carrier_of_batch_protection clean drained hBH hdz ready
          (batch y ready)
        have cmp := healedQ_compatible clean.1 clean.2 drained
          (effStatusCarried_of_drained clean.1 clean.2 drained adm) hcarry hsame hq hQ
        have common := fun {A : Node} (ha : RunExtends r x A)
            (hB' : RunExtends r ⟨B.root, .pending⟩ A) =>
          nodesComparable_of_common clean.1 clean.2 ha hB'
        have hxB := cmp.elim (fun h => common (runExtends_trans hxq' h) hBQ)
          (fun h => common hxq' (runExtends_trans hBQ h))
        have below : RunExtends r x ⟨B.root, .pending⟩ :=
          (nodesComparable_iff.mp hxB).resolve_right fun h => by
            have htime := opening_slot_le_of_confirmed_descendant clean hBH hwrite hehon
              (runExtends_trans h hxq)
            exact he (by linarith only [htime])
        exact runExtends_trans below
          (opening_carried clean hB margin deadline drained adm unanimous c f hc
            (hs ▸ Nat.lt_succ_of_le hBs) hfz)
    · change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ _
      unfold updateTime at hlo
      push_cast
      linarith
    · change _ < 4 * r.1.ΔAC * ((s + 2 : Nat) : Int) + 2 * r.1.ΔAC
      unfold updateTime at hhi
      push_cast
      linarith
  · exact healedHeadCovers_of_recent_domain clean hek hhonk hbatch
      (recent y j k e p m hjk hej hd hkz hj hk hfloor hxq hbatch en ℓ U he hc hslot hU hsel)

end Consensus.EpbsGoldilocks

end
