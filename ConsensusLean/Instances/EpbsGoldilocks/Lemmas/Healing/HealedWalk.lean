module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PreDrainLow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarryPrior
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus

/-! # The raw walk at a healed read

Reader-state facts at an honest read cut used by the raw-head coverage of the healed read point
(`HealedHeadCovers`), stated for a general node `x` with its suppliers as premises: the live
anchor is comparable with `x` once every stored lock target held in the frame is comparable with
`x` in the run (`anchor_comparable_of_locks`); a node below the anchor is covered by the raw head
(`healedHeadCovers_of_anchor`), in particular a protected prefix (`healedHeadCovers_of_protected`).
For the opening, the reader's unexpired locks after its deadline are comparable with it
(`locks_comparable_opening`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The anchor at an honest cut is comparable with a frame node comparable with every live
lock.** If `x`'s block is in the cut's frame and every stored lock, unexpired at `t` and rooted
in the frame, has its target comparable with `x` in the run, then `x` is comparable with the
anchor in the frame (live targets are frame prefixes of such targets). -/
theorem anchor_comparable_of_locks (hclean : CleanRun r) {y : V} {k : Nat}
    (hcut : HonestCut r y k) {x : Node}
    (hxΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root)
    (t : Time)
    (hlocks : ∀ l ∈ (Reads.atCut r y k).node.ac.locks,
      (Family.params (Reads.atCut r y k)).slot t ≤ l.expiry →
      (∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, B.root = l.target.root) →
      CompatibleNodes r x l.target) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) t) ∨
      Extends (Goldilocks.Node.frame (Reads.atCut r y k).node)
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) t) x := by
  obtain ⟨-, hR, -, hanch⟩ := rawFrame_wellFormed r y k
  have erased {z : Node}
      (hz : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = z.root) :
      ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree,
        X.root = z.root := by
    obtain ⟨X, hX, hXr⟩ := hz
    exact ⟨eraseBlock X, ⟨X, hX, rfl⟩, hXr⟩
  have hl : ∀ l ∈ (Reads.atCut r y k).node.ac.locks,
      (Family.params (Reads.atCut r y k)).slot t ≤ l.expiry →
      (∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, B.root = l.target.root) →
      Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x l.target ∨
        Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) l.target x := by
    intro l hl hexp hlΦ
    rcases hlocks l hl hexp hlΦ with h | h
    · exact Or.inl (extends_raw_of_erase
        (extends_frame_of_run hclean hcut (erased hxΦ) (erased hlΦ) h))
    · exact Or.inr (extends_raw_of_erase
        (extends_frame_of_run hclean hcut (erased hlΦ) (erased hxΦ) h))
  exact AC.anchor_comparable (sp := Family.params (Reads.atCut r y k))
    (A := (Reads.atCut r y k).node.ac) (t := t) (hanch x hxΦ)
    (fun l hl' => AC.live_comparable hR hl hl')

/-- **A node below the read cut's anchor is covered by the raw head** (the raw output extends
its anchor, `outputHead_extends_anchor`). -/
theorem healedHeadCovers_of_anchor {y : V} {k : Nat} {x : Node}
    (h : Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x
      (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
        (Goldilocks.Node.frame (Reads.atCut r y k).node) (Reads.atCut r y k).time)) :
    HealedHeadCovers r y k x := by
  obtain ⟨-, -, hF, -⟩ := rawFrame_wellFormed r y k
  exact healedHeadCovers_iff.mpr (Or.inr (h.trans (outputHead_extends_anchor hF)))

/-- **A protected prefix is covered by the raw head**: by the finalized floor, or below the
anchor (`healedHeadCovers_of_anchor`). -/
theorem healedHeadCovers_of_protected {y : V} {k : Nat} {x : Node}
    (h : ProtectedPrefixAt r y k x) : HealedHeadCovers r y k x := by
  rcases protectedPrefixAt_iff.mp h with hF | ⟨-, -, ha⟩
  · exact healedHeadCovers_iff.mpr (Or.inl hF)
  · exact healedHeadCovers_of_anchor ha

/-- **The reader's unexpired locks after the opening's deadline are comparable with the
opening.** At an honest cut `j` of `y` by `z`, every stored lock with expiry past the opening's
slot has its target comparable with `⟨B, PENDING⟩` in the run: its
slotted origin `w` (`lockOrigin_slotted_held_atCut`) is below the honest opening casts (a slot
older than the opening's: the carry after the drain time, `preDrain_lock_below_opening` before),
is the opening (its slot, by unanimity), or has an honest supporter above the opening (a later
slot, `opening_carried`). -/
theorem locks_comparable_opening (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} {j : Nat} (hjc : HonestCut r y j) (hjz : r.2.cutTime j ≤ z)
    {l : Lock} (hl : l ∈ (Reads.atCut r y j).node.ac.locks) (hexp : B.slot + 1 ≤ l.expiry) :
    CompatibleNodes r ⟨B.root, .pending⟩ l.target := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have htime := proposed_evtTime hB.1
  have margin' : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := htime ▸ margin
  have deadline' : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := htime ▸ deadline
  have hgk := gstSlot_add_le_of_drained hD
  have hDdt := drainedAt_drainTime hD
  have hdt : drainTime ep r aR ≤ B.slot := hD.2.2.2.2.1
  have carried := carriedOn_confLock_drained hv hnc hDdt hAdm (gst_margin_of_drained hDdt).le
    (le_add_of_nonneg_right zero_le_one)
  obtain ⟨a₀, j₀, ha₀, ha₀s, ha₀t, ha₀z⟩ :=
    opening_cast_of_drained hclean hB margin' deadline' hD unanimous
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  obtain ⟨i', hi', p, w, hsc, L, hL, hLs, hlL, hLw⟩ := lockOrigin_slotted_held_atCut hv j hjc l hl
  have hil : i' < r.2.events.length := lt_of_lt_of_le hi' hjc.1
  have hij : evtTime r i' ≤ r.2.cutTime j := cutTime_le hv (Nat.succ_le_of_lt hi') hjc.1
  have hon : r.2.point.HonestAt y (evtTime r i') :=
    fun hf => hjc.2 (r.2.point.faultyAt_mono hij hf)
  have hconf : ConfirmedEventAt r y i' p w l.slot := by
    obtain ⟨e, he, ℓ, hℓ, h⟩ := slottedConfirmation_iff.mp hsc
    refine confirmedEventAt_iff.mpr ⟨e, he, ℓ, hℓ, ?_⟩
    rcases h with ⟨q, hq, hk, hs, hx⟩ | ⟨hm, U, hU, hx⟩
    · exact Or.inl ⟨q, hq, hk, hs, hx⟩
    · exact Or.inr ⟨hm.symm, U, hU, hx⟩
  refine compatible_of_below hv hnc ?_ hlL
  have hlo : B.slot + 1 ≤ l.slot + ep.k := by
    have h2 := Family.lockExpiry_atCut r y j l hl
    change l.expiry ≤ l.slot + ep.k at h2
    omega
  have hts : slotStart r l.slot ≤ evtTime r i' := by
    obtain ⟨-, q, hq, hqm, hc⟩ := hconf.read hv
    have T := tallyRead_timing hv hil hq
    rw [hqm] at T
    change 4 * r.1.ΔAC * (l.slot : Time) ≤ _
    rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
    · linarith [(T.1 hk).1]
    · exact (T.2 hk).1
  have hiz : evtTime r i' ≤ z := hij.trans hjz
  rcases Nat.lt_or_ge l.slot B.slot with hlt | hge
  · rcases le_or_gt (evtTime r i') (slotStart r (drainTime ep r aR)) with hpre | hpost
    · have hrc : resetCut r g < evtTime r i' := by
        have h1 : resetCut r g < slotStart r l.slot := by
          change 4 * r.1.ΔAC * (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) <
            4 * r.1.ΔAC * (l.slot : Time)
          have : (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) < l.slot := by
            exact_mod_cast (show (max g 0 / (4 * r.1.ΔAC)).toNat + 3 < l.slot by omega)
          nlinarith
        linarith
      exact Or.inr (preDrain_lock_below_opening hclean hB margin deadline hD hAdm unanimous
        (l := L) hon hrc hpre (hLs ▸ hlo) (hLs ▸ hlt) (hLs ▸ hsc) rfl hL
        (by obtain ⟨F, hF, -⟩ := hLw; exact ⟨F, hF, .refl⟩) hLw)
    · have hC := (carriedOn_iff.mp carried) y i' p w l.slot hconf hpost hiz hon trivial
      have hkz : r.2.cutTime (j₀ + 1) ≤ z := by
        change r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC at ha₀z
        change 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ z at deadline'
        linarith
      exact Or.inr (hLw.trans (ha₀t ▸ hC.2.1 a₀ j₀ ha₀ (ha₀s ▸ hlt) hkz))
  · have hbe : max g 0 + 10 * r.1.ΔAC < evtTime r i' :=
      (gst_margin_of_drained hD).trans_le ((hmono hge).trans hts)
    obtain ⟨c, jc, -, hc, hcs, hcut, hwc⟩ :=
      confirmation_honestSupporter hv hD le_rfl hconf hbe hiz hon
    have hcz : r.2.cutTime (jc + 1) ≤ z := hcut.trans hiz
    rcases Nat.lt_or_ge l.slot (B.slot + 1) with hlt | hge'
    · have hcsB : c.slot = B.slot := by omega
      have hcl := emittedAt_lt_length hv hc
      have hct : evtTime r jc ≤ z := by
        have : r.2.cutTime (jc + 1) = evtTime r jc := by
          simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hcl]
        rw [← this]; exact hcz
      rw [emitted_opening_target hv unanimous hc hcsB hct] at hwc
      exact Or.inr (hLw.trans hwc)
    · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc
        (opening_carried hclean hB margin deadline hD hAdm unanimous c jc hc (by omega) hcz)
        (hLw.trans hwc))

/-- **The anchor of a reader past the opening's slot is comparable with the opening**
(`anchor_comparable_of_locks`, `locks_comparable_opening`), when the opening is in the frame. -/
theorem opening_anchor_comparable (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} {j : Nat} (hjc : HonestCut r y j) (hjz : r.2.cutTime j ≤ z)
    (hσ : B.slot + 1 ≤ (Family.params (Reads.atCut r y j)).slot (Reads.atCut r y j).time)
    (hBΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y j).node).tree, X.root = B.root) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y j).node) ⟨B.root, .pending⟩
        (AC.anchor (Family.params (Reads.atCut r y j)) (Reads.atCut r y j).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y j).node) (Reads.atCut r y j).time) ∨
      Extends (Goldilocks.Node.frame (Reads.atCut r y j).node)
        (AC.anchor (Family.params (Reads.atCut r y j)) (Reads.atCut r y j).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y j).node) (Reads.atCut r y j).time)
        ⟨B.root, .pending⟩ := by
  exact anchor_comparable_of_locks hclean hjc hBΦ _ fun l hl hexp _ =>
    locks_comparable_opening hclean hB margin deadline hD hAdm unanimous hjc hjz hl
      (hσ.trans hexp)

/-- **The raw walk's domain and splits on the line to a viable beacon.** At a cut whose frame holds
`b` in its viable tree, `b` of a slot at most the cut clock's: every node
between any `a` and `⟨b, PENDING⟩` is in the domain (`AC.domain_of_line`, FULL nodes by
`regular_full_line_ready`), and every resolved node strictly between them is of an older slot,
held in payload when FULL and one slot old (the `hdom` and `hsplit` premises of
`headReadAtCut_extends_of_majority`). -/
theorem walk_line_of_viable (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hk : k ≤ r.2.events.length) {b : Beacon (Fintype.card V)}
    (hb : b ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree)
    (hbv : b ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).viableTree
      (Goldilocks.Node.frame (Reads.atCut r y k).node).tree)
    (hbs : b.slot ≤ (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time)
    (a : Node) :
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    (∀ u, Extends Φ a u → Extends Φ u ⟨b.root, .pending⟩ → AC.domain sp L.node.ac Φ Φ.tree u) ∧
      ∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ a ⟨C.root, st⟩ →
        Extends Φ ⟨C.root, st⟩ ⟨b.root, .pending⟩ → C.slot < sp.slot L.time ∧
          (sp.slot L.time = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C) := by
  intro L sp Φ
  obtain ⟨hTree, hRoot, hF, hanch⟩ := rawFrame_wellFormed r y k
  obtain ⟨-, -, W, hW, hWv, hbW⟩ := hbv
  have hLine : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B → Φ.Anc B b → B ∈ Φ.viableTree Φ.tree :=
    fun B hB hFB hBb => ⟨hB, hFB, W, hW, hWv, hBb.trans hbW⟩
  have hFull := regular_full_line_ready hv hk (v := y) b
  refine ⟨fun u _ hub => ?_, fun C hC st hst _ hCb => ?_⟩
  · have hu : ∃ B ∈ Φ.tree, B.root = u.root := by
      rcases hub.cases_head with h | ⟨w, ⟨A, hA, hAr, -⟩, -⟩
      · exact ⟨b, hb, by rw [h]⟩
      · exact ⟨A, hA, hAr⟩
    exact AC.domain_of_line hTree hRoot hF hb hLine hFull (hanch u hu) hub
  · have hne : (⟨b.root, Status.pending⟩ : Node).root ≠ C.root := by
      intro he
      have hback : Extends Φ ⟨C.root, .pending⟩ ⟨C.root, st⟩ :=
        split_extends hC .pending st (fun h => (h rfl).elim)
      rw [← he] at hCb hback
      have := extends_antisymm hTree hRoot hCb hback
      simp only [Node.mk.injEq] at this
      exact hst this.2
    obtain ⟨st', D, hD, hbind, hist, hDb⟩ := extends_child hRoot hC hCb hne
    have hCD : C.slot < D.slot := hbind.2.1
    obtain ⟨E, hE, hEr, hDE⟩ := anc_of_extends hRoot hD hDb
    obtain rfl : E = b := hRoot hE hb hEr
    have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
    have hgeo : ∀ {P Q : Beacon (Fintype.card V)}, Goldilocks.ParentIn Φ.tree P Q →
        P.slot < Q.slot := by
      intro P Q ⟨hP, hQ, hpar⟩
      exact (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.2 P hP.1 Q hQ.1 hpar
    have hDs : D.slot ≤ E.slot := slot_le_of_frame_anc hgeo hDE
    refine ⟨lt_of_lt_of_le hCD (hDs.trans hbs), fun _ hfull => ?_⟩
    subst hfull
    obtain ⟨P, hP, hPb, -⟩ := hFull C hC hCb
    exact ⟨P, hP, hPb⟩

end Consensus.EpbsGoldilocks

end
