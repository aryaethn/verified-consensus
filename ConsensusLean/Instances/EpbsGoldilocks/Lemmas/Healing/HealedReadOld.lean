module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Older inputs of the healed read coverage

Inputs of `HealedReadCovers` (Healing/HealedRead) for a drained honest opening `B` with HEAD
unanimity, at a reader's later ready cut `k` past `d = ts(B.slot) + 6Δ`:

* `prebaseLock_carrier_of_drained`: a stored lock live past the opening's slot has a held
  origin confirmation of the reader, and when that confirmation is at or before the base
  `ts(B.slot) - 1`, the lock's target is below a `HealedQ` carrier. The lock is compatible
  with the opening (`locks_comparable_opening`), so below it (`prebase_lock_below_opening`),
  and the opening is below a carrier (`opening_carrier_of_batch_protection` at the batch
  protection `healed_opening_batch_heads`);
* `laterWalk_of_line`: the raw-walk premises of the later score window
  (`healedHeadCovers_of_later_window`) for a node `x` below a held honest beacon `b` whose
  line every later horizon-honest ballot keeps (`LineKeptByHonest`), given `x` compatible with
  the live stored locks. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A pre-base origin of a live stored lock is below a healed carrier.** -/
theorem prebaseLock_carrier_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} {k : Nat} (hk : ReadyCut r y k) (hdk : slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime k)
    (hkz : r.2.cutTime k ≤ z)
    {l : Lock} (hl : l ∈ (Reads.atCut r y k).node.ac.locks) (hexp : B.slot + 1 ≤ l.expiry) :
    ∃ i' < k, ∃ p w, ConfirmedEventAt r y i' p w l.slot ∧ RunExtends r l.target w ∧
      (evtTime r i' ≤ slotStart r B.slot - 1 →
        ∃ q, HealedQ r g (slotStart r B.slot - 1) z (fun _ _ => True) q ∧
          RunExtends r l.target q) := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have htime := proposed_evtTime hB.1
  have deadline' : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := htime ▸ deadline
  have hBH := honestProposal_mem_honestBlocks hv hnc hB (proposed_slot_pos hB.1)
  have hkc : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  obtain ⟨i', hi', p, w, hsc, L, hL, -, hlL, hLw⟩ := lockOrigin_slotted_held_atCut hv k hkc l hl
  have hil : i' < r.2.events.length := lt_of_lt_of_le hi' hk.1
  have hon : r.2.point.HonestAt y (evtTime r i') :=
    fun hf => hkc.2 (r.2.point.faultyAt_mono (cutTime_le hv (Nat.succ_le_of_lt hi') hk.1) hf)
  have hconf : ConfirmedEventAt r y i' p w l.slot := by
    obtain ⟨e, he, ℓ, hℓ, h⟩ := slottedConfirmation_iff.mp hsc
    refine confirmedEventAt_iff.mpr ⟨e, he, ℓ, hℓ, ?_⟩
    rcases h with ⟨q, hq, hk, hs, hx⟩ | ⟨hm, U, hU, hx⟩
    · exact Or.inl ⟨q, hq, hk, hs, hx⟩
    · exact Or.inr ⟨hm.symm, U, hU, hx⟩
  refine ⟨i', hi', p, w, hconf, hlL.trans hLw, fun hbase => ?_⟩
  have cmp := locks_comparable_opening hclean hB margin deadline hD hAdm unanimous hkc hkz hl hexp
  have below := prebase_lock_below_opening hclean hBH hil hon (by linarith) hL hlL cmp
  have ready := readyAtOpening_iff.mp (readyAtOpening_of_drained hD) y k hk hdk hkz
  have prot := healed_opening_batch_heads hclean hB margin deadline hD unanimous
    (fun _ ready => openingBatchInputHeads_of_drained hclean hB margin deadline hD hAdm unanimous
      ready (liveLockOrigins_of_drained hclean hB margin deadline hD hAdm unanimous ready))
    y ready
  obtain ⟨q, hq, hBq⟩ := opening_carrier_of_batch_protection hclean hD hBH deadline' ready prot
  exact ⟨q, hq, runExtends_trans below hBq⟩

private theorem raw_of_erased' {n : Nat} {Φ : Frame n} {x y : Node}
    (h : Extends (eraseFrame Φ) x y) : Extends Φ x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨_, ⟨B, hB, rfl⟩, hr, hc⟩ := he
    refine ih.tail ⟨B, hB, hr, ?_⟩
    rcases hc with hc | ⟨hp, _, ⟨C, hC, rfl⟩, hCr, hbind⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hp, C, hC, hCr, hbind⟩

private theorem anc_toFrame'' {y : V} {K : Nat} {X : Beacon (Fintype.card V)}
    (h : (Reads.atCut r y K).node.fg.Anc (Reads.atCut r y K).node.fg.F X) :
    (Goldilocks.Node.frame (Reads.atCut r y K).node).Anc
      (Goldilocks.Node.frame (Reads.atCut r y K).node).F X := by
  induction h with
  | refl => exact .refl
  | @tail P Q hFP hp ih => exact ih.tail ⟨⟨hp.1, hFP⟩, ⟨hp.2.1, hFP.tail hp⟩, hp.2.2⟩

open Goldilocks in
/-- **The raw walk to a node below a kept line.** At an honest cut `k` by `z` of a run drained
at slot `u`, let `x` be below `⟨b, PENDING⟩` for an honest beacon `b` held at `k`, of slot at
least `u` and at most the read's slot, voted above by a horizon-honest ballot by `z`, with every
horizon-honest ballot from `b`'s slot on comparable with `b` (`LineKeptByHonest`), and let `x` be
compatible with every live, rooted stored lock. If the reader's floor does not cover `x`, then
the floor is below `x`, `x` is rooted in the raw frame, comparable with the raw anchor, and
the raw walk from the anchor to `x` has domain and splits (`walk_line_of_viable` on `b`, viable
by `fg_line_viable_step`). -/
theorem laterWalk_of_line (hclean : CleanRun r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {y : V} {k : Nat} (hk : HonestCut r y k)
    (hkz : r.2.cutTime k ≤ z) {x : Node} {b : Beacon (Fintype.card V)}
    (hb : b ∈ HonestBlocks r) (hbk : b ∈ (Reads.atCut r y k).node.fg.tree)
    (hxb : RunExtends r x ⟨b.root, .pending⟩) (hub : u ≤ b.slot)
    (hbs : b.slot ≤ (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time)
    (hline : LineKeptByHonest r b z) (hvoted : LineVotedBy r b z)
    (hlocks : ∀ l ∈ (Reads.atCut r y k).node.ac.locks,
      (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time ≤ l.expiry →
      (∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, B.root = l.target.root) →
      CompatibleNodes r x l.target) :
    ¬ RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ →
      let L := Reads.atCut r y k
      let sp := Family.params L
      let Φ := Goldilocks.Node.frame L.node
      let a := AC.anchor sp L.node.ac Φ L.time
      RunExtends r ⟨Φ.F.root, .pending⟩ x ∧ (∃ X ∈ Φ.tree, X.root = x.root) ∧
        (Extends Φ x a ∨ Extends Φ a x) ∧
        (∀ w, Extends Φ a w → Extends Φ w x → AC.domain sp L.node.ac Φ Φ.tree w) ∧
        (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ a ⟨C.root, st⟩ →
          Extends Φ ⟨C.root, st⟩ x → C.slot < sp.slot L.time ∧
          (sp.slot L.time = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C)) := by
  intro hnf L sp Φ a
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hCB := honestChildBinds hv hnc
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g (4 * r.1.ΔAC)
    (by linarith))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hdr _ => castRowSources_of_drained hv hnc hdr)
  -- `b` above the reset height, from its horizon-honest ballot
  obtain ⟨a₀, j₀, ha₀, ha₀z, hba₀, habv⟩ := lineVotedBy_iff.mp hvoted
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp habv
  rw [hinj hR hb hRr] at hRT
  have hbT : RunExtends r ⟨b.root, .pending⟩ a₀.target := by
    have h := runExtends_pending_of_anc hCB hb hRT a₀.target.status
    rwa [hTr] at h
  have hHigh : ∀ w K, b ∈ (Reads.atCut r w K).node.fg.tree →
      resetHeight r g + 1 ≤ ((Reads.atCut r w K).node.fg.σ b.root).h := fun w K hbK =>
    hHigh_of_drained_ext hv hnc hD hF hK ha₀ ha₀z (hub.trans hba₀) hb hbT (by omega) hbK
  -- the reader's finalized tip is below `b`
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD)
    (highSourceFloor_of hv hnc hD hF)
  have hlines : ∀ l n, n ≤ k →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root b.root := by
    intro l n hn hl
    have hnz := (cutTime_le hv hn hk.1).trans hkz
    refine rootsComparable_high hv hnc hD hb hF hK hvoted hl (hn.trans hk.1) hnz
      fun c jc hc hcH hjc hcs => ?_
    exact lineKeptByHonest_iff.mp hline c jc hc hcH
      ((cutTime_le hv (by omega) (hn.trans hk.1)).trans hnz) hcs
  have hFH : (Reads.atCut r y k).node.fg.F ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hk.1 hk.2
      (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2
  have hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F b := by
    rcases voterFinalized_comparable hv hnc hD hA hk.1 hk.2 hbk
        (Nat.lt_of_succ_le (hHigh _ _ hbk)) hk.1 hk.2 hlines with hbF | hFb
    · exact absurd (runExtends_trans hxb (runExtends_pending_of_anc hCB hb hbF .pending)) hnf
    · exact hFb
  have hFbK : (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F b :=
    store_anc_of_held_anc hcoh (hFb.mono honestBlocks_subset_held) hbk
  have hbΦ : b ∈ Φ.tree := ⟨hbk, hFbK⟩
  -- the floor is below `x`
  have hFbR := runExtends_pending_of_anc hCB hFH hFb .pending
  have hFx : RunExtends r ⟨Φ.F.root, .pending⟩ x := by
    rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hxb hFbR) with h | h
    · exact absurd h hnf
    · exact h
  -- `x` is rooted in the raw frame
  obtain ⟨R₀, hR₀, hFx'⟩ := hFx
  obtain ⟨X, hX, hXr, hFX⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, R₀, ∅⟩) hinj hFH hFx'
  have hXP : RunExtends r ⟨X.root, .pending⟩ ⟨b.root, .pending⟩ := by
    obtain ⟨R₁, hR₁, h⟩ := hxb
    have hpx : Extends ⟨HonestBlocks r, R₁, ∅⟩ ⟨X.root, .pending⟩ x := by
      have e : (⟨X.root, x.status⟩ : Node) = x := by rw [hXr]
      exact e ▸ split_extends hX .pending x.status (fun h => (h rfl).elim)
    exact ⟨R₁, hR₁, hpx.trans h⟩
  obtain ⟨R₂, hR₂, hXb'⟩ := hXP
  obtain ⟨E, hE, hEr, hXE⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, R₂, ∅⟩) hinj hX hXb'
  rw [hinj hE hb hEr] at hXE
  have hXK := store_anc_of_held_anc hcoh (hXE.mono honestBlocks_subset_held) hbk
  have hXk : X ∈ (Reads.atCut r y k).node.fg.tree := by
    by_cases h : X = b
    · exact h ▸ hbk
    · exact (hXK.mem h).1
  have hXΦ : X ∈ Φ.tree :=
    ⟨hXk, store_anc_of_held_anc hcoh (hFX.mono honestBlocks_subset_held) hXk⟩
  have hxΦ : ∃ X ∈ Φ.tree, X.root = x.root := ⟨X, hXΦ, hXr⟩
  -- `b` is viable in the read store
  have hTL := honestTargetsOnLine_of_drained' hv hnc hD hb hF hK hvoted hline hk.1 hkz
  have hbv := fg_line_viable_step hv hD hb k hk.1 hTL y hk.2 b hbk hFbK .refl (hHigh y k hbk)
  have hbV : b ∈ Φ.viableTree Φ.tree := by
    obtain ⟨-, -, W, -, hWv, hBW⟩ := hbv
    exact ⟨hbΦ, anc_toFrame'' hFbK, W, ⟨hWv.1, hWv.2.1⟩, hWv, hBW⟩
  -- `x` below `⟨b, PENDING⟩` in the raw frame
  have reach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hxbΦ : Extends Φ x ⟨b.root, .pending⟩ :=
    raw_of_erased' (runExtends_to_frame hv hnc reach (store_subset_honestBlocks hv hk.1 hk.2)
      hxΦ ⟨b, hbΦ, rfl⟩ hxb)
  obtain ⟨hdom, hsplit⟩ := walk_line_of_viable hv hk.1 hbΦ hbV hbs a
  refine ⟨⟨R₀, hR₀, hFx'⟩, hxΦ, anchor_comparable_of_locks hclean hk hxΦ L.time hlocks,
    fun w haw hwx => hdom w haw (hwx.trans hxbΦ),
    fun C hC st hst haC hCx => hsplit C hC st hst haC (hCx.trans hxbΦ)⟩

end Consensus.EpbsGoldilocks

end
