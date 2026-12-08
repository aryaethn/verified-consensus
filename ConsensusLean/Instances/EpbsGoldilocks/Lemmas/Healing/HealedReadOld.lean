module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCutBounded
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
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
* `healedLine_row`, `healedLine_floor`, `healedLine_viable`, `laterWalk_of_healedQ`: the same
  raw-walk premises for a node below a healed source (`HealedQ`), from FG row provenance
  (adversarial checks §66): every honest row above the reset height is sourced by a reset-family
  lock comparable with the source, so the floor is below `x`'s beacon and that beacon has a
  viable descendant on `x`'s refined line;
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
    (hAdm : Relayed r avail) (unanimous : OpeningHeadUnanimous r B z)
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

/-- The first child binding a refined source is shared by every descendant through a strict
intermediate beacon (as in Compat/StatusDomain). -/
private theorem binding_child_on_entry' {n : Nat} {Φ : Frame n}
    (hinj : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    (hcoh : Goldilocks.Coherent Φ.tree) {P E O : Beacon n}
    (hP : P ∈ Φ.tree) (hO : O ∈ Φ.tree)
    (hPE : Φ.Anc P E) (hne : P ≠ E) (hEO : Φ.Anc E O)
    {status : Status} (hst : status ≠ .pending) {target : Node} (hroot : target.root = O.root)
    (hext : Extends Φ ⟨P.root, status⟩ target) :
    ∃ C ∈ Φ.tree, ChildBinds P C status ∧ Φ.Anc C E := by
  rcases hext.cases_head with he | ⟨x, ⟨B, hB, hBr, hl | ⟨hxp, C, hC, hCr, hb⟩⟩, htail⟩
  · have hPO : P = O := hinj hP hO ((congrArg Node.root he).trans hroot)
    exact (hne (Goldilocks.Anc.antisymm hcoh hPE (hPO ▸ hEO))).elim
  · exact (hst hl.1).elim
  · have hBP : B = P := hinj hB hP hBr
    subst B
    have hx : x = ⟨C.root, .pending⟩ := by
      cases x
      exact (Node.mk.injEq ..).mpr ⟨hCr.symm, hxp⟩
    obtain ⟨O', hO', hOr, hCO⟩ := anc_of_extends hinj hC (hx ▸ htail)
    obtain rfl : O' = O := hinj hO' hO (hOr.trans hroot)
    rcases Goldilocks.Anc.total hcoh hCO hEO with hCE | hEC
    · exact ⟨C, hC, hb, hCE⟩
    · rcases hEC.cases_tail with he | ⟨D, hED, hDC⟩
      · exact ⟨C, hC, hb, he ▸ .refl⟩
      · have hDP := hinj hDC.1 hP (Option.some.inj (hDC.2.2.symm.trans hb.1))
        exact (hne (Goldilocks.Anc.antisymm hcoh hPE (hDP ▸ hED))).elim

open Goldilocks FGProjection.RunCuts in
/-- **High honest rows target a healed line** (adversarial checks §66, steps 1–3). Let `x` be
below a healed source `x′` (`HealedQ`), with beacon `X` in an honest store at a cut by `z`. A
block `E` of that store named by a row above the reset height of a horizon-honest signer, held in
the store, is below `X`, or above `X` through the child of `X` binding `x`'s status: the row is
sourced by a reset-family lock (`attSourcedByLockBy_resetHigh`), whose effective target is
comparable with `x′` (`healedQ_compatible`). -/
theorem healedLine_row (hclean : CleanRun r) [Nonempty V] {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hSt : EffStatusCarried r (ResetSources r g z) z)
    {P : Node → Nat → Prop} (hCC : CarriedOn r g z b z P)
    (hS : SameSlotConfirmationsComparable r b z P) {x x' : Node}
    (hx' : HealedQ r g b z P x') (hxx' : RunExtends r x x')
    {y : V} {k : Nat} (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (Reads.atCut r y k).node.fg.tree)
    (hXr : X.root = x.root)
    {E : Beacon (Fintype.card V)} (hE : E ∈ (Reads.atCut r y k).node.fg.tree)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (Reads.atCut r y k).node.fg.tree)
    {a : Goldilocks.FG.Att (Fintype.card V)} (ha : a ∈ Y.fgPayload)
    (haH : r.2.point.HonestAt (r.2.key a.val) r.2.horizon) (hah : resetHeight r g < a.h)
    (haT : a.T = E.root) :
    let st := (Reads.atCut r y k).node.fg
    st.Anc E X ∨ (st.Anc X E ∧ (x.status ≠ .pending →
      ∃ C ∈ st.tree, ChildBinds X C x.status ∧ st.Anc C E)) := by
  classical
  intro st
  have hv := hclean.1
  have hnc := hclean.2
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hsub : st.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hk.1 hk.2
  have hheld : st.tree ⊆ HeldBlocks r := fun _ h => honestBlocks_subset_held (hsub h)
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g (4 * r.1.ΔAC)
    (by linarith [r.1.ΔAC_pos]))
  -- the row, by an honest signer, released before the cut
  obtain ⟨j, hj, t, o, hs, ho, hom⟩ := held_att_released hv hn hY ha haH
  have hjz : r.2.cutTime (j + 1) ≤ z := (cutTime_le hv (by omega) hk.1).trans hkz
  obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
    attSourcedByLockBy_iff.mp (attSourcedByLockBy_resetHigh hv hnc hD hF) j _ t o hs ho hjz haH
      a hom hah
  have hTE : T = E := hcoh.1 hT (hheld hE) (hTr.trans haT)
  subst hTE
  -- the lock's effective target is comparable with `x′`
  have hXH := hsub hX
  have hq : HealedQ r g b z P (effTarget r l) :=
    healedQ_iff.mpr (Or.inl (effSourceOf_iff.mpr
      ⟨l, j + 1, resetSources_iff.mpr hl, X, hXH, .refl⟩))
  have hcmp := healedQ_compatible hv hnc hD hSt hCC hS hq hx'
  let Ψ : Frame (Fintype.card V) := ⟨HeldBlocks r, X, ∅⟩
  have hinjΨ : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Ψ.tree := hcoh.1
  have lift {p q : Node} (h : RunExtends r p q) : Extends Ψ p q := by
    obtain ⟨_, _, h⟩ := h
    exact extends_mono honestBlocks_subset_held h
  have hxΨ : Extends Ψ x x' := lift hxx'
  have hxe : (⟨X.root, x.status⟩ : Node) = x := by rw [hXr]
  -- `X` and the entry are below a common block `O` along whose refined line `x` lies
  obtain ⟨O, hO, hXO, hEO, target, htr, hext⟩ : ∃ O ∈ HeldBlocks r, Goldilocks.Anc Ψ.tree X O ∧
      Goldilocks.Anc Ψ.tree T O ∧ ∃ target : Node, target.root = O.root ∧
        Extends Ψ ⟨X.root, x.status⟩ target := by
    rcases hcmp with h | h
    · -- `effTarget l ⪯ x′`
      have hex := lift h
      obtain ⟨L', hL', hL'r, hLL'⟩ := anc_of_extends (Φ := Ψ) hinjΨ hL
        (show Extends Ψ ⟨L.root, (effTarget r l).status⟩ x' by
          have he : (⟨L.root, (effTarget r l).status⟩ : Node) = effTarget r l := by
            rw [hLr, ← effTarget_root (r := r) (l := l)]
          exact he ▸ hex)
      obtain ⟨O', hO', hO'r, hXO'⟩ := anc_of_extends (Φ := Ψ) hinjΨ (hheld hX)
        (show Extends Ψ ⟨X.root, x.status⟩ x' from hxe ▸ hxΨ)
      have hL'O : L' = O' := hinjΨ hL' hO' (hL'r.trans hO'r.symm)
      subst hL'O
      exact ⟨L', hL', hXO', hTL.trans hLL', x', hO'r.symm, hxe ▸ hxΨ⟩
    · -- `x′ ⪯ effTarget l`
      have hex : Extends Ψ ⟨X.root, x.status⟩ (effTarget r l) := hxe ▸ hxΨ.trans (lift h)
      obtain ⟨L', hL', hL'r, hXL'⟩ := anc_of_extends (Φ := Ψ) hinjΨ (hheld hX) hex
      have hL'L : L' = L :=
        hinjΨ hL' hL (hL'r.trans ((effTarget_root (r := r) (l := l)).trans hLr.symm))
      subst hL'L
      exact ⟨L', hL', hXL', hTL, effTarget r l, hL'r.symm, hex⟩
  have hlocal {A B : Beacon (Fintype.card V)} (hB : B ∈ st.tree) (h : Goldilocks.Anc Ψ.tree A B) :
      st.Anc A B := store_anc_of_held_anc hcoh h hB
  rcases Goldilocks.Anc.total hcoh hXO hEO with hXE | hEX
  · by_cases hne : X = T
    · exact Or.inl (hne ▸ .refl)
    refine Or.inr ⟨hlocal hE hXE, fun hst => ?_⟩
    obtain ⟨C, hC, hbind, hCE⟩ := binding_child_on_entry' hinjΨ hcoh (hheld hX) hO hXE hne hEO
      hst htr hext
    have hCEs := hlocal hE hCE
    have hCs : C ∈ st.tree := if he : C = T then he ▸ hE else (Goldilocks.Anc.mem hCEs he).1
    exact ⟨C, hCs, hbind, hCEs⟩
  · exact Or.inl (hlocal hX hEX)

open Goldilocks FGProjection.RunCuts in
/-- **The floor is below a healed line** (adversarial checks §66, the last step). With `x`, `x′`
and `X` as in `healedLine_row`, `X` above the reset height, and the reader's floor not covering
`x`: the floor is below `X`. A justification above the reset height is named by an honest row,
so it is below `X` or above it through the child binding `x`'s status, and a floor strictly
above `X` on that line would cover `x`; a lower justification puts the floor below `X` (G1.2,
`F_anc_of_hj_lt_of_safe`). -/
theorem healedLine_floor (hclean : CleanRun r) [Nonempty V] {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hSt : EffStatusCarried r (ResetSources r g z) z)
    {P : Node → Nat → Prop} (hCC : CarriedOn r g z b z P)
    (hS : SameSlotConfirmationsComparable r b z P) {x x' : Node}
    (hx' : HealedQ r g b z P x') (hxx' : RunExtends r x x')
    {y : V} {k : Nat} (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (Reads.atCut r y k).node.fg.tree)
    (hXr : X.root = x.root)
    (hXh : resetHeight r g + 1 ≤ ((Reads.atCut r y k).node.fg.σ X.root).h)
    (hnf : ¬ RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩) :
    (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F X := by
  classical
  have hv := hclean.1
  have hnc := hclean.2
  set st := (Reads.atCut r y k).node.fg with hst
  have hcoh := heldBlocks_coherent hv hnc
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have stcoh := (Store.accepted_tree _ _ _ _ hr).2.1
  have hsub : st.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hk.1 hk.2
  have hheld : st.tree ⊆ HeldBlocks r := fun _ h => honestBlocks_subset_held (hsub h)
  have hCB := honestChildBinds hv hnc
  obtain ⟨hFm, hJm, hFJ, -⟩ := Store.cache_invariants _ _ _ _ hr
  -- fewer than `2q − n`, so fewer than `q`, validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
      hD.2.2.1.2.1.1
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hf])
  have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [Hs, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hV : Hsᶜ.ncard < 2 * (Family.params (Reads.atCut r y k)).toParams.fg.q -
      (Family.params (Reads.atCut r y k)).toParams.n := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r y k)).toParams.fg.q := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  by_cases hhigh : resetHeight r g + 1 ≤ st.hj
  swap
  · exact ProtocolBlocks.F_anc_of_hj_lt_of_safe hr hr hcoh hheld hheld hV
      (fun a b ha hb hav => held_atts_not_slashable r hv (S := HeldBlocks r)
        (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheld hY, h⟩)
        (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld hY, h⟩) hav) hX (show st.hj < (st.σ X.root).h by omega)
  obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hr hq hhigh
  rcases healedLine_row hclean hD hSt hCC hS hx' hxx' hk hkz hX hXr hJm hY ha haH hah haT with
    hJX | ⟨hXJ, href⟩
  · exact hFJ.trans hJX
  rcases Goldilocks.Anc.total stcoh hFJ hXJ with hFX | hXF
  · exact hFX
  by_cases hXFe : X = st.F
  · exact hXFe ▸ .refl
  -- `X` strictly below the floor on `x`'s line: the floor covers `x`
  exfalso
  apply hnf
  have hXH := hsub hX
  have hFH := hsub hFm
  by_cases hp : x.status = .pending
  · have hx : x = ⟨X.root, .pending⟩ := by
      cases x; simp only at hp hXr; subst hp; rw [hXr]
    rw [hx]
    exact runExtends_pending_of_anc hCB hXH (hXF.mono hsub) .pending
  obtain ⟨C, hC, hbind, hCJ⟩ := href hp
  have hCF : st.Anc C st.F := by
    rcases Goldilocks.Anc.total stcoh hCJ hFJ with h | hFC
    · exact h
    rcases hFC.cases_tail with he | ⟨D, hFD, hDC⟩
    · exact he ▸ .refl
    have hDX : D = X := (Store.accepted_tree _ _ _ _ hr).2.1.1 hDC.1 hX
      (Option.some.inj (hDC.2.2.symm.trans hbind.1))
    subst hDX
    exact (hXFe (Goldilocks.Anc.antisymm stcoh hXF hFD)).elim
  have hedge : Extends ⟨HonestBlocks r, X, ∅⟩ x ⟨C.root, .pending⟩ := by
    have hx : x = ⟨X.root, x.status⟩ := by rw [hXr]
    rw [hx]
    exact Relation.ReflTransGen.single ⟨X, hXH, rfl, Or.inr ⟨rfl, C, hsub hC, rfl, hbind⟩⟩
  exact runExtends_trans ⟨X, hXH, hedge⟩
    (runExtends_pending_of_anc hCB (hsub hC) (hCF.mono hsub) .pending)

open Goldilocks FGProjection.RunCuts in
/-- **A healed line is viable** (adversarial checks §66, step 5). With `x`, `x′` and `X` as in
`healedLine_row` and `X` above the reset height, `X` has a viable descendant in the store, which
for a FULL or EMPTY `x` is `X` itself or lies above the child of `X` binding `x`'s status: the
height cases of `castWalkDomain`, with every high self-entry the chain left below `X` or on that
line (`healedLine_row` on its exact honest row, `cast_left_entry_row`). -/
theorem healedLine_viable (hclean : CleanRun r) [Nonempty V] {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hSt : EffStatusCarried r (ResetSources r g z) z)
    {P : Node → Nat → Prop} (hCC : CarriedOn r g z b z P)
    (hS : SameSlotConfirmationsComparable r b z P) {x x' : Node}
    (hx' : HealedQ r g b z P x') (hxx' : RunExtends r x x')
    {y : V} {k : Nat} (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (Reads.atCut r y k).node.fg.tree)
    (hXr : X.root = x.root)
    (hXh : resetHeight r g + 1 ≤ ((Reads.atCut r y k).node.fg.σ X.root).h) :
    let st := (Reads.atCut r y k).node.fg
    ∃ W ∈ st.tree, st.Anc X W ∧ st.IsViable W ∧ (x.status ≠ .pending →
      W = X ∨ ∃ C ∈ st.tree, ChildBinds X C x.status ∧ st.Anc C W) := by
  dsimp only
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  set st := (Reads.atCut r y k).node.fg with hst
  let good := fun W : Beacon (Fintype.card V) => x.status ≠ .pending →
    W = X ∨ ∃ C ∈ st.tree, ChildBinds X C x.status ∧ st.Anc C W
  have hGood : good X := fun _ => Or.inl rfl
  have hLeft : ∀ E ∈ st.tree, ∀ C ∈ st.tree, (st.σ E.root).Th = E.root →
      resetHeight r g + 1 ≤ (st.σ E.root).h → st.Anc E C → (st.σ E.root).h < (st.σ C.root).h →
      st.Anc E X ∨ ∃ W ∈ st.tree, good W ∧ st.Anc X W ∧ st.Anc E W := by
    intro E hE C hC hET hEh hEC hlt
    obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ :=
      cast_left_entry_row hr (cast_fg_honest_quorum hD y k) hC hET
        (le_trans (Nat.le_add_left 1 _) hEh) hEC hlt
    rcases healedLine_row hclean hD hSt hCC hS hx' hxx' hk hkz hX hXr hE hY ha haH
        (by rw [hah]; exact hEh) haT with h | ⟨hXE, href⟩
    · exact Or.inl h
    · exact Or.inr ⟨E, hE, fun hp => Or.inr (let ⟨C, hC, hb, hCE⟩ := href hp; ⟨C, hC, hb, hCE⟩),
        hXE, .refl⟩
  have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  have hinj := (Store.accepted_tree _ _ _ _ hr).2.1.1
  have pack (W) (hW : W ∈ st.tree) (hgW : good W) (hPW : st.Anc X W) (hvW : st.IsViable W) :
      ∃ W ∈ st.tree, st.Anc X W ∧ st.IsViable W ∧ good W := ⟨W, hW, hPW, hvW, hgW⟩
  by_cases hm : st.hmax ≤ (st.σ X.root).h
  · exact pack X hX hGood .refl (Or.inl hm)
  obtain ⟨-, hJ, -, ⟨K, hK, hKJ, hKhj⟩, -, ⟨X₀, hX₀, hXh₀⟩, -⟩ :=
    Store.cache_invariants _ _ _ _ hr
  by_cases hgap : st.hj + 1 < st.hmax
  · have viable (W : Beacon (Fintype.card V)) (hW : st.hmax - 1 ≤ (st.σ W.root).h) :
        st.IsViable W := by
      by_cases hw : st.hmax ≤ (st.σ W.root).h
      · exact Or.inl hw
      · exact Or.inr ⟨by omega, Or.inl hgap⟩
    by_cases hnear : st.hmax - 1 ≤ (st.σ X.root).h
    · exact pack X hX hGood .refl (viable X hnear)
    obtain ⟨E, hE, hEX, hEh, hET⟩ :=
      Store.entry_at_height _ _ hr hX₀ (h := st.hmax - 1) (by omega) (by omega)
    rcases hLeft E hE X₀ hX₀ hET (by omega) hEX (by omega) with hep | ⟨W, hw, hg, hpw, hew⟩
    · have := Healing.h_le_of_store_anc hr hep
      omega
    · have := Healing.h_le_of_store_anc hr hew
      exact pack W hw hg hpw (viable W (by omega))
  · have hjH : resetHeight r g + 1 ≤ st.hj := by omega
    obtain ⟨J, hJ', hJr, hJK, hjcase⟩ := Store.J_entry_hj _ _ hr hK
    obtain rfl : J = st.J := hinj hJ' hJ (hJr.trans hKJ)
    rcases hjcase with ⟨-, hz⟩ | ⟨hJh, hJT⟩
    · omega
    have viable (W : Beacon (Fintype.card V)) (hJW : st.Anc st.J W) : st.IsViable W := by
      have := Healing.h_le_of_store_anc hr hJW
      by_cases hw : st.hmax ≤ (st.σ W.root).h
      · exact Or.inl hw
      · exact Or.inr ⟨by omega, Or.inr hJW⟩
    have hKh := ProtocolBlocks.hj_lt_h hr hK
    rcases hLeft st.J hJ K hK hJT (by omega) hJK (by omega) with hjp | ⟨W, hw, hg, hpw, hjw⟩
    · exact pack X hX hGood .refl (viable X hjp)
    · exact pack W hw hg hpw (viable W hjw)

/-- A refined path into a FULL or EMPTY node passes its PENDING split. -/
private theorem extends_terminal {n : Nat} {Φ : Frame n} {w : Node} {ρ : Nat} {st : Status}
    (hst : st ≠ .pending) (h : Extends Φ w ⟨ρ, st⟩) :
    w = ⟨ρ, st⟩ ∨ Extends Φ w ⟨ρ, .pending⟩ := by
  rcases h.cases_tail with he | ⟨u, hwu, B, hB, hBr, hl | ⟨hp, -⟩⟩
  · exact Or.inl he.symm
  · right
    have hu : u = ⟨ρ, .pending⟩ := by
      cases u
      simp only at hBr hl ⊢
      exact (Node.mk.injEq ..).mpr ⟨hBr.symm.trans hl.2.1.symm, hl.1⟩
    exact hu ▸ hwu
  · exact (hst hp).elim

open Goldilocks FGProjection.RunCuts in
/-- **The later window's raw walk on a healed line** (adversarial checks §66, the consumer form
of `laterWalk_of_line`). At an honest cut `k` by `z`, let `x` be below a healed source `x′`, with
beacon `X` in the reader's store above the reset height and of slot at most the read's, and `x`
compatible with every live rooted stored lock. For a FULL or EMPTY `x`, let `X` be older than the
read's slot, held FULL when one slot old, and payload-ready when FULL and a viable head. If the
floor does not cover `x`, the floor is below `x`, `x` is rooted in the raw frame, comparable with
the anchor, and the walk from the anchor to `x` has domain and splits: the floor is below `X`
(`healedLine_floor`), and `X` has a viable descendant on `x`'s line (`healedLine_viable`). -/
theorem laterWalk_of_healedQ (hclean : CleanRun r) [Nonempty V] {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hSt : EffStatusCarried r (ResetSources r g z) z)
    {P : Node → Nat → Prop} (hCC : CarriedOn r g z b z P)
    (hS : SameSlotConfirmationsComparable r b z P) {x x' : Node}
    (hx' : HealedQ r g b z P x') (hxx' : RunExtends r x x')
    {y : V} {k : Nat} (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (Reads.atCut r y k).node.fg.tree)
    (hXr : X.root = x.root)
    (hXh : resetHeight r g + 1 ≤ ((Reads.atCut r y k).node.fg.σ X.root).h)
    (hXs : X.slot ≤ (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time)
    (hterm : x.status ≠ .pending →
      X.slot < (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time ∧
      ((Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time = X.slot + 1 →
        x.status = .full → FullHeld (Reads.atCut r y k).node.ac.holds id X))
    (hready : x.status = .full →
      X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).viableHeads →
      ReadyPayload X (Reads.atCut r y k).node.ac.holds (Reads.atCut r y k).node.ac.sampled id)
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
  have hCB := honestChildBinds hv hnc
  have hsub : (Reads.atCut r y k).node.fg.tree ⊆ HonestBlocks r :=
    store_subset_honestBlocks hv hk.1 hk.2
  have hFX := healedLine_floor hclean hD hSt hCC hS hx' hxx' hk hkz hX hXr hXh hnf
  obtain ⟨W, hW, hXW, hWv, hgood⟩ :=
    healedLine_viable hclean hD hSt hCC hS hx' hxx' hk hkz hX hXr hXh
  have hXΦ : X ∈ Φ.tree := ⟨hX, hFX⟩
  have hWh : W ∈ Φ.viableHeads := ⟨hW, hFX.trans hXW, hWv⟩
  have viable {C : Beacon (Fintype.card V)} (hC : C ∈ (Reads.atCut r y k).node.fg.tree)
      (hFC : (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F C)
      (hCW : (Reads.atCut r y k).node.fg.Anc C W) : C ∈ Φ.viableTree Φ.tree :=
    ⟨⟨hC, hFC⟩, anc_toFrame'' hFC, W, ⟨hW, hFX.trans hXW⟩, hWh, Goldilocks.Anc.restrict hFC hCW⟩
  have hXV := viable hX hFX hXW
  have hxe : (⟨X.root, x.status⟩ : Node) = x := by rw [hXr]
  obtain ⟨hdom, hsplit⟩ := walk_line_of_viable hv hk.1 hXΦ hXV hXs a
  refine ⟨?_, ⟨X, hXΦ, hXr⟩, anchor_comparable_of_locks hclean hk ⟨X, hXΦ, hXr⟩ L.time hlocks,
    fun w haw hwx => ?_, fun C hC st hst haC hCx => ?_⟩
  · exact hxe ▸ runExtends_pending_of_anc hCB
      (hsub (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2)
      (hFX.mono hsub) x.status
  · by_cases hp : x.status = .pending
    · exact hdom w haw (by rw [← hxe, hp] at hwx; exact hwx)
    rcases extends_terminal hp (hxe ▸ hwx) with rfl | hw
    · -- the domain at `x` itself
      refine ⟨X, hXV, rfl, Or.inr ?_⟩
      rcases hgood hp with he | ⟨C, hC, hbind, hCW⟩
      · subst he
        exact ⟨fun hf => hready hf hWh, Or.inl hWh⟩
      · have hFC : (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F C :=
          hFX.tail ⟨hX, hC, hbind.1⟩
        refine ⟨fun hf => ?_, Or.inr ⟨C, viable hC hFC hCW, hbind⟩⟩
        have hedge : Extends Φ ⟨X.root, .full⟩ ⟨C.root, .pending⟩ :=
          Relation.ReflTransGen.single ⟨X, hXΦ, rfl, Or.inr ⟨rfl, C, ⟨hC, hFC⟩, rfl, hf ▸ hbind⟩⟩
        exact regular_full_line_ready hv hk.1 C X hXΦ hedge
    · exact hdom w haw hw
  · by_cases hp : x.status = .pending
    · exact hsplit C hC st hst haC (by rw [← hxe, hp] at hCx; exact hCx)
    rcases extends_terminal hp (hxe ▸ hCx) with he | hw
    · obtain ⟨hCr, hst'⟩ := (Node.mk.injEq ..).mp he
      have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
      have hCX : C = X := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1 hC.1 hX hCr
      subst hCX
      obtain ⟨hlt, hfull⟩ := hterm hp
      exact ⟨hlt, fun h1 h2 => hfull h1 (hst' ▸ h2)⟩
    · exact hsplit C hC st hst haC hw

end Consensus.EpbsGoldilocks

end
