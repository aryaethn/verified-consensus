module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlineSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalLockLines
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotTick
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotRoots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViableHead
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The deadline cast of a post-drain honest proposal, without a frame window

In an admissible run drained at `u`, take an honest proposal `Q` with `u ≤ Q.slot` and an honest
HEAD cast at a cut no later than `Q`'s deadline `ts(Q) + Δ`, whose earlier honest HEADs of `Q`'s
slot extend `⟨Q, PENDING⟩`. Every high joint lock held before the cast is on `Q`'s line
(`highLock_rootsComparable_before_deadline`): a lock two or more slots older than `Q` refines
`⟨Q, PENDING⟩` (`runExtends_proposal_of_drained`), a lock of the previous slot is carried from
before `ts(Q)` (`prevSlotLines_of_drained`), and a lock of `Q`'s slot has an earlier such HEAD as
its counted ballot; no lock is of a later slot (`jointLock_slot_le_of_cutTime`).

So the finalized block of every store of the casting event is below `Q`
(`deadlineCast_floor`: `castFinalized_comparable`, and nothing above `Q` is finalized this
early, `floorNotPast_of_run`), and at a deadline cast `Q` is a viable head of the cast frame
(`proposal_mem_viableHeads_of_drained`: in the frame by `proposal_mem_cast_frame`; viable because
every honest attestation above the reset height in the store is on `Q`'s line, `Q` is above that
height, and the store holds no block of a later slot, `mem_viableHeads_of_line_top`). -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The previous slot's high joint locks before a post-drain proposal's deadline are on its
line**: a held fast lock by `nextSlotFastRootsComparable_upto` with `NextSlotFastCarry` from
`nextSlotFastCarry_of_drained`, and an attest-duty lock by `tickPre_prevSlot_roots` at a tick from
`ts(Q.slot)` and by `tickPre_prevSlot_roots_early` before. -/
theorem prevSlotLines_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hu : u ≤ Q.slot) (hQz : slotStart r Q.slot ≤ z)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnt : r.2.cutTime n ≤ slotStart r Q.slot + r.1.ΔAC)
    (hls : l.slot + 1 = Q.slot) : RootsComparable r l.target.root Q.root := by
  obtain ⟨s, j', hs, hij, hDQ, hQH, hcut, hy, hzi⟩ := proposal_setup_of_drained hv hnc hD hQ hu hQz
  have hnextC := nextSlotFastCarry_of_drained hv hnc hDQ hAdm hQ.1 hs hij hQH hcut hy hzi
  rcases jointLock_iff.mp (highLock_iff.mp hl).1 with h | ⟨v, j, t, pre, post, rfl, he, hw, hds,
    hvt, hlk, hf, -⟩
  · obtain ⟨-, v, hvn, hlk, hf, -⟩ := honestFastLock_iff.mp h
    exact nextSlotFastRootsComparable_upto hv hnc hQH hnextC v n hn hvn hnt l hlk hf hls
  · have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    by_cases hlate : slotStart r Q.slot ≤ t
    · exact tickPre_prevSlot_roots hv hnc hQH hnextC he hw hds hvt hlate (hte ▸ hnt) hlk hf hls
    · exact tickPre_prevSlot_roots_early hv hnc hDQ hAdm hQ.1 hs hij hQH hcut hy hzi v j t pre
        post he hw hds hvt (lt_of_not_ge hlate) l hlk hf hls

/-- **The high joint locks held by `Q`'s deadline are on `Q`'s line**, given that the honest
HEADs of `Q`'s slot emitted before event `N` extend `⟨Q, PENDING⟩`, for locks of cuts `n ≤ N` by
`ts(Q) + Δ`. -/
theorem highLock_rootsComparable_before_deadline [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hu : u ≤ Q.slot) (hQz : slotStart r Q.slot + r.1.ΔAC ≤ z)
    {N : Nat}
    (hEarlier : ∀ c jc, jc < N → EmittedAt r c jc →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.signer ∈ r.2.sel (.c1 Q.slot) →
      c.slot = Q.slot → RunExtends r ⟨Q.root, .pending⟩ c.target)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnN : n ≤ N)
    (hnt : r.2.cutTime n ≤ slotStart r Q.slot + r.1.ΔAC) :
    RootsComparable r l.target.root Q.root := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono hsubH
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hD
  have hpos : 0 < Q.slot := by omega
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
  have hls : l.slot ≤ Q.slot := jointLock_slot_le_of_cutTime hv (highLock_iff.mp hl).1 hn
    (c := Q.slot) (by
      have : slotStart r (Q.slot + 1) = slotStart r Q.slot + 4 * r.1.ΔAC := by
        simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      change r.2.cutTime n < slotStart r (Q.slot + 1)
      linarith)
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g (4 * r.1.ΔAC) hL)
  obtain ⟨⟨R, hR, hRr⟩, c, jc, hjcn, hc, hcs, hext, hch, hcseat⟩ :=
    refinedCountedBefore_of_run_horizon hv hF3 l n (highLock_iff.mp hl).1
  rcases Nat.lt_or_ge (l.slot + 1) Q.slot with h2 | h1
  · exact rootsComparable_of_runExtends hv hnc ⟨R, hR, hRr⟩
      (runExtends_proposal_of_drained hv hnc hD hAdm hQ hu (by linarith) hl hn (by linarith)
        (by omega))
  rcases Nat.lt_or_ge l.slot Q.slot with hlt | hge
  · exact prevSlotLines_of_drained hv hnc hD hAdm hQ hu (by linarith) hl hn hnt (by omega)
  -- a lock of `Q`'s slot: its counted ballot is an earlier honest HEAD of that slot
  have hls' : l.slot = Q.slot := by omega
  have above {x : Node} {Y : Beacon (Fintype.card V)} (hY : Y ∈ HonestBlocks r)
      (hyr : Y.root = x.root) (h : RunExtends r x c.target) : BallotAbove r x.root c := by
    obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
    have hxe : x = ⟨Y.root, x.status⟩ := by
      cases x; simp only [Node.mk.injEq, and_true]; exact hyr.symm
    rw [hxe] at hE
    obtain ⟨T, hT, hTr, hYT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hY hE
    exact ballotAbove_iff.mpr ⟨Y, hY, hyr, T, hT, hTr, hYT⟩
  exact rootsComparable_of_common_ballot hcoh (above hR hRr hext)
    (above hQH rfl (hEarlier c jc (by omega) hc hch (hls' ▸ hcseat) (hcs.trans hls')))

/-- **The finalized blocks of an event by `Q`'s deadline are below `Q`.** At an event `j` of an
honest node `y` ending by `ts(Q) + Δ`, whose earlier honest HEADs of `Q`'s slot extend
`⟨Q, PENDING⟩`: the post-event finalized block and the finalized block of every call store of
the event are below `Q` in the honest tree. -/
theorem deadlineCast_floor [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hu : u ≤ Q.slot) (hQz : slotStart r Q.slot + r.1.ΔAC ≤ z)
    {y : V} {j : Nat} (hj : j < r.2.events.length)
    (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    (hjt : r.2.cutTime (j + 1) ≤ slotStart r Q.slot + r.1.ΔAC)
    (hEarlier : ∀ c jc, jc < j → EmittedAt r c jc →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.signer ∈ r.2.sel (.c1 Q.slot) →
      c.slot = Q.slot → RunExtends r ⟨Q.root, .pending⟩ c.target) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F Q ∧
      ∀ p, Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j p).F Q := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hpos : 0 < Q.slot := by have := gstSlot_add_le_of_drained hD; omega
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
  have lines : ∀ l n, n ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root Q.root := fun l n hnj hl =>
    highLock_rootsComparable_before_deadline hv hnc hD hAdm hQ hu hQz hEarlier hl
      (by omega) hnj ((cutTime_le hv (by omega) hj).trans hjt)
  have hA := attSourcedByLock_of_drained hv hnc hD
  have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V := hD.2.2.1.2.1.1
  obtain ⟨x, i', hi', hx, X, hX, hXr, hXh⟩ :=
    highAt_iff.mp (highAt_proposal_of_drained hv hnc hD hAdm hQ hu (by linarith))
  obtain rfl : Q = X := hcoh.1 (hsubH hQH)
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, i', hX⟩) hXr.symm
  have hLr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1
  have hLsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy
  have hpost : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F Q := by
    rcases castFinalized_comparable hv hnc hf hA hi' hx hX hXh hj hy hLr (fun _ h => h)
      lines with h | h
    · have hFQ := (floorNotPast_iff.mp (floorNotPast_of_run hv hnc Q)) y (j + 1)
        (Nat.succ_le_of_lt hj) hy (by
          have : slotStart r (Q.slot + 1) = slotStart r Q.slot + 4 * r.1.ΔAC := by
            simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          linarith) h
      rw [hFQ]
      exact .refl
    · exact h
  refine ⟨hpost, fun p => ?_⟩
  exact ((fgBeforeCall_F_anc (r := r) y p (Nat.lt_succ_self j)).2.mono hLsub).trans hpost

/-- **At a deadline cast, a post-drain honest proposal is a viable head of the cast frame**, given
that the earlier honest HEADs of its slot extend `⟨Q, PENDING⟩`. -/
theorem proposal_mem_viableHeads_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hu : u ≤ Q.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z)
    (hEarlier : ∀ c jc, jc < j → EmittedAt r c jc →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.signer ∈ r.2.sel (.c1 Q.slot) →
      c.slot = Q.slot → RunExtends r ⟨Q.root, .pending⟩ c.target) :
    Q ∈ q.frame.viableHeads := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hk2 := ep.two_le_k
  have hpos : 0 < Q.slot := by have := gstSlot_add_le_of_drained hD; omega
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh'
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simp only [Model.Run.cutTime, hev]; exact het
  have hyj : r.2.point.HonestAt y (r.2.cutTime (j + 1)) := hcut ▸ hy
  have floor := deadlineCast_floor hv hnc hD hAdm hQ hu (ht ▸ hz) hj hyj (hcut.trans ht).le
    hEarlier
  have hh : HealthyRun r g := ⟨⟨hv, hnc⟩, ⟨avail, hAdm⟩, hD.2.2.1⟩
  have hg : max g 0 ≤ slotStart r Q.slot := by
    refine max_le ((gst_le_of_drained hD).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show u - ep.k ≤ Q.slot by omega)) hL.le)) ?_
    change (0 : Time) ≤ 4 * r.1.ΔAC * Q.slot
    positivity
  have hmem := proposal_mem_cast_frame hh hD.2.2.2.1.1 hQ hpos hg hq hh' ht hy hz
    (fun p _ => floor.2 p)
  obtain ⟨p, e, ℓ, hpe, -, -, hf⟩ := cast_call_store hv hq hh'
  rw [hf] at hmem ⊢
  obtain ⟨X, ⟨hX, hFX⟩, hXe⟩ := hmem
  have hsub := (fgBeforeCall_tree_bounds (r := r) y j p).2
  have hXQ : X = Q := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hsub hX⟩)
    (hsubH hQH) (show X.root = Q.root from
      (congrArg Goldilocks.Block.root hXe : (eraseBlock X).root = Q.root))
  subst hXQ
  have hst := reachable_fgBeforeCall (r := r) y j p
  -- the lines of the high joint locks before the cast
  have hA := attSourcedByLock_of_drained hv hnc hD
  have hT : HonestTargetsOnLineBefore r (resetHeight r g) X j :=
    honestTargetsOnLineBefore_of_lines hcoh hA fun l n hnj hl =>
      highLock_rootsComparable_before_deadline hv hnc hD hAdm hQ hu (ht ▸ hz) hEarlier hl
        (by omega) hnj ((cutTime_le hv (by omega) hj).trans (hcut.trans ht).le)
  -- the honest part of the committee is a quorum complement
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hfc : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V := hD.2.2.1.2.1.1
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hqc : Hsᶜ.ncard < (Family.params (Reads.atCut r y j)).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hfc])
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  have hheld : ∀ B ∈ (fgBeforeCall r y j p).tree, B ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, j + 1, hsub h⟩
  have hmono : ∀ {A B : Beacon (Fintype.card V)},
      (Reads.atCut r y (j + 1)).node.fg.Anc A B →
        Goldilocks.Anc (FGProjection.RunCuts.HeldBlocks r) A B :=
    fun h => Goldilocks.Anc.mono (fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr
      ⟨y, j + 1, h⟩) h
  -- `Q` is above the reset height in the call store
  obtain ⟨x, i', hi', hx, X', hX', hX'r, hX'h⟩ :=
    highAt_iff.mp (highAt_proposal_of_drained hv hnc hD hAdm hQ hu (by linarith))
  have hhigh : resetHeight r g + 1 ≤ ((fgBeforeCall r y j p).σ X.root).h := by
    rw [← (fgBeforeCall_sub_atCut (r := r) (y := y) (q := p) (Nat.lt_succ_self j)).2 X hX]
    exact height_lt_of_highAnchor hv hnc hQH (highAt_iff.mpr ⟨x, i', hi', hx, X', hX', hX'r,
      hX'h⟩) .refl (hsub hX)
  -- the call store holds no block of a later slot
  have hslot : ∀ Y ∈ (fgBeforeCall r y j p).tree, Y.slot ≤ X.slot + 1 := by
    have hTs : ∀ k < j + 1, ∀ e, r.2.events[k]? = some e → e.node = y → e.phase ≠ 0 →
        e.time < 4 * r.1.ΔAC * ((X.slot + 1 : Nat) : Int) := by
      intro k hk e he _ _
      rw [← Family.evtTime_of he]
      have h1 : evtTime r k ≤ r.2.cutTime (j + 1) := cutTime_le hv (by omega) hj
      have h2 : slotStart r (X.slot + 1) = slotStart r X.slot + 4 * r.1.ΔAC := by
        simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      change evtTime r k < slotStart r (X.slot + 1)
      rw [hcut, ht] at h1
      linarith
    intro Y hY
    have := (AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv y (Nat.succ_le_of_lt hj) X.slot
      hTs)).1 Y (hsub hY)
    omega
  refine ⟨X, ProtocolBlocks.mem_viableHeads_of_line_top hst hqc (resetHeight r g)
    (fun Y hY a ha haH hH E hE hEr => ?_) hX hFX hhigh hslot, hXe⟩
  obtain ⟨j', hj', t, x', hs, hx', hxm⟩ := held_att_released_before hv hn (hsub hY) ha haH
  have hU := honestTargetsOnLineBefore_iff.mp hT j' hj' _ t x' hs hx' haH a hxm hH y (j + 1) hj
    E (hsub hE) hEr X (hsub hX) rfl
  rcases hU with h | h
  · exact Or.inl (storeAnc_of_held_anc hcoh hst hheld (hmono h) hX)
  · exact Or.inr (storeAnc_of_held_anc hcoh hst hheld (hmono h) hE)

end Consensus.EpbsGoldilocks

end
