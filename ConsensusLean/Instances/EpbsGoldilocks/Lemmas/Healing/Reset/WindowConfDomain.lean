module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomainFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws

/-! # The walk domain up to a written fast lock's PENDING node, in a frame window

`ConfWalkDomainPending` for the written fast-lock family (`WrittenLock r σ z`) inside a frame
window, from an honest proposal `B` of slot in `[s₀, σ]` whose honest deadline casts target it
(the seed). The lock's counted honest ballot extends both the lock's target and `⟨B, PENDING⟩`
(`seed_below_ballot`), so the two are comparable. If the target is at or below `⟨B, PENDING⟩`, so
is its PENDING node, and the caster's walk domain holds `B`'s line: `B` is held by its proposer at
its slot start, hence by the caster before the freeze, at its line height
(`slowCarry_domain_of_frameWindow`). If the target is above `⟨B, PENDING⟩`, its block `X` is above
`B`, hence at the window's line height too (`lineHeight_of_anc`), and held by the counted ballot's
caster at its cast, so the line to `⟨X, PENDING⟩` is in the domain. Only the counted ballot, the
seed and the window are used; no carry of the current ballot. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The window's line height passes up honest ancestry**: heights grow along a store's
ancestry, and a tight cut's justification below the lower block is below the higher. -/
theorem lineHeight_of_anc (hclean : CleanRun r) {lo hi : Time} {M : Nat} {top : Prop}
    {J B X : Beacon (Fintype.card V)} (hL : LineHeight r lo hi M top J B)
    (hBX : Goldilocks.Anc (HonestBlocks r) B X) : LineHeight r lo hi M top J X := by
  rw [lineHeight_iff] at hL ⊢
  intro y i p hp hy hlo hhi hX
  have hcoh := honestBlocks_coherent hclean
  have hreach := reachable_fgBeforeCall (r := r) y i p
  have hsub := fgBeforeCall_honestBlocks hclean.1 (p := p) (isCall_of_log_index hp).1 hy
  have hBXs := ProtocolBlocks.anc_of_anc_universe hreach hcoh hsub hBX hX
  have hB : B ∈ (fgBeforeCall r y i p).tree := anc_mem_left hBXs hX
  obtain ⟨h1, h2⟩ := hL y i p hp hy hlo hhi hB
  have hle := Goldilocks.Healing.h_le_of_store_anc hreach hBXs
  refine ⟨h1.trans hle, fun ht hEq => ?_⟩
  have hBeq : ((fgBeforeCall r y i p).σ B.root).h = M - 1 := by omega
  exact (h2 ht hBeq).trans hBX

/-- A node refining-below another, read at an honest block of its root, gives an honest block of
the other's root above it. -/
private theorem honestAnc_of_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    {x y : Node} (hxr : X.root = x.root) (h : RunExtends r x y) :
    ∃ Y ∈ HonestBlocks r, Y.root = y.root ∧ Goldilocks.Anc (HonestBlocks r) X Y := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hxr.symm
  rw [hxe] at hE
  exact anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE

/-- The far end of a frame path from a node rooted in the frame is rooted in the frame. -/
private theorem root_of_extends_right {n : Nat} {Φ : Frame n} {a b : Node}
    (ha : ∃ A ∈ Φ.tree, A.root = a.root) (h : Extends Φ a b) :
    ∃ B ∈ Φ.tree, B.root = b.root := by
  induction h with
  | refl => exact ha
  | tail _ he _ =>
    obtain ⟨D, hD, -, ⟨-, hbr, -⟩ | ⟨-, C, hC, hCr, -⟩⟩ := he
    · exact ⟨D, hD, hbr.symm⟩
    · exact ⟨C, hC, hCr⟩

open Goldilocks in
/-- **The walk domain up to a lock's PENDING node, in a frame window, from its counted ballot.**
For a lock family `Q` whose locks have slot at least `σ` and a horizon-honest counted ballot of
their slot run-above their target (`hQ`): in a healthy run with network service, inside a frame
window over `[ts(s₀), ts(N) + 2Δ]` that starts `4Δ` after stabilisation and covers `z`, given an
honest proposal of slot in `[s₀, σ]` whose honest deadline casts target it, every cast before `z`
of a later slot holds in its walk domain the line up to each lock's PENDING node. -/
theorem confWalkDomainPending_of_counted {g z : Time} {σ s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} {Q : Lock → Nat → Prop} (hh : HealthyRun r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hQ : ∀ l n, Q l n → σ ≤ l.slot ∧ ∃ c ic, EmittedAt r c ic ∧ c.slot = l.slot ∧
      RunExtends r l.target c.target ∧ r.2.point.HonestAt (r.2.key c.signer) r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hzN : z ≤ slotStart r N + 2 * r.1.ΔAC)
    (hseed : ∃ i B, HonestProposal r i B ∧ HeadsTargetProposal r B ∧ s₀ ≤ B.slot ∧
      B.slot ≤ σ) :
    ConfWalkDomainPending r z Q := by
  rw [confWalkDomainPending_iff]
  intro l n hl P hP hPr a j ha hjz hlt _ _ q hq hqa aq dq hd x hFx hxl
  obtain ⟨i', B, hB, hcasts, hBs₀, hBσ⟩ := hseed
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hsm {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hcoh := honestBlocks_coherent hh.1
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨hσl, c, ic, hc, hcs, hlc, hch⟩ := hQ l n hl
  -- the cast
  obtain ⟨⟨-, hjl, -⟩, -, hjlo, -⟩ := head_cast_sends hv hq hqa
  obtain ⟨q₀, hq₀, hq₀a, hq₀h⟩ := emittedAt_iff.mp ha
  have hjy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := by
    rw [(head_cast_sends hv hq₀ hq₀a).2.1]; exact hq₀h
  have hjz' : evtTime r j ≤ z := hjz
  have hapos : 0 < a.slot := by omega
  obtain ⟨-, hfreeze, -⟩ := cast_times hv hq hqa hapos
  have haN : a.slot ≤ N := by
    by_contra! h
    have h1 := hsm (show N + 1 ≤ a.slot by omega)
    simp only [slotStart, Nat.cast_add, Nat.cast_one] at h1
    have h2 : 4 * r.1.ΔAC * (a.slot : Time) ≤ 4 * r.1.ΔAC * (N : Time) + 2 * r.1.ΔAC := by
      have := hjlo.trans (hjz'.trans hzN); simpa [slotStart] using this
    nlinarith
  have hsl : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by
    exact_mod_cast (show a.slot = (a.slot - 1) + 1 by omega)
  -- the counted ballot and the seed below it
  have hBpos : 0 < B.slot := by
    by_contra! h0
    have h1 := hsm hBs₀
    have h2 : slotStart r B.slot = 0 := by simp [show B.slot = 0 by omega, slotStart]
    linarith only [h1, h2, hg, le_max_right g 0, hΔ]
  have hBH : B ∈ HonestBlocks r := honestProposal_mem_honestBlocks hv hnc hB hBpos
  have hW' : FrameWindow r (slotStart r s₀) (slotStart r (a.slot - 1) + 2 * r.1.ΔAC) M top J :=
    hW.mono le_rfl (by have := hsm (show a.slot - 1 ≤ N by omega); linarith only [this])
  have hNb : slotStart r (a.slot - 1) + 2 * r.1.ΔAC ≤ z := by
    have h := hjlo.trans hjz'
    rw [hsl, mul_add, mul_one] at h
    change 4 * r.1.ΔAC * ((a.slot - 1 : Nat) : Time) + 2 * r.1.ΔAC ≤ z
    linarith only [h, hΔ]
  have hBc : RunExtends r ⟨B.root, .pending⟩ c.target :=
    seed_below_ballot hh hnet hzH hW' hg hNb hB hBs₀ hcasts hc hch (emittedAt_seated hv hc)
      (by omega) (by omega)
  -- the cast inside the window
  have hlo : slotStart r s₀ ≤ evtTime r j := (hsm (show s₀ ≤ a.slot by omega)).trans hjlo
  have hhi : evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC := hjz'.trans hzN
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  have hgs : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
    have := hsm (show s₀ ≤ a.slot - 1 by omega)
    change max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (s₀ : Time) at hg
    change 4 * r.1.ΔAC * (s₀ : Time) ≤ 4 * r.1.ΔAC * ((a.slot - 1 : Nat) : Time) at this
    linarith only [this, hg, le_max_left g 0, hΔ]
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqa
  obtain ⟨⟨-, hBlocks, hEnv, hObs⟩, -, -, -, -, -, hWalk, -⟩ := castState_iff.mp hA
  have hdw : (AC.walk (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = some (aq, dq) := by
    unfold WalkInput at hWalk; rw [hWalk]; exact hd
  -- the caster's call store and its floor below `B`
  obtain ⟨p, e, ℓ, hpe, -, -, hqf⟩ := cast_call_store hv hq hqa
  have hp := (List.getElem?_eq_some_iff.mp hpe).1
  have hBlo : slotStart r s₀ ≤ slotStart r B.slot := hsm hBs₀
  have hBhi : slotStart r B.slot ≤ slotStart r N + 2 * r.1.ΔAC := by
    have := hsm (show B.slot ≤ N by omega); linarith only [this, hΔ]
  have hFBp := proposal_floor_of_window hW hh hB hBlo hBhi hp hjy hlo hhi
  have hsubp := fgBeforeCall_honestBlocks hv (p := p) hjl hjy
  have hFB : Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F B := by
    have h0 : fgBeforeCall r (r.2.key a.signer) j 0 = (Reads.atCut r (r.2.key a.signer) j).node.fg
      := by simp [fgBeforeCall]
    have hst := (fgBeforeCall_mono (r := r) (r.2.key a.signer) j (Nat.zero_le p)).2
    rw [h0] at hst
    exact (hst.mono hsubp).trans hFBp
  -- a line at its window height, held early, is in the domain below its PENDING node
  have hdom : ∀ P' : Beacon (Fintype.card V),
      LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J P' →
      Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P' →
      (∃ x' i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x' (r.2.cutTime i) ∧
        P' ∈ (Reads.atCut r x' i).node.fg.tree ∧ ∃ m < a.slot,
          r.2.cutTime i ≤ 4 * r.1.ΔAC * m + r.1.ΔAC) → P'.slot < a.slot →
      ∀ x', Extends q.frame ⟨q.frame.F.root, .pending⟩ x' →
        Extends q.frame x' ⟨P'.root, .pending⟩ → dq x' := by
    intro P' hL hFP' ⟨x', i, hi, hxi, hPi, m, hm, hit⟩ hP's x'' hF'' hx''
    obtain ⟨k, hkj, hPk, hkt⟩ := line_stored_before_cast_freeze hv hnet hjy hjz' hq hqa hgs hm
      ⟨x', i, hi, hxi, hPi, hit⟩ hFP'
    exact slowCarry_domain_of_frameWindow hh.1 hW hL hmargin hq hqa hjy hlo hhi hkj hPk hapos
      hP's hBlocks hEnv hObs (by rw [hfreeze]; exact hkt) aq dq hdw x'' hF'' hx''
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hBc hlc) with hBT | hTB
  · -- the target is at or above `⟨B, PENDING⟩`: its block `X` is above `B`
    obtain ⟨X, hXH, hXr, hBX⟩ := honestAnc_of_runExtends hv hnc hBH rfl hBT
    obtain ⟨qc, hqc, hqca, hqch⟩ := emittedAt_iff.mp hc
    have hicl := emittedAt_lt_length hv hc
    have hyc : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (ic + 1)) := by
      change r.2.point.HonestAt _ (evtTime r ic)
      rw [(head_cast_sends hv hqc hqca).2.1]; exact hqch
    have hsubc := store_subset_honestBlocks hv (show ic + 1 ≤ r.2.events.length by omega) hyc
    obtain ⟨T', hT', hT'r⟩ := emitted_target_held hv hqc hqca
    obtain ⟨T'', hT''H, hT''r, hXT''⟩ := honestAnc_of_runExtends hv hnc hXH hXr hlc
    obtain rfl : T'' = T' := hinj hT''H (hsubc hT') (hT''r.trans hT'r.symm)
    have hXT := store_anc_of_honest_anc hcoh hsubc hXT'' hT'
    have hXc : X ∈ (Reads.atCut r (r.2.key c.signer) (ic + 1)).node.fg.tree := anc_mem_left hXT hT'
    have hXs : X.slot < a.slot := by
      have h1 := ProtocolBlocks.slot_le_of_anc
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key c.signer) (ic + 1))).1 hXT
      have h2 := (honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) c ic hc T'' hT''H
        hT''r).1
      omega
    refine hdom X (lineHeight_of_anc hh.1 (proposal_lineHeight hW hh hB hBlo hBhi) hBX)
      (hFB.trans hBX) ⟨r.2.key c.signer, ic + 1, by omega, hyc, hXc, c.slot, by omega,
        (emittedAt_time hv hc).2⟩ hXs x hFx ?_
    rw [hXr]; exact hxl
  · -- the target is below `⟨B, PENDING⟩`, and so is its PENDING node
    have hRT : RunExtends r ⟨l.target.root, .pending⟩ l.target := by
      by_cases hst : l.target.status = .pending
      · have h : (⟨l.target.root, .pending⟩ : Node) = l.target := by rw [← hst]
        rw [h]; exact runExtends_iff.mpr ⟨P, hP, .refl⟩
      · exact runExtends_iff.mpr ⟨P, hP, .single ⟨P, hP, hPr, Or.inl ⟨rfl, hPr.symm, hst⟩⟩⟩
    have hRB := runExtends_trans hRT hTB
    -- `B` held by its proposer at its slot start
    obtain ⟨pp, e', he', -⟩ := proposal_call_logged hB.1 hBpos
    have hil' := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he').1).1
    have hit' : evtTime r i' = slotStart r B.slot := Proposed.evtTime_eq_slotStart hB.1
    have hxB : r.2.point.HonestAt (r.2.key B.proposer) (r.2.cutTime (i' + 1)) := fun hf =>
      hB.2 (r.2.point.faultyAt_mono (by change evtTime r i' ≤ _; rw [hit']; linarith only [hΔ])
        hf)
    have hholdB : ∃ x' i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x' (r.2.cutTime i) ∧
        B ∈ (Reads.atCut r x' i).node.fg.tree ∧
          r.2.cutTime i ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC :=
      ⟨r.2.key B.proposer, i' + 1, by omega, hxB, accept_tree hv (proposal_own_accept hv hnc hB
        hBpos).1, by change evtTime r i' ≤ _; rw [hit']; change
          4 * r.1.ΔAC * (B.slot : Time) ≤ _; linarith only [hΔ]⟩
    -- move the run path into the cast frame
    obtain ⟨k, hkj, hBk, -⟩ := line_stored_before_cast_freeze hv hnet hjy hjz' hq hqa hgs
      (show B.slot < a.slot by omega) hholdB hFB
    have hreach := reachable_fgBeforeCall (r := r) (r.2.key a.signer) j p
    have hBst : B ∈ (fgBeforeCall r (r.2.key a.signer) j p).tree :=
      (fgBeforeCall_tree_bounds (r := r) _ j p).1 (fg_blocks_mono hv _ hkj hBk)
    have hFBst := ProtocolBlocks.anc_of_anc_universe hreach hcoh hsubp hFBp hBst
    have hBf : ∃ X ∈ (eraseFrame (fgBeforeCall r (r.2.key a.signer) j p).toFrame).tree,
        X.root = (⟨B.root, .pending⟩ : Node).root := ⟨eraseBlock B, ⟨B, ⟨hBst, hFBst⟩, rfl⟩, rfl⟩
    have hFf : ∃ X ∈ q.frame.tree, X.root = (⟨q.frame.F.root, .pending⟩ : Node).root := by
      rw [hqf]
      exact ⟨eraseBlock (fgBeforeCall r (r.2.key a.signer) j p).F,
        ⟨_, ⟨(Store.cache_invariants _ _ _ _ hreach).1, .refl⟩, rfl⟩, rfl⟩
    have hRf := root_of_extends_right hFf (hFx.trans hxl)
    rw [hqf] at hRf
    have hRBf : Extends q.frame ⟨l.target.root, .pending⟩ ⟨B.root, .pending⟩ := by
      rw [hqf]; exact frame_extends_of_runExtends hinj hreach hsubp hRf hBf hRB
    obtain ⟨xB, iB, hiB, hxiB, hBiB, htB⟩ := hholdB
    exact hdom B (proposal_lineHeight hW hh hB hBlo hBhi) hFB
      ⟨xB, iB, hiB, hxiB, hBiB, B.slot, by omega, htB⟩ (by omega) x hFx
      (hxl.trans hRBf)

/-- **The walk domain up to a written fast lock's PENDING node, in a frame window**
(`confWalkDomainPending_of_counted` with `writtenLock_counted`). -/
theorem confWalkDomainPending_writtenLock {g z : Time} {σ s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon) (hCH : CommitteeHonestHalf r σ)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hzN : z ≤ slotStart r N + 2 * r.1.ΔAC)
    (hseed : ∃ i B, HonestProposal r i B ∧ HeadsTargetProposal r B ∧ s₀ ≤ B.slot ∧
      B.slot ≤ σ) :
    ConfWalkDomainPending r z (WrittenLock r σ z) :=
  confWalkDomainPending_of_counted hh hnet hzH (fun l n hl => by
    obtain ⟨-, c, ic, -, hc, hcs, hlc, -, hch⟩ := writtenLock_counted hh.1.1 hh.1.2 hzH hCH hl
    exact ⟨hl.2.2.1, c, ic, hc, hcs, hlc, hch⟩) hW hg hzN hseed

/-- **The walk domain up to a written lock's PENDING node, fast or slow, in a frame window**
(`confWalkDomainPending_of_counted` with `writtenAny_counted`; the window start bounds `g` below
`ts(σ - 1)`). -/
theorem confWalkDomainPending_writtenAny {g z : Time} {σ s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon) (hCH : CommitteeHonestHalf r σ)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hzN : z ≤ slotStart r N + 2 * r.1.ΔAC)
    (hseed : ∃ i B, HonestProposal r i B ∧ HeadsTargetProposal r B ∧ s₀ ≤ B.slot ∧
      B.slot ≤ σ) :
    ConfWalkDomainPending r z (WrittenAny r σ z) := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨i, B, hB, hcasts, hBs₀, hBσ⟩ := hseed
  have hsσ : s₀ ≤ σ := hBs₀.trans hBσ
  have hσ1 : 1 ≤ σ := by
    by_contra! h0
    have h : s₀ = 0 := by omega
    simp only [h, slotStart, Nat.cast_zero, mul_zero] at hg
    linarith only [hg, le_max_right g 0, hΔ]
  have hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat) := by
    have hs : (σ : Time) = ((σ - 1 : Nat) : Time) + 1 := by
      exact_mod_cast (show σ = (σ - 1) + 1 by omega)
    have h1 : slotStart r s₀ ≤ slotStart r σ :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hsσ) (by linarith only [hΔ])
    change 4 * r.1.ΔAC * (s₀ : Time) ≤ 4 * r.1.ΔAC * (σ : Time) at h1
    change max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (s₀ : Time) at hg
    rw [hs, mul_add, mul_one] at h1
    linarith only [h1, hg, le_max_left g 0]
  exact confWalkDomainPending_of_counted hh hnet hzH (fun l n hl => by
    obtain ⟨-, c, ic, -, hc, hcs, hlc, -, hch⟩ :=
      writtenAny_counted hh.1.1 hh.1.2 hnet hzH hh.2.2 hCH hσ1 hgσ hl
    exact ⟨hl.2.1, c, ic, hc, hcs, hlc, hch⟩) hW hg hzN ⟨i, B, hB, hcasts, hBs₀, hBσ⟩

end Consensus.EpbsGoldilocks

end
