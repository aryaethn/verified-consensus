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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowCarryWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerFloorVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame

/-! # The walk domain and the walk anchor at a written lock's PENDING node, in a frame window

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

/-! ## The walk anchor against a written lock's PENDING node, at earlier events

`ConfAnchorPendingNode` for the written-lock family (`WrittenAny r σ z`, fast and slow locks of
slot at least `σ`), against `⟨l.target.root, PENDING⟩`. The recorded anchor is the finalized
root, or a domain-truncated live target below an unexpired lock of the cast's walk input
(`anchor_cases`, `mem_live`, `unlock_target`), and is then comparable when that lock is. A
walk-input lock lies below a lock of the caster at the event's cut, or below the confirmation of a
read of the same event (`walkInput_of_head_cast_locks_own`). An anchor from a cut lock of slot
below `σ` is the named input `PreFloorCasterLocks`. A cut lock of the family is comparable through
counted ballots: below the lock's own counted ballot when older (the node-level carry), at the
same slot by `writtenAny_sameSlot_nodes`, and when younger both below the younger lock's counted
ballot, which is above the lock's root (the earlier-ballot premise). A read of the cast event is
optimistic (a regular read's clock is off the cast's), of the cast's slot; an honest supporter
other than the caster's own ballot is an earlier ballot above the lock's root. -/

/-- **Named input: a recorded anchor from a caster lock below the floor is comparable with the
lock's PENDING node**, under the hypotheses of `ConfAnchorPendingNode`: at a cast of a later slot,
a recorded walk anchor below (in the run) a lock of the caster at the event's cut of slot below `σ`
and unexpired at the cast's slot is comparable in the cast frame with `⟨l.target.root, PENDING⟩`. -/
def PreFloorCasterLocks (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time)
    (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L.slot < σ →
          a.slot ≤ L.expiry → RunExtends r aq L.target →
          Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
            Extends q.frame ⟨l.target.root, .pending⟩ aq

theorem preFloorCasterLocks_iff {σ : Nat} {z : Time} {Q : Lock → Nat → Prop} :
    PreFloorCasterLocks r σ z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r,
      P.root = l.target.root → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
      l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L.slot < σ →
          a.slot ≤ L.expiry → RunExtends r aq L.target →
          Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
            Extends q.frame ⟨l.target.root, .pending⟩ aq := Iff.rfl

open Classical in
/-- **An earlier honest supporter of an optimistic read in a cast event**: three quarters of the
slot's committee support the confirmed node, fewer than half of its seats are faulty, and the
supporters are in the walk input's pool, which lacks the caster's own ballot; so an honest
supporter was emitted at an earlier event. -/
private theorem cast_optimistic_supporter (hv : (epbsSystem ep V).Valid r) {s : Nat}
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {y : V} {j : Nat} {q' : Tally (Fintype.card V)} {x : Node} {a : HeadVote (Fintype.card V)}
    {A : State (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r y j)
    (hjl : j < r.2.events.length) (hk : q'.kind = .optimistic) (hqs : q'.slot = s)
    (hc : Compat.Confirms (Family.params (Reads.atCut r y j)) q' x)
    (hpool : ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads)
    (hAH : A.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads) (hnotA : ∀ u, (a, u) ∉ A.heads)
    (ha : EmittedAt r a j) (has : a.slot = s) :
    ∃ c jc, jc < j ∧ EmittedAt r c jc ∧ c.slot = s ∧ Extends q'.frame x c.target := by
  set seats := r.2.sel (.c1 s)
  set F := seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon
  set S := (optimisticSupporters q' x).image Ballot.signer
  obtain ⟨hQq, hQs⟩ := optimistic_quorum hk hc
  have hp : ReadPooled r y j q' := readPooled_iff.mpr fun c hc' => by
    obtain ⟨h1, u, hu⟩ := hpool c hc'
    exact ⟨h1, u, hAH hu⟩
  have hSseats : S ⊆ seats := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    have := hp.seated hv b (Finset.mem_union_right _ (hQs b hb).1)
    rw [hqs] at this
    exact this
  have hQ' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hQq
  obtain ⟨k, hkS, hkF⟩ : ∃ k ∈ S, k ∉ F := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (show S ⊆ F from hall)
    omega
  have hkh : r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra h
    exact hkF (Finset.mem_filter.mpr ⟨hSseats hkS, h⟩)
  obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hkS
  obtain ⟨hcsl, u, hu⟩ := hpool c (Finset.mem_union_right _ (hQs c hcS).1)
  have hτ : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    have hv' : r.2.ExecutionValid := hv
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
    exact (hv'.in_horizon _ (List.getElem_mem hjl)).2
  obtain ⟨jc, hjc, he⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hjl) (hAH hu)
    (fun hf => hkh (r.2.point.faultyAt_mono hτ hf))
  have hne : jc ≠ j := by
    rintro rfl
    obtain ⟨qc, hqc, -, -⟩ := emittedAt_iff.mp he
    obtain ⟨qa, hqa, -, -⟩ := emittedAt_iff.mp ha
    have hev : r.2.events[jc]? = some r.2.events[jc] := List.getElem?_eq_getElem hjl
    have hsig : c.signer = a.signer :=
      r.2.key.injective ((talliesAt_node hqc _ hev).symm.trans (talliesAt_node hqa _ hev))
    have hca := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a jc jc he ha hsig
      (hcsl.trans (hqs.trans has.symm))
    exact hnotA u (hca ▸ hu)
  exact ⟨c, jc, by omega, he, hcsl.trans hqs, (mem_optimisticSupporters.mp hcS).2.1⟩

/-- **Named input: a recorded anchor from a caster lock below the floor is comparable with the
lock's target** (`PreFloorCasterLocks` at `l.target` instead of its PENDING node). -/
def PreFloorCasterLocksNode (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time)
    (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L.slot < σ →
          a.slot ≤ L.expiry → RunExtends r aq L.target →
          Extends q.frame aq l.target ∨ Extends q.frame l.target aq

theorem preFloorCasterLocksNode_iff {σ : Nat} {z : Time} {Q : Lock → Nat → Prop} :
    PreFloorCasterLocksNode r σ z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r,
      P.root = l.target.root → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
      l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L.slot < σ →
          a.slot ≤ L.expiry → RunExtends r aq L.target →
          Extends q.frame aq l.target ∨ Extends q.frame l.target aq := Iff.rfl

/-- **Named input: the status anchor, under the joint induction at earlier events**
(`StatusAnchorInput` with the hypotheses of `ConfAnchorPendingNode` at the cast's cut and the
status carry before the cast, `StatusPrior`). -/
def StatusAnchorInputIH (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    ∀ P ∈ HonestBlocks r, P.root = L.target.root →
    (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
    (∀ b j', j' < j → EmittedAt r b j' → L.slot < b.slot → BallotAbove r L.target.root b) →
    (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
      RunExtends r l'.target b.target) →
    StatusPrior r Q z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      ∀ a d, q.walkDomain = some (a, d) → ∃ y, Extends q.frame a y ∧
        (Extends q.frame y L.target ∨ Extends q.frame L.target y)

theorem statusAnchorInputIH_iff {Q : Lock → Nat → Prop} {z : Time} :
    StatusAnchorInputIH r Q z ↔ ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j,
      EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      BallotAbove r L.target.root c → ∀ P ∈ HonestBlocks r, P.root = L.target.root →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → L.slot < b.slot → BallotAbove r L.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        ∀ a d, q.walkDomain = some (a, d) → ∃ y, Extends q.frame a y ∧
          (Extends q.frame y L.target ∨ Extends q.frame L.target y) := Iff.rfl

open Goldilocks in
/-- **The recorded anchor is comparable with a node `b` once its possible sources are**: the
caster's family locks at the event's cut (`hcut`), the earlier honest ballots of the cast's slot
(`hearly`, for a read of the cast event), and a caster lock below the floor that is the anchor's
source (`hpre`). -/
private theorem anchor_comparable_of_sources {g z : Time} {σ : Nat} (hh : HealthyRun r g)
    (hCH : CommitteeHonestHalf r σ) (hzH : z ≤ r.2.horizon) {a : HeadVote (Fintype.card V)}
    {j : Nat} (ha : EmittedAt r a j) (hjz : r.2.cutTime (j + 1) ≤ z) (hσa : σ ≤ a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) {b : Node} (hbroot : ∃ B ∈ q.frame.tree, B.root = b.root)
    (hcut : ∀ L₀ ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, σ ≤ L₀.slot →
      WrittenAny r σ z L₀ j → NodesComparable r b L₀.target)
    (hearly : ∀ c jc, jc < j → EmittedAt r c jc → c.slot = a.slot → RunExtends r b c.target)
    (hpre : ∀ L₀ ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L₀.slot < σ →
      a.slot ≤ L₀.expiry → RunExtends r aq L₀.target →
      Extends q.frame aq b ∨ Extends q.frame b aq) :
    Extends q.frame aq b ∨ Extends q.frame b aq := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  obtain ⟨⟨-, hjl, -⟩, -, hjlo, hjhi⟩ := head_cast_sends hv hq hqa
  obtain ⟨q₀, hq₀, hq₀a, hq₀h⟩ := emittedAt_iff.mp ha
  have hon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j)
    rw [(head_cast_sends hv hq₀ hq₀a).2.1]; exact hq₀h
  have hjz' : evtTime r j ≤ z := hjz
  have hj1 : j + 1 ≤ r.2.events.length := hjl
  obtain ⟨A, hnotA, -, -, hslotA, -, -, hRootq, hWalk, hAH, -, -, -, -, -, -, -, -, -, hOrig, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq hqa hon
  obtain ⟨-, -, -, -, -, -, -, hAnch⟩ := castFrame_facts hv hq hqa
  have hsubj := store_subset_honestBlocks hv hj1 hon
  obtain ⟨R₀, hR₀, -⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer)
    (j + 1))).1 |> fun hr => (⟨_, hsubj (Store.cache_invariants _ _ _ _ hr).1, rfl⟩ :
      ∃ R ∈ HonestBlocks r, R = R)
  have common : ∀ {x d : Node}, RunExtends r x d → RunExtends r b d → NodesComparable r b x :=
    fun hx hb => nodesComparable_of_common hv hnc hb hx
  -- each walk-input lock is comparable with `b`, or comes from a caster lock below the floor
  have key : ∀ L ∈ A.locks, a.slot ≤ L.expiry → NodesComparable r b L.target ∨
      ∃ L₀ ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L₀.slot < σ ∧
        a.slot ≤ L₀.expiry ∧ RunExtends r L.target L₀.target := by
    intro L hL hexp
    rcases hOrig L hL with ⟨l₀, hl₀, hs₀, -, he₀, hloc⟩ | ⟨q', hq', hqs', -, ⟨x, hcx, hlocx⟩, -,
      hpool⟩
    · have hL0 : RunExtends r L.target l₀.target := runExtends_of_local hsubj hR₀ hloc
      by_cases hσ₀ : l₀.slot < σ
      · exact Or.inr ⟨l₀, hl₀, hσ₀, he₀ ▸ hexp, hL0⟩
      refine Or.inl ?_
      have honj : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j) := fun hf =>
        hon (r.2.point.faultyAt_mono (hmono j (j + 1) (Nat.le_succ j) hj1) hf)
      obtain ⟨v₀, k₀, q₀', x₀, hW₀, hko₀, hfw₀⟩ := lock_writer_atCut_fast hv hjl.le honj hl₀
      have hl₀W : WrittenAny r σ z l₀ j := ⟨⟨v₀, k₀, q₀', x₀, hW₀, hko₀, hfw₀⟩, by omega, hjl.le,
        (hmono j (j + 1) (Nat.le_succ j) hj1).trans hjz⟩
      rcases nodesComparable_iff.mp (hcut l₀ hl₀ (by omega) hl₀W) with h | h
      · exact common hL0 h
      · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hL0 h))
    · -- a read of the cast event: optimistic, of the cast's slot
      refine Or.inl ?_
      have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hjl q' hq').1
      have hqt₀ := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hjl q hq).1
      rcases Compat.confirms_iff.mp hcx with ⟨hr, -⟩ | ⟨ho, -⟩
      · exfalso
        obtain ⟨_, _, _, -, A', hA', _⟩ := Family.regular_event hv _ hq' hr
        have hclock : q'.time = 4 * r.1.ΔAC * ((q'.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC :=
          (AC.regTally_iff.mp hA').1
        have ht : q'.time = evtTime r j := hqt
        rcases Nat.lt_or_ge (q'.slot + 1) a.slot with h | h
        · have h' : ((q'.slot + 1 : Nat) : Time) + 1 ≤ a.slot := by exact_mod_cast h
          have h4 := mul_le_mul_of_nonneg_left h' (by linarith only [hΔ] : (0 : Time) ≤ 4 * r.1.ΔAC)
          rw [mul_add, mul_one] at h4
          linarith only [h4, hclock, ht, hjlo, hΔ]
        · have h' : (a.slot : Time) ≤ ((q'.slot + 1 : Nat) : Time) := by exact_mod_cast h
          have h4 := mul_le_mul_of_nonneg_left h' (by linarith only [hΔ] : (0 : Time) ≤ 4 * r.1.ΔAC)
          linarith only [h4, hclock, ht, hjhi, hΔ]
      · have hqs'' := (AC.optTally_iff.mp (Family.optimistic_event hv _ hq' ho)).1
        have hqa' : q'.slot = a.slot := by
          rw [hqs'', hslotA, hqt, hqt₀]
        have hHalf := committeeHonestHalf_iff.mp hCH a.slot hσa (hjlo.trans (hjz'.trans hzH))
        obtain ⟨c', jc, hjc, hc', hc's, hxc⟩ := cast_optimistic_supporter hv hHalf hq' hjl ho
          hqa' hcx hpool hAH hnotA ha rfl
        have hLx : RunExtends r L.target x := runExtends_of_local hsubj hR₀ hlocx
        exact common (runExtends_trans hLx (runExtends_of_tally hv hjl hon hq' hxc))
          (hearly c' jc hjc hc' hc's)
  -- split on the recorded anchor's source
  have haq := walkInput_anchor hWalk hd
  subst haq
  rcases AC.anchor_cases (sp := Family.params (Reads.atCut r (r.2.key a.signer) j))
      (A := AC.unlock _ A q.frame q.time (AC.views _ A q.frame q.time false)
        ((Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time - 1))
      (Φ := q.frame) (t := q.time) with hF | ⟨l', hl', hl'e⟩
  · rw [hF]; exact Or.inl (hAnch b hbroot)
  rw [← hl'e] at hpre ⊢
  obtain ⟨l₀', h₀', -, -, -, -, -, -, hx₀⟩ := AC.mem_live hl'
  obtain ⟨l₁, h₁, hl₁⟩ := AC.unlock_target h₀'
  rcases hl₁ with hFp | h01
  · rw [hFp] at hx₀; exact Or.inl (hx₀.trans (hAnch b hbroot))
  obtain ⟨L, hL, hexp, hLroot, -, -, -, -, h1L⟩ := AC.mem_live h₁
  have haL : Extends q.frame l'.target L.target := hx₀.trans (h01.trans h1L)
  rcases key L hL (hslotA ▸ hexp) with hc | ⟨L₀, hL₀, hσ₀, hexp₀, hLL₀⟩
  · have hcf : Extends q.frame b L.target ∨ Extends q.frame L.target b := by
      rcases nodesComparable_iff.mp hc with h | h
      · exact Or.inl (runExtends_in_cast hv hnc hq hqa hj1 hon h hbroot hLroot)
      · exact Or.inr (runExtends_in_cast hv hnc hq hqa hj1 hon h hLroot hbroot)
    exact (comparable_of_extends hRootq hcf haL).symm
  · exact hpre L₀ hL₀ hσ₀ hexp₀ (runExtends_trans (runExtends_of_tally hv hjl hon hq haL) hLL₀)

/-- The facts on the lock and the cast shared by the two anchor theorems: the lock's counted
ballot, emitted before the cast, and the slot bound. -/
private theorem lock_counted_before {g z : Time} {σ : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) (hCH : CommitteeHonestHalf r σ)
    (hσ1 : 1 ≤ σ) (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat)) {l : Lock} {n : Nat}
    (hl : WrittenAny r σ z l n) {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : l.slot < a.slot) :
    (∃ c ic, ic < j ∧ EmittedAt r c ic ∧ c.slot = l.slot ∧ RunExtends r l.target c.target) ∧
      4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z := by
  have hv := hh.1.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  obtain ⟨q₀, hq₀, hq₀a, -⟩ := emittedAt_iff.mp ha
  obtain ⟨-, -, hjlo, -⟩ := head_cast_sends hv hq₀ hq₀a
  have hsl : (l.slot : Time) + 1 ≤ a.slot := by exact_mod_cast hlt
  have hsl4 := mul_le_mul_of_nonneg_left hsl (by linarith only [hΔ] : (0 : Time) ≤ 4 * r.1.ΔAC)
  rw [mul_add, mul_one] at hsl4
  have hjz' : evtTime r j ≤ z := hjz
  obtain ⟨-, c, ic, -, hc, hcs, hlc, -, -⟩ :=
    writtenAny_counted hv hh.1.2 hnet hzH hh.2.2 hCH hσ1 hgσ hl
  refine ⟨⟨c, ic, ?_, hc, hcs, hlc⟩, by linarith only [hjlo, hjz', hsl4, hΔ]⟩
  by_contra! h
  have h1 := hmono (j + 1) (ic + 1) (by omega) (emittedAt_lt_length hv hc)
  have h2 := (emittedAt_time hv hc).2
  rw [hcs] at h2
  change evtTime r j ≤ r.2.cutTime (ic + 1) at h1
  linarith only [h1, h2, hjlo, hsl4, hΔ]

open Goldilocks in
/-- **The walk anchor against a written lock's PENDING node, at earlier events**
(`ConfAnchorPendingNode r z (WrittenAny r σ z)`), in a healthy run with network service and
committees honest at half from slot `σ ≥ 1`, stabilised by `ts(σ - 1)`, given the caster's locks
below the floor (`PreFloorCasterLocks`). -/
theorem confAnchorPendingNode_writtenAny {g z : Time} {σ : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) (hCH : CommitteeHonestHalf r σ)
    (hσ1 : 1 ≤ σ) (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat))
    (hpre : PreFloorCasterLocks r σ z (WrittenAny r σ z)) :
    ConfAnchorPendingNode r z (WrittenAny r σ z) := by
  rw [confAnchorPendingNode_iff]
  intro l n hl P hP hPr a j ha hjz hlt hroots hprior hnode q hq hqa aq dq hd hFR
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hgσ' : g ≤ 4 * r.1.ΔAC * σ := hgσ.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le σ 1) (by linarith only [hΔ]))
  obtain ⟨-, -, -, -, -, -, hFmem, -⟩ := castFrame_facts hv hq hqa
  obtain ⟨⟨c, ic, hicj, hc, hcs, hlc⟩, hsz⟩ :=
    lock_counted_before hh hnet hzH hCH hσ1 hgσ hl ha hjz hlt
  have hσl : σ ≤ l.slot := hl.2.1
  have hRT : RunExtends r ⟨l.target.root, .pending⟩ l.target := by
    by_cases hst : l.target.status = .pending
    · have h : (⟨l.target.root, .pending⟩ : Node) = l.target := by rw [← hst]
      rw [h]; exact runExtends_iff.mpr ⟨P, hP, .refl⟩
    · exact runExtends_iff.mpr ⟨P, hP, .single ⟨P, hP, hPr, Or.inl ⟨rfl, hPr.symm, hst⟩⟩⟩
  have above : ∀ b jb, jb < j → EmittedAt r b jb → l.slot < b.slot →
      RunExtends r ⟨l.target.root, .pending⟩ b.target := by
    intro b jb hjb hb hbs
    obtain ⟨R, hR, hRr, T, hT, hTr, hRT'⟩ := ballotAbove_iff.mp (hprior b jb hjb hb hbs)
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT' b.target.status
    rw [hTr, hRr] at h
    exact h
  have common : ∀ {x d : Node}, RunExtends r x d → RunExtends r ⟨l.target.root, .pending⟩ d →
      NodesComparable r ⟨l.target.root, .pending⟩ x :=
    fun hx hb => nodesComparable_of_common hv hnc hb hx
  refine anchor_comparable_of_sources hh hCH hzH ha hjz (by omega) hq hqa hd
    (root_of_extends_right ⟨q.frame.F, hFmem, rfl⟩ hFR) (fun l₀ hl₀ hσ₀ hl₀W => ?_)
    (fun c' jc hjc hc' hc's => above c' jc hjc hc' (by omega))
    (hpre l n hl P hP hPr a j ha hjz hlt hroots hprior hnode q hq hqa hFR aq dq hd)
  rcases lt_trichotomy l₀.slot l.slot with hlt₀ | heq₀ | hgt₀
  · exact common (hnode l₀ j le_rfl hl₀W c ic hicj hc (by omega)) (runExtends_trans hRT hlc)
  · rcases nodesComparable_iff.mp
        (writtenAny_sameSlot_nodes hv hnc hnet hzH hCH hgσ' l n l₀ j hl hl₀W heq₀.symm hsz)
      with h | h
    · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hRT h))
    · exact common h hRT
  · obtain ⟨-, c₀, ic₀, hic₀, hc₀, hc₀s, hlc₀, -, -⟩ :=
      writtenAny_counted hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hl₀W
    exact common hlc₀ (above c₀ ic₀ hic₀ hc₀ (by omega))

open Goldilocks in
/-- **The status anchor for the written locks, under the joint induction**
(`StatusAnchorInputIH r (WrittenAny r σ z) z`), under the premises of
`confAnchorPendingNode_writtenAny`, with the caster's locks below the floor at the target
(`PreFloorCasterLocksNode`). The recorded anchor is comparable with the lock's target: the status
carry before the cast (`StatusPrior`) puts the target below every earlier honest ballot of a later
slot above its root. -/
theorem statusAnchorInput_writtenAny {g z : Time} {σ : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) (hCH : CommitteeHonestHalf r σ)
    (hσ1 : 1 ≤ σ) (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat))
    (hpre : PreFloorCasterLocksNode r σ z (WrittenAny r σ z)) :
    StatusAnchorInputIH r (WrittenAny r σ z) z := by
  rw [statusAnchorInputIH_iff]
  intro l n hl hst a j ha hjz hlt _ P hP hPr hroots hprior hnode hSP q hq hqa hTroot aq dq hd
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hgσ' : g ≤ 4 * r.1.ΔAC * σ := hgσ.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le σ 1) (by linarith only [hΔ]))
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  obtain ⟨-, -, -, -, -, -, -, hAnch⟩ := castFrame_facts hv hq hqa
  have hFR : Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ :=
    hAnch _ hTroot
  obtain ⟨⟨c, ic, hicj, hc, hcs, hlc⟩, hsz⟩ :=
    lock_counted_before hh hnet hzH hCH hσ1 hgσ hl ha hjz hlt
  have hσl : σ ≤ l.slot := hl.2.1
  have hjl := emittedAt_lt_length hv ha
  -- an earlier ballot of a later slot above the root is above the target
  have above : ∀ b jb, jb < j → EmittedAt r b jb → l.slot < b.slot →
      RunExtends r l.target b.target := fun b jb hjb hb hbs =>
    statusPrior_iff.mp hSP l n hl hst b jb hjb hb
      ((hmono (jb + 1) (j + 1) (by omega) hjl).trans hjz) hbs (hprior b jb hjb hb hbs)
  have common : ∀ {x d : Node}, RunExtends r x d → RunExtends r l.target d →
      NodesComparable r l.target x :=
    fun hx hb => nodesComparable_of_common hv hnc hb hx
  have hcmp : Extends q.frame aq l.target ∨ Extends q.frame l.target aq := by
    refine anchor_comparable_of_sources hh hCH hzH ha hjz (by omega) hq hqa hd hTroot
      (fun l₀ hl₀ hσ₀ hl₀W => ?_) (fun c' jc hjc hc' hc's => above c' jc hjc hc' (by omega))
      (hpre l n hl P hP hPr a j ha hjz hlt hroots hprior hnode q hq hqa hFR aq dq hd)
    rcases lt_trichotomy l₀.slot l.slot with hlt₀ | heq₀ | hgt₀
    · exact common (hnode l₀ j le_rfl hl₀W c ic hicj hc (by omega)) hlc
    · exact writtenAny_sameSlot_nodes hv hnc hnet hzH hCH hgσ' l n l₀ j hl hl₀W heq₀.symm hsz
    · obtain ⟨-, c₀, ic₀, hic₀, hc₀, hc₀s, hlc₀, -, -⟩ :=
        writtenAny_counted hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hl₀W
      exact common hlc₀ (above c₀ ic₀ hic₀ hc₀ (by omega))
  rcases hcmp with h | h
  · exact ⟨l.target, h, Or.inl .refl⟩
  · exact ⟨aq, .refl, Or.inr h⟩

/-! ## A window slow lock's target in the proposer's read frame

At an honest proposal `C` of the warm window (`B.slot + k ≤ C.slot ≤ N`), a slow lock held at an
honest cut before `ts(C)`, of slot in `[C.slot − k, C.slot − 2]`, is a written lock of floor
`B.slot` (`slowLock_regular_writer`). Its counted ballot `c` is of slot at least the seed's, so the
proposer's finalized block `F` is below `c`'s target (`callFloor_below_votes_of_seed`), and the
lock's target and `⟨F, PENDING⟩` are comparable. Above `⟨F, PENDING⟩`, the target's block is
below `c`'s target block, which reached the proposer before `ts(c.slot) + 2Δ`
(`cast_target_relayed_early`); so it is in the proposer's store above `F`, in its read frame, of
slot at most `c.slot`. Below `⟨F, PENDING⟩`, the target is below the proposal, whose floor is `F`
(`proposal_floor_of_window`). -/

open Goldilocks in
/-- **A window slow lock's target in the proposer's read frame, or below the proposal**
(`SlowTargetInProposerFrame` with the case of a target below the proposer's finalized block). -/
theorem slowTargetInProposerFrame_of_window {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : HonestProposal r i C) (hCN : C.slot ≤ N)
    (hBC : B.slot + ep.k ≤ C.slot) :
    ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        let L := proposalRead ep r i (r.2.key C.proposer) (slotStart r C.slot)
        (∃ D ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, D.root = l.target.root ∧
          D.slot < C.slot ∧ (l.target.status ≠ .pending → D.slot + 1 < C.slot)) ∨
        RunExtends r l.target ⟨C.root, .pending⟩ := by
  intro v n hn hvn hnt l hl hslow hkl hl2
  dsimp only
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  set z := slotStart r N + 2 * r.1.ΔAC with hzdef
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hsucc (u : Nat) : slotStart r (u + 1) = slotStart r u + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hcoh := honestBlocks_coherent hh.1
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hσ1 : 1 ≤ B.slot := by
    by_contra h0
    have h1 := hmono hBs₀
    rw [show B.slot = 0 by omega] at h1
    simp only [slotStart, Nat.cast_zero, mul_zero] at h1
    have := le_max_right g 0
    have hg' : max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * s₀ := hg
    linarith
  have hgσ : g ≤ 4 * r.1.ΔAC * (B.slot - 1 : Nat) := by
    have h1 := hmono hBs₀
    have h2 := hsucc (B.slot - 1)
    rw [show B.slot - 1 + 1 = B.slot by omega] at h2
    have := le_max_left g 0
    change g ≤ slotStart r (B.slot - 1)
    linarith
  have hgσ' : g ≤ 4 * r.1.ΔAC * B.slot :=
    hgσ.trans (hmono (show B.slot - 1 ≤ B.slot by omega))
  have : Nonempty V := ⟨r.2.key C.proposer⟩
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgσ'
  have hzH : z ≤ r.2.horizon := hb
  have hCz : slotStart r C.slot ≤ z := by
    have := hmono hCN; linarith only [this, hΔ]
  have hkp : (Family.params (Reads.atCut r v n)).k = ep.k := rfl
  rw [hkp] at hkl
  have hσl : B.slot ≤ l.slot := by omega
  -- the lock is a written lock of floor `B.slot`, with a counted ballot `c` of its slot
  obtain ⟨w, j, q, x, hW', hkind, -⟩ := slowLock_regular_writer hv hn hvn hl hslow
  have hWA : WrittenAny r B.slot z l n :=
    ⟨⟨w, j, q, x, hW', fun h => absurd (hkind.symm.trans h) (by decide),
      fastWriter_iff.mpr fun _ hf => absurd hf (by simp [hslow])⟩, hσl, hn, hnt.le.trans hCz⟩
  obtain ⟨-, c, ic, -, hc, hcs, hlc, -, -⟩ :=
    writtenAny_counted hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hWA
  -- the proposer's call and store
  set y := r.2.key C.proposer with hydef
  have hCpos : 0 < C.slot := by omega
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hC.1 hCpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have h0 : 0 < (eventLog r y i).length := lt_of_le_of_lt (Nat.zero_le _) hpp
  have hil : i < r.2.events.length := (isCall_of_log_index hpp).1
  have hit : evtTime r i = slotStart r C.slot := Proposed.evtTime_eq_slotStart hC.1
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    hC.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hmono' := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hyc : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hyi (r.2.point.faultyAt_mono
    (hmono' i (i + 1) (Nat.le_succ i) hil) hf)
  have hilo : slotStart r s₀ ≤ evtTime r i := by rw [hit]; exact hmono (by omega)
  have hihi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by rw [hit]; linarith only [hCz]
  set S := (Reads.atCut r y i).node.fg with hSdef
  have hreachS := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hsubS : S.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hil.le hyc
  have hFH : S.F ∈ HonestBlocks r := hsubS (Store.cache_invariants _ _ _ _ hreachS).1
  have callFloor := callFloor_below_votes_of_seed hh hnet hb hW hg le_rfl hB hBs₀ (by omega)
    hcasts h0 hyi hilo hihi
  -- `⟨F, PENDING⟩` is below `c`'s target
  obtain ⟨qc, hqc, hqca, hqch⟩ := emittedAt_iff.mp hc
  have hicl := emittedAt_lt_length hv hc
  have hxc : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (ic + 1)) := by
    change r.2.point.HonestAt _ (evtTime r ic)
    rw [(head_cast_sends hv hqc hqca).2.1]; exact hqch
  have hsubc := store_subset_honestBlocks hv (show ic + 1 ≤ r.2.events.length by omega) hxc
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hqc hqca
  have hFT := callFloor c ic hc (by omega) (by omega) T (hsubc hT) hTr
  have hFc : RunExtends r ⟨S.F.root, .pending⟩ c.target := by
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hFH hFT c.target.status
    rw [hTr] at h
    exact h
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hFc hlc) with hFl | hlF
  · -- the target is above `⟨F, PENDING⟩`: its block is in the proposer's store, above `F`
    left
    obtain ⟨D, hD, hDr, hFD⟩ := honestAnc_of_runExtends hv hnc hFH rfl hFl
    have hgl : g ≤ 4 * r.1.ΔAC * l.slot := hgσ'.trans (hmono hσl)
    have hrs : ∀ j' ≤ i, RestartAt r y j' → evtTime r j' ≤ 4 * r.1.ΔAC * l.slot := by
      intro j' _ hj'
      obtain ⟨t, ht'⟩ := Family.restart_event hv hj'
      rw [Family.evtTime_of ht']
      have h1 := restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? ht')
      have h2 := hmono hσl
      have h3 := hmono hBs₀
      change t ≤ slotStart r l.slot
      linarith only [h1, h2, h3, hg, hΔ]
    have hkt : 4 * r.1.ΔAC * l.slot + 2 * r.1.ΔAC ≤ evtTime r i := by
      have := hmono (show l.slot + 1 ≤ C.slot by omega)
      rw [hsucc] at this
      rw [hit]; change slotStart r l.slot + 2 * r.1.ΔAC ≤ _; linarith only [this, hΔ]
    obtain ⟨D₁, hD₁c, hD₁r, hD₁S, -, -⟩ := cast_target_relayed_early hv hnet hqc hqca hqch hcs hgl
      hyi (isCall_of_log_index hpp) hihi hkt hrs
      (fun D' hD' hD'r => callFloor c ic hc (by omega) (by omega) D' (hsubc hD') hD'r)
    obtain ⟨Y, hYH, hYr, hDY⟩ := honestAnc_of_runExtends hv hnc hD hDr hlc
    obtain rfl : Y = D₁ := hinj hYH (hsubc hD₁c) (hYr.trans hD₁r.symm)
    have hDYS := store_anc_of_honest_anc hcoh hsubS hDY hD₁S
    have hDS : D ∈ S.tree := anc_mem_left hDYS hD₁S
    have hFDS : S.Anc S.F D := store_anc_of_honest_anc hcoh hsubS hFD hDS
    have hDs : D.slot ≤ Y.slot := ProtocolBlocks.slot_le_of_anc hreachS hDYS
    have hYs := (honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) c ic hc Y hYH hYr).1
    have hfg : (proposalRead ep r i y (slotStart r C.slot)).node.fg = S := by
      have h := proposalRead_fg_eq_atCut r y i (C.slot - 1)
      rw [show C.slot - 1 + 1 = C.slot by omega] at h
      exact h
    have hΦ : Goldilocks.Node.frame (proposalRead ep r i y (slotStart r C.slot)).node =
        S.toFrame := by
      change (proposalRead ep r i y (slotStart r C.slot)).node.fg.toFrame = S.toFrame
      rw [hfg]
    rw [hΦ]
    exact ⟨eraseBlock D, ⟨D, ⟨hDS, hFDS⟩, rfl⟩, hDr, by change D.slot < C.slot; omega,
      fun _ => by change D.slot + 1 < C.slot; omega⟩
  · -- the target is below `⟨F, PENDING⟩`, which is below the proposal
    right
    have hFC := proposal_floor_of_window hW hh hC (hit ▸ hilo) (hit ▸ hihi) h0 hyi hilo hihi
    have h00 : fgBeforeCall r y i 0 = S := by simp [fgBeforeCall, hSdef]
    rw [h00] at hFC
    exact runExtends_trans hlF (runExtends_pending_of_anc (honestChildBinds hv hnc) hFH hFC
      .pending)

end Consensus.EpbsGoldilocks

end
