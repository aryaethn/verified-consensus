module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Proposal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.OptimisticParent
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedRows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.RowService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HealedC4
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalWindowDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.DeepQuarantine
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.ProposalMembers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.WindowParents
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeBase
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Crossings and anchor height steps of the route-A window, under growing faults

The trace lemmas of the route-A window crossings and anchor height steps on the canonical growing
trace, which the seed height and the anchor steps read. Each node is honest at its own cut; a
reader of a held state is honest at an observation time after the state's cuts:

* `proposal_parent_held_at`: an honest proposal's parent is held by its proposer at the cut;
* `anchor_height_step_or_crossed_at`, `anchorStep_of_or_crossed_at`: the anchor height step,
  from a quorum of target attestations signed by signers honest at their signing;
* `report_slot_le_time_at`: a report above `P` is not before the slot of `P`;
* `crossed_parents_above_upTo_at`: the parent of a later honest proposal is above a report, and
  above its height at every holder (C3 of the healed window, from the clean-source lemmas). -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
variable {hold : Time}

/-- **The parent of a proposal is held**: the parent of a block proposed at a cut of a node
honest at it is in the node's tree at the cut (the static `proposal_parent_held` on the prefix
through the cut). -/
theorem proposal_parent_held_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {p : Fin sp.n} {kX : Nat} (hp : p ∈ H (tr.time kX))
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : tr.ProposesAt p kX X) :
    ∃ Pr : AC.Blk sp.n (List (FG.Att sp.n)), X.parent = some Pr.root ∧
      Pr ∈ (tr.state p kX).fg.tree := by
  have hX' : (tr.upTo (tr.time kX)).ProposesAt p kX X :=
    ⟨(RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, hX.1⟩, hX.2.1, hX.2.2⟩
  obtain ⟨Pr, hpar, hPr⟩ := Healing.proposal_parent_held (hrun.upTo (hrun.time_nonneg kX))
    (hnc.upTo _) hp hX'
  rw [RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at hPr
  exact ⟨Pr, hpar, hPr⟩

/-- **The anchor height step, attestations only at the old height**, under growing faults. An
honest anchor `X` (proposal cut `kX`, parent `Pr`) with `A ⪯ Pr` in the proposer's store: when
`σ[Pr]` is still at the height of `A`, a quorum of target attestations for its entry signed by `v`,
each by a signer still honest at `v + hold` (the release hold of the HS premises), gives
`σ[A].h + 1 ≤ σ[X].h` on the post-store. -/
theorem anchor_height_step_or_crossed_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g ΔF v b hold : Time}
    (hs : Healing.Growing.HSSharedUpTo tr H dg g ΔF b hold) (hhold : 0 ≤ hold) (hv : gbar g ≤ v)
    {p : Fin sp.n} {kX : Nat} (hp : p ∈ H (tr.time kX))
    {A X Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : tr.ProposesAt p kX X) (hvx : v + ΔF ≤ tr.time kX) (hkb : tr.time kX ≤ b)
    (hpar : X.parent = some Pr.root) (hPr : Pr ∈ (tr.state p kX).fg.tree)
    (hAPr : (tr.state p kX).fg.Anc A Pr)
    (hrows : ((tr.state p kX).fg.σ Pr.root).h = ((tr.state p kX).fg.σ A.root).h →
      ∃ S : Finset (Fin sp.n), sp.toParams.fg.q ≤ S.card ∧
      ∀ y ∈ S, ∃ k att, y ∈ H (v + hold) ∧ tr.SignAt y k att ∧ tr.time k ≤ v ∧
        att.h = ((tr.state p kX).fg.σ Pr.root).h ∧
        att.T = ((tr.state p kX).fg.σ Pr.root).Th ∧ att.timeout = false ∧
        (((tr.state p kX).fg.σ Pr.root).previousHeightJustified →
          (((tr.state p kX).fg.σ Pr.root).hj, ((tr.state p kX).fg.σ Pr.root).J) ∈
            ((tr.state p kX).fg.σ Pr.root).pending →
          att.fin = some (((tr.state p kX).fg.σ Pr.root).hj,
            ((tr.state p kX).fg.σ Pr.root).J))) :
    ((tr.state p kX).fg.σ A.root).h + 1 ≤ ((tr.post kX).fg.σ X.root).h := by
  have hnc := hs.noColl
  have h0 := hrun.time_nonneg kX
  have hle0 : ∀ q < kX, tr.time q ≤ tr.time kX := fun _ hq => hrun.time_mono hq.le
  have hle1 : ∀ q < kX + 1, tr.time q ≤ tr.time kX := fun _ hq => hrun.time_mono (by omega)
  have hr1 := Healing.Growing.fg_reachable_at hrun h0 hle1 hp
  have hle := Healing.h_le_of_store_anc (Healing.Growing.fg_reachable_at hrun h0 hle0 hp) hAPr
  obtain ⟨-, hXm, he⟩ := accept_of_proposesAt_at hrun hnc hp hX
  by_cases heq : ((tr.state p kX).fg.σ Pr.root).h = ((tr.state p kX).fg.σ A.root).h
  · obtain ⟨S, hS, hsig⟩ := hrows heq
    have hj := (Healing.Growing.justify_of_signed_rows'_upTo_at hrun hs hhold hv hp hX hvx hkb
      hpar S hS hsig).1
    have hlt := Healing.Store.hj_lt_h hr1 hXm
    rw [← he] at hlt
    omega
  · have hXH : X ∈ tr.HonestBlocksAt H := ⟨p, kX + 1, tr.time kX, h0, hle1, hp, hXm⟩
    have hPrX : Anc (tr.HonestBlocksAt H) Pr X :=
      .single ⟨⟨p, kX, tr.time kX, h0, hle0, hp, hPr⟩, hXH, hpar⟩
    have hPrm := Healing.Growing.mem_of_honest_anc_at hrun hnc h0 hle1 hp hPrX hXm
    have hle' := Healing.h_le_of_store_anc hr1 (.single ⟨hPrm, hXm, hpar⟩)
    rw [← Healing.Growing.σ_eq_honest_at hrun hnc h0 hle0 hp h0 hle1 hp hPr hPrm] at hle'
    rw [he]
    omega

/-- **An anchor step from `anchor_height_step_or_crossed_at`.** With its premises,
`AnchorStepAt tr H A X`, observed at the proposer of `X` at the proposal cut and just after it. -/
theorem anchorStep_of_or_crossed_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g ΔF v b hold : Time}
    (hs : Healing.Growing.HSSharedUpTo tr H dg g ΔF b hold) (hhold : 0 ≤ hold) (hv : gbar g ≤ v)
    {p : Fin sp.n} {kX : Nat} (hp : p ∈ H (tr.time kX))
    {A X Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : tr.ProposesAt p kX X) (hvx : v + ΔF ≤ tr.time kX) (hkb : tr.time kX ≤ b)
    (hpar : X.parent = some Pr.root) (hPr : Pr ∈ (tr.state p kX).fg.tree)
    (hAPr : (tr.state p kX).fg.Anc A Pr)
    (hrows : ((tr.state p kX).fg.σ Pr.root).h = ((tr.state p kX).fg.σ A.root).h →
      ∃ S : Finset (Fin sp.n), sp.toParams.fg.q ≤ S.card ∧
      ∀ y ∈ S, ∃ k att, y ∈ H (v + hold) ∧ tr.SignAt y k att ∧ tr.time k ≤ v ∧
        att.h = ((tr.state p kX).fg.σ Pr.root).h ∧
        att.T = ((tr.state p kX).fg.σ Pr.root).Th ∧ att.timeout = false ∧
        (((tr.state p kX).fg.σ Pr.root).previousHeightJustified →
          (((tr.state p kX).fg.σ Pr.root).hj, ((tr.state p kX).fg.σ Pr.root).J) ∈
            ((tr.state p kX).fg.σ Pr.root).pending →
          att.fin = some (((tr.state p kX).fg.σ Pr.root).hj,
            ((tr.state p kX).fg.σ Pr.root).J))) :
    AnchorStepAt tr H A X := by
  have hst := anchor_height_step_or_crossed_at hrun hs hhold hv hp hX hvx hkb hpar hPr hAPr
    hrows
  obtain ⟨ha, hXm, he⟩ := accept_of_proposesAt_at hrun hs.noColl hp hX
  obtain ⟨-, -, -, ht⟩ := accept_next_at hrun hp ha
  have h0 := hrun.time_nonneg kX
  have hle0 : ∀ q < kX, tr.time q ≤ tr.time kX := fun _ hq => hrun.time_mono hq.le
  have hA := Healing.Growing.mem_of_honest_anc_at hrun hs.noColl h0 hle0 hp
    (Healing.Growing.honest_anc_of_store_anc_at h0 hle0 hp hAPr) hPr
  rw [he] at hst
  exact anchorStepAt_iff.mpr ⟨p, kX, kX + 1, hp, ht ▸ hp, hA, hXm, hst⟩

/-- **A report above `P` is not before the slot of `P`**, for a reporter honest at its report. -/
theorem report_slot_le_time_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {z : Fin sp.n} {r : Nat} (hz : z ∈ H (tr.time r))
    {ell : ACLabel (goldilocksNode sp)} {P C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hto : AC.ToFGAt tr.projAC z r ell C) (hPC : Anc (tr.HonestBlocksAt H) P C) :
    sp.ts (P.slot : Int) ≤ tr.time r := by
  have hd := hrun.time_nonneg r
  have hr := (Compose.goldilocks_ac_projection_from (hrun.upTo hd) (hnc.upTo _)).localRun
  have hto' := (Healing.Growing.toFGAt_upTo_iff hrun.time_mono le_rfl).mpr hto
  have hCs : C.slot ≤ sp.slot (tr.time r) :=
    AC.frame_slot_leU sp hr.toU hz hto'.1 C
      (toFG_live_fast_lock (AC.frameIn_of_callAt hr hz hto'.1).1 hto).1
  have hPs := Healing.slot_le_of_anc (Compose.Growing.honest_blocks_coherent hrun hnc) hPC
  exact (AC.ts_le_iff_le_slot sp hd _).2 (by omega)

/-- **Parents above a crossing report, through the horizon**, under growing faults. A report
`C` of a node honest at its report, after the drain, at height above `h`, and an honest proposal
`P` of a slot `s` with `t_r + Δ ≤ t_s ≤ b`: the parent `Pr` of `P` is an honest block above `C`,
of height above `h` at every holder honest at an observation time after the holder's cuts. -/
theorem crossed_parents_above_upTo_at {g ΔF a b : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {z : Fin sp.n} {r : Nat} (hz : z ∈ H (tr.time r)) {ell : ACLabel (goldilocksNode sp)}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hto : AC.ToFGAt tr.projAC z r ell C)
    (hR : Healing.drainTime sp a ≤ tr.time r) {h : Nat}
    (hlt : h < ((tr.state z r).fg.σ C.root).h)
    {s : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : Healing.Growing.HonestProposalRun tr H proposer s P) (hs : tr.time r + sp.Δ ≤ sp.ts s)
    (hsb : sp.ts s ≤ b) :
    ∃ Pr ∈ tr.HonestBlocksAt H, P.parent = some Pr.root ∧ Anc (tr.HonestBlocksAt H) C Pr ∧
      ∀ y k t, 0 ≤ t → (∀ q < k, tr.time q ≤ t) → y ∈ H t → Pr ∈ (tr.state y k).fg.tree →
        h < ((tr.state y k).fg.σ Pr.root).h := by
  have hrun := hp.run
  have hnc := hp.noColl
  have hΔ := sp.toParams.hΔ
  have hk0 := hrun.time_nonneg r
  have hleR : ∀ q < r, tr.time q ≤ tr.time r := fun _ hq => hrun.time_mono hq.le
  have hCz : C ∈ (tr.state z r).fg.tree := Healing.Growing.toFG_mem_tree_at hrun hz hto
  -- C3 at the report, on the prefix through it
  suffices hC3 : ∃ Pr ∈ tr.HonestBlocksAt H, P.parent = some Pr.root ∧
      Anc (tr.HonestBlocksAt H) C Pr by
    obtain ⟨Pr, hPr, hpar, hCPr⟩ := hC3
    refine ⟨Pr, hPr, hpar, hCPr, fun y k t ht hle hy hPrk => ?_⟩
    have hCk := Healing.Growing.mem_of_honest_anc_at hrun hnc ht hle hy hCPr hPrk
    have hle' := Healing.h_le_of_store_anc (Healing.Growing.fg_reachable_at hrun ht hle hy)
      (Healing.Growing.store_anc_of_honest_anc_at hrun hnc ht hle hy hCPr hPrk)
    rw [Healing.Growing.σ_eq_honest_at hrun hnc hk0 hleR hz ht hle hy hCz hCk] at hlt
    omega
  obtain ⟨_, hlock | ⟨_, D, _, hdeep⟩⟩ := AC.toFG_source_below_lock_or_finalized
    (Compose.Growing.frameIn_at hrun hnc hz hto.1).1 hto.2.2
  swap
  · have hCF : Anc (tr.HonestBlocksAt H) C ell.frame.F := hdeep.2.1.mono
      (Compose.Growing.frameIn_at hrun hnc hz hto.1).2
    have hFe : ell.frame.F = (tr.state z r).fg.F := by
      rw [Compose.Growing.frame_of_projAC_at hrun hz hto.1, Node.frame_eq, Store.toFrame_F]
    rw [hFe] at hCF
    obtain ⟨hpH, i, ell₂, dd, pay, hci, hcall, hdd, hti, hpar, _⟩ := hP
    change tr.time i = sp.ts s at hti
    have hpi : proposer s ∈ H (tr.time i) := hrun.antitone (by
      rw [hti]; exact le_add_of_nonneg_right hΔ.le) hpH
    have ha0 : 0 ≤ a := by
      linarith [Healing.lt_cutZ sp g, AC.gbar_nonneg g, hp.cutZ_lt_reset_at]
    have haR : a ≤ Healing.drainTime sp a := by
      have ha' : a < sp.ts ((sp.slot a : Int) + 1) := not_le.1 fun h => by
        have := (AC.ts_le_iff_le_slot sp ha0 _).1 h
        omega
      apply ha'.le.trans
      rw [Healing.drainTime_eq]
      exact (AC.ts_le_iff sp).2 (by push_cast; omega)
    have hFQ := hp.finalized_below_later_proposal_head_at hz (haR.trans hR) hpi
      (by linarith) hci hcall hdd hti (hti ▸ hsb) (by linarith)
    obtain ⟨hPhiP, hPhiPU⟩ := Compose.Growing.frameIn_at hrun hnc hpi hci
    obtain ⟨hst', hsQ⟩ := Compose.acProposal_start_anc_head hPhiP hdd
    have hQt : dd.head ∈ ell₂.frame.tree := by
      rcases eq_or_ne dd.start dd.head with he | he
      · exact he ▸ hst'
      · exact (Anc.mem hsQ he).2
    exact ⟨dd.head, hPhiPU hQt, hpar, hCF.trans hFQ⟩
  obtain ⟨A, ⟨hAt, l, hl, hlA⟩, hCA⟩ := hlock
  obtain ⟨l₀, hl₀, B, hB, hBr, hlive', rfl⟩ := hl
  have hU' := RunTrace.honestBlocks_upTo_subset hrun.time_mono (H := H) hk0
  have hr := (Compose.goldilocks_ac_projection_from (hrun.upTo hk0) (hnc.upTo _)).localRun
  have hst : (tr.upTo (tr.time r)).projAC.state z r = tr.projAC.state z r := by
    rw [RunTrace.upTo_projAC]
    exact Trace.upTo_state tr.projAC z hleR
  have hck : (tr.upTo (tr.time r)).projAC.CallAt z r ell := by
    rw [RunTrace.upTo_projAC]
    exact (Trace.upTo_callAt_of_le _ le_rfl).mpr hto.1
  have hl₀' : l₀ ∈ ((tr.upTo (tr.time r)).projAC.state z r).locks := by rw [hst]; exact hl₀
  have hwf := AC.locksWF_stateU (hr := hr.toU) hrun.vstart hz r
  rw [hst] at hwf
  have hlive : sp.slot (tr.time r) ≤ l₀.slot + sp.k := le_trans hlive' (hwf.cap hl₀)
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hr hz hck
  have hvB := AC.viableAncestor_anc hPhi hB
  obtain rfl : A = ell.frame.viableAncestor B :=
    hr.coherent.1 (hPhiU hAt) (hPhiU hvB.1) hlA.symm
  have hCB : Anc (tr.HonestBlocksAt H) C (ell.frame.viableAncestor B) :=
    Anc.mono hU' (hCA.mono hPhiU)
  -- the lock's write by the reporter, at an earlier cut
  obtain ⟨r', hrk, D, hsrc, hXD⟩ : ∃ r' < r, ∃ D,
      ((∃ CV, AC.FastLockAt tr.projAC z r' l₀.slot D CV) ∨
        AC.SlowLockAt tr.projAC z r' l₀.slot D) ∧
      Anc (tr.HonestBlocksAt H) (ell.frame.viableAncestor B) D := by
    cases hlf : l₀.fast
    · obtain ⟨r', hrk, D, ⟨ℓu, C', hu, hC', hD'⟩, L, hL, hLr, hLD⟩ :=
        AC.slow_lock_provenance hr hrun.vstart hz r l₀ hl₀' hlf
      rw [hr.coherent.1 hL (hPhiU hB) (hLr.trans hBr.symm)] at hLD
      rw [RunTrace.upTo_projAC] at hu hC' hD'
      obtain ⟨hrt, hu⟩ := (AC.upTo_updateAt hrun.time_mono).1 hu
      have hs' : (tr.projAC.upTo (tr.time r)).state z r' = tr.projAC.state z r' :=
        Trace.upTo_state _ z fun _ hq => (hrun.time_mono hq.le).trans hrt
      rw [hs'] at hC' hD'
      rw [Trace.upTo_time] at hD'
      exact ⟨r', hrk, D, Or.inr ⟨ℓu, C', hu, hC', hD'⟩,
        Anc.mono hU' ((hvB.2.mono hPhiU).trans hLD)⟩
    · obtain ⟨r', hrk, CV, ℓ', D, hcr, hfl, L, hL, hLr, hLD⟩ :=
        Healing.stored_fast_lock_provenance hr hrun.vstart hz r l₀ hl₀' hlf
      rw [hr.coherent.1 hL (hPhiU hB) (hLr.trans hBr.symm)] at hLD
      obtain ⟨ell', hc', hD⟩ := Healing.fastLock_mem hfl
      obtain rfl : ell' = ℓ' := Option.some.inj (hc'.2.symm.trans hcr.2)
      obtain ⟨hPhi', hPhiU'⟩ := AC.frameIn_of_callAt hr hz hc'
      have hrt : tr.time r' ≤ tr.time r := hrun.time_mono hrk.le
      exact ⟨r', hrk, D,
        Or.inl ⟨CV, (Healing.Growing.fastLockAt_upTo_iff hrun.time_mono hrt).mp hfl⟩,
        Anc.mono hU' ((hvB.2.mono hPhiU).trans
          (hLD.trans ((AC.viableAncestor_anc hPhi' hD).2.mono hPhiU')))⟩
  have hrt : tr.time r' ≤ tr.time r := hrun.time_mono hrk.le
  have hzr : z ∈ H (tr.time r') := hrun.antitone hrt hz
  obtain ⟨hpH, i, ell₂, dd, pay, hci, hcall, hdd, hti, hpar, -⟩ := hP
  change tr.time i = sp.ts s at hti
  have hpi : proposer s ∈ H (tr.time i) := hrun.antitone (by
    rw [hti]; exact le_add_of_nonneg_right sp.toParams.hΔ.le) hpH
  -- the horizon bounds
  have hib : tr.time i ≤ b := hti ▸ hsb
  have hrb : tr.time r' ≤ b := by linarith
  -- the slot bounds
  have hRk := hR
  rw [Healing.drainTime_eq] at hRk
  have hsk := (AC.ts_le_iff_le_slot sp hk0 _).1 hRk
  have hks' : ¬ sp.ts s ≤ tr.time r := by linarith
  rw [AC.ts_le_iff_le_slot sp hk0] at hks'
  have hlab : Healing.cleanLabel sp a + sp.k + 2 ≤ l₀.slot := by
    rw [Healing.cleanLabel_eq]; omega
  have hRs : Healing.drainTime sp a ≤ sp.ts s := by
    rw [Healing.drainTime_eq]; exact (AC.ts_le_iff sp).2 (by push_cast; omega)
  have hQ : Anc (tr.HonestBlocksAt H) D dd.head → ∃ Pr ∈ tr.HonestBlocksAt H,
      P.parent = some Pr.root ∧ Anc (tr.HonestBlocksAt H) C Pr := by
    intro hDQ
    have h0i := hrun.time_nonneg i
    have hri := (Compose.goldilocks_ac_projection_from (hrun.upTo h0i) (hnc.upTo _)).localRun
    have hci' : (tr.upTo (tr.time i)).projAC.CallAt (proposer s) i ell₂ := by
      rw [RunTrace.upTo_projAC]
      exact (Trace.upTo_callAt_of_le _ le_rfl).mpr hci
    obtain ⟨hPhiP, hPhiPU⟩ := AC.frameIn_of_callAt hri hpi hci'
    obtain ⟨hst', hsQ⟩ := Compose.acProposal_start_anc_head hPhiP hdd
    have hQt : dd.head ∈ ell₂.frame.tree := by
      rcases eq_or_ne dd.start dd.head with he | he
      · exact he ▸ hst'
      · exact (Anc.mem hsQ he).2
    exact ⟨dd.head, RunTrace.honestBlocks_upTo_subset hrun.time_mono h0i (hPhiPU hQt), hpar,
      hCB.trans (hXD.trans hDQ)⟩
  have hclean : l₀.slot + 2 ≤ s → Anc (tr.HonestBlocksAt H) D dd.head := fun h2 =>
    hp.clean_source_proposal_parent_before_at hzr hpi hsrc hlab h2 hrb hRs
      hci hcall hdd hti hib
  -- a regular write (fast update or slow lock) is at `t_{s'} + 6Δ`, so before `t_{s'+2}`
  have hreg : tr.time r' = sp.ts l₀.slot + 6 * sp.Δ → Anc (tr.HonestBlocksAt H) D dd.head := by
    intro ht'
    have h2 : l₀.slot + 2 ≤ s := by
      have hlt : sp.ts (l₀.slot + 1 : Nat) < sp.ts s := by
        have : sp.ts (l₀.slot + 1 : Nat) = sp.ts l₀.slot + 4 * sp.Δ := by
          simp only [AC.ACParams.ts]; push_cast; ring
        linarith
      have := (AC.ts_lt_iff sp).1 hlt
      omega
    exact hclean h2
  rcases hsrc with ⟨CV, hup | hop⟩ | hsl
  · obtain ⟨-, -, ⟨-, -, ht, -⟩, -⟩ := hup
    exact hQ (hreg ht)
  · rcases Nat.lt_or_ge (l₀.slot + 1) s with h2 | h1
    · exact hQ (hclean (by omega))
    · have hsl : sp.slot (tr.time r') = l₀.slot := hop.choose_spec.choose_spec.2.1
      have hsm := AC.slot_mono sp (hrun.time_nonneg r') hrt
      obtain rfl : s = l₀.slot + 1 := by omega
      exact hQ (hp.clean_optimistic_proposal_parent_at hzr hpi hop hlab hrb hRs hci hcall hdd
        hti hib)
  · obtain ⟨-, -, ⟨-, -, ht, -⟩, -⟩ := hsl
    exact hQ (hreg ht)

end Consensus.Goldilocks.Obligations.Growing

end
