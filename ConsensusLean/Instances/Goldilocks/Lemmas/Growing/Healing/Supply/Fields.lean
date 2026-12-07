module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksBridge
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksHealing
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CommitteeFaults
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowReportOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ReportFollow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Window.ProposalViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks healing field bodies

Proofs of `ACHealing` fields at the committee-start Goldilocks run interface
`goldilocksRunInterface`, each with exactly the field's statement:

* `reportAt_iff_toFGAt`: an actual report of a node honest at it is an AC `ac_to_fg` call of the
  AC projection;
* `goldilocks_proposal_height`: the `proposal_height` field;
* `committeeHalf_of_committeeFaults`: the committee half bound at the run's slot committees, from
  the committee fault bound with `βK ≤ 1/2` and collision freedom;
* `goldilocks_report_follow`: the `report_follow` field with report delay `G` and
  `follow = 3 + (G + 3) / 4`;
* `goldilocks_ac_healing`: the assembled canonical committee-start healing witness,
  assuming `follow ≤ sp.toParams.δt`; this supplies healing, not `ACCorrectLocal` or the endpoint.
-/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload gbar)
open Healing.Growing (HZ IsReset)
open Shadow.PU.Witness (onBlock_σ hmax_pred_le_of_isViable hj_lt_of_isViable)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {sign : Fin sp.n → Time → Bool} {G : Nat}

/-- Selected execution reports are the actual available-chain source calls. -/
theorem reportAt_iff_toFGAtWith
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {R : AC.Blk sp.n (List (FG.Att sp.n))} :
    ReportAt tr y i R ↔ ∃ ℓ, AC.ToFGAt tr.projAC y i ℓ R := by
  have hr := hrun.upTo (hrun.time_nonneg i)
  have hs := Compose.projAC_stateWith hr.toLocalRun hy i
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y
    (fun _ hk => hrun.time_mono hk.le), Trace.upTo_state tr y
    (fun _ hk => hrun.time_mono hk.le)] at hs
  unfold ReportAt AC.ToFGAt
  rw [hs]
  refine exists_congr fun ℓ => ?_
  rw [Compose.projAC_callAt]
  rfl

/-- An actual report of a node honest at it is an `ac_to_fg` call of the AC projection. -/
theorem reportAt_iff_toFGAt {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    {i : Nat} (hy : y ∈ H (tr.time i)) {R : AC.Blk sp.n (List (FG.Att sp.n))} :
    ReportAt tr y i R ↔ ∃ ℓ, AC.ToFGAt tr.projAC y i ℓ R :=
  reportAt_iff_toFGAtWith hrun hy

/-- **The warm proposal bounds at one store** (`warm_proposal_bounds_at'` without a window): a
designated honest proposal, under the FG fault bound at its slot, reaches the predecessor of the
pre-proposal maximum height and exceeds the pre-proposal justification height. -/
private theorem warm_proposal_store_bounds_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    {z : Fin sp.n} {kP : Nat} (hz : z ∈ H (sp.ts u)) (_hdes : z = proposer u)
    (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    (hf : (H (sp.ts u))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n) :
    (tr.state z kP).fg.hmax - 1 ≤ ((tr.state z (kP + 1)).fg.σ P.root).h ∧
      (tr.state z kP).fg.hj < ((tr.state z (kP + 1)).fg.σ P.root).h := by
  have htime : tr.time kP = sp.ts u := by
    simpa only [sp.slotTime_eq, hPs, ACParams.ts] using hP.2.2
  have hzk : z ∈ H (tr.time kP) := htime ▸ hz
  have ht := hrun.time_nonneg kP
  have hr := hrun.upTo ht
  have h := hr.toLocalRun
  have hP' : (tr.upTo (tr.time kP)).ProposesAt z kP P :=
    ⟨(RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, hP.1⟩, hP.2.1, hP.2.2⟩
  have hleB : ∀ q < kP + 1, tr.time q ≤ tr.time kP :=
    fun q hq => hrun.time_mono (by omega)
  obtain ⟨hacc, -, -⟩ := Healing.accept_of_proposesAt hr (hnc.upTo _) hzk hP'
  obtain ⟨⟨⟨-, -⟩, hpos⟩, -, -⟩ := hP'
  rcases Compose.blockCall_cases h hzk hacc with hg |
    ⟨j, x, fgDue, rfl, hg, hpr, d, pay, hdp, hB, hacc', ⟨ℓ₀, h₀⟩, -, hst2⟩
  · exact absurd (by simpa using (hg.2.1 0 (List.length_pos_iff.2 hg.1)).2.2.2.1) hpos
  obtain ⟨hc1, ht1, hst1⟩ := Healing.tick_proposal_call h hzk hg hpr
  set tu := tr.upTo (tr.time (j + 2)) with htu
  have hc := Compose.projAC_callAt.2 hc1
  have hj1 : tu.time (j + 1) = sp.ts u := by
    rw [ht1]
    exact htime
  have hzi : z ∈ H (tr.time (j + 1)) := by
    have : tu.time (j + 1) = tr.time (j + 1) := rfl
    rw [← this, hj1]
    exact hz
  have hle1 : ∀ q < j + 1, tr.time q ≤ tr.time (j + 2) :=
    fun q hq => hrun.time_mono (by omega)
  have hfr := Compose.frame_of_projAC hr hzk hc
  rw [Trace.upTo_state tr z hle1] at hfr
  have hac := (Compose.goldilocks_ac_projection_from hr (hnc.upTo _)).localRun
  obtain ⟨Q, hQ, hv, hroot⟩ :=
    Healing.Growing.full_frame_viable_witness_at hrun hnc hzi (by
      have : tr.time (j + 1) = sp.ts u := hj1
      rw [this]
      exact hf)
  rw [← hfr] at hQ hv hroot
  have hd : (AC.acProposal sp (tu.projAC.state z (j + 1))
      (Node.frame (Node.tickStep proposer dg z (tu.state z j) (tu.time (j + 2)) x
        .acTick).1) (tu.projAC.time (j + 1))).2 = some (d, pay) := by
    have ht1' : tu.projAC.time (j + 1) = tu.time (j + 2) := ht1
    rw [Compose.projAC_state h hzk, hst1, ht1']
    exact hdp
  have hvd := Healing.proposal_head_viable hac hr.vstart hzk hc rfl
    (by rw [sp.slotTime_eq]; exact hj1) hd
    ⟨(AC.frameIn_of_callAt hac hzk hc).1.rooted.1, .refl, Q, hQ, hv, hroot⟩
  rw [hfr, Node.frame_eq, Store.toFrame_viableHeads] at hvd
  obtain ⟨hDm, -, hDv⟩ := hvd
  -- the proposal's store, block and state
  have hfgj : (tr.state z (j + 1)).fg = (tu.state z j).fg := by
    rw [← Trace.upTo_state tr z hle1, tu.state_succ_of_call h₀,
      (h.cutLaw z hzk _ _ h₀).2.2.1]
  obtain ⟨fg', hfg'⟩ := hacc'.1 rfl
  have hpost : (tu.state z (j + 2 + 1)).fg = fg' := by
    have hcl := (h.cutLaw z hzk _ _ hacc).2.1
    change (tu.state z (j + 2)).fg.onBlock P = some _ at hcl
    rw [tu.state_succ_of_call hacc]
    rw [hst2, hfg'] at hcl
    exact (Option.some.inj hcl).symm
  obtain ⟨pr, hpar, hσ'⟩ := onBlock_σ hfg'
  rw [← hpost, Trace.upTo_state tr z hleB] at hσ'
  rw [hfgj] at hDm hDv
  have hpr' : pr = d.head.root := by
    rw [hB] at hpar
    simp only [Node.mkBlock] at hpar
    exact (Option.some.inj hpar).symm
  subst hpr'
  have hatts : P.fgView.atts = (tu.state z j).fg.proposalAttestations d.head := by
    rw [hB]
    rfl
  have hreach := Compose.fg_reachable h hzk j
  have hkP : (tr.state z (j + 2)).fg = (tu.state z j).fg := by
    have hle2 : ∀ q < j + 2, tr.time q ≤ tr.time (j + 2) :=
      fun q hq => hrun.time_mono (by omega)
    rw [← Trace.upTo_state tr z hle2, hst2]
  rw [hkP]
  exact ⟨hmax_pred_le_of_isViable hDv hσ',
    hj_lt_of_isViable hreach hDm hDv hatts hσ'⟩

/-- **The `proposal_height` field** at the Goldilocks run interface: an honest designated proposal,
under the FG fault bound at its slot, reaches the predecessor of its proposer's pre-proposal
maximum height and exceeds its pre-proposal justification height
(`warm_proposal_store_bounds_at`). -/
theorem goldilocks_proposal_height {cm : Time → Finset (Fin sp.n)} {lo hi : Time}
    {M u : Nat} {isTop : Prop} {J B : AC.Blk sp.n (List (FG.Att sp.n))} {z : Fin sp.n}
    {kB : Nat} (hrun : (goldilocksRunInterface sp sign G).Run cm proposer dg H tr)
    (hnc : Compose.NoCollRun dg tr) (_hframe : FrameWindow tr H lo hi M isTop J)
    (hz : z ∈ H (sp.toParams.slotTime u)) (hdes : z = proposer u) (hP : tr.ProposesAt z kB B)
    (hBs : B.slot = u) (_hlo : lo ≤ sp.toParams.slotTime u)
    (_hhi : sp.toParams.slotTime u ≤ hi)
    (hf : (H (sp.toParams.slotTime u))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n) :
    (tr.state z kB).fg.hmax - 1 ≤ ((tr.state z (kB + 1)).fg.σ B.root).h ∧
      (tr.state z kB).fg.hj < ((tr.state z (kB + 1)).fg.σ B.root).h := by
  have hts : sp.toParams.slotTime u = sp.ts u := by
    rw [sp.slotTime_eq]
    rfl
  rw [hts] at hz hf
  exact warm_proposal_store_bounds_at ((goldilocksRunInterface_run_iff cm).mp hrun).1 hnc hz hdes
    hP hBs hf

/-- `committeeHalf_of_committeeFaults` from the committee size, positivity and facts alone, without
the rest of the run interface (its calendar and release laws). -/
theorem committeeHalf_of_facts {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {g b : Time}
    (hβ : βK ≤ 1 / 2) (hpos : 0 < sp.committeeSize)
    (hsize : ∀ s, ((dictOfTime sp cm).committee s).ncard = sp.committeeSize)
    (hfacts : Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm))
    (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b) :
    Healing.Growing.CommitteeHalfUpTo tr H (dictOfTime sp cm) g b :=
  ⟨hfacts, fun s hgs hsb _ hd0 hdb => hcf.committee_cs2_at hβ hpos (hsize s) hgs hsb hd0 hdb⟩

/-- **The committee half bound from the committee fault bound** at the run's slot committees:
with `βK ≤ 1/2`, the committee fault bound leaves fewer than half of each slot committee from `ḡ`
by `b` faulty at every read time in `[0, b]` (`CommitteeFaultsUpTo.committee_cs2_at`). The
committee facts, sizes and positivity are the run's, under collision freedom. No reset and no
other premise is read. -/
theorem committeeHalf_of_committeeFaults {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {g b : Time}
    (hβ : βK ≤ 1 / 2)
    (hrun : (goldilocksRunInterface sp sign G).Run cm proposer dg H tr)
    (hnc : Compose.NoCollRun dg tr) (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b) :
    Healing.Growing.CommitteeHalfUpTo tr H (dictOfTime sp cm) g b := by
  obtain ⟨-, hpos, hsize, hfacts, -, -⟩ := (goldilocksRunInterface_run_iff cm).mp hrun
  exact committeeHalf_of_facts hβ hpos hsize (hfacts hnc) hcf

/-- **The `report_follow` field** at the Goldilocks run interface: after warmup the proposal is
reported by nodes honest at the delayed report deadline, and the same report is an ancestor of
later honest proposal heads (`Shadow.PU.Growing.proposal_report_follow_delayed_at`). -/
theorem goldilocks_report_follow {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    {hold : Time} {g ΔF b : Time}
    {s₀ N u M : Nat} {isTop : Prop} {J B : AC.Blk sp.n (List (FG.Att sp.n))} {z : Fin sp.n}
    {kB : Nat} (hβ : βK ≤ 1 / 2)
    (hrun : (goldilocksRunInterface sp sign G).Run cm proposer dg H tr)
    (hp : Premises tr H cm βK proposer dg (fun v => v.val) g ΔF b hold)
    (hframe : FrameWindow tr H (sp.toParams.slotTime s₀)
      (shiftDelay sp.toParams G (sp.toParams.slotTime N + 2 * sp.toParams.Δ)) M isTop J)
    (hm : gbar g + 4 * sp.toParams.Δ ≤ sp.toParams.slotTime s₀) (hwarm : s₀ + 2 * sp.k ≤ u)
    (hN : u + 1 ≤ N)
    (hmb : shiftDelay sp.toParams G (sp.toParams.slotTime N + 2 * sp.toParams.Δ) ≤ b)
    (hB : HonestProposal tr H proposer u z kB B) :
    ∀ y, y ∈ H (shiftDelay sp.toParams G (sp.toParams.slotTime (u + 1) + 2 * sp.toParams.Δ)) →
      ∃ i R, y ∈ H (tr.time i) ∧ ReportAt tr y i R ∧ sp.toParams.slotTime u ≤ tr.time i ∧
        tr.time i ≤ shiftDelay sp.toParams G (sp.toParams.slotTime (u + 1) + 2 * sp.toParams.Δ) ∧
        Anc (tr.HonestBlocksAt H) B R ∧
        ∀ x, u + (3 + (G + 3) / 4) ≤ x → x ≤ N → ∀ w c d, w ∈ H (tr.time c) →
          ProposalHeadAt tr w c d → tr.time c = sp.toParams.slotTime x →
          Anc (tr.HonestBlocksAt H) R d.head := by
  obtain ⟨hr, -, -, -, hcal, hgap⟩ := (goldilocksRunInterface_run_iff cm).mp hrun
  have hK := committeeHalf_of_committeeFaults hβ hrun hp.noColl hp.committee
  intro y hy
  have hts (s : Nat) : sp.toParams.slotTime s = sp.ts s := by
    rw [sp.slotTime_eq]
    rfl
  obtain ⟨hz, hdes, hP, hPs⟩ := hB
  rw [hts] at hz hm
  rw [shiftDelay_eq_add, hts] at hy
  rw [hts, hts] at hframe
  rw [hts] at hmb
  have hmax : max (sp.ts N + 2 * sp.Δ)
      (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ) ≤
      shiftDelay sp.toParams G (sp.ts N + 2 * sp.Δ) := by
    rw [shiftDelay_eq_add]
    have hG : 0 ≤ (G : Time) * sp.Δ := mul_nonneg (by positivity) sp.toParams.hΔ.le
    have hmono := sp.toParams.slotTime_strictMono.monotone hN
    rw [hts, hts] at hmono
    exact max_le (by linarith) (by linarith)
  have ht₀ : 0 ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ := by
    have hΔ := sp.toParams.hΔ
    simp only [ACParams.ts]
    positivity
  obtain ⟨i, ell, R, hyi, hto, hlo, hhi, hPR, hheads⟩ :=
    Shadow.PU.Growing.proposal_report_follow_delayed_at (hframe.mono le_rfl hmax) hr hp.noColl
      ⟨hp.sync.deltaF, hp.sync.message, hp.sync.block, hp.sync.relay, hp.sync.signedRow,
      hp.sync.hold_le⟩
      hp.awake hp.faults hp.catchUp hp.noRestart hm hwarm hN (hmax.trans hmb) hz hdes hP hPs
      hcal hgap ht₀ hy hK
  refine ⟨i, R, hyi, (reportAt_iff_toFGAt hr hyi).mpr ⟨ell, hto⟩, (hts u).symm ▸ hlo,
    by rw [shiftDelay_eq_add, hts]; exact hhi, hPR, ?_⟩
  intro x hx hxN w c d hw ⟨ℓ, pay, hc, hcall, hd⟩ htc
  exact hheads x (by omega) hxN w c ℓ hw (Compose.projAC_callAt.mpr hc) hcall
    (htc.trans (hts x)) d pay
    (by rw [Compose.Growing.projAC_state_at hr hw]; exact hd)

/-- The Goldilocks healing witness, with the committee-start run interface and the exact
warmup, follow, drain and joined stored-fast-lock origin equations. -/
theorem goldilocks_ac_healing {Rg : Nat} (hδ : 3 + (G + 3) / 4 ≤ sp.toParams.δt) :
    goldilocksACHealing sp sign G Rg := by
  let O : ACHealing (goldilocksNode sp) (fun v => v.val)
      (goldilocksRunInterface sp sign G) ((Rg : Time) * sp.Δ) :=
    { warmup := 2 * sp.k
      follow := 3 + (G + 3) / 4
      reportDelay := G
      drain := 2 * sp.k + 5
      ResetAdmissible := ResetInBudget sp.toParams sp.deepDepth (2 * sp.k + 5)
      follow_le := fun _ _ => hδ
      report_in_frame := goldilocks_report_in_frame
      proposal_height := goldilocks_proposal_height
      report_follow := goldilocks_report_follow
      heal_after_reset := goldilocks_heal_after_reset }
  exact ⟨goldilocksRunInterface sp sign G, O, goldilocksRunInterface_data,
    rfl, rfl, rfl, rfl, rfl⟩

end Consensus.Goldilocks.Generic

end
