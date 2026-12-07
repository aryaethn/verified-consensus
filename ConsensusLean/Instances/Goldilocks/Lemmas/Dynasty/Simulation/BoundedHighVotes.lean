module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedCounts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedParticipation
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- High-origin induction is confined to a bounded quarantine window. Service and
participation remain available through the actual run horizon, without requiring
that later horizon to lie in quarantine. -/
theorem native_high_origin_votes_before
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g b : Time) (hbh : b ≤ run.2.horizon) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ law labels proposer dg ini ownOrigin,
    Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin →
    Compose.EventPairing labels → Compose.SelectedEventLaws tr H labels →
    Compose.TickCalendar labels →
    ∀ (cm : Time → Finset (Fin sp.n)) (βK : ℚ),
    AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini →
    Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm) →
    Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g run.2.horizon →
    βK ≤ 1 / 2 → 0 < sp.committeeSize →
    (∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ run.2.horizon → tr.awake y t) →
    ∀ c, 0 ≤ Healing.cutZ sp.toParams g → Healing.cutZ sp.toParams g ≤ b →
    Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g) →
    Healing.Growing.ResetPremisesUpTo.InQuarantine sp g b →
    SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g run.2.horizon tr.projAC →
    ∀ k, tr.time k ≤ b → ∀ x i j B,
      Healing.Growing.HighOrigin tr H g x i j B → tr.time i ≤ b →
      ∀ y ell e, y ∈ H (tr.time k) → AC.CastAt tr.projAC y k ell e → j < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn b hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn H b
  have Gall := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn
    run.2.horizon hv hcol
  have srcAll := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn H run.2.horizon
  have label : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ b → Healing.cutZ sp.toParams g ≤ sp.ts j := by
    intro x i j B ho hib
    exact Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos ho hib
      hz0 hzb hsnap
  apply Generic.selected_high_origin_votes_geometry G src hrun hac hK hpos
    (nativeChainAccountabilityFacts S P run hn hv hcol hobs b) hz0 hzb hsnap
  · intro x i j B ho hib
    exact Generic.selected_high_origin_committee_count_geometry Gall srcAll hrun hac
      hcf hβ hpos hK.hsize ho (hib.trans hbh) hz0 (hzb.trans hbh) hsnap
      (hrun.time_nonneg i) (hib.trans hbh)
  · intro x i j B ho hib
    exact Generic.selected_high_origin_committee_count_geometry Gall srcAll hrun hac
      hcf hβ hpos hK.hsize ho (hib.trans hbh) hz0 (hzb.trans hbh) hsnap
      (hz0.trans hzb) hbh
  · intro x i j B ho hib
    exact projectedTrace_syncACAt_window S (fun n => (P n).toFGPolicy) run.2 hn hv H
      hsync ((AC.le_gbar g).trans (Healing.gbar_le_of_cutZ_le sp (label x i j B ho hib)))
  · intro x i j B ho hib y k ell e hy hc hkb hj
    exact Generic.selected_transfer_service_of_awake hrun calendar hac hawake hcf hβ hpos
      hK hsync (label x i j B ho hib) hy hc (hkb.trans hbh) hj
  · exact ⟨fun x i m hx hm hai hib => hsync.1 x i m hx hm hai (hib.trans hbh),
      fun x i B hx ha hai hib => hsync.2 x i B hx ha hai (hib.trans hbh)⟩
  · intro y k ell e hy hkb hc E C hE hET hEh hEC hlt
    have hC := (Anc.mem hEC (fun h => by subst C; omega)).2
    exact native_left_entry_vote_origin S P run hn hv hcol hb g hz0 (hzb.trans hbh)
      law labels proposer dg ini ownOrigin hrun pairing events calendar ini
      (Generic.dictOfTime sp cm) hac hK y k c hy (hkb.trans hbh) hsnap
      (fun D hD => hkb.trans (hq D hD)) hc hC hE hET hEh hEC hlt

/-- A unanimous honest vote places a bounded reset origin below the seed.
The vote-extension input is supplied by the bounded native high-origin
induction; unanimity has the native warm-vote producer's exact shape. The
seed floor then uses shared held geometry, not a stock transition. -/
theorem native_seed_floor_of_unanimous_vote
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) (E := E))
    (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) (g b : Time) :
    let tr := projectedTrace S P rho hn
    let sp := S.params (Model.pubOf E) hn
    let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
    ∀ law labels proposer dg ini ownOrigin,
    Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin →
    ∀ (x y : Fin sp.n) (r m k u : Nat) (t : Time) (O Q : Blk sp),
    Healing.Growing.HighOrigin tr H g x r m O → tr.time r ≤ b →
    Q ∈ tr.HonestBlocksAt H →
    (∀ z i e, rho.key z ∉ rho.faultyAt (tr.time i) →
      AC.VoteAt tr.projAC z i e → e.msg.slot = u → e.msg.head = Q.root) →
    (∃ z i e, z ∈ H (tr.time i) ∧ tr.time i ≤ b ∧
      AC.VoteAt tr.projAC z i e ∧ e.msg.slot = u) →
    tr.time r < sp.ts u →
    (∀ i, tr.time i ≤ b → ∀ z ell e, z ∈ H (tr.time i) →
      AC.CastAt tr.projAC z i ell e → m < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg O) →
    0 ≤ t → t ≤ b → (∀ j < k, tr.time j ≤ t) → y ∈ H t →
    Q ∈ (tr.state y k).fg.tree →
    Anc (tr.HonestBlocksAt H) O Q ∧
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y k).fg.σ Q.root).h := by
  intro tr sp H law labels proposer dg ini ownOrigin hrun x y r m k u t O Q ho hrb
    hQ hun hvote hru hext ht htb hk hy hQheld
  have hmu : m < u := by
    obtain ⟨_, _, ⟨CV, ell, D, _, hlock, _⟩, _⟩ := ho
    rcases hlock with ⟨ell, C, hu, _⟩ | ⟨ell, A, _, hs, _⟩
    · have htime : tr.time r = sp.ts m + 6 * sp.Δ := hu.2.2.1
      have hts : sp.ts m < sp.ts u := by linarith [sp.toParams.hΔ]
      have := (AC.ts_lt_iff sp).mp hts
      omega
    · have hslot := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r) (u : Int)).not.mp
        (not_le.mpr hru)
      have hm : sp.slot (tr.time r) = m := hs
      omega
  obtain ⟨z, i, e, hz, hib, ⟨ell, hc⟩, heu⟩ := hvote
  obtain ⟨D, hD, hDr, hOD⟩ := hext i hib z ell e hz hc (heu ▸ hmu)
  have he : D = Q := Simulation.projectedTrace_honest_blocks_root_injective
    S P rho hn hv hcol hD hQ (hDr.trans (hun z i e hz ⟨ell, hc⟩ heu))
  have hOQ : Anc (tr.HonestBlocksAt H) O Q := he ▸ hOD
  refine ⟨hOQ, ?_⟩
  exact Generic.selected_high_of_ancestor_geometry
    (heldStoreGeometry S P rho hn b hv hcol)
    (Simulation.projectedTrace_sourceCalls S P rho hn H b)
    hrun ho hrb ht htb hk hy hQheld hOQ

private theorem signed_source_high_origin
    {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {b g : Time} (G : Generic.HeldStoreGeometry b tr H)
    (src : Generic.SelectedSourceCalls tr H b)
    {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (pairing : Compose.EventPairing labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {c : Nat} (hz0 : 0 ≤ Healing.cutZ sp.toParams g)
    (hzb : Healing.cutZ sp.toParams g ≤ b)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g b)
    {v k C att} (hv : v ∈ H (max (Healing.cutZ sp.toParams g) (tr.time k)))
    (hkb : tr.time k ≤ b) (hc : tr.CallAt v k (.fg (.attest C (some att))))
    (hh : Healing.Growing.HZ tr H g + 1 ≤ att.h) :
    ∃ i < k, ∃ j O, Healing.Growing.HighOrigin tr H g v i j O ∧
      Anc (tr.HonestBlocksAt H) C O := by
  have hvk := hrun.antitone (le_max_right _ _) hv
  obtain ⟨r, hrk, hR, ht, E, hE, _, hEC, hEh, _⟩ :=
    Generic.selected_sign_from_report_of_geometry G src hrun hvk hkb hc
  have hvr := hrun.antitone (hrun.time_mono hrk.le) hvk
  have hrb := (hrun.time_mono hrk.le).trans hkb
  have hhC : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state v r).fg.σ C.root).h :=
    hh.trans (hEh ▸ (G.height v r (tr.time r) (hrun.time_nonneg r) hrb
      (fun q hq => hrun.time_mono hq.le) hvr E C hEC).1)
  obtain ⟨ell, hcall, hto, hresult⟩ := hR
  have hrep : AC.ToFGAt tr.projAC v r ell C := by
    refine ⟨Compose.projAC_callAt.mpr hcall, hto, ?_⟩
    rw [Generic.selected_ac_state_at hrun (hrun.time_nonneg r)
      (fun q hq => hrun.time_mono hq.le) hvr]
    exact hresult
  obtain ⟨i, hir, j, O, _, _, ho, _, hCO, _⟩ :=
    Generic.selected_high_report_origin_of_geometry G src pairing hrun hac.localRun
      hac.vstart hz0 hzb hsnap
      (hrun.antitone (max_le_max le_rfl (hrun.time_mono hrk.le)) hv) hrep hrb hhC
      (fun D hD => hrb.trans (hq D hD))
  exact ⟨i, hir.trans hrk, j, O, ho, hCO⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two actual high signing sources in the quarantine window are compatible.
Each is traced to its earlier high report origin; bounded high-origin induction
compares those origins without an ordinary-source seed or a reset premise. -/
theorem native_high_signing_sources_compatible
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g b : Time) (hbh : b ≤ run.2.horizon) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ law labels proposer dg ini ownOrigin,
    Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin →
    Compose.EventPairing labels → Compose.SelectedEventLaws tr H labels →
    Compose.TickCalendar labels →
    ∀ (cm : Time → Finset (Fin sp.n)) (βK : ℚ),
    AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini →
    Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm) →
    Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g run.2.horizon →
    βK ≤ 1 / 2 → 0 < sp.committeeSize →
    (∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ run.2.horizon → tr.awake y t) →
    ∀ c, 0 ≤ Healing.cutZ sp.toParams g → Healing.cutZ sp.toParams g ≤ b →
    Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g) →
    Healing.Growing.ResetPremisesUpTo.InQuarantine sp g b →
    SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g run.2.horizon tr.projAC →
    ∀ v k C att w l D row,
    v ∈ H (max (Healing.cutZ sp.toParams g) (tr.time k)) → tr.time k ≤ b →
    tr.CallAt v k (.fg (.attest C (some att))) → Healing.Growing.HZ tr H g + 1 ≤ att.h →
    w ∈ H (max (Healing.cutZ sp.toParams g) (tr.time l)) → tr.time l ≤ b →
    tr.CallAt w l (.fg (.attest D (some row))) → Healing.Growing.HZ tr H g + 1 ≤ row.h →
      Compatible (tr.HonestBlocksAt H) C D := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync v k C att w l D row
    hvk hkb hc hh hwl hlb hd hrow
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn b hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn H b
  obtain ⟨i, hik, j, O, ho, hCO⟩ :=
    signed_source_high_origin G src hrun pairing hac hz0 hzb hsnap hq hvk hkb hc hh
  obtain ⟨r, hrl, m, W, hW, hDW⟩ :=
    signed_source_high_origin G src hrun pairing hac hz0 hzb hsnap hq hwl hlb hd hrow
  have hib := (hrun.time_mono hik.le).trans hkb
  have hrb := (hrun.time_mono hrl.le).trans hlb
  have high := native_high_origin_votes_before S P run hn hv hcol hb hobs g b hbh
    law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync
  have Gall := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn
    run.2.horizon hv hcol
  have srcAll := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn H run.2.horizon
  have count : ∀ x q s B, Healing.Growing.HighOrigin tr H g x q s B →
      tr.time q ≤ b → ∀ t, 0 ≤ t → t ≤ b →
      2 * ((Generic.dictOfTime sp cm).committee s ∩ (H t)ᶜ).ncard < sp.committeeSize := by
    intro x q s B hB hqb t ht htb
    exact Generic.selected_high_origin_committee_count_geometry Gall srcAll hrun hac
      hcf hβ hpos hK.hsize hB (hqb.trans hbh) hz0 (hzb.trans hbh) hsnap ht (htb.trans hbh)
  have hOW := Generic.selected_origins_compatible_before_geometry G src hrun hac hK
    (fun x q s B hB hqb => count x q s B hB hqb _ (hrun.time_nonneg q) hqb)
    (fun x q s B hB hqb => count x q s B hB hqb b (hz0.trans hzb) le_rfl)
    (fun x q s B hB hqb => projectedTrace_syncACAt_window S
      (fun n => (P n).toFGPolicy) run.2 hn hv H hsync
      ((AC.le_gbar g).trans (Healing.gbar_le_of_cutZ_le sp
        (Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos hB hqb
          hz0 hzb hsnap))))
    (k := max i r + 1)
    (by
      rintro x q s B hB hqb z d e _ hz hdb ⟨ell, he⟩ hs
      exact high d hdb x q s B hB hqb z ell e hz he hs)
    ho hib (Or.inl (by omega)) hW hrb (by omega)
  rcases hOW with hOW | hWO
  · exact AC.anc_total hac.localRun.coherent (hCO.trans hOW) hDW
  · exact AC.anc_total hac.localRun.coherent hCO (hDW.trans hWO)

set_option backward.isDefEq.respectTransparency false in
/-- Exact reset-row fields from an actual high signing-source witness above
the target. High target and predecessor floors exclude low historical rows;
all chronological source comparisons are produced by bounded native induction. -/
theorem native_high_reset_row_fields
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g b : Time) (hbh : b ≤ run.2.horizon) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ law labels proposer dg ini ownOrigin,
    Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin →
    Compose.EventPairing labels → Compose.SelectedEventLaws tr H labels →
    Compose.TickCalendar labels →
    ∀ (cm : Time → Finset (Fin sp.n)) (βK : ℚ),
    AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini →
    Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm) →
    Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g run.2.horizon →
    βK ≤ 1 / 2 → 0 < sp.committeeSize →
    (∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ run.2.horizon → tr.awake y t) →
    ∀ c, 0 ≤ Healing.cutZ sp.toParams g → Healing.cutZ sp.toParams g ≤ b →
    Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g) →
    Healing.Growing.ResetPremisesUpTo.InQuarantine sp g b →
    SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g run.2.horizon tr.projAC →
    ∀ z j a C y m t T,
    z ∈ H (max (Healing.cutZ sp.toParams g) (tr.time j)) → tr.time j ≤ b →
    tr.CallAt z j (.fg (.attest C (some a))) →
    0 ≤ t → t ≤ b → (∀ q < m, tr.time q ≤ t) → y ∈ H t →
    T ∈ (tr.state y m).fg.tree → ((tr.state y m).fg.σ T.root).Th = T.root →
    a.h = ((tr.state y m).fg.σ T.root).h →
    Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y m).fg.σ T.root).h →
    (((tr.state y m).fg.σ T.root).previousHeightJustified →
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y m).fg.σ T.root).hj) →
    (∃ w l D row, w ∈ H (max (Healing.cutZ sp.toParams g) (tr.time l)) ∧
      tr.time l ≤ b ∧ tr.CallAt w l (.fg (.attest D (some row))) ∧
      Healing.Growing.HZ tr H g + 1 ≤ row.h ∧ Anc (tr.HonestBlocksAt H) T D) →
    (∀ W ∈ (tr.state z j).fg.tree, ∀ D ∈ (tr.state z j).fg.tree,
      ((tr.state z j).fg.σ W.root).hj = ((tr.state z j).fg.σ D.root).hj →
        ((tr.state z j).fg.σ W.root).J = ((tr.state z j).fg.σ D.root).J) →
    a.timeout = false ∧
      (((tr.state y m).fg.σ T.root).previousHeightJustified →
        (((tr.state y m).fg.σ T.root).hj, ((tr.state y m).fg.σ T.root).J) ∈
          ((tr.state y m).fg.σ T.root).pending →
        a.fin = some (((tr.state y m).fg.σ T.root).hj,
          ((tr.state y m).fg.σ T.root).J)) := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync z j a C y m t T
    hz hjb hc ht htb hm hy hT hTe hah hh hprev hwitness hjust
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have pair := native_high_signing_sources_compatible S P run hn hv hcol hb hobs g b hbh
    law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync
  have priorHonest : ∀ k, k ≤ j → z ∈ H (max (Healing.cutZ sp.toParams g) (tr.time k)) :=
    fun k hkj => hrun.antitone (max_le_max le_rfl (hrun.time_mono hkj)) hz
  obtain ⟨w, l, D, row, hw, hlb, hd, hrow, hTD⟩ := hwitness
  have target : ∀ v k B att,
      v ∈ H (max (Healing.cutZ sp.toParams g) (tr.time k)) → tr.time k ≤ b →
      tr.CallAt v k (.fg (.attest B (some att))) →
      Healing.Growing.HZ tr H g + 1 ≤ att.h → Compatible (tr.HonestBlocksAt H) B T := by
    intro v k B att hvk hkb hbcall hatt
    have hBD := pair v k B att w l D row hvk hkb hbcall hatt hw hlb hd hrow
    rcases hBD with hBD | hDB
    · exact AC.anc_total hac.localRun.coherent hBD hTD
    · exact Or.inr (hTD.trans hDB)
  apply Simulation.selected_reset_row_fields S (fun n => (P n).toFGPolicy)
    run.2 hn hv hcol (hrun.antitone (le_max_right _ _) hz) hjb hc ht htb hm hy hT hTe hah
  · exact target z j C a hz hjb hc (hah ▸ hh)
  · intro k hkj att _ hatt B hbcall
    exact pair z k B att z j C a (priorHonest k hkj.le)
      ((hrun.time_mono hkj.le).trans hjb) hbcall (hatt ▸ (hah ▸ hh))
      hz hjb hc (hah ▸ hh)
  · exact hjust
  · intro hp k hkj att _ hatt B hbcall
    exact target z k B att (priorHonest k hkj.le)
      ((hrun.time_mono hkj.le).trans hjb) hbcall (hatt ▸ hprev hp)
  · intro hp k hkj att _ hatt B hbcall l hlk row _ hrow D hdcall
    exact pair z l D row z k B att (priorHonest l (hlk.le.trans hkj.le))
      ((hrun.time_mono (hlk.le.trans hkj.le)).trans hjb) hdcall
      (hrow ▸ (hatt ▸ hprev hp)) (priorHonest k hkj.le)
      ((hrun.time_mono hkj.le).trans hjb) hbcall (hatt ▸ hprev hp)

end Consensus.Goldilocks.Dynasty
end
