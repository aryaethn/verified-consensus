module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftEntryOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedParticipation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedOrdinaryVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence

/-! # Native selected-domain induction

Ancestor replay supplies left-entry origins and the native shared-snapshot
accountability theorem supplies finalized ancestry. Strong vote induction
then derives the actual finite-domain membership and origin comparisons.
Numerical committee, participation and synchrony facts remain intermediate
inputs, not new dynasty row endpoint premises. In particular, native
composition must discharge
`SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
  ((projectedTrace S P rho hn).HonestBlocksAt H) g horizon
  (projectedTrace S P rho hn).projAC`
using `nativeACTrace_syncACAt` and `projectedTrace_projAC`.
-/

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- Native ancestor replay provides the left-entry origins at every bounded
cast, without assuming the target's heldness separately. -/
theorem native_left_entries_vote_origins {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (g : Time)
    (hz0 : 0 ≤ Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g)
    (hzb : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ run.2.horizon)
    (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (hrun : Growing.LocalRunWith law labels proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) (fun v : AC.Vote (Fintype.card V) => v.val)
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini ownOrigin)
    (pairing : Compose.EventPairing labels)
    (events : Compose.SelectedEventLaws
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) labels)
    (calendar : Compose.TickCalendar labels)
    (acIni) (K)
    (hac : AC.Growing.ACRun proposer
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) acIni)
    (hK : Compose.Growing.CommitteeFacts
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    (c : Nat)
    (hsnap : Healing.FirstCutAfter
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) c
      (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g))
    (hq : ∀ k, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤
      run.2.horizon → Healing.Growing.ResetPremisesUpTo.InQuarantine
        (S.params (Model.pubOf run.1) hn) g
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k)) :
    ∀ y k ell e, run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k) →
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ run.2.horizon →
      AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y k ell e →
      ∀ E C, E ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree →
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).Th =
        E.root →
      Healing.Growing.HZ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g + 1 ≤
        (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).h →
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.Anc E C →
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).h <
        (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ C.root).h →
      ∃ v r l O, Healing.Growing.HighOrigin
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g v r l O ∧ r < k ∧
        l < e.msg.slot ∧ Anc
          ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
            (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) E O := by
  intro y k ell e hy hkb hc E C hE hET hEh hEC hlt
  have hC := (Anc.mem hEC (fun h => by subst C; omega)).2
  exact native_left_entry_vote_origin S P run hn hv hcol hb g hz0 hzb
    law labels proposer dg ini ownOrigin hrun pairing events calendar acIni K hac hK
    y k c hy hkb hsnap (hq k hkb) hc hC hE hET hEh hEC hlt

set_option backward.isDefEq.respectTransparency false in
/-- Native replay and shared accountability discharge the causal domain inputs
of strong vote induction; no source-cover or domain conclusion is assumed. -/
private theorem native_high_origin_votes {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels)
    (_ : Compose.SelectedEventLaws tr H labels) (_ : Compose.TickCalendar labels)
    (acIni) (K)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (_ : Compose.Growing.CommitteeFacts tr H K)
    (_ : 0 < sp.committeeSize)
    (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g run.2.horizon)
    (_ : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ run.2.horizon →
      2 * (K.committee j ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (_ : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ run.2.horizon →
      2 * (K.committee j ∩ (H run.2.horizon)ᶜ).ncard < sp.committeeSize)
    (_ : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ run.2.horizon → SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
        (tr.HonestBlocksAt H) (sp.ts j) (sp.ts (j + 1 : Nat) + sp.Δ) tr.projAC)
    (_ : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ run.2.horizon → ∀ y k ell e, y ∈ H (tr.time k) →
      AC.CastAt tr.projAC y k ell e → tr.time k ≤ run.2.horizon → j < e.msg.slot →
      (∀ m, j ≤ m → m < e.msg.slot →
        SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H (tr.HonestBlocksAt H)
          g (sp.ts m + 2 * sp.Δ) tr.projAC) ∧
      SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H (tr.HonestBlocksAt H)
        (sp.ts j) (tr.time k) tr.projAC ∧
      (∀ m, j ≤ m → m < e.msg.slot →
        AC.FaultBoundK K m tr.projAC (H (tr.time k)) (tr.time k)) ∧
      2 * (K.committee e.msg.slot ∩ (H (tr.time k))ᶜ).ncard < sp.committeeSize ∧
      ∀ m, j < m → e.msg.slot = m + 1 →
        sp.committeeSize ≤ 2 * {z | z ∈ H (tr.time k) ∧ ∃ q e', z ∈ H (tr.time q) ∧
          AC.VoteAt tr.projAC z q e' ∧ e'.msg.slot = m}.ncard)
    (_ : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g run.2.horizon tr.projAC),
    ∀ k, tr.time k ≤ run.2.horizon → ∀ x i j B,
      Healing.Growing.HighOrigin tr H g x i j B → tr.time i ≤ run.2.horizon →
      ∀ y ell e, y ∈ H (tr.time k) → AC.CastAt tr.projAC y k ell e → j < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar acIni K hac hK
    hpos c hz0 hzb hsnap hq hcount hcountEnd horiginSync htransfer hsync
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy) run.2 hn
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  exact Generic.selected_high_origin_votes_geometry G src hrun hac hK hpos
    (nativeChainAccountabilityFacts S P run hn hv hcol hobs _) hz0 hzb hsnap
    hcount hcountEnd horiginSync htransfer hsync
    (native_left_entries_vote_origins S P run hn hv hcol hb g hz0 hzb law labels proposer
      dg ini ownOrigin hrun pairing events calendar acIni K hac hK c hsnap
      (fun k hkb D hD => hkb.trans (hq D hD)))

/-- Healthy committee bounds and awake participation discharge the numerical
and transfer suppliers of native strong vote induction. Origin-window
synchrony remains an intermediate bounded-service obligation. -/
private theorem native_high_origin_votes_of_healthy_committees
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels)
    (_ : Compose.SelectedEventLaws tr H labels) (_ : Compose.TickCalendar labels)
    (cm : Time → Finset (Fin sp.n)) (βK : ℚ)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (_ : Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm))
    (_ : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g run.2.horizon)
    (_ : βK ≤ 1 / 2) (_ : 0 < sp.committeeSize)
    (_ : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ run.2.horizon → tr.awake y t)
    (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g run.2.horizon)
    (_ : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ run.2.horizon → SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
        (tr.HonestBlocksAt H) (sp.ts j) (sp.ts (j + 1 : Nat) + sp.Δ) tr.projAC)
    (_ : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g run.2.horizon tr.projAC),
    ∀ k, tr.time k ≤ run.2.horizon → ∀ x i j B,
      Healing.Growing.HighOrigin tr H g x i j B → tr.time i ≤ run.2.horizon →
      ∀ y ell e, y ∈ H (tr.time k) → AC.CastAt tr.projAC y k ell e → j < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq horiginSync hsync
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy) run.2 hn
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  apply native_high_origin_votes S P run hn hv hcol hb hobs g law labels proposer dg ini
    ownOrigin hrun pairing events calendar ini (Generic.dictOfTime sp cm) hac hK hpos
    c hz0 hzb hsnap hq
  · intro x i j B ho hib
    exact Generic.selected_high_origin_committee_count_geometry G src hrun hac hcf hβ hpos
      hK.hsize ho hib hz0 hzb hsnap (hrun.time_nonneg i) hib
  · intro x i j B ho hib
    exact Generic.selected_high_origin_committee_count_geometry G src hrun hac hcf hβ hpos
      hK.hsize ho hib hz0 hzb hsnap (hz0.trans hzb) le_rfl
  · exact horiginSync
  · intro x i j B ho hib y k ell e hy hc hkb hj
    exact Generic.selected_transfer_service_of_awake hrun calendar hac hawake hcf hβ hpos hK
      hsync (Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos ho hib
        hz0 hzb hsnap) hy hc hkb hj
  · exact hsync

private theorem projectedTrace_call_time_le_horizon {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    {E : Env V} (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {c}
    (hc : (projectedTrace S P rho hn).CallAt y k c) :
    (projectedTrace S P rho hn).time k ≤ rho.horizon := by
  have ha := Simulation.nativeTrace_awake_of_call S P rho hn hv
    ((projectedTrace_callAt S P rho hn y k c).mp hc)
  rw [Simulation.nativeTrace_awake_iff] at ha
  rw [projectedTrace_time]
  exact ha.2.2

/-- Bounded native service covers any later window: every actual emission
or acceptance belongs to a native call within the run horizon. -/
theorem projectedTrace_syncACAt_window {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    {E : Env V} (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (H : Time → Set (Fin (Fintype.card V))) {g lo hi : Time}
    (hsync : SyncACAt (goldilocksNode (S.params (Model.pubOf E) hn)) H
      ((projectedTrace S P rho hn).HonestBlocksAt H) g rho.horizon
      (projectedTrace S P rho hn).projAC)
    (hlo : g ≤ lo) :
    SyncACAt (goldilocksNode (S.params (Model.pubOf E) hn)) H
      ((projectedTrace S P rho hn).HonestBlocksAt H) lo hi
      (projectedTrace S P rho hn).projAC := by
  refine ⟨?_, ?_⟩
  · intro x i m hx hm hai _
    obtain ⟨ell, hc, _⟩ := hm
    exact hsync.1 x i m hx ⟨ell, hc, by assumption⟩ (hlo.trans hai)
      (projectedTrace_call_time_le_horizon S P rho hn hv (Compose.projAC_callAt.mp hc))
  · intro x i B hx ha hai _
    obtain ⟨ell, hc, _⟩ := ha
    exact hsync.2 x i B hx ⟨ell, hc, by assumption⟩ (hlo.trans hai)
      (projectedTrace_call_time_le_horizon S P rho hn hv (Compose.projAC_callAt.mp hc))

/-- Native bounded service supplies origin-window synchrony, so the high-origin
vote induction needs neither origin service nor numerical transfer conclusions
as separate premises. -/
theorem native_high_origin_votes_of_bounded_service
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels)
    (_ : Compose.SelectedEventLaws tr H labels) (_ : Compose.TickCalendar labels)
    (cm : Time → Finset (Fin sp.n)) (βK : ℚ)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (_ : Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm))
    (_ : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g run.2.horizon)
    (_ : βK ≤ 1 / 2) (_ : 0 < sp.committeeSize)
    (_ : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ run.2.horizon → tr.awake y t)
    (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g run.2.horizon)
    (_ : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g run.2.horizon tr.projAC),
    ∀ k, tr.time k ≤ run.2.horizon → ∀ x i j B,
      Healing.Growing.HighOrigin tr H g x i j B → tr.time i ≤ run.2.horizon →
      ∀ y ell e, y ∈ H (tr.time k) → AC.CastAt tr.projAC y k ell e → j < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy) run.2 hn
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  apply native_high_origin_votes_of_healthy_committees S P run hn hv hcol hb hobs g
    law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq ?_ hsync
  intro x i j B ho hib
  apply projectedTrace_syncACAt_window S (fun n => (P n).toFGPolicy) run.2 hn hv _ hsync
  exact (AC.le_gbar g).trans (Healing.gbar_le_of_cutZ_le _
    (Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos ho hib
      hz0 hzb hsnap))

set_option backward.isDefEq.respectTransparency false in
/-- Native replay and high-origin vote production discharge the result-prefix
domain inputs. Only the actual reset seed and bounded native service remain. -/
theorem native_result_prefix_votes_of_seed_margin
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels)
    (_ : Compose.SelectedEventLaws tr H labels) (_ : Compose.TickCalendar labels)
    (cm : Time → Finset (Fin sp.n)) (βK : ℚ)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (_ : Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm))
    (_ : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g run.2.horizon)
    (_ : βK ≤ 1 / 2) (_ : 0 < sp.committeeSize)
    (_ : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ run.2.horizon → tr.awake y t)
    (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g run.2.horizon)
    (_ : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g run.2.horizon tr.projAC)
    (_ : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (B C : AC.Blk sp.n (List (FG.Att sp.n))) (s : Nat)
    (w : Fin sp.n) (q : Nat) (CV : Set (AC.Vote sp.n))
    (_ : w ∈ H (tr.time q)) (_ : tr.time q ≤ run.2.horizon)
    (_ : AC.ResultAt tr.projAC w q s C CV) (_ : Anc (tr.HonestBlocksAt H) B C)
    (_ : sp.slot (AC.gbar g) + 2 + 2 * sp.k ≤ s)
    (x : Fin sp.n) (r m : Nat) (O : AC.Blk sp.n (List (FG.Att sp.n)))
    (_ : Healing.Growing.HighOrigin tr H g x r m O) (_ : tr.time r ≤ run.2.horizon)
    (_ : tr.time r < sp.ts (s + 2 - sp.k : Nat)) (_ : m < s + 1 - sp.k),
    ∀ i, tr.time i ≤ run.2.horizon → ∀ y ell e, y ∈ H (tr.time i) →
      AC.CastAt tr.projAC y i ell e → s < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync hcatch B C s w q CV hw hqb hres hBC
    hfloor x r m O ho hrb hrt hm
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy) run.2 hn
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  apply Generic.selected_result_prefix_votes_of_seed_margin G src hrun calendar hac hK hcf
    hβ hpos hawake hsync hcatch (nativeChainAccountabilityFacts S P run hn hv hcol hobs _)
    hz0 hzb hsnap ?_ ?_ hw hqb hres hBC hfloor ho hrb hrt hm
  · intro x r m O ho hrb z j e hz hjb hv hms
    obtain ⟨ell, hc⟩ := hv
    exact native_high_origin_votes_of_bounded_service S P run hn hv hcol hb hobs g
      law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
      hcf hβ hpos hawake c hz0 hzb hsnap hq hsync j hjb x r m O ho hrb z ell e hz hc hms
  · exact native_left_entries_vote_origins S P run hn hv hcol hb g hz0 hzb law labels proposer
      dg ini ownOrigin hrun pairing events calendar ini (Generic.dictOfTime _ cm) hac hK c hsnap
      (fun k hkb D hD => hkb.trans (hq D hD))

/-- An actual reset supplies the seed and both margin bounds for native result
votes. Native service and pre-stabilization catch-up remain independent inputs. -/
theorem native_result_prefix_votes_of_reset
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels)
    (_ : Compose.SelectedEventLaws tr H labels) (_ : Compose.TickCalendar labels)
    (cm : Time → Finset (Fin sp.n)) (βK : ℚ)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (_ : Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm))
    (_ : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g run.2.horizon)
    (_ : βK ≤ 1 / 2) (_ : 0 < sp.committeeSize)
    (_ : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ run.2.horizon → tr.awake y t)
    (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g run.2.horizon)
    (_ : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g run.2.horizon tr.projAC)
    (_ : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (a : Time) (_ : Healing.Growing.IsReset tr H g a) (_ : a ≤ run.2.horizon)
    (B C : AC.Blk sp.n (List (FG.Att sp.n))) (s : Nat)
    (w : Fin sp.n) (q : Nat) (CV : Set (AC.Vote sp.n))
    (_ : w ∈ H (tr.time q)) (_ : tr.time q ≤ run.2.horizon)
    (_ : AC.ResultAt tr.projAC w q s C CV) (_ : Anc (tr.HonestBlocksAt H) B C)
    (_ : sp.slot (AC.gbar g) + 2 + 2 * sp.k ≤ s) (_ : sp.slot a + sp.k ≤ s),
    ∀ i, tr.time i ≤ run.2.horizon → ∀ y ell e, y ∈ H (tr.time i) →
      AC.CastAt tr.projAC y i ell e → s < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync hcatch a reset hab B C s w q CV
    hw hqb hres hBC hfloor hmargin
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy) run.2 hn
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  obtain ⟨x, r, m, O, ho, hrb, hrt, hm⟩ :=
    Generic.selected_reset_seed_margin_of_geometry G src pairing hrun hac.localRun hac.vstart
      hz0 hzb hsnap reset hab (fun D hD => hab.trans (hq D hD)) hmargin
  exact native_result_prefix_votes_of_seed_margin S P run hn hv hcol hb hobs g
    law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync hcatch B C s w q CV hw hqb hres hBC
    hfloor x r m O ho hrb hrt hm

set_option backward.isDefEq.respectTransparency false in
/-- Native replay and high-origin vote production discharge both generic source-cover
inputs. Quarantine through the bounded horizon and native service remain explicit. -/
theorem native_healed_votes_of_reset
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels)
    (_ : Compose.SelectedEventLaws tr H labels) (_ : Compose.TickCalendar labels)
    (cm : Time → Finset (Fin sp.n)) (βK : ℚ)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (_ : Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm))
    (_ : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g run.2.horizon)
    (_ : βK ≤ 1 / 2) (_ : 0 < sp.committeeSize)
    (_ : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ run.2.horizon → tr.awake y t)
    (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g run.2.horizon)
    (_ : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g run.2.horizon tr.projAC)
    (_ : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (a : Time) (_ : Healing.Growing.IsReset tr H g a) (_ : a ≤ run.2.horizon)
    (_ : sp.slot (AC.gbar g) + 3 ≤ sp.slot a)
    (B : AC.Blk sp.n (List (FG.Att sp.n))) (s : Nat)
    (_ : Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
      (Healing.Growing.healedOriginFloor sp a) B s run.2.horizon),
    ∀ y i e, Compose.Growing.HVoteAt tr H y i e → tr.time i ≤ run.2.horizon →
      s < e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync hcatch a reset hab hfloor B s hB
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy) run.2 hn
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  apply Generic.selected_healed_votes_of_reset G src hrun pairing calendar hac hK hcf hβ hpos
    hawake hsync hcatch (nativeChainAccountabilityFacts S P run hn hv hcol hobs _)
    hz0 hzb hsnap ?_ ?_ reset hab (fun D hD => hab.trans (hq D hD)) hfloor hB
  · intro x r m O ho hrb z j e hz hjb hv hms
    obtain ⟨ell, hc⟩ := hv
    exact native_high_origin_votes_of_bounded_service S P run hn hv hcol hb hobs g
      law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
      hcf hβ hpos hawake c hz0 hzb hsnap hq hsync j hjb x r m O ho hrb z ell e hz hc hms
  · exact native_left_entries_vote_origins S P run hn hv hcol hb g hz0 hzb law labels proposer
      dg ini ownOrigin hrun pairing events calendar ini (Generic.dictOfTime _ cm) hac hK c hsnap
      (fun k hkb D hD => hkb.trans (hq D hD))

set_option backward.isDefEq.respectTransparency false in
/-- Native healed-source compatibility uses the shared selected adapter and native
votes. The bounded quarantine, service, catch-up and run premises remain explicit. -/
theorem native_healed_compatible_of_reset
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels)
    (_ : Compose.SelectedEventLaws tr H labels) (_ : Compose.TickCalendar labels)
    (cm : Time → Finset (Fin sp.n)) (βK : ℚ)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (_ : Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm))
    (_ : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g run.2.horizon)
    (_ : βK ≤ 1 / 2) (_ : 0 < sp.committeeSize)
    (_ : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ run.2.horizon → tr.awake y t)
    (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g run.2.horizon)
    (_ : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g run.2.horizon tr.projAC)
    (_ : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (a : Time) (_ : Healing.Growing.IsReset tr H g a) (_ : a ≤ run.2.horizon)
    (_ : sp.slot (AC.gbar g) + 3 ≤ sp.slot a)
    (B C : AC.Blk sp.n (List (FG.Att sp.n))) (s u : Nat)
    (_ : Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
      (Healing.Growing.healedOriginFloor sp a) B s run.2.horizon)
    (_ : Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
      (Healing.Growing.healedOriginFloor sp a) C u run.2.horizon),
    Compatible (tr.HonestBlocksAt H) B C := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync hcatch a reset hab hfloor B C s u hB hC
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy) run.2 hn
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  have highVotes := native_high_origin_votes_of_bounded_service S P run hn hv hcol hb hobs g
    law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync
  apply Generic.selected_healed_compatible_of_votes G src hrun calendar hac hK hcf hβ hpos
    hawake hsync hfloor ?_ ?_ hB hC
  · intro D j hD
    exact native_healed_votes_of_reset S P run hn hv hcol hb hobs g
      law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
      hcf hβ hpos hawake c hz0 hzb hsnap hq hsync hcatch a reset hab hfloor D j hD
  · intro x i j D x' i' j' D' ho hib ho' hib'
    apply Generic.selected_high_origins_compatible_geometry G src hrun hac hK
      ?_ ?_ ?_ ?_ ho hib ho' hib'
    · intro z q m O hO hqb
      exact Generic.selected_high_origin_committee_count_geometry G src hrun hac hcf hβ hpos
        hK.hsize hO hqb hz0 hzb hsnap (hrun.time_nonneg q) hqb
    · intro z q m O hO hqb
      exact Generic.selected_high_origin_committee_count_geometry G src hrun hac hcf hβ hpos
        hK.hsize hO hqb hz0 hzb hsnap (hz0.trans hzb) le_rfl
    · intro z q m O hO hqb
      apply projectedTrace_syncACAt_window S (fun n => (P n).toFGPolicy) run.2 hn hv _ hsync
      exact (AC.le_gbar g).trans (Healing.gbar_le_of_cutZ_le _
        (Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos hO hqb
          hz0 hzb hsnap))
    · intro z q m O hO hqb y k e hy hkb he hms
      obtain ⟨ell, hc⟩ := he
      exact highVotes k hkb z q m O hO hqb y ell e hy hc hms

set_option backward.isDefEq.respectTransparency false in
/-- Native cache certificates supply the honest fallback row for bounded
high-row provenance. This classification needs no network service premise. -/
theorem native_high_row_member {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run) (g : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels) (acIni)
    (_ : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (_ : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    (a T d : Time) (c : Nat) (_ : 0 ≤ d) (_ : d ≤ run.2.horizon)
    (_ : Healing.cutZ sp.toParams g ≤ d) (_ : 0 ≤ Healing.cutZ sp.toParams g)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : ∀ k, tr.time k ≤ T →
      Healing.Growing.ResetPremisesUpTo.InQuarantine sp g (tr.time k))
    (_ : Healing.drainTime sp a ≤ T)
    (y : Fin sp.n) (i : Nat) (_ : ∀ q < i, tr.time q ≤ d) (_ : y ∈ H d)
    (X : AC.Blk sp.n (List (FG.Att sp.n))) (_ : X ∈ (tr.state y i).fg.tree)
    (att : FG.Att sp.n) (_ : att ∈ X.fgPayload) (_ : att.val ∈ H d)
    (_ : Healing.Growing.HZ tr H g + 1 ≤ att.h),
    ∃ m < i, tr.AcceptAt y m X ∧ ∃ k < m, tr.SignAt att.val k att ∧
      ∃ D, (∃ q ≤ k, D ∈ (tr.state att.val q).fg.tree ∧
        ((tr.state att.val q).fg.σ D.root).Th = att.T) ∧
      ∃ w < k, ∃ C l O OV,
        Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
          (Healing.Growing.healedOriginFloor sp a) C l (tr.time w) ∧
        (∃ z, z ∈ H d ∧ z ∈ H (tr.time w) ∧
          (AC.ResultAt tr.projAC z w l O OV ∨ AC.OptimisticLockAt tr.projAC z w l O OV)) ∧
        Anc (tr.HonestBlocksAt H) D C ∧ Anc (tr.HonestBlocksAt H) C O := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing acIni hac hini a T d c
    hd hdb hzd hz0 hsnap hpre hdrain y i hi hy X hX att ha hav hah
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy) run.2 hn
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  apply Compose.Growing.selected_high_row_member_of_geometry G src
    (Simulation.projectedTrace_honest_blocks_coherent S (fun n => (P n).toFGPolicy)
      run.2 hn hv hcol) pairing hrun hac hini hd hdb hzd hz0 hsnap hpre hdrain
    ?_ hi hy hX ha hav hah
  intro v j hj hvd hng
  obtain ⟨Z, hZ, b, hb, hvb, hT⟩ := native_cache_honest_row S P run hn hv hb v j d hd
    (fun q hq => by simpa only [projectedTrace_time] using hj q hq) hvd (Or.inr rfl) hng
  exact ⟨Z, hZ, b, hb, fun hf => hvb (run.2.faultyAt_mono hdb hf), hT⟩

end Consensus.Goldilocks.Dynasty

end
