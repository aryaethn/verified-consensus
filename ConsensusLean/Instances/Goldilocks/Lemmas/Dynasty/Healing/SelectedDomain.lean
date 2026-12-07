module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftEntryOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedParticipation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedOrdinaryVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeededWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedLowFinal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeCatchRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRetention
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportJoined
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Joined
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen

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

set_option backward.isDefEq.respectTransparency false in
/-- Actual high-row provenance supplies honest sources below any predicate
covering its healed members. The source cut stays inside the reader prefix. -/
theorem native_rows_above {V : Type} [Fintype V] [DecidableEq V]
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
    (Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop)
    (_ : ∀ m < i, ∀ X, tr.AcceptAt y m X → ∀ att ∈ X.fgPayload, att.val ∈ H d →
      ∀ k < m, tr.SignAt att.val k att → ∀ w < k, ∀ C l O OV,
      Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
        (Healing.Growing.healedOriginFloor sp a) C l (tr.time w) →
      (∃ z, z ∈ H d ∧ z ∈ H (tr.time w) ∧
        (AC.ResultAt tr.projAC z w l O OV ∨ AC.OptimisticLockAt tr.projAC z w l O OV)) →
      Anc (tr.HonestBlocksAt H) C O → Q C l),
    Compose.RowsAbove (tr.upTo d) (H d)
      (fun D => ∃ C l, Q C l ∧ Anc (tr.HonestBlocksAt H) D C) y i
      (Healing.Growing.HZ tr H g + 1) := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing acIni hac hini a T d c
    hd hdb hzd hz0 hsnap hpre hdrain y i hi hy Q hQ
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy) run.2 hn
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  have coh := Simulation.projectedTrace_honest_blocks_coherent S
    (fun n => (P n).toFGPolicy) run.2 hn hv hcol
  have hst := Trace.upTo_state tr y hi
  refine Compose.rowsAbove_iff.mpr fun X hX att ha hav ⟨E, hE, hEr⟩ hh => ?_
  rw [hst] at hX hE hh
  obtain ⟨q, _, _, _, _, hEq, hqh⟩ := Generic.selected_observed_row_entry_of_geometry
    G src coh hrun hd le_rfl hdb hi hy hE hX ha hEr.symm hav
  have hah : Healing.Growing.HZ tr (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g + 1 ≤
      att.h := by
    rw [← hEq, hqh, hEr]
    exact hh
  obtain ⟨m, hmi, hA, k, hkm, hs, D, ⟨p, hpk, hD, hDT⟩,
      w, hwk, C, l, O, OV, hC, hO, hDC, hCO⟩ :=
    native_high_row_member S P run hn hv hcol hb g law labels proposer dg ini ownOrigin
      hrun pairing acIni hac hini a T d c hd hdb hzd hz0 hsnap hpre hdrain
      y i hi hy X hX att ha hav hah
  have hp : ∀ j < p, tr.time j ≤ d := fun j hj => hi j (by omega)
  refine ⟨D, ⟨C, l, hQ m hmi X hA att ha hav k hkm hs w hwk C l O OV hC hO hCO, hDC⟩,
    Compose.isHonestSource_iff.mpr ⟨att.val, hav, p, ?_, ?_⟩⟩
  · rw [Trace.upTo_state tr att.val hp]
    exact hD
  · rw [Trace.upTo_state tr att.val hp]
    exact hDT

set_option backward.isDefEq.respectTransparency false in
/-- Native quorum witnesses and bounded source transport instantiate the shared
seeded-witness geometry. The low seed and domain extensions remain actual witnesses. -/
theorem native_seeded_witness {V : Type} [Fintype V] [DecidableEq V]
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
    (Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop)
    (_ : ∀ m < i, ∀ X, tr.AcceptAt y m X → ∀ att ∈ X.fgPayload, att.val ∈ H d →
      ∀ k < m, tr.SignAt att.val k att → ∀ w < k, ∀ C l O OV,
      Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
        (Healing.Growing.healedOriginFloor sp a) C l (tr.time w) →
      (∃ z, z ∈ H d ∧ z ∈ H (tr.time w) ∧
        (AC.ResultAt tr.projAC z w l O OV ∨ AC.OptimisticLockAt tr.projAC z w l O OV)) →
      Anc (tr.HonestBlocksAt H) C O → Q C l)
    (B : AC.Blk sp.n (List (FG.Att sp.n))) (domain : Set (AC.Blk sp.n (List (FG.Att sp.n))))
    (_ : domain ⊆ (tr.state y i).fg.tree)
    (_ : ∀ C l, Q C l → Compatible (tr.HonestBlocksAt H) C B)
    (_ : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g →
      ∃ E ∈ domain, Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ E.root).h ∧
        Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F E ∧
        Compatible (tr.HonestBlocksAt H) E B)
    (_ : ∀ E C l X, Q C l → Anc (tr.HonestBlocksAt H) E C →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F E →
      X ∈ (tr.state y i).fg.tree → (tr.state y i).fg.Anc E X →
      ∃ W ∈ domain, Anc (tr.HonestBlocksAt H) E W)
    (_ : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B →
      ∃ W ∈ domain, Anc (tr.HonestBlocksAt H) B W),
    Anc (tr.HonestBlocksAt H) B (tr.state y i).fg.F ∨
      (Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B ∧
        ∃ W ∈ domain, Anc (tr.HonestBlocksAt H) B W ∧ (tr.state y i).fg.IsViable W) := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing acIni hac hini a T d c
    hd hdb hzd hz0 hsnap hpre hdrain y i hi hy Q hQ B domain hdom hGB hseed hlift htarget
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have coh := Simulation.projectedTrace_honest_blocks_coherent S
    (fun n => (P n).toFGPolicy) run.2 hn hv hcol
  have cache := G.cache y i d hd hdb hi hy
  have height := G.height y i d hd hdb hi hy
  have lift := G.lift_anc y i d hd hdb hi hy
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, d, hd, hi, hy, h⟩
  have hz : 1 ≤ Healing.Growing.HZ tr H g := by
    have hyz := hrun.antitone hzd hy
    have hmax : (tr.state y c).fg.hmax ≤ Healing.Growing.HZ tr H g := by
      refine le_csSup (((Set.finite_range fun v => (tr.state v c).fg.hmax).subset ?_).bddAbove)
        ⟨y, hyz, c, hsnap, rfl⟩
      rintro _ ⟨v, _, c', hc', rfl⟩
      obtain rfl := hc'.unique hsnap
      exact ⟨v, rfl⟩
    have hpos := G.hj_lt_hmax y c _ hz0 (hzd.trans hdb) hsnap.1 hyz
    exact (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hpos)).trans hmax
  have member : ∀ E ∈ (tr.state y i).fg.tree,
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ E.root).h →
      ∀ Z ∈ (tr.state y i).fg.tree, ∀ att ∈ Z.fgPayload, att.val ∈ H d → att.T = E.root →
      ∃ C l, Q C l ∧ Anc (tr.HonestBlocksAt H) E C := by
    intro E hE hh Z hZ att ha hav haT
    have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
      run.2 hn H run.2.horizon
    obtain ⟨q, _, _, _, _, hEq, hqh⟩ := Generic.selected_observed_row_entry_of_geometry
      G src coh hrun hd le_rfl hdb hi hy hE hZ ha haT hav
    have hah : Healing.Growing.HZ tr H g + 1 ≤ att.h := by
      rw [← hEq, hqh]
      exact hh
    obtain ⟨m, hmi, hA, k, hkm, hs, D, ⟨p, hpk, hD, hDT⟩,
        w, hwk, C, l, O, OV, hC, hO, hDC, hCO⟩ :=
      native_high_row_member S P run hn hv hcol hb g law labels proposer dg ini ownOrigin
        hrun pairing acIni hac hini a T d c hd hdb hzd hz0 hsnap hpre hdrain
        y i hi hy Z hZ att ha hav hah
    have hED := Compose.Growing.selected_source_link_of_geometry G coh hd hi hy hd hdb
      (fun j hj => hi j (by omega)) hav hE hD (hDT.trans haT)
    exact ⟨C, l, hQ m hmi Z hA att ha hav k hkm hs w hwk C l O OV hC hO hCO,
      hED.trans hDC⟩
  refine Compose.Growing.seeded_witness_of_geometry
    (A := AC.goldilocksAC (S.params (Model.pubOf run.1) hn) (List (FG.Att (Fintype.card V))))
    coh (tr.state y i).fg sub (fun _ _ h => (height _ _ h).1) lift
    cache.2.1 cache.2.2.1 (G.hj_lt_hmax y i d hd hdb hi hy) cache.2.2.2.2.2.1
    ?_ ?_ hdom hGB hseed hlift htarget
  · intro hh
    change Healing.Growing.HZ tr H g + 1 ≤ (tr.state y i).fg.hj at hh
    have self := G.J_self_entry y i d hd hdb hi hy
    change ((tr.state y i).fg.J = _ ∧ (tr.state y i).fg.hj = 0) ∨
      (((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj ∧ _) at self
    obtain ⟨hJh, _⟩ := self.resolve_left (by
      rintro ⟨_, hz⟩
      omega)
    have hng : (tr.state y i).fg.J.root ≠ S.genesisRoot := by
      intro he
      have hgen := (G.genesis y i d hd hdb hi hy).2.1
      rw [he] at hJh
      change ((tr.state y i).fg.σ S.genesisRoot).h = 1 at hgen
      omega
    obtain ⟨Z, hZ, att, ha, hav, haT⟩ := native_cache_honest_row S P run hn hv hb y i d hd
      (fun q hq => by simpa only [projectedTrace_time] using hi q hq) hy (Or.inl rfl) hng
    obtain ⟨C, l, hC, hJC⟩ := member _ cache.2.1 (hJh ▸ hh) Z hZ att ha
      (fun hf => hav (run.2.faultyAt_mono hdb hf)) haT
    exact ⟨hJh, C, l, hC, hJC⟩
  · intro W hB hW j hj0 hj1 hBj hjW
    change Healing.Growing.HZ tr H g + 1 ≤ j at hj0
    change ((tr.state y i).fg.σ B.root).h < j at hBj
    change j < ((tr.state y i).fg.σ W.root).h at hjW
    obtain ⟨E, hE, hEW, hEh, hET⟩ :=
      G.entry_at_height y i d hd hdb hi hy W hW j hj1 hjW.le
    change ((tr.state y i).fg.σ E.root).h = j at hEh
    obtain ⟨Z, hZ, att, ha, hav, _, haT⟩ := native_left_honest_row S P run hn hv hb y i d hd
      (fun q hq => by simpa only [projectedTrace_time] using hi q hq) hy hW hEW
      (by rw [hEh]; exact hjW)
    obtain ⟨C, l, hC, hEC⟩ := member E hE (by omega) Z hZ att ha
      (fun hf => hav (run.2.faultyAt_mono hdb hf)) (haT.trans hET)
    have hBE : (tr.state y i).fg.Anc B E := by
      have no : ¬ Anc (tr.HonestBlocksAt H) E B := fun h => by
        have hh : ((tr.state y i).fg.σ E.root).h ≤ ((tr.state y i).fg.σ B.root).h :=
          (height E B (lift E B h hB)).1
        omega
      rcases hGB C l hC with hCB | hBC
      · exact (no (hEC.trans hCB)).elim
      · rcases Anc.total coh hBC hEC with h | h
        · exact lift _ _ h hE
        · exact (no h).elim
    exact ⟨E, hE, hEW, hEh, hBE, C, l, hC, hEC⟩

set_option backward.isDefEq.respectTransparency false in
/-- A public native tick after continuous wakefulness is the reader's first
call at that clock. Joining is derived from the native restart history. -/
theorem native_first_call_of_awake {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {t b : Time}
    (hy : rho.key y ∉ rho.faultyAt t)
    (hp : (S.params (Model.pubOf E) hn).toParams.IsPublic t)
    (hb : b ≤ (S.params (Model.pubOf E) hn).ts
      (((S.params (Model.pubOf E) hn).slot t : Int) - 1))
    (hw : ∀ u, b ≤ u → u ≤ t → (projectedTrace S P rho hn).awake y u)
    (hbt : b ≤ t) :
    ∃ j l, (projectedTrace S P rho hn).projAC.CallAt y j l ∧
      l.call = .tick ∧ (projectedTrace S P rho hn).time j = t ∧
      ∀ k < j, (projectedTrace S P rho hn).time k = t →
        ¬ (projectedTrace S P rho hn).IsCall y k := by
  obtain ⟨j, x, due, hg⟩ :=
    Simulation.projectedTrace_tick_of_awake S P rho hn hv proposer dg hy hp (hw t hbt le_rfl)
  obtain ⟨i, hq⟩ := Simulation.nativeTrace_tick_origin S P rho hn hv
    (projectedTrace S P rho hn) (projectedTrace_node S P rho hn)
    (projectedTrace_time S P rho hn) (Simulation.projectedTrace_event S P rho hn)
    (projectedTrace_pos S P rho hn) (projectedTrace_label S P rho hn) _
    (Simulation.nativeEventLabels_tickCalendar S P rho hn hv _ proposer dg) hg
  obtain ⟨l, hc, hl, ht⟩ := Simulation.nativeTickQuery_first_call S P rho hn hv hq
  have ht' : (projectedTrace S P rho hn).time j = t := by
    rw [projectedTrace_time]
    exact ht
  have hc' := hc
  have joined := Simulation.projectedTrace_joined_of_awake S P rho hn hv hcol
    (ht' ▸ hy) (ht' ▸ hb) (fun u hu hut => hw u hu (ht' ▸ hut))
  have hj : AC.JoinedAt (Simulation.nativeACTrace S P rho hn) y t := by
    rw [← ht', projectedTrace_time, ← Simulation.nativeACTrace_time_eq S P rho hn j]
    apply (nativeACTrace_joined_state S P rho hn hv hc' ?_).mpr
    · simpa only [projectedTrace_projAC, Simulation.nativeACTrace_time_eq,
        projectedTrace_time] using joined
    · rintro ⟨l', hc'', hr⟩
      cases Option.some.inj (hc'.2.symm.trans hc''.2)
      rw [hl] at hr
      cases hr
  obtain ⟨⟨l, hc, hl, ht⟩, hfirst⟩ :=
    Simulation.projectedTrace_tick_first_call S P rho hn hv proposer dg hg hj
  exact ⟨j, l, hc, hl, ht, hfirst⟩

set_option backward.isDefEq.respectTransparency false in
/-- A healthy-prefix public tick pays the seed relay deadline before a later
reader. Continuous wakefulness bounds every restart through the actual call. -/
theorem native_paid_call_of_awake {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {i : Nat} {q b a g : Time}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    (hp : (S.params (Model.pubOf E) hn).toParams.IsPublic q)
    (hb : b ≤ (S.params (Model.pubOf E) hn).ts
      (((S.params (Model.pubOf E) hn).slot q : Int) - 1))
    (hw : ∀ u, b ≤ u → u ≤ q → (projectedTrace S P rho hn).awake y u)
    (hdelay : max (max a g) b + (S.params (Model.pubOf E) hn).Δ ≤ q)
    (hqi : q < (projectedTrace S P rho hn).time i) :
    ∃ j < i, (projectedTrace S P rho hn).IsCall y j ∧
      (projectedTrace S P rho hn).deadline y j (max a g)
        (S.params (Model.pubOf E) hn).Δ ≤ (projectedTrace S P rho hn).time j := by
  have hbt : b ≤ q := (le_max_right (max a g) b).trans
    ((le_add_of_nonneg_right (S.params (Model.pubOf E) hn).toParams.hΔ.le).trans hdelay)
  have hyq : rho.key y ∉ rho.faultyAt q := fun hf => hy (rho.faultyAt_mono hqi.le hf)
  obtain ⟨j, l, hc, _, ht, _⟩ :=
    native_first_call_of_awake S P rho hn hv hcol proposer dg hyq hp hb hw hbt
  have hj : j < i := by
    by_contra! h
    have := Simulation.projectedTrace_time_mono S P rho hn hv h
    rw [ht] at this
    exact (not_lt_of_ge this hqi).elim
  refine ⟨j, hj, ⟨.ac l, Compose.projAC_callAt.mp hc⟩, ?_⟩
  have hrs : ∀ k ≤ j, (projectedTrace S P rho hn).RestartAt y k →
      (projectedTrace S P rho hn).time k ≤ b := by
    intro k hkj hr
    have hkq : (projectedTrace S P rho hn).time k ≤ q :=
      ht ▸ Simulation.projectedTrace_time_mono S P rho hn hv hkj
    by_contra! hbk
    obtain ⟨lk, hck, hlk⟩ := hr
    have hnative := (Simulation.nativeACTrace_callAt S P rho hn y k lk).mpr
      ((projectedTrace_callAt S P rho hn y k _).mp hck)
    obtain ⟨r, t, he, _, htime⟩ :=
      Simulation.nativeACTrace_restart_origin S P rho hn ⟨lk, hnative, hlk⟩
    have hkt : (projectedTrace S P rho hn).time k = t := by
      simpa only [Simulation.nativeACTrace_time_eq, projectedTrace_time] using htime
    obtain ⟨_, _, hs⟩ := hv.restart_at_wake _ _ (List.mem_of_getElem? he)
    have ha := ((Simulation.nativeTrace_awake_iff S P rho hn y (t - 1)).mp
      ((projectedTrace_awake S P rho hn y (t - 1)).mp
        (hw _ (Int.le_sub_one_of_lt (hkt ▸ hbk))
          ((sub_one_lt t).le.trans (hkt ▸ hkq))))).1
    rw [hs] at ha
    cases ha
  exact (Compose.deadline_le_of_restarts hrs (max a g) _).trans (ht ▸ hdelay)

set_option backward.isDefEq.respectTransparency false in
/-- An actual reset seed reaches a low reader once an earlier call has paid
its relay deadline. Native catch-up covers seeds accepted before synchrony. -/
theorem native_low_reset_seed_held {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) (hnet : run.2.log.PSync run.2.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ run.2.horizon →
      u ≤ max g 0 + run.1.ΔAC - 1 → v ∉ run.2.faultyAt u → run.1.awake v u = true) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels) (acIni)
    (_ : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (_ : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    (a d ΔF hold : Time) (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.IsReset tr H g a) (_ : a ≤ run.2.horizon)
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g a)
    (_ : Generic.Service tr H g ΔF run.2.horizon hold)
    (y : Fin sp.n) (i : Nat) (_ : 0 ≤ d) (_ : d ≤ run.2.horizon)
    (_ : tr.time i ≤ d) (_ : y ∈ H d)
    (_ : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g)
    (_ : ∃ k < i, tr.IsCall y k ∧ tr.deadline y k (max a g) sp.Δ ≤ tr.time k)
    (_ : AC.gbar g + 2 * sp.Δ ≤ tr.time i),
    ∃ x r m O, Healing.Growing.HighOrigin tr H g x r m O ∧ tr.time r ≤ a ∧
      m ≤ sp.slot a ∧ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F O ∧
      O ∈ (tr.state y i).fg.tree := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing acIni hac hini a d ΔF hold c
    hz0 hzb hsnap reset hab hq hsvc y i hd hdb hid hy hlow hcall hcatchTime
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have hi : ∀ k < i, tr.time k ≤ d := fun k hk => (hrun.time_mono hk.le).trans hid
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn H run.2.horizon
  obtain ⟨x, r, m, O, ho, hr, hm⟩ := Generic.selected_reset_seed_of_geometry G src pairing
    hrun hac hini hz0 hzb hsnap reset hab hq
  have hFO := Generic.selected_low_finalized_below_origin_geometry G src hrun
    (nativeChainAccountabilityFacts S P run hn hv hcol hobs _) hd hdb hi hy hlow ho
    (hr.trans hab)
  refine ⟨x, r, m, O, ho, hr, hm, hFO, ?_⟩
  apply Generic.held_of_relay_at_with hrun hsvc
    (Simulation.projectedTrace_catchRun S (fun n => (P n).toFGPolicy) run.2 hn
      hv hcol hnet hawake) (hrun.time_nonneg r)
    (hrun.antitone (le_max_right _ _) ho.1) (hrun.antitone hid hy)
    (Generic.selected_high_origin_mem_of_geometry G src hrun ho (hr.trans hab))
    (fun k hk => hrun.time_mono hk.le)
    (Simulation.projectedTrace_genesis_held S (fun n => (P n).toFGPolicy) run.2 hn y i)
    (fun k hk ha => Simulation.projectedTrace_accepted_mem S
      (fun n => (P n).toFGPolicy) run.2 hn hk ha)
    (fun k hk => (G.F_mono y i d hd hdb hi hy k hk).trans hFO) ?_ hcatchTime
  obtain ⟨k, hk, hc, hdl⟩ := hcall
  refine ⟨k, hk, hc, le_trans ?_ hdl⟩
  unfold RunTrace.deadline
  cases tr.lastWake y k with
  | bot => exact add_le_add (max_le_max hr le_rfl) le_rfl
  | coe w => exact add_le_add (max_le_max (max_le_max hr le_rfl) le_rfl) le_rfl

set_option backward.isDefEq.respectTransparency false in
/-- Healthy-prefix wakefulness discharges the earlier paid-call input to
actual reset-seed transport, with no reset-seed heldness premise. -/
theorem native_low_reset_seed_held_of_awake {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) (hnet : run.2.log.PSync run.2.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ run.2.horizon →
      u ≤ max g 0 + run.1.ΔAC - 1 → v ∉ run.2.faultyAt u → run.1.awake v u = true) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels) (acIni)
    (_ : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (_ : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    (a d ΔF hold : Time) (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.IsReset tr H g a) (_ : a ≤ run.2.horizon)
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g a)
    (_ : Generic.Service tr H g ΔF run.2.horizon hold)
    (y : Fin sp.n) (i : Nat) (_ : 0 ≤ d) (_ : d ≤ run.2.horizon)
    (_ : tr.time i ≤ d) (_ : y ∈ H d)
    (_ : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g)
    (q b : Time) (_ : sp.toParams.IsPublic q)
    (_ : b ≤ sp.ts ((sp.slot q : Int) - 1))
    (_ : ∀ u, b ≤ u → u ≤ q → tr.awake y u)
    (_ : max (max a g) b + sp.Δ ≤ q) (_ : q < tr.time i)
    (_ : AC.gbar g + 2 * sp.Δ ≤ tr.time i),
    ∃ x r m O, Healing.Growing.HighOrigin tr H g x r m O ∧ tr.time r ≤ a ∧
      m ≤ sp.slot a ∧ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F O ∧
      O ∈ (tr.state y i).fg.tree := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing acIni hac hini a d ΔF hold c
    hz0 hzb hsnap reset hab hq hsvc y i hd hdb hid hy hlow q b hpub hb hw hdelay hqi hcatch
  apply native_low_reset_seed_held S P run hn hv hcol hobs g hnet hawake law labels proposer dg
    ini ownOrigin hrun pairing acIni hac hini a d ΔF hold c hz0 hzb hsnap reset hab hq hsvc
    y i hd hdb hid hy hlow ?_ hcatch
  exact native_paid_call_of_awake S (fun n => (P n).toFGPolicy) run.2 hn hv hcol
    proposer dg (hrun.antitone hid hy) hpub hb hw hdelay hqi

set_option backward.isDefEq.respectTransparency false in
/-- A held reset seed and covered post-drain rows give full-tree viability.
The seed's height is transported from its actual high-origin store; the full
held tree discharges both domain-extension obligations. -/
theorem native_seeded_viable_of_seed {V : Type} [Fintype V] [DecidableEq V]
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
    (Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop)
    (_ : ∀ m < i, ∀ X, tr.AcceptAt y m X → ∀ att ∈ X.fgPayload, att.val ∈ H d →
      ∀ k < m, tr.SignAt att.val k att → ∀ w < k, ∀ C l O OV,
      Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
        (Healing.Growing.healedOriginFloor sp a) C l (tr.time w) →
      (∃ z, z ∈ H d ∧ z ∈ H (tr.time w) ∧
        (AC.ResultAt tr.projAC z w l O OV ∨ AC.OptimisticLockAt tr.projAC z w l O OV)) →
      Anc (tr.HonestBlocksAt H) C O → Q C l)
    (B : AC.Blk sp.n (List (FG.Att sp.n))) (_ : B ∈ (tr.state y i).fg.tree)
    (_ : ∀ C l, Q C l → Compatible (tr.HonestBlocksAt H) C B)
    (_ : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g →
      ∃ x r m O, Healing.Growing.HighOrigin tr H g x r m O ∧
        tr.time r ≤ run.2.horizon ∧ O ∈ (tr.state y i).fg.tree ∧
        Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F O ∧
        Compatible (tr.HonestBlocksAt H) O B),
    Anc (tr.HonestBlocksAt H) B (tr.state y i).fg.F ∨
      (Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B ∧
        ∃ W ∈ (tr.state y i).fg.tree,
          Anc (tr.HonestBlocksAt H) B W ∧ (tr.state y i).fg.IsViable W) := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing acIni hac hini a T d c
    hd hdb hzd hz0 hsnap hpre hdrain y i hi hy Q hQ B hB hcomp hseed
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn H run.2.horizon
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, d, hd, hi, hy, h⟩
  apply native_seeded_witness S P run hn hv hcol hb g law labels proposer dg ini ownOrigin
    hrun pairing acIni hac hini a T d c hd hdb hzd hz0 hsnap hpre hdrain y i hi hy Q hQ
    B (tr.state y i).fg.tree (fun _ h => h) hcomp
  · intro hlow
    obtain ⟨x, r, m, O, ho, hr, hO, hFO, hOB⟩ := hseed hlow
    exact ⟨O, hO, Generic.selected_high_of_ancestor_geometry G src hrun ho hr
      hd hdb hi hy hO .refl, hFO, hOB⟩
  · intro E C l X _ _ _ hX hEX
    exact ⟨X, hX, hEX.mono sub⟩
  · intro _
    exact ⟨B, hB, .refl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Native awake reset transport supplies the full-tree viability seed.
Only service, covered-row compatibility and compatibility with high origins
through the reset time remain; no seed heldness or domain lift is assumed. -/
theorem native_seeded_viable_of_reset {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) (hnet : run.2.log.PSync run.2.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ run.2.horizon →
      u ≤ max g 0 + run.1.ΔAC - 1 → v ∉ run.2.faultyAt u → run.1.awake v u = true) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels) (acIni)
    (_ : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (_ : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    (a T d ΔF hold : Time) (c : Nat) (_ : 0 ≤ d) (_ : d ≤ run.2.horizon)
    (_ : Healing.cutZ sp.toParams g ≤ d) (_ : 0 ≤ Healing.cutZ sp.toParams g)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : ∀ k, tr.time k ≤ T →
      Healing.Growing.ResetPremisesUpTo.InQuarantine sp g (tr.time k))
    (_ : Healing.drainTime sp a ≤ T)
    (_ : Healing.Growing.IsReset tr H g a) (_ : a ≤ run.2.horizon)
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g a)
    (_ : Generic.Service tr H g ΔF run.2.horizon hold)
    (y : Fin sp.n) (i : Nat) (_ : tr.time i ≤ d) (_ : y ∈ H d)
    (q b : Time) (_ : sp.toParams.IsPublic q)
    (_ : b ≤ sp.ts ((sp.slot q : Int) - 1))
    (_ : ∀ u, b ≤ u → u ≤ q → tr.awake y u)
    (_ : max (max a g) b + sp.Δ ≤ q) (_ : q < tr.time i)
    (_ : AC.gbar g + 2 * sp.Δ ≤ tr.time i)
    (Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop)
    (_ : ∀ m < i, ∀ X, tr.AcceptAt y m X → ∀ att ∈ X.fgPayload, att.val ∈ H d →
      ∀ k < m, tr.SignAt att.val k att → ∀ w < k, ∀ C l O OV,
      Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
        (Healing.Growing.healedOriginFloor sp a) C l (tr.time w) →
      (∃ z, z ∈ H d ∧ z ∈ H (tr.time w) ∧
        (AC.ResultAt tr.projAC z w l O OV ∨ AC.OptimisticLockAt tr.projAC z w l O OV)) →
      Anc (tr.HonestBlocksAt H) C O → Q C l)
    (B : AC.Blk sp.n (List (FG.Att sp.n))) (_ : B ∈ (tr.state y i).fg.tree)
    (_ : ∀ C l, Q C l → Compatible (tr.HonestBlocksAt H) C B)
    (_ : ∀ x r m O, Healing.Growing.HighOrigin tr H g x r m O → tr.time r ≤ a →
      Compatible (tr.HonestBlocksAt H) O B),
    Anc (tr.HonestBlocksAt H) B (tr.state y i).fg.F ∨
      (Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B ∧
        ∃ W ∈ (tr.state y i).fg.tree,
          Anc (tr.HonestBlocksAt H) B W ∧ (tr.state y i).fg.IsViable W) := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing acIni hac hini a T d ΔF hold c
    hd hdb hzd hz0 hsnap hpre hdrain reset hab hq hsvc y i hid hy q b hpub hjoin hw hdelay
    hqi hcatch Q hQ B hB hcomp hhigh
  have hi := fun k (hk : k < i) => (hrun.time_mono hk.le).trans hid
  apply native_seeded_viable_of_seed S P run hn hv hcol hb g law labels proposer dg ini
    ownOrigin hrun pairing acIni hac hini a T d c hd hdb hzd hz0 hsnap hpre hdrain
    y i hi hy Q hQ B hB hcomp
  intro hlow
  obtain ⟨x, r, m, O, ho, hr, _, hFO, hO⟩ :=
    native_low_reset_seed_held_of_awake S P run hn hv hcol hobs g hnet hawake law labels
      proposer dg ini ownOrigin hrun pairing acIni hac hini a d ΔF hold c hz0
      (hzd.trans hdb) hsnap reset hab hq hsvc y i hd hdb hid hy hlow q b hpub hjoin hw
      hdelay hqi hcatch
  exact ⟨x, r, m, O, ho, hr.trans hab, hO, hFO, hhigh x r m O ho hr⟩

set_option backward.isDefEq.respectTransparency false in
/-- A reset seed held at an earlier paid public call is frozen at the later
vote. Acceptance provenance and native AC pairing supply the actual
pre-freeze receipt used by the shared voter-tree theorem. -/
theorem native_low_reset_seed_frozen_of_awake {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) (hnet : run.2.log.PSync run.2.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ run.2.horizon →
      u ≤ max g 0 + run.1.ΔAC - 1 → v ∉ run.2.faultyAt u → run.1.awake v u = true) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels) (acIni)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (a ΔF hold : Time) (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.IsReset tr H g a) (_ : a ≤ run.2.horizon)
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g a)
    (_ : Generic.Service tr H g ΔF run.2.horizon hold)
    (y : Fin sp.n) (i j s : Nat) (ell : ACLabel (goldilocksNode sp))
    (e : AC.Em sp (List (FG.Att sp.n)))
    (_ : y ∈ H (tr.time i)) (_ : AC.CastAt tr.projAC y i ell e)
    (_ : e.msg.slot = s + 1) (_ : tr.time i ≤ run.2.horizon)
    (_ : j < i) (_ : tr.time j < sp.ts s + 3 * sp.Δ)
    (_ : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g)
    (q b : Time) (_ : sp.toParams.IsPublic q)
    (_ : b ≤ sp.ts ((sp.slot q : Int) - 1))
    (_ : ∀ u, b ≤ u → u ≤ q → tr.awake y u)
    (_ : max (max a g) b + sp.Δ ≤ q) (_ : q < tr.time j)
    (_ : AC.gbar g + 2 * sp.Δ ≤ tr.time j)
    (_ : ∀ x r m O, Healing.Growing.HighOrigin tr H g x r m O → tr.time r ≤ a →
      Anc (tr.HonestBlocksAt H) ell.frame.F O),
    ∃ x r m O, Healing.Growing.HighOrigin tr H g x r m O ∧ tr.time r ≤ a ∧
      m ≤ sp.slot a ∧ O ∈ AC.voterBlockTree sp e.readPoint ell.frame (s + 1) := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing acIni hac a ΔF hold c hz0 hzb
    hsnap reset hab hq hsvc y i j s ell e hy hc hs hib hji hjfreeze hlow q b hpub hjoin hw
    hdelay hqj hcatch hF
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have hjb := (hrun.time_mono hji.le).trans hib
  have hyj := hrun.antitone (hrun.time_mono hji.le) hy
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have hlowj := (G.hj_mono y i (tr.time i) (hrun.time_nonneg i) hib
    (fun k hk => hrun.time_mono hk.le) hy j hji.le).trans hlow
  obtain ⟨x, r, m, O, ho, hr, hm, _, hO⟩ :=
    native_low_reset_seed_held_of_awake S P run hn hv hcol hobs g hnet hawake law labels
      proposer dg ini ownOrigin hrun pairing acIni hac.localRun hac.vstart a (tr.time j)
      ΔF hold c hz0 hzb hsnap reset hab hq hsvc y j (hrun.time_nonneg j) hjb le_rfl hyj
      hlowj q b hpub hjoin hw hdelay hqj hcatch
  have acc : AC.AcceptedBefore tr.projAC y O
      ((S.params (Model.pubOf run.1) hn).ts s + 3 * (S.params (Model.pubOf run.1) hn).Δ) := by
    have pre := hrun.upTo (hrun.time_nonneg j)
    have hOj : O ∈ ((tr.upTo (tr.time j)).state y j).fg.tree := by
      rwa [RunTrace.upTo_state_of_le hrun.time_mono le_rfl]
    rcases Compose.tree_casesWith pre hyj hOj with hg | ⟨k, hkj, hk⟩
    · exact Or.inl (congrArg (·.root) hg)
    · obtain ⟨lk, hck, hlk, _⟩ := Compose.accept_nextWith pairing pre hyj hk
      obtain ⟨htk, hck⟩ := (Trace.upTo_callAt tr).mp hck
      exact Or.inr ⟨k + 1, ⟨lk, Compose.projAC_callAt.mpr hck, hlk⟩,
        htk.trans_lt hjfreeze⟩
  refine ⟨x, r, m, O, ho, hr, hm, ?_⟩
  exact Compose.Growing.SleepyKernel.accepted_voter_tree_at hac hy hc hs
    ⟨y, j, tr.time j, hrun.time_nonneg j, fun k hk => hrun.time_mono hk.le, hyj, hO⟩
    acc (hF x r m O ho hr)

set_option backward.isDefEq.respectTransparency false in
/-- Frozen reset transport supplies the low seed of the actual voter-domain
witness. Covered members and the target supply their frozen descendants;
no frozen seed or arbitrary-domain extension premise remains. -/
theorem native_seeded_vote_witness_of_reset {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) (hnet : run.2.log.PSync run.2.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ run.2.horizon →
      u ≤ max g 0 + run.1.ΔAC - 1 → v ∉ run.2.faultyAt u → run.1.awake v u = true) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels) (acIni)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (a T ΔF hold : Time) (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : ∀ k, tr.time k ≤ T →
      Healing.Growing.ResetPremisesUpTo.InQuarantine sp g (tr.time k))
    (_ : Healing.drainTime sp a ≤ T)
    (_ : Healing.Growing.IsReset tr H g a) (_ : a ≤ run.2.horizon)
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g a)
    (_ : Generic.Service tr H g ΔF run.2.horizon hold)
    (y : Fin sp.n) (i j s : Nat) (ell : ACLabel (goldilocksNode sp))
    (e : AC.Em sp (List (FG.Att sp.n)))
    (_ : y ∈ H (tr.time i)) (_ : AC.CastAt tr.projAC y i ell e)
    (_ : e.msg.slot = s + 1) (_ : tr.time i ≤ run.2.horizon)
    (_ : Healing.cutZ sp.toParams g ≤ tr.time i)
    (_ : j < i) (_ : tr.time j < sp.ts s + 3 * sp.Δ)
    (q b : Time) (_ : sp.toParams.IsPublic q)
    (_ : b ≤ sp.ts ((sp.slot q : Int) - 1))
    (_ : ∀ u, b ≤ u → u ≤ q → tr.awake y u)
    (_ : max (max a g) b + sp.Δ ≤ q) (_ : q < tr.time j)
    (_ : AC.gbar g + 2 * sp.Δ ≤ tr.time j)
    (Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop)
    (_ : ∀ m < i, ∀ X, tr.AcceptAt y m X → ∀ att ∈ X.fgPayload,
      att.val ∈ H (tr.time i) → ∀ k < m, tr.SignAt att.val k att →
      ∀ w < k, ∀ C l O OV,
      Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
        (Healing.Growing.healedOriginFloor sp a) C l (tr.time w) →
      (∃ z, z ∈ H (tr.time i) ∧ z ∈ H (tr.time w) ∧
        (AC.ResultAt tr.projAC z w l O OV ∨ AC.OptimisticLockAt tr.projAC z w l O OV)) →
      Anc (tr.HonestBlocksAt H) C O → Q C l)
    (B : AC.Blk sp.n (List (FG.Att sp.n)))
    (_ : ∀ C l, Q C l → Compatible (tr.HonestBlocksAt H) C B)
    (_ : ∀ x r m O, Healing.Growing.HighOrigin tr H g x r m O → tr.time r ≤ a →
      Anc (tr.HonestBlocksAt H) ell.frame.F O ∧ Compatible (tr.HonestBlocksAt H) O B)
    (_ : ∀ C l, Q C l → Anc (tr.HonestBlocksAt H) ell.frame.F C →
      ∃ W ∈ AC.voterBlockTree sp e.readPoint ell.frame (s + 1),
        Anc (tr.HonestBlocksAt H) C W)
    (_ : Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ W ∈ AC.voterBlockTree sp e.readPoint ell.frame (s + 1),
        Anc (tr.HonestBlocksAt H) B W),
    Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
      (Anc (tr.HonestBlocksAt H) ell.frame.F B ∧
        ∃ W ∈ AC.voterBlockTree sp e.readPoint ell.frame (s + 1),
          Anc (tr.HonestBlocksAt H) B W ∧ (tr.state y i).fg.IsViable W) := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing acIni hac a T ΔF hold c hz0 hzb
    hsnap hpre hdrain reset hab hq hsvc y i j s ell e hy hc hs hib hzi hji hjfreeze q b
    hpub hjoin hw hdelay hqj hcatch Q hQ B hcomp hhigh hfrozen htarget
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn H run.2.horizon
  have hfr : ell.frame = Goldilocks.Node.frame (tr.state y i) :=
    (hrun.cutLaw y i _ (Compose.projAC_callAt.mp hc.1) hy).1
  have dom : AC.voterBlockTree (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame
      (s + 1) ⊆ (tr.state y i).fg.tree := by
    intro W hW
    have := hW.1
    rw [hfr] at this
    exact this.1
  have hi := fun k (hk : k < i) => hrun.time_mono hk.le
  have result := native_seeded_witness S P run hn hv hcol hb g law labels proposer dg ini
    ownOrigin hrun pairing acIni hac.localRun hac.vstart a T (tr.time i) c
    (hrun.time_nonneg i) hib hzi hz0 hsnap hpre hdrain y i hi hy Q hQ B
    (AC.voterBlockTree (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame (s + 1)) dom
    hcomp
  have hseed : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g →
      ∃ O ∈ AC.voterBlockTree (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame (s + 1),
        Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ O.root).h ∧
        Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F O ∧
        Compatible (tr.HonestBlocksAt H) O B := by
    intro hlow
    obtain ⟨x, r, m, O, ho, hr, _, hO⟩ := native_low_reset_seed_frozen_of_awake
      S P run hn hv hcol hobs g hnet hawake law labels proposer dg ini ownOrigin hrun
      pairing acIni hac a ΔF hold c hz0 hzb hsnap reset hab hq hsvc y i j s ell e
      hy hc hs hib hji hjfreeze hlow q b hpub hjoin hw hdelay hqj hcatch
      (fun x r m O ho hr => (hhigh x r m O ho hr).1)
    have hFO := (hhigh x r m O ho hr).1
    rw [hfr] at hFO
    exact ⟨O, hO, Generic.selected_high_of_ancestor_geometry G src hrun ho (hr.trans hab)
      (hrun.time_nonneg i) hib hi hy (dom hO) .refl, hFO, (hhigh x r m O ho hr).2⟩
  have h := result hseed (fun E C l X hC hEC hFE _ _ => by
    have hFC := hFE.trans hEC
    change Anc (tr.HonestBlocksAt H) (Goldilocks.Node.frame (tr.state y i)).F C at hFC
    rw [← hfr] at hFC
    obtain ⟨W, hW, hCW⟩ := hfrozen C l hC hFC
    exact ⟨W, hW, hEC.trans hCW⟩) (by
      intro hFB
      change Anc (tr.HonestBlocksAt H) (Goldilocks.Node.frame (tr.state y i)).F B at hFB
      rw [← hfr] at hFB
      exact htarget hFB)
  have hframeF : ell.frame.F = (tr.state y i).fg.F := by
    rw [hfr, Goldilocks.Node.frame_eq, Store.toFrame_F]
  simpa only [hframeF] using h

set_option backward.isDefEq.respectTransparency false in
/-- Native reset viability at a vote from timely honest receipts of descendants.
The receipt suppliers replace frozen-domain premises for both covered members
and the target; the viable-tree conclusion consumes the actual seeded witness. -/
theorem native_seeded_vote_frame_of_receipts {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g : Time) (hnet : run.2.log.PSync run.2.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ run.2.horizon →
      u ≤ max g 0 + run.1.ΔAC - 1 → v ∉ run.2.faultyAt u → run.1.awake v u = true) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels) (acIni)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (a T ΔF hold : Time) (c : Nat)
    (_ : 0 ≤ Healing.cutZ sp.toParams g) (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : ∀ k, tr.time k ≤ T →
      Healing.Growing.ResetPremisesUpTo.InQuarantine sp g (tr.time k))
    (_ : Healing.drainTime sp a ≤ T)
    (_ : Healing.Growing.IsReset tr H g a) (_ : a ≤ run.2.horizon)
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g a)
    (_ : Generic.Service tr H g ΔF run.2.horizon hold)
    (_ : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g run.2.horizon tr.projAC)
    (y : Fin sp.n) (i j s : Nat) (ell : ACLabel (goldilocksNode sp))
    (e : AC.Em sp (List (FG.Att sp.n)))
    (_ : y ∈ H (tr.time i)) (_ : AC.CastAt tr.projAC y i ell e)
    (_ : e.msg.slot = s + 1) (_ : tr.time i ≤ run.2.horizon)
    (_ : Healing.cutZ sp.toParams g ≤ tr.time i)
    (_ : j < i) (_ : tr.time j < sp.ts s + 3 * sp.Δ)
    (q b : Time) (_ : sp.toParams.IsPublic q)
    (_ : b ≤ sp.ts ((sp.slot q : Int) - 1))
    (_ : ∀ u, b ≤ u → u ≤ q → tr.awake y u)
    (_ : max (max a g) b + sp.Δ ≤ q) (_ : q < tr.time j)
    (_ : AC.gbar g + 2 * sp.Δ ≤ tr.time j)
    (Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop)
    (_ : ∀ m < i, ∀ X, tr.AcceptAt y m X → ∀ att ∈ X.fgPayload,
      att.val ∈ H (tr.time i) → ∀ k < m, tr.SignAt att.val k att →
      ∀ w < k, ∀ C l O OV,
      Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
        (Healing.Growing.healedOriginFloor sp a) C l (tr.time w) →
      (∃ z, z ∈ H (tr.time i) ∧ z ∈ H (tr.time w) ∧
        (AC.ResultAt tr.projAC z w l O OV ∨ AC.OptimisticLockAt tr.projAC z w l O OV)) →
      Anc (tr.HonestBlocksAt H) C O → Q C l)
    (B : AC.Blk sp.n (List (FG.Att sp.n)))
    (_ : ∀ C l, Q C l → Compatible (tr.HonestBlocksAt H) C B)
    (_ : ∀ x r m O, Healing.Growing.HighOrigin tr H g x r m O → tr.time r ≤ a →
      Anc (tr.HonestBlocksAt H) ell.frame.F O ∧ Compatible (tr.HonestBlocksAt H) O B)
    (_ : ∀ C l, Q C l → Anc (tr.HonestBlocksAt H) ell.frame.F C →
      ∃ x k W, x ∈ H (tr.time k) ∧ tr.projAC.AcceptAt x k W ∧
        g ≤ tr.time k ∧ tr.time k ≤ run.2.horizon ∧
        tr.time k < sp.ts s + 2 * sp.Δ ∧ Anc (tr.HonestBlocksAt H) C W)
    (_ : Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ x k W, x ∈ H (tr.time k) ∧ tr.projAC.AcceptAt x k W ∧
        g ≤ tr.time k ∧ tr.time k ≤ run.2.horizon ∧
        tr.time k < sp.ts s + 2 * sp.Δ ∧ Anc (tr.HonestBlocksAt H) B W),
    B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ell.frame.F := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing acIni hac a T ΔF hold c hz0 hzb
    hsnap hpre hdrain reset hab hq hsvc hsync y i j s ell e hy hc hs hib hzi hji hjfreeze
    q b hpub hjoin hw hdelay hqj hcatch Q hQ B hcomp hhigh hmembers htarget
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have frozen := fun C W x k hx hacc hg hkb hkt
      (hFC : Anc (tr.HonestBlocksAt H) ell.frame.F C)
      (hCW : Anc (tr.HonestBlocksAt H) C W) =>
    Generic.selected_relay_mem_voterBlockTree_at hrun hac.localRun hac.vstart hkt hy hc
      (by omega : s + 1 ≤ e.msg.slot) (hFC.trans hCW)
      (fun hd => hsync.2 x k W hx hacc hg hkb y i ell hy hc.1 hd (hFC.trans hCW))
  have witness := native_seeded_vote_witness_of_reset S P run hn hv hcol hb hobs g hnet
    hawake law
    labels proposer dg ini ownOrigin hrun pairing acIni hac a T ΔF hold c hz0 hzb hsnap
    hpre hdrain reset hab hq hsvc y i j s ell e hy hc hs hib hzi hji hjfreeze q b hpub
    hjoin hw hdelay hqj hcatch Q hQ B hcomp hhigh (by
      intro C l hC hFC
      obtain ⟨x, k, W, hx, hacc, hg, hkb, hkt, hCW⟩ := hmembers C l hC hFC
      exact ⟨W, by simpa only [hs] using frozen C W x k hx hacc hg hkb hkt hFC hCW, hCW⟩)
    (by
      intro hFB
      obtain ⟨x, k, W, hx, hacc, hg, hkb, hkt, hBW⟩ := htarget hFB
      exact ⟨W, by simpa only [hs] using frozen B W x k hx hacc hg hkb hkt hFB hBW, hBW⟩)
  rcases witness with h | ⟨hFB, W, hW, hBW, hviable⟩
  · exact Or.inr h
  left
  rw [← hs] at hW ⊢
  exact Generic.selected_vote_viable_of_descendant_geometry
    (heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol)
    (Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
      run.2 hn _ run.2.horizon)
    hrun hac.localRun hac.vstart hy hib hc hFB hW hBW hviable

end Consensus.Goldilocks.Dynasty

end
