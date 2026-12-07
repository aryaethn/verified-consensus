module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedCounts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedParticipation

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

end Consensus.Goldilocks.Dynasty
end
