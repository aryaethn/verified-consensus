module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedCounts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedParticipation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedOrdinaryVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSourceCompare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow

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

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary fast-source induction supplies earlier target votes locally,
so chronological comparison needs no earlier-vote or high-vote premise. The
seed is a genuinely older high origin, not a reset-dependent compatibility fact. -/
theorem native_fast_source_compatible_high_before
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
    (∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ) →
    ∀ B C s, Compose.Growing.OriginWithin tr H C s b →
    Anc (tr.HonestBlocksAt H) B C → Healing.cutZ sp.toParams g ≤ sp.ts s →
    ∀ w q D CV, w ∈ H (tr.time q) → AC.FastLockAt tr.projAC w q s D CV →
    Anc (tr.HonestBlocksAt H) B D →
    ∀ x₀ r₀ m₀ O₀, Healing.Growing.HighOrigin tr H g x₀ r₀ m₀ O₀ →
    tr.time r₀ ≤ b → tr.time r₀ < sp.ts (s + 1 : Nat) → m₀ < s →
    ∀ i x r m O, tr.time i ≤ b → r < i →
    Healing.Growing.HighOrigin tr H g x r m O → tr.time r ≤ b →
      Compatible (tr.HonestBlocksAt H) B O := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync hcatch B C s hC hBC hcut
    w q D CV hw hfast hBD x₀ r₀ m₀ O₀ ho₀ hr₀b hr₀t hm₀
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn b hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn H b
  have high := native_high_origin_votes_before S P run hn hv hcol hb hobs g b hbh
    law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync
  have highVote : ∀ x r m O, Healing.Growing.HighOrigin tr H g x r m O →
      tr.time r ≤ b → ∀ z q e, z ∈ H (tr.time q) → tr.time q ≤ b →
      AC.VoteAt tr.projAC z q e → m < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg O := by
    rintro x r m O ho hrb z q e hz hqb ⟨ell, hc⟩ hm
    exact high q hqb x r m O ho hrb z ell e hz hc hm
  have cf : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b := by
    intro t d ht htb hd hdb hne
    exact hcf t d ht (htb.trans hbh) hd (hdb.trans hbh) hne
  have awake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ b → tr.awake y t :=
    fun y t hy ht htb => hawake y t hy ht (htb.trans hbh)
  have sync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g b tr.projAC :=
    ⟨fun x i m hx hm hai hib => hsync.1 x i m hx hm hai (hib.trans hbh),
      fun x i B hx ha hai hib => hsync.2 x i B hx ha hai (hib.trans hbh)⟩
  have left : ∀ y i ell e, y ∈ H (tr.time i) → tr.time i ≤ b →
      AC.CastAt tr.projAC y i ell e → ∀ E D, E ∈ (tr.state y i).fg.tree →
      ((tr.state y i).fg.σ E.root).Th = E.root →
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ E.root).h →
      (tr.state y i).fg.Anc E D →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ D.root).h →
      ∃ v q n W, Healing.Growing.HighOrigin tr H g v q n W ∧ q < i ∧
        n < e.msg.slot ∧ Anc (tr.HonestBlocksAt H) E W := by
    intro y i ell e hy hib hc E D hE hET hEh hED hlt
    have hD := (Anc.mem hED (fun h => by subst D; omega)).2
    exact native_left_entry_vote_origin S P run hn hv hcol hb g hz0 (hzb.trans hbh)
      law labels proposer dg ini ownOrigin hrun pairing events calendar ini
      (Generic.dictOfTime sp cm) hac hK y i c hy (hib.trans hbh) hsnap
      (fun D hD => hib.trans (hq D hD)) hc hD hE hET hEh hED hlt
  have votes := Generic.selected_ordinary_fast_votes_of_healthy G src hrun calendar hac
    hK cf hβ hpos awake sync hcatch
    (nativeChainAccountabilityFacts S P run hn hv hcol hobs b) hz0 hzb hsnap
    highVote left hC hBC hcut hw hfast hBD ho₀ hr₀b hr₀t hm₀
  intro i x r m O hib hri ho hrb
  apply Generic.selected_source_compatible_high_before G src hrun calendar hac hK cf hβ
    hpos awake sync highVote hC hBC hcut ?_ ho hrb hri
  rintro z q e hqi hz ⟨ell, hc⟩ hs
  exact votes q ((hrun.time_mono hqi.le).trans hib) z ell e hz hc hs

/-- The exact native signing source retains the shared post-drain split into
an earlier fast/slow lock and the finalized cache at its actual report cut. -/
theorem native_signed_source_lock_after_drain
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    {E : Env V} (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    let tr := projectedTrace S P rho hn
    let sp := S.params (Model.pubOf E) hn
    let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
    ∀ law labels proposer dg ini ownOrigin,
    Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin →
    AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini →
    ∀ b a v k src att, v ∈ H (tr.time k) → tr.time k ≤ b →
    tr.CallAt v k (.fg (.attest src (some att))) → Healing.drainTime sp a ≤ tr.time k →
    src ∈ (tr.state v k).fg.tree ∧
      ((∃ c < k, ∃ l D, Healing.Growing.healedLockFloor sp a ≤ l ∧
        ((∃ CV, AC.FastLockAt tr.projAC v c l D CV) ∨ AC.SlowLockAt tr.projAC v c l D) ∧
        Anc (tr.HonestBlocksAt H) src D) ∨
        ∃ j, k = j + 1 ∧ src = (tr.state v j).fg.F ∧ src.root ≠ sp.genesisRoot) := by
  intro tr sp H law labels proposer dg ini ownOrigin hrun hac b a v k src att hy hkb hs hk
  exact Compose.Growing.selected_signed_source_lock_after_drain
    (heldStoreGeometry S P rho hn b hv hcol)
    (Simulation.projectedTrace_sourceCalls S P rho hn H b)
    hrun hac.localRun hac.vstart hy hkb hs hk

end Consensus.Goldilocks.Dynasty
end
