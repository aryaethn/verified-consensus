module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftEntryOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SourceLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedLowFinal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The native voter floor after a reset

A head block above every high origin written before an honest vote (with a label below its
slot) bounds the voter's finalized block and is viable in the voter's store. The reset seed,
the native left-entry origins and the low-finality bound are native; the passage of the high
origins below the head is the caller's input. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- A result or optimistic lock written before an honest row's signature, the row accepted
before an honest cast, has a label below the cast slot: a result's update time is too late, and a
same-slot optimistic lock is excluded by `no_optimistic` under the slot's committee count. -/
private theorem row_member_label_lt {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (ahead : Time) (hahead : 0 ≤ ahead)
    (hbP : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : Compose.Growing.CommitteeFacts
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    (hBK : Compose.Growing.CommitteeBoundsFrom
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K 0 run.2.horizon)
    {y : Fin (Fintype.card V)} {k : Nat} {ell} {e}
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k))
    (hc : AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y k ell e)
    (hu0 : 0 < e.msg.slot)
    (hkb : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ run.2.horizon)
    {m : Nat} {X : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hA : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).AcceptAt y m X) (hmk : m < k)
    {att : FG.Att (Fintype.card V)} {d : Nat}
    (hav : run.2.key att.val ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time d))
    (hs : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).SignAt att.val d att)
    (hdm : d < m) {z : Fin (Fintype.card V)} {w l : Nat}
    {O : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)} {OV}
    (hz : run.2.key z ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time w))
    (hwd : w < d)
    (hres :
      AC.ResultAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC z w l O OV ∨
        AC.OptimisticLockAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC
          z w l O OV) :
    l < e.msg.slot := by
  let sp := S.params (Model.pubOf run.1) hn
  have facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hbP
  have hΔ := sp.toParams.hΔ
  have hk0 := facts.run.time_nonneg k
  have hkt := (Compose.Growing.SleepyKernel.cast_head_fcRoot_at facts.run facts.acRun hy hc).2
  have hsk := (Compose.Growing.SleepyKernel.castAt_spec_at facts.run facts.acRun hy hc).2.1
  have hwk := facts.run.time_mono (show w ≤ k by omega)
  rcases hres with ⟨ell', hu, -⟩ | hopt
  · have ht : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time w =
        sp.ts l + 6 * sp.Δ := hu.2.2.1
    have h₁ : sp.ts (l + 1 : Nat) ≤
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k := by
      have he : sp.ts (l + 1 : Nat) = sp.ts l + 4 * sp.Δ := by
        simp only [AC.ACParams.ts]; push_cast; ring
      rw [he]
      linarith
    have h₂ := (AC.ts_le_iff_le_slot sp hk0 _).mp h₁
    have hsk' : e.msg.slot = sp.slot
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k) := hsk
    omega
  · have hl : l ≤ e.msg.slot := by
      obtain ⟨_, _, _, hsl, _⟩ := hopt
      rw [hsk, ← hsl]
      exact AC.slot_mono sp (facts.run.time_nonneg w) hwk
    rcases hl.lt_or_eq with hl | hle
    · exact hl
    exfalso
    obtain ⟨s, hs1⟩ : ∃ s, e.msg.slot = s + 1 := ⟨e.msg.slot - 1, by omega⟩
    rw [hle, hs1] at hopt
    have hts : sp.ts (s + 1 : Nat) ≤
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time w := by
      obtain ⟨_, _, _, hsl, _⟩ := hopt
      change sp.slot ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time w) = s + 1
        at hsl
      exact (AC.ts_le_iff_le_slot sp (facts.run.time_nonneg w) _).mpr (by rw [hsl])
    have hfK := hBK.twoK (s + 1) _ (Nat.zero_le _) hts (hwk.trans hkb)
      (by rw [hs1] at hkt; linarith)
    rw [hKB.hsize] at hfK
    exact no_optimistic S (fun n => (P n).toFGPolicy) run.2 hn hv _ _ _ _ _ _ facts K hKB
      hy hc hs1 hA hmk hav hs hdm hz hwd hopt hfK

set_option backward.isDefEq.respectTransparency false in
/-- **The native reset voter floor.** At an honest cast `(y, k)` after the reset time `a`, of a
slot above `slot a`, at a time `≤ b` with `b` inside the deep quarantine or under the high-source
cover through `b`: a block `W` above every high origin written before `k` with a label below the
cast slot, and (under the cover) above every healed member through `b` of label below the cast
slot, is above the voter's finalized block, and viable in the voter's store when held there. -/
theorem native_reset_voter_floor {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (ahead : Time) (hahead : 0 ≤ ahead)
    (hbP : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (g a b : Time)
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
    (hBK : Compose.Growing.CommitteeBoundsFrom
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K 0 run.2.horizon)
    (c : Nat)
    (hsnap : Healing.FirstCutAfter
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) c
      (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g))
    (reset : Healing.Growing.IsReset (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a)
    (y : Fin (Fintype.card V)) (k : Nat)
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k))
    (hkb : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ run.2.horizon)
    (hkb' : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ b)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn)
        g b ∨
      Healing.Growing.HighSourceCover (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b)
    {ell} {e} (hc : AC.CastAt
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y k ell e)
    (hak : a < (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k)
    (has : (S.params (Model.pubOf run.1) hn).slot a < e.msg.slot)
    {W : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hbound : ∀ v r l O, Healing.Growing.HighOrigin
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g v r l O → r < k → l < e.msg.slot →
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) O W)
    (hhealed : Healing.Growing.HighSourceCover
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b →
      ∀ C s, Compose.Growing.HealedOrigin
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g
        (Healing.Growing.healedLockFloor (S.params (Model.pubOf run.1) hn) a)
        (Healing.Growing.healedOriginFloor (S.params (Model.pubOf run.1) hn) a) C s b →
      s < e.msg.slot →
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) C W) :
    Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.F W ∧
    (W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree →
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.IsViable W) := by
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  set tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn with htr
  set H : Time → Set (Fin (Fintype.card V)) := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    with hH
  have ht := hrun.time_nonneg k
  have hpre : ∀ q < k, tr.time q ≤ tr.time k := fun _ h => hrun.time_mono h.le
  have hU := hac.localRun.coherent
  have hsub : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, k, tr.time k, ht, hpre, hy, h⟩
  have hanc := G.lift_anc y k (tr.time k) ht hkb hpre hy
  have hheight := G.height y k (tr.time k) ht hkb hpre hy
  have cache := G.cache y k (tr.time k) ht hkb hpre hy
  have hab : a ≤ run.2.horizon := hak.le.trans hkb
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn)
      g a := by
    intro D hD
    rcases hcover with hq | hc
    · exact hak.le.trans (hkb'.trans (hq D hD))
    · have hdr := hc.drain_le D hD
      have hD0 : (0 : Time) ≤ 4 * D * (S.params (Model.pubOf run.1) hn).Δ := by positivity
      by_cases ha0 : 0 ≤ a
      · linarith [Healing.lt_drainTime (sp := S.params (Model.pubOf run.1) hn) ha0]
      · linarith
  obtain ⟨x₀, r₀, m₀, O₀, ho₀, hr₀, hm₀⟩ := Generic.selected_reset_seed_of_geometry G src
    pairing hrun hac.localRun hac.vstart hz0 hzb hsnap reset hab hqa
  have hr₀k : r₀ < k := lt_of_not_ge fun h => absurd ((hrun.time_mono h).trans hr₀) (not_le.mpr hak)
  have hO₀W := hbound x₀ r₀ m₀ O₀ ho₀ hr₀k (by omega)
  -- every high left entry of the voter's store is below `W`
  have left : ∀ E C, C ∈ (tr.state y k).fg.tree → E ∈ (tr.state y k).fg.tree →
      ((tr.state y k).fg.σ E.root).Th = E.root →
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y k).fg.σ E.root).h →
      (tr.state y k).fg.Anc E C →
      ((tr.state y k).fg.σ E.root).h < ((tr.state y k).fg.σ C.root).h →
      Anc (tr.HonestBlocksAt H) E W := by
    intro E C hC hE hET hEh hEC hlt
    by_cases hqk : Healing.Growing.ResetPremisesUpTo.InQuarantine
        (S.params (Model.pubOf run.1) hn) g (tr.time k)
    · obtain ⟨v, r, l, O, ho, hrk, hl, hEO⟩ := native_left_entry_vote_origin S P run hn hv hcol
        hb g hz0 hzb law labels proposer dg ini ownOrigin hrun pairing events calendar acIni K
        hac hK y k c hy hkb hsnap hqk hc hC hE hET hEh hEC hlt
      exact hEO.trans (hbound v r l O ho hrk hl)
    -- past the deep quarantine: the entry is below a healed member of the cover
    have hcv : Healing.Growing.HighSourceCover tr H g a b := by
      rcases hcover with hq | hcv
      · exact absurd (fun D hD => hkb'.trans (hq D hD)) hqk
      · exact hcv
    have hq' := hqk
    simp only [Healing.Growing.ResetPremisesUpTo.InQuarantine, not_forall] at hq'
    obtain ⟨D, hD, hDt⟩ := hq'
    have hD0 : (0 : Time) ≤ 4 * D * (S.params (Model.pubOf run.1) hn).Δ := by positivity
    have hzt : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ tr.time k := by
      linarith [not_le.mp hDt]
    obtain ⟨X, hX, att, ha, hav, hah, haT⟩ := native_left_honest_row S P run hn hv hb y k
      (tr.time k) ht (fun j hj => by
        have h := hpre j hj
        rwa [htr, projectedTrace_time] at h) hy hC hEC hlt
    have havk : att.val ∈ H (tr.time k) := fun hf => hav (run.2.faultyAt_mono hkb hf)
    obtain ⟨m, hmk, hA, d, hdm, hs, D', ⟨q, hqd, hD', hD'T⟩, w, hwd, C', l, O', OV, hC',
        ⟨z, -, hz, hres⟩, hD'C, -⟩ :=
      native_high_row_member S P run hn hv hcol hb g law labels proposer dg ini ownOrigin hrun
        pairing acIni hac.localRun hac.vstart a
        (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g +
          4 * D * (S.params (Model.pubOf run.1) hn).Δ) (tr.time k) c ht hkb hzt hz0 hsnap
        (fun j _ D'' hD'' => by
          obtain rfl : D'' = D := Option.some.inj (hD''.symm.trans hD)
          assumption)
        (by have := hcv.drain_le D hD; linarith)
        y k hpre hy X hX att ha havk (hah ▸ hEh)
    have hqt : ∀ j < q, tr.time j ≤ tr.time k := fun j hj => hpre j (by omega)
    have hED' := Compose.Growing.selected_source_link_of_geometry G hU ht hpre hy ht hkb hqt
      havk hE hD' (hD'T.trans (haT.trans hET))
    have hdk := hrun.time_mono (show d ≤ k by omega)
    have hl := row_member_label_lt S P run hn hv hcol ahead hahead hbP hK hBK hy hc
      (by omega) hkb hA hmk (fun hf => hav (run.2.faultyAt_mono (hdk.trans hkb) hf)) hs hdm
      hz hwd hres
    have hwb : tr.time w ≤ b := (hrun.time_mono (show w ≤ k by omega)).trans hkb'
    exact hED'.trans (hD'C.trans (hhealed hcv C' l (hC'.mono hwb) hl))
  -- a high justified block is a high left entry
  have hJW : Healing.Growing.HZ tr H g + 1 ≤ (tr.state y k).fg.hj →
      Anc (tr.HonestBlocksAt H) (tr.state y k).fg.J W := by
    intro hhigh
    obtain ⟨Bj, hBj, hBjJ, hBjhj⟩ := cache.2.2.2.1
    obtain ⟨EJ, hEJ, hEJr, hEJB, hcase⟩ := G.J_entry y k (tr.time k) ht hkb hpre hy Bj hBj
    obtain rfl : EJ = (tr.state y k).fg.J := hU.1 (hsub hEJ) (hsub cache.2.1) (hEJr.trans hBjJ)
    rcases hcase with ⟨_, hzero⟩ | ⟨hJh, hJT⟩
    · omega
    have hJlt := (G.chain y k (tr.time k) ht hkb hpre hy Bj hBj).2.1
    exact left _ Bj hBj cache.2.1 hJT (by omega) hEJB (by omega)
  refine ⟨?_, fun hWt => ?_⟩
  · by_cases hhigh : Healing.Growing.HZ tr H g + 1 ≤ (tr.state y k).fg.hj
    · exact (cache.2.2.1.mono hsub).trans (hJW hhigh)
    · exact (Generic.selected_low_finalized_below_origin_geometry G src hrun
        (nativeChainAccountabilityFacts S P run hn hv hcol hobs _) ht hkb hpre hy (by omega) ho₀
        (hr₀.trans hab)).trans hO₀W
  have hWh := Generic.selected_high_of_ancestor_geometry G src hrun ho₀ (hr₀.trans hab) ht hkb
    hpre hy hWt hO₀W
  have hjm := G.hj_lt_hmax y k (tr.time k) ht hkb hpre hy
  obtain ⟨C, hC, hCh⟩ := cache.2.2.2.2.2.1
  have hpred : (tr.state y k).fg.hmax - 1 ≤ ((tr.state y k).fg.σ W.root).h := by
    by_contra hlt
    obtain ⟨E, hE, hEC, hEh, hET⟩ := G.entry_at_height y k (tr.time k) ht hkb hpre hy
      C hC ((tr.state y k).fg.hmax - 1) (by omega) (by omega)
    have := (hheight E W (hanc E W (left E C hC hE hET (by omega) hEC (by omega)) hWt)).1
    omega
  change _ ∨ (_ ∧ _)
  by_cases hm : (tr.state y k).fg.hmax ≤ ((tr.state y k).fg.σ W.root).h
  · exact Or.inl hm
  refine Or.inr ⟨by omega, ?_⟩
  by_cases hgap : (tr.state y k).fg.hj + 1 < (tr.state y k).fg.hmax
  · exact Or.inl hgap
  exact Or.inr (hanc _ W (hJW (by omega)) hWt)

end Consensus.Goldilocks.Dynasty

end
