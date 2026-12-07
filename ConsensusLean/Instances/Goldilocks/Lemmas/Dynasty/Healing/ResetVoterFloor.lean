module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftEntryOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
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
/-- **The native reset voter floor.** At an honest cast `(y, k)` after the reset time `a`, of a
slot above `slot a`, within quarantine: a block `W` above every high origin written before
`k` with a label below the cast slot is above the voter's finalized block, and viable in the
voter's store when held there. -/
theorem native_reset_voter_floor {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g a : Time)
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
    (reset : Healing.Growing.IsReset (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a)
    (y : Fin (Fintype.card V)) (k : Nat)
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k))
    (hkb : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ run.2.horizon)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn)
      g ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k))
    {ell} {e} (hc : AC.CastAt
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y k ell e)
    (hak : a < (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k)
    (has : (S.params (Model.pubOf run.1) hn).slot a < e.msg.slot)
    {W : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hbound : ∀ v r l O, Healing.Growing.HighOrigin
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g v r l O → r < k → l < e.msg.slot →
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) O W) :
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
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn)
      g a := fun D hD => hak.le.trans (hq D hD)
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
    obtain ⟨v, r, l, O, ho, hrk, hl, hEO⟩ := native_left_entry_vote_origin S P run hn hv hcol hb
      g hz0 hzb law labels proposer dg ini ownOrigin hrun pairing events calendar acIni K hac hK
      y k c hy hkb hsnap hq hc hC hE hET hEh hEC hlt
    exact hEO.trans (hbound v r l O ho hrk hl)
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
