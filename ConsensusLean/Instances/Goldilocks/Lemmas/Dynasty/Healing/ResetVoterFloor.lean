module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftEntryOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCoverDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SourceLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedLowFinal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LabelTime
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteAnchor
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
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (ahead : Time) (hahead : 0 ≤ ahead)
    (hbP : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : Compose.Growing.CommitteeFacts
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    {g b : Time}
      (hfrac : ∀ t, 0 ≤ t → t ≤ b → ∀ r : Nat, AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts r →
      (S.params (Model.pubOf run.1) hn).ts r ≤ t →
      2 * (K.committee r ∩ ((fun t => {y | run.2.key y ∉ run.2.faultyAt t}) t)ᶜ).ncard <
          (S.params (Model.pubOf run.1) hn).committeeSize)
    {y : Fin (Fintype.card V)} {k : Nat} {ell} {e}
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k))
    (hc : AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y k ell e)
    (hgu : AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts e.msg.slot)
    (hu0 : 0 < e.msg.slot)
    (hkb' : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ b)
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
    have hfK := hfrac _ (facts.run.time_nonneg w) (hwk.trans hkb') (s + 1) (hs1 ▸ hgu) hts
    exact no_optimistic S (fun n => (P n).toFGPolicy) run.2 hn hv _ _ _ _ _ _ facts K hKB
      hy hc hs1 hA hmk hav hs hdm hz hwd hopt hfK

set_option backward.isDefEq.respectTransparency false in
/-- The store floor of an honest reader `(y, k)`: a block `W` above a bounded high origin and
above every high left entry of the reader's store is above its finalized block, and viable
there when held. -/
private theorem reset_store_floor {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run) (g : Time)
    (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (hrun : Growing.LocalRunWith law labels proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) (fun v : AC.Vote (Fintype.card V) => v.val)
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini ownOrigin)
    (y : Fin (Fintype.card V)) (k : Nat)
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k))
    (hkb : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ run.2.horizon)
    {W : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    {x₀ : Fin (Fintype.card V)} {r₀ m₀ : Nat}
      {O₀ : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (ho₀ : Healing.Growing.HighOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g x₀ r₀ m₀ O₀)
    (hr₀ : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r₀ ≤ run.2.horizon)
    (hO₀W : Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) O₀ W)
    (left : ∀ E C, C ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree →
      E ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree →
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).Th = E.root
        →
      Healing.Growing.HZ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g + 1 ≤
        (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).h →
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.Anc E C →
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).h <
        (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ C.root).h →
      Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) E W) :
    Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.F W ∧
    (W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree →
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.IsViable W) := by
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  set tr := (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) with htr
  set H : Time → Set (Fin (Fintype.card V)) := (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) with
      hH
  have ht := hrun.time_nonneg k
  have hpre : ∀ q < k, tr.time q ≤ tr.time k := fun _ h => hrun.time_mono h.le
  have hU := Simulation.projectedTrace_honest_blocks_coherent S (fun n => (P n).toFGPolicy)
    run.2 hn hv hcol
  have hsub : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, k, tr.time k, ht, hpre, hy, h⟩
  have hanc := G.lift_anc y k (tr.time k) ht hkb hpre hy
  have hheight := G.height y k (tr.time k) ht hkb hpre hy
  have cache := G.cache y k (tr.time k) ht hkb hpre hy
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
        hr₀).trans hO₀W
  have hWh := Generic.selected_high_of_ancestor_geometry G src hrun ho₀ hr₀ ht hkb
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

set_option backward.isDefEq.respectTransparency false in
/-- **Labels of writes before a native proposal.** An honest write of label `m` (an update at
`t_m + 6Δ` or an optimistic write of slot `m`) made before the proposal call of slot `u` at
`t_u` has label below `u`: a same-slot optimistic write is excluded by
`projected_proposal_no_optimistic` under the slot's committee count. -/
theorem native_label_lt_at_proposal {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) (acIni)
    (hac : AC.Growing.ACRun proposer (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) acIni)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hK : Compose.Growing.CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    {g b : Time}
      (hfrac : ∀ t, 0 ≤ t → t ≤ b → ∀ r : Nat, AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts r →
      (S.params (Model.pubOf run.1) hn).ts r ≤ t →
      2 * (K.committee r ∩ ((fun t => {y | run.2.key y ∉ run.2.faultyAt t}) t)ᶜ).ncard <
          (S.params (Model.pubOf run.1) hn).committeeSize)
    {p : Fin (Fintype.card V)} {i u : Nat}
      {ellp : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    (hci : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.CallAt p i ellp)
      (hcall : ellp.call = .proposal)
    (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts u)
      (hgu : AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts u)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ b)
    {x : Fin (Fintype.card V)} {r m : Nat}
      (hx : run.2.key x ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r))
    (hri : r < i)
    (hw : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r =
      (S.params (Model.pubOf run.1) hn).ts m + 6 * (S.params (Model.pubOf run.1) hn).Δ ∨
      ∃ D CV, AC.OptimisticLockAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC x r
          m D CV) : m < u := by
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have h0 := hac.localRun.time_nonneg r
  have hrt : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r ≤
      (S.params (Model.pubOf run.1) hn).ts u := hti ▸ hac.localRun.time_mono hri.le
  have hfK := hfrac _ (hac.localRun.time_nonneg i) hib u hgu hti.ge
  rcases hw with ht | ⟨D, CV, hop⟩
  · refine Healing.Growing.Outcome.label_lt_of_le_ts h0 (Or.inl ht) hrt ?_
    rintro - rfl h
    linarith
  · obtain ⟨_, _, _, hsl, _⟩ := id hop
    refine Healing.Growing.Outcome.label_lt_of_le_ts h0 (Or.inr hsl) hrt ?_
    rintro - rfl -
    exact projected_proposal_no_optimistic S (fun n => (P n).toFGPolicy) run.2 hn hv proposer dg
      hac hK.hP hci hcall hti hfK x r hx hri D CV hop

set_option backward.isDefEq.respectTransparency false in
/-- A healed origin through the time of a cut in `[t_u, t_u + Δ]`, of label below `u`, is a member
of the healed family written before that cut. -/
private theorem healed_member_before_slot {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (proposer : Nat → Fin (Fintype.card V)) (acIni)
    (hac : AC.Growing.ACRun proposer (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) acIni)
    {g a b t₀ : Time} {i u s : Nat} {C : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hlo : (S.params (Model.pubOf run.1) hn).ts u ≤
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i)
    (hup : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤
      (S.params (Model.pubOf run.1) hn).ts u + (S.params (Model.pubOf run.1) hn).Δ)
    (ht₀ : t₀ ≤ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i)
      (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ b)
    (hs : s < u)
    (hC : Compose.Growing.HealedOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g
      (Healing.Growing.healedLockFloor (S.params (Model.pubOf run.1) hn) a)
        (Healing.Growing.healedOriginFloor (S.params (Model.pubOf run.1) hn) a)
      C s t₀) :
    Healing.Growing.HealedMemberBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b C s i := by
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have before : ∀ j, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j ≤ t₀ →
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j =
        (S.params (Model.pubOf run.1) hn).ts s + 6 * (S.params (Model.pubOf run.1) hn).Δ ∨
        (S.params (Model.pubOf run.1) hn).slot
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) = s) → j < i := by
    intro j hj hw
    have h0 : 0 ≤ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j :=
        hac.localRun.time_nonneg j
    have hlt := Healing.Growing.Outcome.time_lt_ts_of_label h0 hw hs (by linarith)
    by_contra hc
    have hij : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j := hac.localRun.time_mono
        (not_lt.mp hc)
    linarith
  refine Healing.Growing.healedMemberBefore_iff.2 ?_
  rcases Compose.Growing.healedOrigin_iff.1 hC with ⟨hfl, hO⟩ | ⟨hfl, hL⟩ | ⟨x, j, hj, ho⟩
  · obtain ⟨x, j, CV, hx, hj, hres⟩ := Compose.Growing.originWithin_iff.1 hO
    refine Or.inl ⟨hfl, x, j, CV, ?_, hx, by linarith, hres⟩
    rcases hres with ⟨ell, hu, -⟩ | ⟨_, _, _, hsl, _⟩
    · exact before j hj (Or.inl hu.2.2.1)
    · exact before j hj (Or.inr hsl)
  · obtain ⟨x, j, hx, hj, hlock⟩ := Compose.Growing.lockWithin_iff.1 hL
    refine Or.inr (Or.inl ⟨hfl, x, j, ?_, hx, by linarith, hlock⟩)
    rcases hlock with ⟨CV, ⟨ell, C', hu, -⟩ | ⟨_, _, _, hsl, _⟩⟩ | ⟨ell, C', hu, -⟩
    · exact before j hj (Or.inl hu.2.2.1)
    · exact before j hj (Or.inr hsl)
    · exact before j hj (Or.inl hu.2.2.1)
  · refine Or.inr (Or.inr ⟨x, j, ?_, by linarith, ho⟩)
    obtain ⟨_, _, ⟨CV, ell, D, _, hfl, _⟩, _⟩ := ho
    rcases hfl with ⟨ell', C', hu, -⟩ | ⟨_, _, _, hsl, _⟩
    · exact before j hj (Or.inl hu.2.2.1)
    · exact before j hj (Or.inr hsl)

set_option backward.isDefEq.respectTransparency false in
/-- **The native reset voter floor.** At an honest cast `(y, k)` after the reset time `a`, of a
slot above `slot a`, at a time `≤ b` with `b` inside the deep quarantine or under the high-source
cover through `b`: a block `W` above every high origin written before `k` with a label below the
cast slot, and (under the cover) above every healed member written before `k` of label below the
cast slot, is above the voter's finalized block, and viable in the voter's store when held there. -/
theorem native_reset_voter_floor {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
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
    (hfrac : ∀ t, 0 ≤ t → t ≤ b → ∀ r : Nat, AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts r →
      (S.params (Model.pubOf run.1) hn).ts r ≤ t →
      2 * (K.committee r ∩ ((fun t => {y | run.2.key y ∉ run.2.faultyAt t}) t)ᶜ).ncard <
          (S.params (Model.pubOf run.1) hn).committeeSize)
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
    (hgu : AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts e.msg.slot)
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
      ∀ C s, Healing.Growing.HealedMemberBefore
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b C s k →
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
    have hl := row_member_label_lt S P run hn hv hcol ahead hahead hbP hK hfrac hy hc hgu
      (by omega) hkb' hA hmk (fun hf => hav (run.2.faultyAt_mono (hdk.trans hkb) hf)) hs hdm
      hz hwd hres
    have hr' := (hac.upTo ht).localRun
    have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
    have hsk : e.msg.slot = (S.params (Model.pubOf run.1) hn).slot (tr.time k) :=
        (AC.castAt_specU hr'.toU hy hc').2.1
    have hkd : tr.time k ≤ (S.params (Model.pubOf run.1) hn).ts e.msg.slot +
        (S.params (Model.pubOf run.1) hn).Δ :=
      (Compose.cast_head_fcRoot hr' hac.vstart hy hc').2
    have hmem := healed_member_before_slot S P run hn proposer acIni hac (b := b)
      ((AC.ts_le_iff_le_slot (S.params (Model.pubOf run.1) hn) ht _).2 (by rw [hsk])) hkd
      (hrun.time_mono (show w ≤ k by omega)) hkb' hl hC'
    exact hED'.trans (hD'C.trans (hhealed hcv C' l hmem hl))
  exact reset_store_floor S P run hn hv hcol hobs g law labels proposer dg ini ownOrigin hrun
    y k hy hkb ho₀ (hr₀.trans hab) hO₀W left

set_option backward.isDefEq.respectTransparency false in
/-- **The native reset floor at an honest cut.** At an honest cut `(p, i)` after the reset time
`a`, at a time `≤ b` with `b` inside the deep quarantine or under the high-source cover through
`b`, and a slot bound `σ` with `a < t_σ` such that every honest update or optimistic write made
before the cut has a label below `σ` (`hlab`) and every healed origin through the cut of label
below `σ` is a healed member written before it (`hmemb`): a block `W` above every high origin
written before the cut with a label below `σ` and (under the cover) above every healed member
written before the cut with a label below `σ` is above the reader's finalized block, and viable
in its store when held there. -/
theorem native_reset_cut_floor {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g a b : Time)
    (hz0 : 0 ≤ Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g)
    (hzb : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ run.2.horizon)
    (law) (labels) (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) (ini) (ownOrigin)
    (hrun : Growing.LocalRunWith law labels proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (fun v : AC.Vote (Fintype.card V) => v.val)
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini ownOrigin)
    (pairing : Compose.EventPairing labels) (acIni)
    (hac : AC.Growing.ACRun proposer (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) acIni)
    (c : Nat)
      (hsnap : Healing.FirstCutAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) c
      (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g))
    (reset : Healing.Growing.IsReset (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn) g b ∨
      Healing.Growing.HighSourceCover (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b)
    (hbh : b ≤ run.2.horizon)
    {p : Fin (Fintype.card V)} {i : Nat}
    (hp : run.2.key p ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
      (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ b)
    (hai : a < (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i)
    (σ : Nat) (hσa : a < (S.params (Model.pubOf run.1) hn).ts σ)
    (hlab : ∀ (x : Fin (Fintype.card V)) (r m : Nat), run.2.key x ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r) → r < i →
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r =
        (S.params (Model.pubOf run.1) hn).ts m + 6 * (S.params (Model.pubOf run.1) hn).Δ ∨
        ∃ D CV, AC.OptimisticLockAt
          (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC x r m D CV) → m < σ)
    (hmemb : ∀ C (s : Nat) t₀,
      t₀ ≤ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i → s < σ →
      Compose.Growing.HealedOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g
        (Healing.Growing.healedLockFloor (S.params (Model.pubOf run.1) hn) a)
        (Healing.Growing.healedOriginFloor (S.params (Model.pubOf run.1) hn) a) C s t₀ →
      Healing.Growing.HealedMemberBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b C s i)
    {W : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hbound : ∀ x r (l : Nat) O, Healing.Growing.HighOrigin
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g x r l O → r < i → l < σ → Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) O W)
    (hhealed : Healing.Growing.HighSourceCover
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b → ∀ C s,
      Healing.Growing.HealedMemberBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b C s i → s < σ → Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) C W) :
    Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state p i).fg.F W ∧
    (W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state p i).fg.tree →
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state p i).fg.IsViable W) := by
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  set tr := (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) with htr
  set H : Time → Set (Fin (Fintype.card V)) := (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) with
      hH
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have ht := hrun.time_nonneg i
  have hpre : ∀ q < i, tr.time q ≤ tr.time i := fun _ h => hrun.time_mono h.le
  have hU := hac.localRun.coherent
  have hih : tr.time i ≤ run.2.horizon := hib.trans hbh
  have hab : a ≤ run.2.horizon := hai.le.trans hih
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn) g a :=
      by
    intro D hD
    rcases hcover with hq | hc
    · exact hai.le.trans (hib.trans (hq D hD))
    · have hdr := hc.drain_le D hD
      have hD0 : (0 : Time) ≤ 4 * D * (S.params (Model.pubOf run.1) hn).Δ := by positivity
      by_cases ha0 : 0 ≤ a
      · linarith [Healing.lt_drainTime (sp := (S.params (Model.pubOf run.1) hn)) ha0]
      · linarith
  obtain ⟨x₀, r₀, m₀, O₀, ho₀, hr₀, hm₀⟩ := Generic.selected_reset_seed_of_geometry G src
    pairing hrun hac.localRun hac.vstart hz0 hzb hsnap reset hab hqa
  have hr₀i : r₀ < i := lt_of_not_ge fun h => absurd ((hrun.time_mono h).trans hr₀) (not_le.mpr hai)
  have hm₀σ : (m₀ : Int) < σ := by
    by_contra hc
    have h := (AC.ts_le_iff_le_slot (S.params (Model.pubOf run.1) hn)
      ((hrun.time_nonneg r₀).trans hr₀) σ).mpr (by omega)
    linarith
  have hO₀W := hbound x₀ r₀ m₀ O₀ ho₀ hr₀i (by exact_mod_cast hm₀σ)
  refine reset_store_floor S P run hn hv hcol hobs g law labels proposer dg ini ownOrigin hrun
    p i hp hih ho₀ (hr₀.trans hab) hO₀W ?_
  intro E C hC hE hET hEh hEC hlt
  obtain ⟨X, hX, att, ha, hav, hah, haT⟩ := native_left_honest_row S P run hn hv hb p i
    (tr.time i) ht (fun j hj => by
      have h := hpre j hj
      rwa [htr, projectedTrace_time] at h) hp hC hEC hlt
  have havi : att.val ∈ H (tr.time i) := fun hf => hav (run.2.faultyAt_mono hih hf)
  by_cases hqi : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn) g
      (tr.time i)
  · have havz : att.val ∈ H
      (max (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g) (tr.time i)) :=
      fun hf => hav (run.2.faultyAt_mono (max_le hzb hih) hf)
    obtain ⟨_, _, _, _, d, hdi, _, _, _, r, hrd, l, O, ho, hEO⟩ :=
      Generic.selected_left_entry_origin_of_rows_geometry G src pairing hrun hU
        hac.localRun hac.vstart ht hih hpre hp hz0 hzb hsnap hqi hE hET hEh
        ⟨X, hX, att, ha, havz, hah, haT⟩
    have hri : r < i := hrd.trans hdi
    have hrt : tr.time r ≤ tr.time i := hrun.time_mono hri.le
    obtain ⟨hx, -, ⟨CV, ell, D, -, hfl, -⟩, -⟩ := id ho
    have hxr := hrun.antitone (le_max_right _ _) hx
    have hl := hlab _ r l hxr hri (by
      rcases hfl with ⟨ell', C', hu, -⟩ | hop
      · exact Or.inl hu.2.2.1
      · exact Or.inr ⟨D, CV, hop⟩)
    exact hEO.trans (hbound _ r l O ho hri hl)
  -- past the deep quarantine: the entry is below a healed member of the cover
  have hcv : Healing.Growing.HighSourceCover tr H g a b := by
    rcases hcover with hq | hcv
    · exact absurd (fun D hD => hib.trans (hq D hD)) hqi
    · exact hcv
  have hq' := hqi
  simp only [Healing.Growing.ResetPremisesUpTo.InQuarantine, not_forall] at hq'
  obtain ⟨D, hD, hDt⟩ := hq'
  have hD0 : (0 : Time) ≤ 4 * D * (S.params (Model.pubOf run.1) hn).Δ := by positivity
  have hzt : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ tr.time i := by
    linarith [not_le.mp hDt]
  obtain ⟨m, hmi, -, d, hdm, -, D', ⟨q, hqd, hD', hD'T⟩, w, hwd, C', l, O', OV, hC',
      ⟨z, -, hz, hres⟩, hD'C, -⟩ :=
    native_high_row_member S P run hn hv hcol hb g law labels proposer dg ini ownOrigin hrun
      pairing acIni hac.localRun hac.vstart a
      (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g + 4 * D *
        (S.params (Model.pubOf run.1) hn).Δ) (tr.time i) c ht hih hzt hz0 hsnap
      (fun j _ D'' hD'' => by
        obtain rfl : D'' = D := Option.some.inj (hD''.symm.trans hD)
        assumption)
      (by have := hcv.drain_le D hD; linarith)
      p i hpre hp X hX att ha havi (hah ▸ hEh)
  have hqt : ∀ j < q, tr.time j ≤ tr.time i := fun j hj => hpre j (by omega)
  have hED' := Compose.Growing.selected_source_link_of_geometry G hU ht hpre hp ht hih hqt
    havi hE hD' (hD'T.trans (haT.trans hET))
  have hwi : w < i := by omega
  have hl := hlab z w l hz hwi (by
      rcases hres with ⟨ell', hu, -⟩ | hop
      · exact Or.inl hu.2.2.1
      · exact Or.inr ⟨O', OV, hop⟩)
  exact hED'.trans (hD'C.trans (hhealed hcv C' l (hmemb C' l _ (hrun.time_mono hwi.le) hl hC') hl))

set_option backward.isDefEq.respectTransparency false in
/-- **The native reset proposal floor.** At the honest proposal call `(p, i)` of slot `u` at
`t_u`, after the drain of the reset time `a`, at a time `≤ b` with `b` inside the deep quarantine
or under the high-source cover through `b`: a block `W` above every high origin written before
`t_u` and (under the cover) above every healed member written before the call with a label below
`u` is above the proposer's finalized block, and viable in its store when held there. -/
theorem native_reset_proposal_floor {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (g a b : Time)
    (hz0 : 0 ≤ Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g)
    (hzb : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ run.2.horizon)
    (law) (labels) (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) (ini) (ownOrigin)
    (hrun : Growing.LocalRunWith law labels proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (fun v : AC.Vote (Fintype.card V) => v.val)
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini ownOrigin)
    (pairing : Compose.EventPairing labels) (acIni) (K)
    (hac : AC.Growing.ACRun proposer (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) acIni)
    (hK : Compose.Growing.CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    (hfrac : ∀ t, 0 ≤ t → t ≤ b → ∀ r : Nat, AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts r →
      (S.params (Model.pubOf run.1) hn).ts r ≤ t →
      2 * (K.committee r ∩ ((fun t => {y | run.2.key y ∉ run.2.faultyAt t}) t)ᶜ).ncard <
          (S.params (Model.pubOf run.1) hn).committeeSize)
    (c : Nat)
      (hsnap : Healing.FirstCutAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) c
      (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g))
    (reset : Healing.Growing.IsReset (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn) g b ∨
      Healing.Growing.HighSourceCover (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b)
    (hbh : b ≤ run.2.horizon)
    {p : Fin (Fintype.card V)} {i u : Nat}
    (hp : run.2.key p ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
    {ellp : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    (hci : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.CallAt p i ellp)
      (hcall : ellp.call = .proposal)
    (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts u)
      (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ b)
    (hgu : AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts u)
    (hR : Healing.drainTime (S.params (Model.pubOf run.1) hn) a ≤
      (S.params (Model.pubOf run.1) hn).ts u)
    {W : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hBold : ∀ x r l O, Healing.Growing.HighOrigin
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g x r l O →
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r <
        (S.params (Model.pubOf run.1) hn).ts u → Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) O W)
    (hBcov : Healing.Growing.HighSourceCover (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b → ∀ C s,
      Healing.Growing.HealedMemberBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b C s i → s < u → Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) C W) :
    Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state p i).fg.F W ∧
    (W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state p i).fg.tree →
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state p i).fg.IsViable W) := by
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  set tr := (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) with htr
  have ht := hrun.time_nonneg i
  have hai : a < tr.time i := by
    rw [hti]
    by_cases ha0 : 0 ≤ a
    · exact (Healing.lt_drainTime (sp := (S.params (Model.pubOf run.1) hn)) ha0).trans_le hR
    · linarith
  have hσa : a < (S.params (Model.pubOf run.1) hn).ts u := by
    by_cases ha0 : 0 ≤ a
    · exact (Healing.lt_drainTime (sp := (S.params (Model.pubOf run.1) hn)) ha0).trans_le hR
    · have : (0 : Time) ≤ (S.params (Model.pubOf run.1) hn).ts u := by
        simp only [AC.ACParams.ts]; positivity
      linarith
  refine native_reset_cut_floor S P run hn hv hcol hb hobs g a b hz0 hzb law labels proposer dg
    ini ownOrigin hrun pairing acIni hac c hsnap reset hcover hbh hp hib hai u hσa
    (fun x r m hx hri hw => native_label_lt_at_proposal S P run hn hv proposer dg acIni hac hK
      hfrac hci hcall hti hgu hib hx hri hw)
    (fun C s t₀ ht₀ hs hC => healed_member_before_slot S P run hn proposer acIni hac (b := b)
      hti.ge (by rw [hti]; linarith) ht₀ hib hs hC)
    (fun x r l O ho hri hl => hBold x r l O ho ?_) hBcov
  obtain ⟨-, -, ⟨_, _, _, -, hfl, -⟩, -⟩ := id ho
  have hw : tr.time r =
      (S.params (Model.pubOf run.1) hn).ts l + 6 * (S.params (Model.pubOf run.1) hn).Δ ∨
      (S.params (Model.pubOf run.1) hn).slot (tr.time r) = l := by
    rcases hfl with ⟨ell', C', hu, -⟩ | ⟨_, _, _, hsl, _⟩
    · exact Or.inl hu.2.2.1
    · exact Or.inr hsl
  exact Healing.Growing.Outcome.time_lt_ts_of_label (hrun.time_nonneg r) hw hl
    (by rw [← hti]; linarith [hrun.time_mono hri.le])

set_option backward.isDefEq.respectTransparency false in
/-- A healed member written before a cut in `[t_u, t_u + Δ]`, of label below `u`, was written
before the call at `t_u`. -/
theorem native_healed_member_before_proposal {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (proposer : Nat → Fin (Fintype.card V)) (acIni)
    (hac : AC.Growing.ACRun proposer (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) acIni)
    {g a b : Time} {i k u s : Nat} {C : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts u)
      (hku : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤
      (S.params (Model.pubOf run.1) hn).ts u + (S.params (Model.pubOf run.1) hn).Δ)
    (hs : s < u)
    (hC : Healing.Growing.HealedMemberBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b C s k) :
    Healing.Growing.HealedMemberBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b C s i := by
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have before : ∀ j, j < k →
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j =
        (S.params (Model.pubOf run.1) hn).ts s + 6 * (S.params (Model.pubOf run.1) hn).Δ ∨
        (S.params (Model.pubOf run.1) hn).slot
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) = s) → j < i := by
    intro j hjk hw
    have h0 : 0 ≤ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j :=
        hac.localRun.time_nonneg j
    have hjk' : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j ≤
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k := hac.localRun.time_mono
        hjk.le
    have hlt := Healing.Growing.Outcome.time_lt_ts_of_label h0 hw hs (by linarith)
    by_contra hc
    have hij : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j := hac.localRun.time_mono
        (not_lt.mp hc)
    linarith
  refine Healing.Growing.healedMemberBefore_iff.2 ?_
  rcases Healing.Growing.healedMemberBefore_iff.1 hC with
    ⟨hfl, x, j, CV, hjk, hx, hjb, hres⟩ | ⟨hfl, x, j, hjk, hx, hjb, hlock⟩ | ⟨x, j, hjk, hjb, ho⟩
  · refine Or.inl ⟨hfl, x, j, CV, ?_, hx, hjb, hres⟩
    rcases hres with ⟨ell, hu, -⟩ | ⟨_, _, _, hsl, _⟩
    · exact before j hjk (Or.inl hu.2.2.1)
    · exact before j hjk (Or.inr hsl)
  · refine Or.inr (Or.inl ⟨hfl, x, j, ?_, hx, hjb, hlock⟩)
    rcases hlock with ⟨CV, ⟨ell, C', hu, -⟩ | ⟨_, _, _, hsl, _⟩⟩ | ⟨ell, C', hu, -⟩
    · exact before j hjk (Or.inl hu.2.2.1)
    · exact before j hjk (Or.inr hsl)
    · exact before j hjk (Or.inl hu.2.2.1)
  · refine Or.inr (Or.inr ⟨x, j, ?_, hjb, ho⟩)
    obtain ⟨_, _, ⟨CV, ell, D, _, hfl, _⟩, _⟩ := ho
    rcases hfl with ⟨ell', C', hu, -⟩ | ⟨_, _, _, hsl, _⟩
    · exact before j hjk (Or.inl hu.2.2.1)
    · exact before j hjk (Or.inr hsl)

set_option backward.isDefEq.respectTransparency false in
/-- **The native reset vote anchor.** At an honest cast `(y, k)` of slot `u` after the reset,
for the pivot `D` below the proposal parent `Q` of the unanimous `P`, with `D` above every high
origin written before `t_u` and (under the cover) above every healed member written before the
proposal call `i` at `t_u` of label below `u`: the cast's anchor is below `D`, or above `D` and
below `P`. `Outcome.vote_anchor_cases_of` with the native reset voter floor at `D`; the older
live locks below `Q` (`hlocks`) stay an input. -/
theorem native_reset_vote_anchor {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (ahead : Time) (hahead : 0 ≤ ahead)
    (hbP : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (g a b : Time)
    (hz0 : 0 ≤ Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g)
    (hzb : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ run.2.horizon)
    (law) (labels) (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) (ini) (ownOrigin)
    (hrun : Growing.LocalRunWith law labels proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (fun v : AC.Vote (Fintype.card V) => v.val)
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini ownOrigin)
    (pairing : Compose.EventPairing labels)
    (events : Compose.SelectedEventLaws (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) labels)
    (calendar : Compose.TickCalendar labels) (acIni) (K)
    (hac : AC.Growing.ACRun proposer (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) acIni)
    (hK : Compose.Growing.CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    (hfrac : ∀ t, 0 ≤ t → t ≤ b → ∀ r : Nat, AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts r →
      (S.params (Model.pubOf run.1) hn).ts r ≤ t →
      2 * (K.committee r ∩ ((fun t => {y | run.2.key y ∉ run.2.faultyAt t}) t)ᶜ).ncard <
          (S.params (Model.pubOf run.1) hn).committeeSize)
    (hpos : 0 < (S.params (Model.pubOf run.1) hn).committeeSize)
    (c : Nat)
      (hsnap : Healing.FirstCutAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) c
      (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g))
    (reset : Healing.Growing.IsReset (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn) g b ∨
      Healing.Growing.HighSourceCover (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b)
    {i u : Nat}
      (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts u)
    (hgu : AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts u)
    (hR : Healing.drainTime (S.params (Model.pubOf run.1) hn) a ≤
      (S.params (Model.pubOf run.1) hn).ts u)
    {P' Q D : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hPU : P' ∈ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) (hPQ : P'.parent = some Q.root)
    (hQU : Q ∈ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))
      (hDQ : Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) D Q)
    (hDold : ∀ x r l O, Healing.Growing.HighOrigin
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g x r l O →
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r <
        (S.params (Model.pubOf run.1) hn).ts u → Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) O D)
    (hDcov : Healing.Growing.HighSourceCover (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b → ∀ C s,
      Healing.Growing.HealedMemberBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b C s i → s < u → Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) C D)
    (y : Fin (Fintype.card V)) (k : Nat)
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k))
    (hkb : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ run.2.horizon)
      (hkb' : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ b)
    {ell : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
      {e : AC.Em (S.params (Model.pubOf run.1) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y k ell e)
      (hes : e.msg.slot = u)
    (hE : ∀ x j' e', run.2.key x ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j') → j' < k →
      AC.VoteAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC x j' e' → e'.msg.slot
        = u → e'.msg.head = P'.root)
    (hlocks : ∀ l ∈ e.readPoint.locks, l.slot ≠ u →
      (S.params (Model.pubOf run.1) hn).slot
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k) ≤ l.slot +
        (S.params (Model.pubOf run.1) hn).k →
      ∀ L ∈ ell.frame.tree, L.root = l.block → Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) (ell.frame.viableAncestor L) Q) :
    Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))
      (AC.getAnchor (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k)) D ∨
      (Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) D
        (AC.getAnchor (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k)) ∧
        Anc
          ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
          (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))
          (AC.getAnchor (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame
          ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k)) P') := by
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have ht := hrun.time_nonneg k
  have hpre : ∀ q < k, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k := fun _ h => hrun.time_mono
      h.le
  have hr' := (hac.upTo ht).localRun
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hsk : e.msg.slot = (S.params (Model.pubOf run.1) hn).slot
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k) :=
      (AC.castAt_specU hr'.toU hy hc').2.1
  have hkd : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤
      (S.params (Model.pubOf run.1) hn).ts e.msg.slot + (S.params (Model.pubOf run.1) hn).Δ :=
    (Compose.cast_head_fcRoot hr' hac.vstart hy hc').2
  rw [hes] at hsk hkd
  have htk : (S.params (Model.pubOf run.1) hn).ts u ≤
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k :=
      (AC.ts_le_iff_le_slot (S.params (Model.pubOf run.1) hn) ht _).2 (by rw [hsk])
  have hak : a < (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k := by
    by_cases ha0 : 0 ≤ a
    · exact
        ((Healing.lt_drainTime (sp := (S.params (Model.pubOf run.1) hn)) ha0).trans_le hR).trans_le
        htk
    · linarith
  have hu0 : (S.params (Model.pubOf run.1) hn).slot a < u := by
    by_contra hc0
    have h1 : (S.params (Model.pubOf run.1) hn).ts u ≤ (S.params (Model.pubOf run.1) hn).ts
        ((S.params (Model.pubOf run.1) hn).slot a : Nat) :=
      (AC.ts_le_iff (S.params (Model.pubOf run.1) hn)).2 (by exact_mod_cast not_lt.mp hc0)
    rw [Healing.drainTime_eq] at hR
    have h2 := (AC.ts_le_iff (S.params (Model.pubOf run.1) hn)).1 (hR.trans h1)
    push_cast at h2
    omega
  have hfloor := native_reset_voter_floor S P run hn hv hcol hb hobs ahead hahead hbP g a b hz0 hzb
    law labels proposer dg ini ownOrigin hrun pairing events calendar acIni K hac hK hfrac c hsnap
    reset y k hy hkb hkb' hcover hc (by rw [hes]; exact hgu) hak (by rw [hes]; exact hu0) (W := D)
    (fun v r l O ho hrk hl => hDold v r l O ho (by
      obtain ⟨_, _, ⟨CV, ell', D', _, hfl, _⟩, _⟩ := id ho
      have hw : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r =
          (S.params (Model.pubOf run.1) hn).ts l + 6 * (S.params (Model.pubOf run.1) hn).Δ ∨
          (S.params (Model.pubOf run.1) hn).slot
          ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r) = l := by
        rcases hfl with ⟨ell'', C', hu, -⟩ | ⟨_, _, _, hsl, _⟩
        · exact Or.inl hu.2.2.1
        · exact Or.inr hsl
      exact Healing.Growing.Outcome.time_lt_ts_of_label (hrun.time_nonneg r) hw (hes ▸ hl)
        ((hrun.time_mono hrk.le).trans hkd)))
    (fun hcv C s hm hs => hDcov hcv C s
      (native_healed_member_before_proposal S P run hn proposer acIni hac hti hkd (hes ▸ hs) hm)
      (hes ▸ hs))
  have hfr := src.frame y k ell hy hkb (Compose.projAC_callAt.mp hc.1)
  have hPhi : FrameOK ell.frame := hfr ▸ G.frameOK y k
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k) ht hkb hpre hy
  have hPhiU : ell.frame.tree ⊆
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) := by
    intro W hW
    rw [hfr] at hW
    exact ⟨y, k, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k, ht, hpre, hy, hW.1⟩
  have hfK := hfrac _ ht hkb' u hgu htk
  exact Healing.Growing.Outcome.vote_anchor_cases_of hac hK.hP hpos hPU hPQ hQU hDQ hy hc hes
    hPhi hPhiU (by rw [hfr]; exact hfloor.1) hfK hE hlocks

end Consensus.Goldilocks.Dynasty

end
