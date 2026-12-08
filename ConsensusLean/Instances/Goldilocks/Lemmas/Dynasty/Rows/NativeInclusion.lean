module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeAdoption
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFrontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ReadyPropagation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Joined
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledOwnProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalRead
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceFrames
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native finite sleepy inclusion and growth

A proposal of slot `s` by a proposer honest through `t_s + Δ` is in the confirmed read,
after all events at `t`, of every node ready at `t ∈ [t_s + 6Δ, horizon]` with catch-up
`c ≥ 10Δ`. The reader runs the update of the latest slot `m ≥ s` with `t_m + 6Δ ≤ t`; the
certificate `native_update_adopts_proposal` adopts the proposal there, using an honest
awake joined slot-`s` updater from the committee count; the read then retains it.

Growth (`native_grow_sleepy_at`): a ready selected proposer in the window after `t` constructs
an actual proposal, which every ready read at `t + (4k + 6)Δ` includes, no ready read at `t`
includes (its slot is after `t`), and ready reads at the two times are compatible. -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- A native node honest, awake and joined at `t_s + 6Δ` runs the update of slot `s`. -/
private theorem native_update_of_awake_joined {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) {y : Fin (Fintype.card V)} {s : Nat}
    (hy : rho.key y ∉ rho.faultyAt
      ((S.params (Model.pubOf E) hn).ts s + 6 * (S.params (Model.pubOf E) hn).Δ))
    (hw : (projectedTrace S P rho hn).awake y
      ((S.params (Model.pubOf E) hn).ts s + 6 * (S.params (Model.pubOf E) hn).Δ))
    (hj : (projectedTrace S P rho hn).JoinedAt y
      ((S.params (Model.pubOf E) hn).ts s + 6 * (S.params (Model.pubOf E) hn).Δ)) :
    ∃ k l, AC.UpdateAt (projectedTrace S P rho hn).projAC y k s l := by
  let sp := S.params (Model.pubOf E) hn
  have hp : sp.toParams.IsPublic (sp.ts s + 6 * sp.Δ) := by
    refine ⟨4 * (s : Int) + 6, ?_⟩
    simp only [AC.ACParams.ts]
    ring
  have ha : (Simulation.nativeACTrace S P rho hn).awake y (sp.ts s + 6 * sp.Δ) :=
    (Simulation.nativeACTrace_awake_iff S P rho hn y _).mpr
      ((projectedTrace_awake S P rho hn y _).mp hw)
  obtain ⟨k, l, hc, hl, htime⟩ := Simulation.nativeACTrace_tick_of_awake S P rho hn hv hy hp ha
  have hnr : ¬ (Simulation.nativeACTrace S P rho hn).RestartAt y k := by
    rintro ⟨l', hc', hr'⟩
    cases Option.some.inj (hc.2.symm.trans hc'.2)
    rw [hl] at hr'
    cases hr'
  have hjs := (nativeACTrace_joined_state S P rho hn hv hc hnr).mp
    (htime ▸ (projectedTrace_joined_iff S P rho hn hv y _).mp hj)
  rw [projectedTrace_projAC]
  exact ⟨k, l, hc, hl, htime, hjs⟩

set_option backward.isDefEq.respectTransparency false in
/-- The native committee count at `t_s + 6Δ` supplies an honest update of slot `s`. -/
private theorem native_slot_updater {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {θ : ℚ} {c W : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf E) hn).Δ ≤ W)
    (hsl : rho.point.CommitteeSleepyOn
      (fun t => (rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot t))).map
        rho.key.toEmbedding) θ 0 c W 0 rho.horizon)
    {s : Nat}
    (hsb : (S.params (Model.pubOf E) hn).ts s + 6 * (S.params (Model.pubOf E) hn).Δ ≤
      rho.horizon) :
    ∃ x k l, rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time k) ∧
      AC.UpdateAt (projectedTrace S P rho hn).projAC x k s l := by
  let sp := S.params (Model.pubOf E) hn
  have hΔ := sp.toParams.hΔ
  have ht0 : 0 ≤ sp.ts s + 6 * sp.Δ := add_nonneg (ts_natCast_nonneg _) (by linarith)
  obtain ⟨y, hy⟩ := native_voteK_nonempty S P rho hn hv (sp.slot (sp.ts s + 6 * sp.Δ))
  have hcnt := native_committee_count S P rho hn hv hcol hθ hc hW le_rfl hsl ht0 ht0 hsb
    ⟨rho.key y, (native_voteK_selection S P rho hn _ y).mp hy⟩
  obtain ⟨x, -, hxh, hxw, hxj⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcnt).ne'
  have hx : rho.key x ∉ rho.faultyAt (sp.ts s + 6 * sp.Δ) := fun hf =>
    hxh (rho.faultyAt_mono (le_min (by linarith) hsb) hf)
  obtain ⟨k, l, hu⟩ := native_update_of_awake_joined S P rho hn hv hx hxw hxj
  exact ⟨x, k, l, hu.2.2.1 ▸ hx, hu⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Native finite inclusion under the sleepy regime.** A proposal of slot `s > 0` by
the slot's proposer, honest through `t_s + Δ`, is an ancestor of the read after all events
at `t` of every node ready at `t ∈ [t_s + 6Δ, horizon]` with catch-up `c ≥ 10Δ`, which the
contract's catch-up `contract_catchUp · ΔAC` meets. Only the original pair budget, genesis
synchrony and committee participation are assumed. -/
theorem native_include_sleepy_at {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (hnet : run.2.log.PSync run.2.point 0)
    {θ : ℚ} {c W : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 10 * (S.params (Model.pubOf run.1) hn).Δ ≤ c)
    (hW : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ W)
    (hsl : run.2.point.CommitteeSleepyOn
      (fun t => (run.2.sel (S.vote.voteRole
        ((S.params (Model.pubOf run.1) hn).slot t))).map run.2.key.toEmbedding)
      θ 0 c W 0 run.2.horizon)
    {B : Blk (S.params (Model.pubOf run.1) hn)} {s : Nat} (hs0 : 0 < s) (hBs : B.slot = s)
    {p : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot)
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) p q a B)
    (hta : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time a =
      (S.params (Model.pubOf run.1) hn).ts s)
    (hp : run.2.key p ∉ run.2.faultyAt
      ((S.params (Model.pubOf run.1) hn).ts s + (S.params (Model.pubOf run.1) hn).Δ))
    (hpp : p = NodeAsChainShape.CanonicalTrace.runProposer run.2 hn s)
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    (hmargin : (S.params (Model.pubOf run.1) hn).ts s +
      6 * (S.params (Model.pubOf run.1) hn).Δ ≤ t)
    (htb : t ≤ run.2.horizon) (hready : run.2.point.Ready c (run.2.key y) t)
    (hj : Regimes.CutAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) j t) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    Anc (tr.HonestBlocksAt (fun u => {x | run.2.key x ∉ run.2.faultyAt u})) B
      (Regimes.readAfter tr y j t) := by
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  have hΔ := sp.toParams.hΔ
  have hc8 : 8 * sp.Δ ≤ c + 1 := by linarith
  have hinv := sleepy_invariant_of_native_pair_regime S P run hn hv hcol ahead hahead hb hnet
    hθ hc8 hW hsl
  have hKB := native_committeeFacts S policy run.2 hn hv hcol
  have hBK := native_sleepy_committee_bounds S policy run.2 hn hv hcol hθ hc8 hW hsl
  -- the latest update before `t`: of slot `m = slot(t − 6Δ) ≥ s`, at `t_m + 6Δ ≤ t`
  have ht0 : 0 ≤ t - 6 * sp.Δ := by linarith [ts_natCast_nonneg (sp := sp) s]
  set m := sp.slot (t - 6 * sp.Δ)
  have hms : s ≤ m := by
    have := (AC.ts_le_iff_le_slot sp ht0 (s : Int)).1 (by linarith)
    omega
  have hm₁ : sp.ts m ≤ t - 6 * sp.Δ := (AC.ts_le_iff_le_slot sp ht0 (m : Int)).2 le_rfl
  have hm₂ : t - 6 * sp.Δ < sp.ts m + 4 * sp.Δ := by
    by_contra hh
    have := (AC.ts_le_iff_le_slot sp ht0 ((m : Int) + 1)).1 (by
      simp only [AC.ACParams.ts] at hh ⊢; linarith)
    omega
  have hyu : run.2.key y ∉ run.2.faultyAt (sp.ts m + 6 * sp.Δ) := fun hf =>
    hready.1 (run.2.faultyAt_mono (by linarith) hf)
  obtain ⟨k, ℓ, hu⟩ := Simulation.projectedTrace_update_of_awake S policy run.2 hn hv hcol
    hyu le_rfl (fun u hlu hut => (projectedTrace_awake S policy run.2 hn y u).mpr
      ((Simulation.nativeTrace_awake_iff S policy run.2 hn y u).mpr
        ⟨hready.2 u (max_le ((ts_natCast_nonneg _).trans hlu) (by linarith)) (by linarith),
          (ts_natCast_nonneg _).trans hlu, by linarith⟩))
  have hk : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
  have hyk : run.2.key y ∉ run.2.faultyAt (tr.time k) := hk ▸ hyu
  have hkb : tr.time k ≤ run.2.horizon := by rw [hk]; linarith
  have hwit := native_slot_updater S policy run.2 hn hv hcol hθ hc8 hW hsl (s := s) (by
    have := (AC.ts_le_iff sp).2 (show (s : Int) ≤ m by exact_mod_cast hms)
    linarith)
  obtain ⟨E, hE, hEr, hBE⟩ := native_update_adopts_proposal S P run hn hv hcol ahead hahead hb
    hnet hinv hKB hBK hs0 hBs ho hta hp hpp hwit hms hyk hu hkb
  have hkj : k + 1 ≤ j := by
    by_contra hh
    have := (Simulation.projectedTrace_localRun S policy run.2 hn hv hcol).time_mono
      (show j ≤ k by omega)
    have := hj.2
    change tr.time j ≤ tr.time k at *
    linarith
  exact native_ready_read_extends_of_adoption S P run hn hv hcol ahead hahead hb hnet hinv hBK
    hkj (by linarith [ts_natCast_nonneg (sp := sp) s]) htb hc8 hready ⟨hj.1, hj.2.le⟩ hE hEr hBE

set_option backward.isDefEq.respectTransparency false in
/-- A read of a node honest at `t`, after its cuts up to `t`, has a slot at most `slot t`:
every held non-genesis block was accepted at an earlier cut, not from the future. -/
private theorem native_read_slot_le {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {x : Fin (Fintype.card V)} {j : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ run.2.horizon)
    (hx : run.2.key x ∉ run.2.faultyAt t)
    (hj : ∀ k < j, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t) :
    (Regimes.readAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) x j t).slot ≤
      (S.params (Model.pubOf run.1) hn).slot t := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  have hΦ := facts.store.frameOK x j t ht htb hj hx
  have hR := (Regimes.ac_tips (A := (tr.state x j).ac) hΦ t).1
  change (AC.acConfirmed sp (tr.state x j).ac (Node.frame (tr.state x j)) t).slot ≤ _
  set R := AC.acConfirmed sp (tr.state x j).ac (Node.frame (tr.state x j)) t
  have hRt : R ∈ (tr.state x j).fg.tree := hR.1
  have hmem : ∀ {X}, X ∈ (tr.state x j).fg.tree →
      X ∈ tr.HonestBlocksAt (fun u => {y | run.2.key y ∉ run.2.faultyAt u}) :=
    fun hX => ⟨x, j, t, ht, hj, hx, hX⟩
  by_cases hg : R.root = sp.genesisRoot
  · have hG := (facts.store.genesis x j t ht htb hj hx).1
    have hRG : R = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
      facts.coherent.1 (hmem hRt) (hmem hG) hg
    rw [hRG]
    exact Nat.zero_le _
  have state : (tr.state x j).fg =
      ((Simulation.nativeTrace S policy run.2 hn).state x j).fg.toStore := by
    rw [projectedTrace_state, Simulation.project_eq]
  obtain ⟨i, hij, hc⟩ := Simulation.nativeTrace_held_origin S policy run.2 hn x j
    (state ▸ hRt) hg
  have hs := (Simulation.nativeTrace_accept_frame_step S policy run.2 hn hc).2
  have hti : (Simulation.nativeTrace S policy run.2 hn).time i ≤ t :=
    projectedTrace_time S policy run.2 hn i ▸ hj i hij
  exact hs.trans (AC.slot_mono sp (Simulation.nativeTrace_time_nonneg S policy run.2 hn hv i) hti)

set_option backward.isDefEq.respectTransparency false in
/-- A ready selected proposer of slot `s > 0` constructs, accepts and releases an
actual proposal at `t_s`, and is the slot's canonical proposer. -/
theorem native_ready_proposal {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {s : Nat} {c : Time} (hs0 : 0 < s)
    (hysel : y ∈ rho.sel (.proposer s))
    (hc : 4 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hready : rho.point.Ready c (rho.key y) ((S.params (Model.pubOf E) hn).ts s))
    (htsb : (S.params (Model.pubOf E) hn).ts s ≤ rho.horizon) :
    ∃ (B : Blk (S.params (Model.pubOf E) hn)) (q : Nat),
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
        (projectedTrace S P rho hn) y q (q + 1) B ∧ B.slot = s ∧ B.proposer = y ∧
      (projectedTrace S P rho hn).time (q + 1) = (S.params (Model.pubOf E) hn).ts s ∧
      y = NodeAsChainShape.CanonicalTrace.runProposer rho hn s ∧
      rho.releases (rho.key y) (blockObj (S.params (Model.pubOf E) hn) B)
        ((S.params (Model.pubOf E) hn).ts s) := by
  let sp := S.params (Model.pubOf E) hn
  have hts0 : 0 ≤ sp.ts s := ts_natCast_nonneg _
  have hc0 : sp.ts s - c - 1 ≤ sp.ts s := by linarith [sp.toParams.hΔ]
  have hkey : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply y
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp (hv.tick_total (rho.key y) (sp.ts s) hts0 htsb
    hready.1 (hready.2 _ (max_le hts0 hc0) le_rfl))
  obtain ⟨B, q, ho, hBs, hBp, hτ, -, hrel⟩ := ready_scheduled_ownProposalAt_released S P rho hn
    hv hcol (c := c) hs0 he (by rw [hkey]; exact hysel) hready.1 hc (fun u hu hut => by
      rw [hkey, Simulation.nativeACTrace_awake_iff, Simulation.nativeTrace_awake_iff]
      exact ⟨hready.2 u hu hut, (le_max_left 0 _).trans hu, hut.trans htsb⟩)
  rw [hkey] at ho hBp
  have hpp : y = NodeAsChainShape.CanonicalTrace.runProposer rho hn s := by
    have hcard := hv.selValid (.proposer s)
    change (rho.sel (.proposer s)).card = min 1 (Fintype.card V) at hcard
    rw [min_eq_left hn] at hcard
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    rw [NodeAsChainShape.CanonicalTrace.runProposer_eq, hp]
    rw [hp, Finset.mem_singleton] at hysel
    simpa using hysel
  exact ⟨B, q, ho, hBs, hBp, hτ, hpp, hrel⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Native finite growth under the sleepy regime.** For `t ≥ 0`, `k ≥ 1` and
`t + (4k + 6)Δ ≤ horizon`, when every window of `k` slots after `t` ending by
`t + (4k + 6)Δ` has a selected proposer ready (catch-up `c ≥ 10Δ`, met by
`contract_catchUp · ΔAC`) at its slot start and honest through `t_s + Δ`: some actual
proposal of a slot starting after `t` is in every ready read at `t + (4k + 6)Δ`, in no
ready read at `t`, and each ready read at `t` is an ancestor of each ready read at
`t + (4k + 6)Δ`. -/
theorem native_grow_sleepy_at {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (hnet : run.2.log.PSync run.2.point 0)
    {θ : ℚ} {c W : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 10 * (S.params (Model.pubOf run.1) hn).Δ ≤ c)
    (hW : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ W)
    (hsl : run.2.point.CommitteeSleepyOn
      (fun t => (run.2.sel (S.vote.voteRole
        ((S.params (Model.pubOf run.1) hn).slot t))).map run.2.key.toEmbedding)
      θ 0 c W 0 run.2.horizon)
    {k : Nat} (hk : 1 ≤ k) {t : Time} (ht : 0 ≤ t)
    (htb : t + (4 * k + 6) * (S.params (Model.pubOf run.1) hn).Δ ≤ run.2.horizon)
    (hrec : ∀ s₀ : Nat, t < (S.params (Model.pubOf run.1) hn).ts s₀ →
      (S.params (Model.pubOf run.1) hn).ts (s₀ + k - 1 : Nat) ≤
        t + (4 * k + 6) * (S.params (Model.pubOf run.1) hn).Δ →
      ∃ s, s₀ ≤ s ∧ s < s₀ + k ∧ ∃ y ∈ run.2.sel (.proposer s),
        run.2.point.Ready c (run.2.key y) ((S.params (Model.pubOf run.1) hn).ts s) ∧
        run.2.key y ∉ run.2.faultyAt
          ((S.params (Model.pubOf run.1) hn).ts s + (S.params (Model.pubOf run.1) hn).Δ)) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let U := tr.HonestBlocksAt (fun u => {x | run.2.key x ∉ run.2.faultyAt u})
    let D := (4 * (k : Time) + 6) * (S.params (Model.pubOf run.1) hn).Δ
    ∃ (B : Blk (S.params (Model.pubOf run.1) hn)) (s : Nat) (p : Fin (Fintype.card V)) (q : Nat),
      t < (S.params (Model.pubOf run.1) hn).ts s ∧ B.slot = s ∧
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot) tr
        p q (q + 1) B ∧
      tr.time (q + 1) = (S.params (Model.pubOf run.1) hn).ts s ∧
      p = NodeAsChainShape.CanonicalTrace.runProposer run.2 hn s ∧
      run.2.point.Ready c (run.2.key p) ((S.params (Model.pubOf run.1) hn).ts s) ∧
      run.2.key p ∉ run.2.faultyAt
        ((S.params (Model.pubOf run.1) hn).ts s + (S.params (Model.pubOf run.1) hn).Δ) ∧
      (∀ y j, run.2.point.Ready c (run.2.key y) (t + D) → Regimes.CutAfter tr j (t + D) →
        Anc U B (Regimes.readAfter tr y j (t + D))) ∧
      (∀ x jx, run.2.point.Ready c (run.2.key x) t → Regimes.CutAfter tr jx t →
        ¬ Anc U B (Regimes.readAfter tr x jx t)) ∧
      ∀ x jx y j, run.2.point.Ready c (run.2.key x) t → Regimes.CutAfter tr jx t →
        run.2.point.Ready c (run.2.key y) (t + D) → Regimes.CutAfter tr j (t + D) →
        Anc U (Regimes.readAfter tr x jx t) (Regimes.readAfter tr y j (t + D)) := by
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  have hΔ := sp.toParams.hΔ
  have hc0 : 0 ≤ c := by linarith
  set D := (4 * (k : Time) + 6) * sp.Δ with hD
  have hD0 : 0 ≤ t + D := by rw [hD]; positivity
  have htD : t + D ≤ run.2.horizon := by rw [hD]; exact_mod_cast htb
  -- the window `(t, t + 4kΔ]` has a ready selected proposer, honest through `t_s + Δ`
  set s₀ := sp.slot t + 1
  have hts₀ : t < sp.ts s₀ := by
    by_contra h
    have := (AC.ts_le_iff_le_slot sp ht (s₀ : Int)).1 (not_lt.1 h)
    omega
  have hts₀' : sp.ts s₀ ≤ t + 4 * sp.Δ := by
    have := (AC.ts_le_iff_le_slot sp ht (sp.slot t : Int)).2 le_rfl
    simp only [AC.ACParams.ts] at this ⊢
    push_cast [s₀]
    linarith
  obtain ⟨s, hs₀s, hss, y, hysel, hready, hhold⟩ := hrec s₀ hts₀ (by
    simp only [AC.ACParams.ts] at hts₀' ⊢
    have h1k : (1 : Time) ≤ k := by exact_mod_cast hk
    rw [show ((s₀ + k - 1 : Nat) : Time) = (s₀ : Time) + k - 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
    linarith)
  have hts : t < sp.ts s := lt_of_lt_of_le hts₀ ((AC.ts_le_iff sp).2 (by exact_mod_cast hs₀s))
  have htsD : sp.ts s + 6 * sp.Δ ≤ t + D := by
    have : sp.ts s ≤ sp.ts (s₀ + (k - 1) : Nat) := (AC.ts_le_iff sp).2 (by push_cast; omega)
    simp only [AC.ACParams.ts, hD] at this hts₀' ⊢
    push_cast at this hts₀' ⊢
    rw [show ((k - 1 : Nat) : Time) = k - 1 by rw [Nat.cast_sub hk]; simp] at this
    linarith
  have hs0 : 0 < s := by omega
  have hts0 : 0 ≤ sp.ts s := ts_natCast_nonneg _
  have htsb : sp.ts s ≤ run.2.horizon := by linarith
  -- the ready selected proposer constructs its proposal at `t_s`
  obtain ⟨B, q, ho, hBs, -, hτ, hpp, -⟩ := native_ready_proposal S policy run.2 hn hv hcol
    hs0 hysel (by linarith) hready htsb
  have hinc : ∀ x j, run.2.point.Ready c (run.2.key x) (t + D) →
      Regimes.CutAfter tr j (t + D) →
      Anc (tr.HonestBlocksAt (fun u => {z | run.2.key z ∉ run.2.faultyAt u})) B
        (Regimes.readAfter tr x j (t + D)) := fun x j hx hj =>
    native_include_sleepy_at S P run hn hv hcol ahead hahead hb hnet hθ hc hW hsl hs0 hBs ho
      hτ hhold hpp htsD htD hx hj
  -- `B` is newer than every block of a read at `t`
  have hcoh := (native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb).coherent
  have hnot : ∀ x jx, run.2.point.Ready c (run.2.key x) t → Regimes.CutAfter tr jx t →
      ¬ Anc (tr.HonestBlocksAt (fun u => {z | run.2.key z ∉ run.2.faultyAt u})) B
        (Regimes.readAfter tr x jx t) := by
    intro x jx hx hjx hBx
    have hXs : (Regimes.readAfter tr x jx t).slot ≤ sp.slot t :=
      native_read_slot_le S P run hn hv hcol ahead hahead hb ht (by linarith) hx.1 hjx.1
    have := (Anc.slot_le hcoh hBx).1
    have hslt : sp.slot t < s := by
      by_contra h
      have := (AC.ts_le_iff_le_slot sp ht (s : Int)).2 (by omega)
      linarith
    change B.slot ≤ _ at this
    omega
  refine ⟨B, s, y, q, hts, hBs, ho, hτ, hpp, hready, hhold, hinc, hnot,
    fun x jx z j hx hjx hz hj => ?_⟩
  have hinv := sleepy_invariant_of_native_pair_regime S P run hn hv hcol ahead hahead hb hnet
    hθ (by linarith) hW hsl
  rcases native_confirmed_reads_compatible_at S P run hn hv hcol ahead hahead hb hinv
      ht hjx.1 (by linarith) hx.1 hD0 hj.1 htD hz.1 t (t + D) with h | h
  · exact h
  · exact absurd ((hinc z j hz hj).trans h) (hnot x jx hx hjx)

end Consensus.Goldilocks.Dynasty

end
