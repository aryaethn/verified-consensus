module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeInclusion
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeReadPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeSelection
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.EngineReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CommitteeBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledOwnProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Chains
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalRead
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ReadyReadRecord
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReader
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native sleepy liveness and safety of the dynasty adapter -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing Blocks

set_option backward.isDefEq.respectTransparency false in
/-- A held tip of an honest reader's state at a read point after `t` carries, in its header
walk, every positive-slot block below it. -/
private theorem native_header_mem_of_tip {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {y : Fin (Fintype.card V)} {j : Nat} {T : Time} (hT : 0 ≤ T) (hTh : T ≤ run.2.horizon)
    (hcut : Regimes.CutAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) j T)
    (hy : run.2.key y ∉ run.2.faultyAt T)
    {B C : Blk (S.params (Model.pubOf run.1) hn)} (hpos : 0 < B.slot)
    (hCt : C ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.tree)
    (hBC : Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun u => {x | run.2.key x ∉ run.2.faultyAt u})) B C) :
    headerOf (S.params (Model.pubOf run.1) hn) B ∈
      chainTo ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.blocks
        (C.slot + 1) C := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  have hanc := facts.store.lift_anc y j T hT hTh hcut.1 hy B _ hBC hCt
  have gen := facts.store.genesis y j T hT hTh hcut.1 hy
  have hsub : (tr.state y j).fg.tree ⊆
      tr.HonestBlocksAt (fun u => {x | run.2.key x ∉ run.2.faultyAt u}) :=
    fun X hX => ⟨y, j, T, hT, hcut.1, hy, hX⟩
  have hcoh : Coherent (tr.state y j).fg.tree :=
    ⟨facts.coherent.1.mono hsub, fun X hX Z hZ => facts.coherent.2 X (hsub hX) Z (hsub hZ)⟩
  have hBt : B ∈ (tr.state y j).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hCt
    · exact (Goldilocks.Anc.mem hanc he).1
  have hgen : B.root ≠ sp.genesisRoot := by
    intro h
    have hBg := hcoh.1 hBt gen.1 h
    rw [hBg] at hpos
    exact (Nat.lt_irrefl 0) hpos
  have hmem : headerOf sp B ∈ chainTo (tr.state y j).fg.blocks (B.slot + 1) B := by
    rw [chainTo_succ_eq, ite_eq_right_of_eq_false _ _ (eq_false hgen)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  exact (Simulation.chainTo_prefix hcoh gen.1 gen.2.2.2.2 hanc).subset hmem

/-- A block below the native confirmed read of a ready end-of-time reader has its
header in that reader's confirmed engine read. -/
theorem native_ready_read_header_mem {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {v : V} {c T : Time} (hc : 0 ≤ c) (hT : 0 ≤ T) (hTh : T ≤ run.2.horizon)
    (hr : run.2.point.Ready c v T) {B : Blk (S.params (Model.pubOf run.1) hn)}
    (hpos : 0 < B.slot)
    (hBR : ∀ j, Regimes.CutAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) j T →
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun u => {x | run.2.key x ∉ run.2.faultyAt u})) B
        (Regimes.readAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
          (run.2.ownKey v) j T)) :
    headerOf (S.params (Model.pubOf run.1) hn) B ∈ (chainTrace run.2).readAt .confirmed v T := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  obtain ⟨hcut, -, -, hread⟩ := native_ready_endCut_read_point S policy run.2 hn hv hc hT hTh hr
  have hy : run.2.key (run.2.ownKey v) ∉ run.2.faultyAt T := by
    have hk : run.2.key (run.2.ownKey v) = v := run.2.key.apply_symm_apply v
    rw [hk]
    exact hr.1
  change _ ∈ (chainTrace run.2).read .confirmed v ((chainTrace run.2).endCut T)
  rw [hread .confirmed]
  have hΦ := facts.store.frameOK _ _ T hT hTh hcut.1 hy
  exact native_header_mem_of_tip S P run hn hv hcol ahead hahead hb hT hTh hcut hy hpos
    (Regimes.ac_tips (A := (tr.state _ _).ac) hΦ T).1.1 (hBR _ hcut)

/-- A block below the finalized block of a ready end-of-time reader has its header in that
reader's finalized engine read. -/
theorem native_ready_finalized_header_mem {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    {v : V} {c T : Time} (hc : 0 ≤ c) (hT : 0 ≤ T) (hTh : T ≤ run.2.horizon)
    (hr : run.2.point.Ready c v T) {B : Blk (S.params (Model.pubOf run.1) hn)}
    (hpos : 0 < B.slot)
    (hBF : ∀ j, Regimes.CutAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) j T →
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun u => {x | run.2.key x ∉ run.2.faultyAt u})) B
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state
          (run.2.ownKey v) j).fg.F) :
    headerOf (S.params (Model.pubOf run.1) hn) B ∈ (chainTrace run.2).readAt .finalized v T := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  obtain ⟨hcut, -, -, hread⟩ := native_ready_endCut_read_point S _ run.2 hn hv hc hT hTh hr
  have hy : run.2.key (run.2.ownKey v) ∉ run.2.faultyAt T := by
    have hk : run.2.key (run.2.ownKey v) = v := run.2.key.apply_symm_apply v
    rw [hk]
    exact hr.1
  change _ ∈ (chainTrace run.2).read .finalized v ((chainTrace run.2).endCut T)
  rw [hread .finalized]
  have hΦ := facts.store.frameOK _ _ T hT hTh hcut.1 hy
  exact native_header_mem_of_tip S P run hn hv hcol ahead hahead hb hT hTh hcut hy hpos
    (by have h := hΦ.rooted.1; rw [Goldilocks.Node.frame_eq] at h; exact h.1) (hBF _ hcut)

set_option backward.isDefEq.respectTransparency false in
/-- The original sleepy regime of the Goldilocks contract, in the native shapes:
catch-up `19·ΔAC`, synchrony from genesis and committee participation on the run's
vote-role selection. -/
private theorem native_sleepy_regime (S : Setup) (A : ContractAssumptions S) {V : Type}
    [Fintype V] [DecidableEq V] (P : ∀ n, PolicyConfig n) {E : Env V}
    (rho : Model.Run
      (compiled (Shape.unweighted (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (hs : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Sleepy
      (shapeProgress (Shape.unweighted (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)))
        V).toExternal
      (goldilocksContract A (contract_coefficients S A)) ⟨E, rho⟩) :
    (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).cDur
        (goldilocksContract A (contract_coefficients S A)) ⟨E, rho⟩ = 19 * E.ΔAC ∧
      rho.log.PSync rho.point 0 ∧
      rho.point.CommitteeSleepyOn
        (fun t => (rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot t))).map
          rho.key.toEmbedding) (1 / 2) 0 (19 * E.ΔAC) (5 * E.ΔAC) 0 rho.horizon := by
  have hcD : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).cDur
      (goldilocksContract A (contract_coefficients S A)) ⟨E, rho⟩ = 19 * E.ΔAC := by
    have h19 : (contract_catchUp S A : Nat) = 19 := rfl
    change ((contract_catchUp S A : Nat) : Time) * E.ΔAC = _
    rw [h19]
    norm_num
  refine ⟨hcD, (Model.sysOf_delivers_iff rho _ _ _).mp hs.1, ?_⟩
  intro u hu hub hne
  have heq := native_selected_eq S (fun n => (P n).toFGPolicy) rho hn hv hu
  dsimp only at hne ⊢
  rw [← heq] at hne ⊢
  have h5 : (5 : Time) * E.ΔAC = ((5 : Nat) : Time) * E.ΔAC := by norm_num
  rw [← hcD, h5]
  exact hs.2.2 u hu hub hne

set_option backward.isDefEq.respectTransparency false in
/-- **Native sleepy liveness** of the dynasty adapter: the pattern recurrence's ready
selected proposer of a slot after `t` releases a proposal that every ready reader holds
by `t + (4X + 6)ΔAC`, from the original sleepy regime and pair budget alone. -/
theorem native_sleepy_live (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V]
    [DecidableEq V] (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) : SleepyLive S A V cfg C K := by
  intro M _ sys cap g hcap hg idx r hv hA
  obtain ⟨E, rho⟩ := r
  by_cases hcol : rho.HashCollision
  · exact Or.inr hcol
  refine Or.inl ?_
  obtain ⟨hs, hpb, hprog⟩ := hA
  have hg' : g = Out.confirmed := by
    rcases hcap with rfl | rfl <;> exact Option.some.inj hg.symm
  subst hg'
  intro t ht0 htT hex
  obtain ⟨v₀, -⟩ := hex
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  let P := cfg.policies M
  let policy := fun n => (P n).toFGPolicy
  let sp := S.params (Model.pubOf E) hn
  have hΔ : (1 : Time) ≤ E.ΔAC := E.ΔAC_pos
  obtain ⟨hcD₀, hnet, hsl⟩ := native_sleepy_regime S A P rho hn hv hs
  have hcD : sys.cDur K.toCapabilityContract.base ⟨E, rho⟩ = 19 * E.ΔAC := hcD₀
  have hlat : ((K.toCapabilityContract.base.params.latency cap idx : Nat) : Time) =
      4 * ((idx.1 : Nat) : Time) + 6 := by
    rcases hcap with rfl | rfl <;>
    · change ((4 * (idx.1 : Nat) + 6 : Nat) : Time) = _
      push_cast
      ring
  have hT : t + ((K.toCapabilityContract.base.params.latency cap idx : Nat) : Time) * E.ΔAC =
      t + (4 * ((idx.1 : Nat) : Time) + 6) * E.ΔAC := by rw [hlat]
  -- the recurrence window after `t`
  have hlen : t + (((⟨Pattern.single, idx.1, 1⟩ : Recurrence).len : Nat) : Time) *
      (4 * E.ΔAC) ≤ rho.horizon := by
    have : (((⟨Pattern.single, idx.1, 1⟩ : Recurrence).len : Nat) : Time) =
        ((idx.1 : Nat) : Time) := by
      simp [Recurrence.len, Pattern.span, Pattern.single]
    rw [this]
    have hX : (0 : Time) ≤ ((idx.1 : Nat) : Time) := Nat.cast_nonneg _
    nlinarith
  have hrec : PatternRecurrence rho.point rho.key (fun s => rho.sel (ShapeRole.proposer s))
      (skeleton (Model.pubOf E) S.vote).grid ⟨Pattern.single, idx.1, 1⟩
      (sys.cDur K.toCapabilityContract.base ⟨E, rho⟩) 0 rho.horizon := by
    rcases hcap with rfl | rfl <;> exact hprog
  obtain ⟨s, hts, hts', hrd⟩ := hrec t (by simpa using ht0) hlen hlen
  obtain ⟨⟨y, hysel⟩, hall⟩ := hrd 0 (by simp [Pattern.single])
  obtain ⟨hready, hhon⟩ := hall y hysel
  simp only [Nat.add_zero] at hysel hready hhon
  have hslot : (skeleton (Model.pubOf E) S.vote).grid.slotTime s = sp.ts s := by
    change (s : Time) * (4 * E.ΔAC) = 4 * E.ΔAC * (s : Time)
    ring
  -- the native regime premises
  let run : (WSys (AsChainShape.goldilocks S policy) V).Run := ⟨E, rho⟩
  have hb : Valset.PairBudget _ (AsChainShape.interface S P)
      (sys.aheadDur K.toCapabilityContract.base ⟨E, rho⟩) run := hpb
  have hahead : 0 ≤ sys.aheadDur K.toCapabilityContract.base ⟨E, rho⟩ := by
    change (0 : Time) ≤ ((5 : Nat) : Time) * E.ΔAC
    positivity
  have hθ : (1 / 2 : ℚ) ≤ 1 / 2 := le_rfl
  have hc10 : 10 * sp.Δ ≤ sys.cDur K.toCapabilityContract.base ⟨E, rho⟩ := by
    rw [hcD]
    change 10 * E.ΔAC ≤ 19 * E.ΔAC
    linarith
  have hW : 5 * sp.Δ ≤ 5 * E.ΔAC := le_rfl
  -- the proposal of slot `s`
  have hΔsp : sp.Δ = E.ΔAC := rfl
  have hX : (0 : Time) ≤ ((idx.1 : Nat) : Time) := Nat.cast_nonneg _
  rw [hslot] at hts hts' hready hhon
  have hts' : sp.ts s ≤ t + 4 * ((idx.1 : Nat) : Time) * E.ΔAC := by
    have h := hts'
    change sp.ts s ≤ t + (((idx.1 : ℕ+) : Nat) : Time) * (4 * E.ΔAC) at h
    linarith
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      simp only [AC.ACParams.ts, Nat.cast_zero, mul_zero] at hts
      linarith
    · exact h0
  have htsD : sp.ts s + 6 * sp.Δ ≤
      t + ((K.toCapabilityContract.base.params.latency cap idx : Nat) : Time) * E.ΔAC := by
    rw [hT, hΔsp]
    linarith
  have hTh : t + ((K.toCapabilityContract.base.params.latency cap idx : Nat) : Time) * E.ΔAC ≤
      rho.horizon := htT
  have htsb : sp.ts s ≤ rho.horizon := by linarith
  have hhold : rho.key y ∉ rho.faultyAt (sp.ts s + sp.Δ) := by
    have h := hhon
    change rho.key y ∉ rho.faultyAt (min (sp.ts s + ((1 : Nat) : Time) * E.ΔAC) rho.horizon) at h
    rwa [Nat.cast_one, one_mul, min_eq_left (by linarith)] at h
  obtain ⟨B, q, ho, hBs, hBp, hτ, hpp, hrel⟩ := native_ready_proposal S policy rho hn hv hcol
    hs0 hysel (by linarith) hready htsb
  have hobj : blockObj (binding := S.vote) sp B = Model.Obj.mk (.signed y (.proposer s))
      (.item (headerOf sp B)) (payloadObjs (binding := S.vote) B.fgPayload B.acPayload) := by
    rw [← hBp, ← hBs]
    rfl
  refine ⟨sp.ts s, y, headerOf sp B, ?_, hready, ⟨hready.1, .proposer s,
    payloadObjs (binding := S.vote) B.fgPayload B.acPayload, hBs.symm, hobj ▸ hrel⟩, ?_⟩
  · simpa only [hslot] using hts
  intro v hvr
  have hkv : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  exact native_ready_read_header_mem S P run hn hv hcol _ hahead hb (by rw [hcD]; positivity)
    (by linarith) hTh hvr (hBs ▸ hs0) fun j hj =>
      native_include_sleepy_at S P run hn hv hcol _ hahead hb hnet hθ hc10 hW (hcD₀ ▸ hsl)
        hs0 hBs ho hτ hhold hpp htsD hTh (by
          change rho.point.Ready _ (rho.key (rho.ownKey v)) _
          rw [hkv]
          exact hvr) hj

set_option backward.isDefEq.respectTransparency false in
/-- **Native sleepy safety** of the dynasty adapter: ready confirmed reads agree and
each ready reader's confirmed reads only extend, from the original sleepy regime and
pair budget alone. -/
theorem native_sleepy_safe (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V]
    [DecidableEq V] (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) : SleepySafe S A V cfg C K := by
  intro M _ sys cap g hcap hg r hv hA
  obtain ⟨E, rho⟩ := r
  by_cases hcol : rho.HashCollision
  · exact Or.inr hcol
  refine Or.inl ?_
  obtain ⟨hs, hpb⟩ := hA
  have hg' : g = Out.confirmed := by
    rcases hcap with rfl | rfl <;> exact Option.some.inj hg.symm
  subst hg'
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨fun u => (IsEmpty.false u).elim, fun v => (IsEmpty.false v).elim⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  let P := cfg.policies M
  let policy := fun n => (P n).toFGPolicy
  let sp := S.params (Model.pubOf E) hn
  let run : (WSys (AsChainShape.goldilocks S policy) V).Run := ⟨E, rho⟩
  have hΔ : (1 : Time) ≤ E.ΔAC := E.ΔAC_pos
  obtain ⟨hcD₀, hnet, hsl⟩ := native_sleepy_regime S A P rho hn hv hs
  have hcD : sys.cDur K.toCapabilityContract.base ⟨E, rho⟩ = 19 * E.ΔAC := hcD₀
  have hb : Valset.PairBudget _ (AsChainShape.interface S P)
      (sys.aheadDur K.toCapabilityContract.base ⟨E, rho⟩) run := hpb
  have hahead : 0 ≤ sys.aheadDur K.toCapabilityContract.base ⟨E, rho⟩ := by
    change (0 : Time) ≤ ((5 : Nat) : Time) * E.ΔAC
    positivity
  have hc8 : 8 * sp.Δ ≤ 19 * E.ΔAC + 1 := by
    change 8 * E.ΔAC ≤ 19 * E.ΔAC + 1
    linarith
  have hW : 5 * sp.Δ ≤ 5 * E.ΔAC := le_rfl
  have hinv := sleepy_invariant_of_native_pair_regime S P run hn hv hcol _ hahead hb hnet
    le_rfl hc8 hW hsl
  have hBK := native_sleepy_committee_bounds S policy run.2 hn hv hcol le_rfl hc8 hW hsl
  -- readiness `cDur = c + 1` at an engine cut
  set c : Time := 19 * E.ΔAC - 1 with hc
  have hc0 : 0 ≤ c := by linarith
  have hc8' : 8 * sp.Δ ≤ c + 1 := by rw [hc]; linarith
  have hready : ∀ {v t}, rho.point.Ready (sys.cDur K.toCapabilityContract.base ⟨E, rho⟩) v t →
      rho.point.Ready (c + 1) v t := fun h => by
    rw [hc, sub_add_cancel, ← hcD]
    exact h
  refine ⟨fun u v i j hi hj hu hv' => ?_, fun v i j hi hij hj hvi hvj => ?_⟩
  · obtain ⟨qu, -, hrpu, -, hu0, hub, hyu, hreadu⟩ :=
      native_engine_ready_read_point S policy rho hn hv hi.1 hc0 (hready hu)
    obtain ⟨qv, -, hrpv, -, hv0, hvb, hyv, hreadv⟩ :=
      native_engine_ready_read_point S policy rho hn hv hj.1 hc0 (hready hv')
    change Consensus.Compatible ((chainTrace rho).read .confirmed u i)
      ((chainTrace rho).read .confirmed v j)
    rw [hreadu .confirmed, hreadv .confirmed]
    have hCu := native_read_mem_tree S P run hn hv hcol _ hahead hb hu0 hrpu.1 hub hyu.1
    have hCv := native_read_mem_tree S P run hn hv hcol _ hahead hb hv0 hrpv.1 hvb hyv.1
    rcases native_confirmed_reads_compatible_at S P run hn hv hcol _ hahead hb hinv
        hu0 hrpu.1 hub hyu.1 hv0 hrpv.1 hvb hyv.1 _ _ with h | h
    · exact Or.inl (native_chain_prefix S P run hn hv hcol _ hahead hb hu0 hrpu.1 hub hyu.1
        hv0 hrpv.1 hvb hyv.1 hCu hCv h)
    · exact Or.inr (native_chain_prefix S P run hn hv hcol _ hahead hb hv0 hrpv.1 hvb hyv.1
        hu0 hrpu.1 hub hyu.1 hCv hCu h)
  · obtain ⟨qi, qj, hq, ⟨hrpi, -, hi0, hib, hyi, hreadi⟩, ⟨hrpj, -, hj0, hjb, hyj, hreadj⟩⟩ :=
      native_engine_ready_read_points_mono S policy rho hn hv hij hj.1 hc0 (hready hvi)
        (hready hvj)
    change ((chainTrace rho).read .confirmed v i).IsPrefix
      ((chainTrace rho).read .confirmed v j)
    rw [hreadi .confirmed, hreadj .confirmed]
    have hkv : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
    have hri : run.2.point.Ready c (run.2.key (rho.ownKey v))
        (Simulation.stateAt S policy rho hn v i).envelope.now := by
      change rho.point.Ready c (rho.key (rho.ownKey v)) _
      rw [hkv]
      exact Simulation.ready_at_stored_now S policy rho hn hv hi.1 hc0 (hready hvi)
    have hrj : run.2.point.Ready c (run.2.key (rho.ownKey v))
        (Simulation.stateAt S policy rho hn v j).envelope.now := by
      change rho.point.Ready c (rho.key (rho.ownKey v)) _
      rw [hkv]
      exact Simulation.ready_at_stored_now S policy rho hn hv hj.1 hc0 (hready hvj)
    have hei := native_ready_read_eq_record_at S P run hn hv hcol _ hahead hb hnet hinv hBK
      hi0 hib hc8' hri hrpi
    have hej := native_ready_read_eq_record_at S P run hn hv hcol _ hahead hb hnet hinv hBK
      hj0 hjb hc8' hrj hrpj
    have hmono := native_effective_record_mono_at S P run hn hv hcol _ hahead hb hinv
      (Simulation.nativeCutMap_mono S policy rho hn hq) hj0 hrpj.1 hjb hyj.1
    have hanc : Anc ((projectedTrace S policy rho hn).HonestBlocksAt
        (fun u => {x | rho.key x ∉ rho.faultyAt u}))
        (Regimes.readAfter (projectedTrace S policy rho hn) (rho.ownKey v)
          (Simulation.nativeCutMap S policy rho hn qi)
          (Simulation.stateAt S policy rho hn v i).envelope.now)
        (Regimes.readAfter (projectedTrace S policy rho hn) (rho.ownKey v)
          (Simulation.nativeCutMap S policy rho hn qj)
          (Simulation.stateAt S policy rho hn v j).envelope.now) := by
      rw [hei, hej]
      exact hmono
    exact native_chain_prefix S P run hn hv hcol _ hahead hb hi0 hrpi.1 hib hyi.1
      hj0 hrpj.1 hjb hyj.1
      (native_read_mem_tree S P run hn hv hcol _ hahead hb hi0 hrpi.1 hib hyi.1)
      (native_read_mem_tree S P run hn hv hcol _ hahead hb hj0 hrpj.1 hjb hyj.1) hanc

end Consensus.Goldilocks.Dynasty

end
