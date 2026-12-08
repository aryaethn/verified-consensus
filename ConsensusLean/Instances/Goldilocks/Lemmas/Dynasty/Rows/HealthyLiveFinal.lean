module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeFinalProgress
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeReportAcquisition
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealthySeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAssembly
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetNative
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeSleepyLive
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.EngineReadPoint
import ConsensusLean.Lemmas.Problem.Valset.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Healthy liveness of the finalized output

The final row of healthy liveness (`healthy_live_final`). For a query time `t` after the
heal time and the read time `T = t + latency·ΔAC`, every reader ready at `T` gets the final
query at the end-of-time cut of `T`. One choice of duty start, four designated anchors and a
post-drain seed serves every such query, since they read only the run, `t` and `T`. Each
reader's finalized read then holds the first anchor (`final_anchor_captured_of_seed`), whose
release by its ready designated proposer after `t` is the honest proposal. -/

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape FinalProgress Blocks

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V) (K : DynamicContract S A)

set_option backward.isDefEq.respectTransparency false in
/-- **Healthy liveness of the finalized output**: the final row of `HealthyLive`, with its
own premises and no others. -/
theorem healthy_live_final :
    let F := AsChainShape.dynamicAdapter S cfg C
    let base := K.toCapabilityContract.base
    DynamicPremises S A V cfg C K → ∀ M ∈ C.supports,
      let sys := WSys (F.shape M) V
      ∀ g, schema.output .final = some g →
        ∀ idx gst, sys.Holds
          (fun r => sys.Healthy (shapeProgress (Shape.unweighted (F.shape M)) V).toExternal
              base gst r ∧
            Valset.FGObservationBudget _ (F.interface M) r ∧
            sys.prog (shapeProgress (Shape.unweighted (F.shape M)) V) base .final idx
                (sys.ready base gst r)
              (sys.pt r).horizon r)
          (fun r => ProposalLiveReady r.2 (sys.cDur base r) g (sys.heal base .final idx gst r)
            (base.params.latency .final idx)) := by
  intro F base _ M _ sys g hg idx gst r hv hA
  obtain ⟨E, rho⟩ := r
  by_cases hcol : rho.HashCollision
  · exact Or.inr hcol
  refine Or.inl ?_
  obtain ⟨hh, hobs, hprog⟩ := hA
  have hg' : g = Out.finalized := Option.some.inj hg.symm
  subst hg'
  intro t ht htT hex
  obtain ⟨v₀, hr₀⟩ := hex
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  let P := cfg.policies M
  let policy := fun n => (P n).toFGPolicy
  let sp := S.params (Model.pubOf E) hn
  have hΔ : (1 : Time) ≤ E.ΔAC := E.ΔAC_pos
  set T := t + ((base.params.latency .final idx : Nat) : Time) * E.ΔAC with hTdef
  have hheal0 : 0 ≤ sys.heal base .final idx gst ⟨E, rho⟩ := by
    change 0 ≤ max gst 0 + _
    exact add_nonneg (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg _)
      (show (0 : Time) ≤ E.ΔAC by linarith))
  have ht0 : 0 ≤ t := hheal0.trans ht
  have hT0 : 0 ≤ T := by rw [hTdef]; positivity
  have hcD : sys.cDur base ⟨E, rho⟩ = 19 * E.ΔAC := rfl
  -- the end-of-time cut of `T` is at time `T`
  set n := (chainTrace rho).endCut T with hn_def
  have hnle : n ≤ rho.events.length := Nat.findGreatest_le _
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hv.tick_total v₀ T hT0 htT hr₀.1
    (hr₀.2 _ (max_le hT0 (by rw [hcD]; linarith)) le_rfl))
  have hti : rho.cutTime (i + 1) = T := by
    simp only [Model.Run.cutTime, hi]
    rfl
  have hin : i + 1 ≤ n := Nat.le_findGreatest
    (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp hi).1) (le_of_eq hti)
  have hcutT : rho.cutTime n = T := by
    apply le_antisymm
    · exact Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ T) (Nat.zero_le _)
        (by simpa only [Model.Run.cutTime] using hT0)
    · have := ((Model.sysOf_laws _ _ V).trace ⟨E, rho⟩ hv).cutTime_mono (i + 1) n hin hnle
      change rho.cutTime (i + 1) ≤ rho.cutTime n at this
      rwa [hti] at this
  have htT' : t ≤ T := by
    have : (0 : Time) ≤ ((base.params.latency .final idx : Nat) : Time) * E.ΔAC := by
      positivity
    linarith
  -- the final query of a reader ready at `T`
  let Qf : ∀ v, rho.point.Ready (sys.cDur base ⟨E, rho⟩) v T → FinalQueryAt S A V cfg M :=
    fun v hr =>
      { run := ⟨E, rho⟩, hn := hn, index := idx, gst := gst, query := t, stop := rho.horizon,
        reader := v, cut := n, valid := hv, noCollision := hcol, observationBudget := hobs,
        healthy := hh, progress := hprog, stop_bounded := le_rfl, mature := ht,
        query_stop := htT'.trans htT, cut_bound := hnle,
        query_deadline := by rw [hcutT]; exact htT',
        ready := hcutT ▸ hr, stop_eq := rfl, reserve := by rw [hcutT] }
  let Q₀ := Qf v₀ hr₀
  have hQd : Q₀.deadline = T := hcutT
  -- one duty start, its four anchors, the reset and the seed
  obtain ⟨start, hd⟩ := final_window_duties Q₀
  obtain ⟨B, q, -, hB⟩ := final_four_designated_released_of_duties Q₀ hd
  obtain ⟨a, ha, -⟩ := final_reset_native Q₀.toHealthyQueryAt
  have hslot0 : Q₀.grid.slotTime start = Q₀.params.ts start := by
    change (start : Time) * (4 * E.ΔAC) = 4 * E.ΔAC * (start : Time)
    ring
  have hq : Q₀.query < Q₀.params.ts start := by
    have h := (hd 0).2.1
    simp only [Fin.val_zero, zero_mul, Nat.add_zero] at h
    rwa [hslot0] at h
  obtain ⟨u, Bs, zs, qs, hBs, hos, htqs, hdes, hzs, hRu, hux, hgu, hzu, hus⟩ :=
    final_seeded_of_start Q₀ ha start hq
  -- the honest proposal: the first anchor, released at its slot start
  obtain ⟨ho0, hs0, hpos0, hq0, -, ht0', -, -, ⟨-, hdes0, -, -⟩, hrel0⟩ := hB 0
  have hsel : (B 0).proposer ∈ rho.sel (.proposer (B 0).slot) := by
    rw [hdes0, NodeAsChainShape.CanonicalTrace.runProposer_eq]
    have hnon := (hd 0).2.2.2.1
    simp only [Fin.val_zero, zero_mul, Nat.add_zero] at hnon
    rw [hs0]
    simp only [Fin.val_zero, zero_mul, Nat.add_zero, hnon, dite_true]
    exact Finset.min'_mem _ _
  have hready0 : rho.point.Ready (sys.cDur base ⟨E, rho⟩) (rho.key (B 0).proposer)
      (sp.ts (B 0).slot) := by
    have h := ((hd 0).2.2.2.2 _ (by
      rw [hs0] at hsel
      simpa only [Fin.val_zero, zero_mul, Nat.add_zero] using hsel)).1
    rw [hs0]
    simp only [Fin.val_zero, zero_mul, Nat.add_zero, hslot0] at h ⊢
    exact h
  have hτ : t < sp.ts (B 0).slot := by
    have h := hq0
    rw [ht0'] at h
    change t < sp.toParams.slotTime (B 0).slot at h
    rwa [sp.slotTime_eq] at h
  have hobj : blockObj (binding := S.vote) sp (B 0) =
      Model.Obj.mk (.signed (B 0).proposer (.proposer (B 0).slot))
        (.item (headerOf sp (B 0))) (payloadObjs (binding := S.vote) (B 0).fgPayload
          (B 0).acPayload) := rfl
  refine ⟨sp.ts (B 0).slot, (B 0).proposer, headerOf sp (B 0), hτ, hready0,
    ⟨hready0.1, .proposer (B 0).slot, payloadObjs (binding := S.vote) (B 0).fgPayload
      (B 0).acPayload, rfl, hobj ▸ hrel0⟩, ?_⟩
  -- every ready reader's finalized read at `T` holds the first anchor
  intro v hvr
  let Qv := Qf v hvr
  have hkeys : Q₀.keys = Qv.keys :=
    funext fun s => Set.ext fun y => by rw [Q₀.mem_keys, Qv.mem_keys]
  have hcap := final_anchor_captured_of_seed Qv
    (fun Q => final_report_cover_post_drain_native Q)
    ha (start := start) (B := B) (q := q)
    (fun i => let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hB i;
      ⟨h1, h2, h3, h4, h5, h6, hkeys ▸ h7, h8, h9⟩)
    hBs hos htqs hdes hzs hRu hux hgu hzu hus
  let run : (WSys (AsChainShape.goldilocks S policy) V).Run := ⟨E, rho⟩
  have hkv : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  have hy : rho.key (rho.ownKey v) ∉ rho.faultyAt T := by rw [hkv]; exact hvr.1
  obtain ⟨hcut, -, -, -⟩ := native_ready_endCut_read_point S policy rho hn hv
    (by rw [hcD]; positivity) hT0 htT hvr
  have hs := Simulation.engine_reachable S policy rho hn v n
  have hF := (Store.cache_invariants hs).1
  have hanc := Store.linked_anc (Store.tree_coherent hs).2.2 (Store.chains_mem hs _)
    (Store.chains_linked hs _) (Or.inr hcap)
  rw [Store.chains_last hs hF] at hanc
  exact native_ready_finalized_header_mem S P run hn hv hcol 0 le_rfl
    (Valset.pairBudget_of_horizonBudget hobs.1 0) (by rw [hcD]; positivity) hT0 htT hvr
    (hpos0) fun j hj => by
      have hjJ : j = Simulation.nativeCutMap S policy rho hn n := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact absurd (hcut.1 j hlt) (not_le.mpr hj.2)
        · exact absurd (hj.1 _ hlt) (not_le.mpr hcut.2)
      subst hjJ
      have hst : ((projectedTrace S policy rho hn).state (rho.ownKey v)
          (Simulation.nativeCutMap S policy rho hn n)).fg =
          (Simulation.stateAt S policy rho hn v n).fg.toStore := by
        rw [projectedTrace_state_boundary, hkv, Simulation.project_eq]
        rfl
      rw [hst]
      exact hanc.mono fun X hX => ⟨rho.ownKey v, _, T, hT0, hcut.1, hy, hst ▸ hX⟩

end Consensus.Goldilocks.Dynasty
end
