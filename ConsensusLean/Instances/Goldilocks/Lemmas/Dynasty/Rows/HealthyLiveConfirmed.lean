module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealthyInclusion
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetNative
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSourceCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeInclusion
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeSleepyLive
import ConsensusLean.Lemmas.Problem.Valset.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Healthy liveness of the confirmed output

For the available and stable capabilities (both read `confirmed`), healthy liveness holds
natively (`healthy_live_confirmed`). For a query time `t` after the heal time and a reader
ready at `T = t + (4X + 6)ΔAC`, the healthy query at that reader's tick supplies a reset
that drains before `t`, the single-slot recurrence supplies a ready designated proposer of a
slot `s` in `(t, t + 4XΔAC]`, and its own proposal is in every reader's confirmed read at
`T ≥ t_s + 6ΔAC` (`healthy_include_at`, `native_ready_read_header_mem`). -/

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape FinalProgress Blocks

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V) (K : DynamicContract S A)

set_option backward.isDefEq.respectTransparency false in
/-- **Healthy liveness of the confirmed output**: the available and stable rows of
`HealthyLive`, with their own premises and no others. -/
theorem healthy_live_confirmed :
    let F := AsChainShape.dynamicAdapter S cfg C
    let base := K.toCapabilityContract.base
    DynamicPremises S A V cfg C K → ∀ M ∈ C.supports,
      let sys := WSys (F.shape M) V
      ∀ cap g, (cap = .available ∨ cap = .stable) → schema.output cap = some g →
        ∀ idx gst, sys.Holds
          (fun r => sys.Healthy (shapeProgress (Shape.unweighted (F.shape M)) V).toExternal
              base gst r ∧
            Valset.FGObservationBudget _ (F.interface M) r ∧
            sys.prog (shapeProgress (Shape.unweighted (F.shape M)) V) base cap idx
                (sys.ready base gst r)
              (sys.pt r).horizon r)
          (fun r => ProposalLiveReady r.2 (sys.cDur base r) g (sys.heal base cap idx gst r)
            (base.params.latency cap idx)) := by
  intro F base _ M _ sys cap g hcap hg idx gst r hv hA
  obtain ⟨E, rho⟩ := r
  by_cases hcol : rho.HashCollision
  · exact Or.inr hcol
  refine Or.inl ?_
  obtain ⟨hh, hobs, hprog⟩ := hA
  have hg' : g = Out.confirmed := by
    rcases hcap with rfl | rfl <;> exact Option.some.inj hg.symm
  subst hg'
  intro t ht htT hex
  obtain ⟨v₀, hr₀⟩ := hex
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  let P := cfg.policies M
  let policy := fun n => (P n).toFGPolicy
  let sp := S.params (Model.pubOf E) hn
  have hΔ : (1 : Time) ≤ E.ΔAC := E.ΔAC_pos
  have hlat : ((base.params.latency cap idx : Nat) : Time) =
      4 * ((idx.1 : Nat) : Time) + 6 := by
    rcases hcap with rfl | rfl <;>
    · change ((4 * (idx.1 : Nat) + 6 : Nat) : Time) = _
      push_cast
      ring
  set T := t + ((base.params.latency cap idx : Nat) : Time) * E.ΔAC with hTdef
  have hT : T = t + (4 * ((idx.1 : Nat) : Time) + 6) * E.ΔAC := by rw [hTdef, hlat]
  have hX : (0 : Time) ≤ ((idx.1 : Nat) : Time) := Nat.cast_nonneg _
  -- the healthy query at the reader's tick at `T`
  have hheal0 : 0 ≤ sys.heal base cap idx gst ⟨E, rho⟩ := by
    change 0 ≤ max gst 0 + _
    exact add_nonneg (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg _)
      (show (0 : Time) ≤ E.ΔAC by linarith))
  have ht0 : 0 ≤ t := hheal0.trans ht
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hcD : sys.cDur base ⟨E, rho⟩ = 19 * E.ΔAC := rfl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hv.tick_total v₀ T hT0 htT hr₀.1
    (hr₀.2 _ (max_le hT0 (by rw [hcD]; linarith)) le_rfl))
  have hcut : rho.cutTime (i + 1) = T := by
    simp only [Model.Run.cutTime, hi]
    rfl
  have hib : i + 1 ≤ rho.events.length :=
    Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp hi).1
  let Q : HealthyQueryAt S A V cfg M cap :=
    { run := ⟨E, rho⟩, hn := hn, index := idx, gst := gst, query := t, stop := rho.horizon,
      reader := v₀, cut := i + 1, valid := hv, noCollision := hcol, observationBudget := hobs,
      healthy := hh, progress := hprog, stop_bounded := le_rfl, mature := ht,
      query_stop := by
        have : (0 : Time) ≤ ((base.params.latency cap idx : Nat) : Time) * E.ΔAC := by
          positivity
        linarith,
      cut_bound := hib,
      query_deadline := by
        rw [hcut]
        have : (0 : Time) ≤ ((base.params.latency cap idx : Nat) : Time) * E.ΔAC := by
          positivity
        linarith,
      ready := hcut ▸ hr₀ }
  have hQd : Q.deadline = T := hcut
  -- the reset and its drain before `t`
  obtain ⟨a, ha, -⟩ := final_reset_native_within Q
  have hdrain : Healing.drainTime Q.params a ≤ t := healthy_drain_le_query Q ha
  have hcover := final_deep_cover Q ha
  -- the designated proposer after `t`
  have hpat : (if cap = .final then finalWindow A else Pattern.single) = Pattern.single := by
    rcases hcap with rfl | rfl <;> rfl
  have hrec := query_recurrence Q
  rw [hpat] at hrec
  have hlen : t + (((⟨Pattern.single, idx.1, 1⟩ : Recurrence).len : Nat) : Time) *
      Q.grid.slotLen ≤ rho.horizon := by
    have : (((⟨Pattern.single, idx.1, 1⟩ : Recurrence).len : Nat) : Time) =
        ((idx.1 : Nat) : Time) := by
      simp [Recurrence.len, Pattern.span, Pattern.single]
    rw [this]
    change t + _ * (4 * E.ΔAC) ≤ rho.horizon
    rw [hT] at htT
    nlinarith
  obtain ⟨s, hts, hts', hrd⟩ := hrec t (final_query_after_ready Q) hlen hlen
  obtain ⟨⟨y, hysel⟩, hall⟩ := hrd 0 (by simp [Pattern.single])
  obtain ⟨hready, hhon⟩ := hall y hysel
  simp only [Nat.add_zero] at hysel hready hhon
  have hslot : Q.grid.slotTime s = sp.ts s := by
    change (s : Time) * (4 * E.ΔAC) = 4 * E.ΔAC * (s : Time)
    ring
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
  have hΔsp : sp.Δ = E.ΔAC := rfl
  have htsD : sp.ts s + 6 * sp.Δ ≤ T := by rw [hT, hΔsp]; linarith
  have htsb : sp.ts s ≤ rho.horizon := by linarith [sp.toParams.hΔ]
  have hhold : rho.key y ∉ rho.faultyAt (sp.ts s + sp.Δ) := by
    have h := hhon
    change rho.key y ∉ rho.faultyAt (min (sp.ts s + ((1 : Nat) : Time) * E.ΔAC) rho.horizon) at h
    rwa [Nat.cast_one, one_mul, min_eq_left (by linarith [sp.toParams.hΔ])] at h
  obtain ⟨B, q, ho, hBs, hBp, hτ, hpp, hrel⟩ := native_ready_proposal S policy rho hn hv hcol
    hs0 hysel (by change 4 * E.ΔAC ≤ 19 * E.ΔAC + 1; linarith) hready htsb
  have hobj : blockObj (binding := S.vote) sp B = Model.Obj.mk (.signed y (.proposer s))
      (.item (headerOf sp B)) (payloadObjs (binding := S.vote) B.fgPayload B.acPayload) := by
    rw [← hBp, ← hBs]
    rfl
  have hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s := by
    have hs := final_query_after_ready Q
    change max (max gst 0 + 19 * E.ΔAC + 1) 0 ≤ t at hs
    change max gst 0 + 4 * E.ΔAC ≤ sp.ts s
    have := le_max_left (max gst 0 + 19 * E.ΔAC + 1) 0
    linarith
  refine ⟨sp.ts s, y, headerOf sp B, hts, hready, ⟨hready.1, .proposer s,
    payloadObjs (binding := S.vote) B.fgPayload B.acPayload, hBs.symm, hobj ▸ hrel⟩, ?_⟩
  intro v hvr
  have hkv : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  let run : (WSys (AsChainShape.goldilocks S policy) V).Run := ⟨E, rho⟩
  exact native_ready_read_header_mem S P run hn hv hcol 0 le_rfl
    (Valset.pairBudget_of_horizonBudget hobs.1 0) (by rw [hcD]; positivity) hT0 htT hvr
    (hBs ▸ hs0) fun j hj =>
      healthy_include_at Q ha hcover (hdrain.trans hts.le) hgu hBs ho hτ hpp hhold htsD
        hQd.ge (by
          change rho.point.Ready _ (rho.key (rho.ownKey v)) _
          rw [hkv]
          exact hvr) hj

end Consensus.Goldilocks.Dynasty
end
