module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ReportPairing
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

private theorem final_report_attest_attempt (Q : HealthyQueryAt S A V cfg M cap)
    {v : Fin (Fintype.card V)} {i : Nat} {C : Blk Q.params}
    (hR : Generic.ReportAt Q.trace v i C) :
    ∃ signed, Q.trace.CallAt v (i + 1) (.fg (.attest C signed)) ∧
      Q.trace.time (i + 1) = Q.trace.time i ∧
      (Q.trace.state v (i + 1)).fg = (Q.trace.state v i).fg := by
  obtain ⟨ell, hc, hcall, ht⟩ := hR
  exact projected_report_next S (fun n => (cfg.policies M n).toFGPolicy)
    Q.run.2 Q.hn hc hcall ht

set_option backward.isDefEq.respectTransparency false in
private theorem final_raw_row_at_equal_parent (Q : HealthyQueryAt S A V cfg M cap)
    {v p : Fin (Fintype.card V)} {i k : Nat} {c T : Time} {hfront : Nat}
    {B C P : Blk Q.params} {signed : Option (FG.Att (Fintype.card V))}
    (hna : ∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt (max c (Q.trace.time j)) →
      Q.trace.SignAt y j att → Q.trace.time j < T → att.h ≤ hfront)
    (hv : Q.run.2.key v ∉ Q.run.2.faultyAt (max c (Q.trace.time i)))
    (hib : Q.trace.time i ≤ Q.deadline)
    (hc : Q.trace.CallAt v i (.fg (.attest C signed))) (hiT : Q.trace.time i < T)
    (hC : C ∈ (Q.trace.state v i).fg.tree)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C)
    (hkind : ((Q.trace.state v i).fg.σ C.root).h = ((Q.trace.state v i).fg.σ B.root).h →
      ((Q.trace.state v i).fg.σ B.root).h = hfront ∨
      (Q.trace.state v i).fg.hj < ((Q.trace.state v i).fg.σ B.root).h ∨
      ((Q.trace.state v i).fg.hj = ((Q.trace.state v i).fg.σ B.root).h ∧
        (Q.trace.state v i).fg.Anc (Q.trace.state v i).fg.J C))
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hkb : Q.trace.time k ≤ Q.deadline)
    (hBk : B ∈ (Q.trace.state p k).fg.tree) (hCk : C ∈ (Q.trace.state p k).fg.tree)
    (hCP : (Q.trace.state p k).fg.Anc C P) (hBP : (Q.trace.state p k).fg.Anc B P)
    (heq : ((Q.trace.state p k).fg.σ B.root).h = ((Q.trace.state p k).fg.σ P.root).h) :
    ∃ att j, Q.trace.SignAt v j att ∧ att.WellFormed ∧ att.val = v ∧
      att.h = ((Q.trace.state p k).fg.σ P.root).h ∧
      att.T = ((Q.trace.state p k).fg.σ P.root).Th ∧ Q.trace.time j ≤ Q.trace.time i := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have geom := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn H facts
    (by funext y j pair qs root h
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y j pair qs root h))
  apply Generic.selected_raw_row_of_attest_equal_parent geom hr
    (Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn
      Q.valid Q.noCollision) ?_
    (fun _ _ _ _ hs => Simulation.projectedTrace_sign_wellFormed S policy Q.run.2 Q.hn hs)
    ?_ facts crossing hna hv hib hib ?_ ?_ hc hiT hC hBC hkind
    (hr.time_nonneg k) hkb (fun _ hq => hr.time_mono hq.le) hp hBk hCk hCP hBP heq
  · intro y j D att hy hjb hj
    obtain ⟨a, ha, hR, ht, hfg⟩ :=
      Simulation.projectedTrace_sign_source S policy Q.run.2 Q.hn hj
    have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn H Q.deadline
    have hheld := Generic.selected_report_held_of_geometry geom src (hr.time_nonneg a)
      (ht.trans_le hjb) (fun _ hq => hr.time_mono hq.le) (ht ▸ hy) hR
    exact hfg ▸ hheld
  · intro y j D att _ _
    have inv := store_chain_invariant
      (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn y j)
      (((Q.trace.state y j).fg.σ D.root).Th)
    rw [projectedTrace_state, Simulation.project_eq] at inv
    rw [projectedTrace_state, Simulation.project_eq]
    exact ⟨inv.one_le_h, inv.hj_lt_h,
      fun a ha => (inv.mem_pending a ha).2.trans_lt inv.hj_lt_h⟩
  · intro horizon hh
    have he := congrArg (fun tr => tr.observationHorizon)
      (projectedTrace_projAC S policy Q.run.2 Q.hn)
    have hhor : Q.trace.observationHorizon = some Q.run.2.horizon := by
      simpa only [RunTrace.projAC, Simulation.nativeACTrace_observationHorizon_eq] using he
    rw [hhor] at hh
    exact Option.some.inj (Option.mem_def.mp hh) ▸ hib.trans Q.deadline_bounded
  · intro pair qs root h hcount
    exact final_counted_budget Q
      (fun hf => hv (Q.run.2.faultyAt_mono (le_max_right _ _) hf)) hcount

private theorem final_no_restart_before_deadline (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {k : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hr : Q.trace.RestartAt y k) (hb : Q.trace.time k ≤ Q.deadline) :
    Q.trace.time k ≤ AC.gbar Q.gst := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  obtain ⟨l, hc, hl⟩ := hr
  have hca := (Simulation.nativeACTrace_callAt S policy Q.run.2 Q.hn y k l).mpr
    ((projectedTrace_callAt S policy Q.run.2 Q.hn y k (.ac l)).mp hc)
  obtain ⟨i, t, he, _, ht⟩ :=
    Simulation.nativeACTrace_restart_origin S policy Q.run.2 Q.hn ⟨l, hca, hl⟩
  have htk : Q.trace.time k = t := by
    simpa only [Simulation.nativeACTrace_time_eq, projectedTrace_time] using ht
  obtain ⟨_, _, hs⟩ := Q.valid.restart_at_wake _ _ (List.mem_of_getElem? he)
  by_contra hn
  have hgt : AC.gbar Q.gst ≤ t - 1 := by
    rw [htk] at hn
    exact Int.le_sub_one_of_lt (lt_of_not_ge hn)
  have hprev : t - 1 ≤ Q.trace.time k := by rw [htk]; linarith
  have haw := Q.healthy.2.1.2 (Q.run.2.key y) (t - 1) hgt
    (hprev.trans (hb.trans Q.deadline_bounded))
    (fun hf => hy (Q.run.2.faultyAt_mono hprev hf))
  change Q.run.1.awake (Q.run.2.key y) (t - 1) = true at haw
  rw [hs] at haw
  cases haw

/-- A row signed by `t` is processed before a later honest call `ΔF` after
`t`, by a signer still honest at that call. -/
theorem final_row_service_before_call (Q : HealthyQueryAt S A V cfg M cap)
    {ΔF hold t : Time}
    (svc : Generic.Service Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst ΔF Q.deadline hold)
    (ht : AC.gbar Q.gst ≤ t)
    {p v : Fin (Fintype.card V)} {k j : Nat} {att : FG.Att (Fintype.card V)}
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hc : Q.trace.IsCall p k) (hdelivery : t + ΔF ≤ Q.trace.time k)
    (hkb : Q.trace.time k ≤ Q.deadline)
    (hs : Q.trace.SignAt v j att) (hjt : Q.trace.time j ≤ t)
    (hv : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time k)) :
    ∃ r < k, Q.trace.ProcessAttAt p r att := by
  have hr := Simulation.projectedTrace_localRun S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
  have hsig : max (Q.trace.time j) Q.gst ≤ t :=
    max_le hjt ((le_max_left Q.gst 0).trans ht)
  have hdl : ∀ r ≤ k,
      Q.trace.deadline p r (max (Q.trace.time j) Q.gst) ΔF ≤ t + ΔF := by
    intro r hrk
    have hd := Compose.deadline_le_of_restarts
      (fun a har hrestart => final_no_restart_before_deadline Q
        (fun hf => hp (Q.run.2.faultyAt_mono
          (hr.time_mono (har.trans hrk)) hf)) hrestart
        ((hr.time_mono (har.trans hrk)).trans hkb))
      (max (Q.trace.time j) Q.gst) ΔF
    have hm := max_le hsig ht
    linarith
  obtain ⟨r, hrk, hproc, hlt⟩ := svc.signedRow v j att
    (hr.antitone (hjt.trans (by linarith [svc.deltaF])) hv) hs
    (fun _ _ _ _ _ => hr.antitone (by linarith [svc.hold_le]) hv)
    p k hp hc hkb (by linarith [hdl k le_rfl])
  refine ⟨r, lt_of_le_of_ne hrk (fun he => ?_), hproc⟩
  subst he
  linarith only [hdl r le_rfl, hlt, hdelivery]

/-- An actual report supplies a historical well-formed row for the equal-height
parent; bounded healthy service processes it before the later honest call. -/
theorem final_report_row_delivered (Q : HealthyQueryAt S A V cfg M cap)
    {ΔF hold t c T : Time} {hfront : Nat}
    (svc : Generic.Service Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst ΔF Q.deadline hold)
    (ht : AC.gbar Q.gst ≤ t)
    (hna : ∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt (max c (Q.trace.time j)) →
      Q.trace.SignAt y j att → Q.trace.time j < T → att.h ≤ hfront)
    {v p : Fin (Fintype.card V)} {i k : Nat} {B C P : Blk Q.params}
    (hv : Q.run.2.key v ∉ Q.run.2.faultyAt (max c (Q.trace.time i)))
    (hR : Generic.ReportAt Q.trace v i C)
    (hit : Q.trace.time i ≤ t) (hiT : Q.trace.time i < T)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C)
    (hkind : ((Q.trace.state v i).fg.σ C.root).h = ((Q.trace.state v i).fg.σ B.root).h →
      ((Q.trace.state v i).fg.σ B.root).h = hfront ∨
      (Q.trace.state v i).fg.hj < ((Q.trace.state v i).fg.σ B.root).h ∨
      ((Q.trace.state v i).fg.hj = ((Q.trace.state v i).fg.σ B.root).h ∧
        (Q.trace.state v i).fg.Anc (Q.trace.state v i).fg.J C))
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hc : Q.trace.IsCall p k) (hdelivery : t + ΔF ≤ Q.trace.time k)
    (hkb : Q.trace.time k ≤ Q.deadline)
    (hvk : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hBk : B ∈ (Q.trace.state p k).fg.tree) (hCk : C ∈ (Q.trace.state p k).fg.tree)
    (hCP : (Q.trace.state p k).fg.Anc C P) (hBP : (Q.trace.state p k).fg.Anc B P)
    (heq : ((Q.trace.state p k).fg.σ B.root).h = ((Q.trace.state p k).fg.σ P.root).h) :
    ∃ att j r, Q.trace.SignAt v j att ∧ att.WellFormed ∧ att.val = v ∧
      att.h = ((Q.trace.state p k).fg.σ P.root).h ∧
      att.T = ((Q.trace.state p k).fg.σ P.root).Th ∧
      Q.trace.time j ≤ t ∧ r < k ∧ Q.trace.ProcessAttAt p r att := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  obtain ⟨signed, hatt, htime, hfg⟩ := final_report_attest_attempt Q hR
  have hib : Q.trace.time i ≤ Q.deadline :=
    hit.trans ((le_add_of_nonneg_right svc.deltaF.le).trans (hdelivery.trans hkb))
  have hh : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time i) :=
    fun hf => hv (Q.run.2.faultyAt_mono (le_max_right _ _) hf)
  have hC := Generic.selected_report_held_of_geometry
    (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline)
    (hr.time_nonneg i) hib (fun _ hq => hr.time_mono hq.le) hh hR
  obtain ⟨att, j, hs, hw, hval, hheight, hTh, hj⟩ := final_raw_row_at_equal_parent Q hna
    (htime ▸ hv) (htime ▸ hib) hatt (htime ▸ hiT) (hfg ▸ hC) hBC
    (hfg ▸ hkind) hp hkb hBk hCk hCP hBP heq
  have hjt : Q.trace.time j ≤ t := hj.trans (htime ▸ hit)
  obtain ⟨r, hrk, hproc⟩ := final_row_service_before_call Q svc ht hp hc hdelivery hkb hs hjt hvk
  exact ⟨att, j, r, hs, hw, hval, hheight, hTh, hjt, hrk, hproc⟩

/-- The signing deadline after a proposal leaves enough delivery time before a
proposal one final gap later, including the release hold. -/
theorem final_row_delivery_slack_of_gap (Q : HealthyQueryAt S A V cfg M cap)
    {u x : Nat} {t : Time} (hux : u + A.finalSlots ≤ x)
    (ht : t ≤ Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) :
    t + (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) ≤
      Q.params.toParams.slotTime x := by
  have hfg := Q.healthy.2.2.1
  change Q.run.1.ΔFG ≤ (A.fgDelay : Time) * Q.run.1.ΔAC at hfg
  have hdel := Obligations.release_final_delivery (f := A.fgSlots)
    (R := A.releaseGap) (G := A.signGap) Q.run.1.ΔAC_pos
    (by simpa only [A.fgDelay_val] using hfg)
  have hslots : (u : Time) + A.finalSlots ≤ x := by exact_mod_cast hux
  change t ≤ 4 * Q.run.1.ΔAC * ((u + 1 : Nat) : Time) +
    2 * Q.run.1.ΔAC + (A.signGap : Time) * Q.run.1.ΔAC at ht
  change t + _ ≤ 4 * Q.run.1.ΔAC * (x : Time)
  rw [← A.finalSlots_eq] at hdel
  push_cast at ht
  nlinarith [Q.run.1.ΔAC_pos]

/-- The signing deadline after a warm proposal leaves enough delivery time
before a proposal separated by the timeout, including the release hold. -/
theorem final_row_delivery_slack (Q : HealthyQueryAt S A V cfg M cap)
    {u x : Nat} {t : Time} (hux : u + S.δt ≤ x)
    (ht : t ≤ Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) :
    t + (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) ≤
      Q.params.toParams.slotTime x :=
  final_row_delivery_slack_of_gap Q (by
    have h : 3 * A.finalSlots ≤ S.δt := A.timeout
    omega) ht

set_option backward.isDefEq.respectTransparency false in
private theorem source_safe_kind (Q : HealthyQueryAt S A V cfg M cap)
    {af bf : Time} {m hfront : Nat} {top : Prop} {J B C : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) af bf m top J)
    {v : Fin (Fintype.card V)} {i : Nat}
    (hv : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hlo : af ≤ Q.trace.time i) (hhi : Q.trace.time i ≤ bf)
    (hib : Q.trace.time i ≤ Q.deadline)
    (hC : C ∈ (Q.trace.state v i).fg.tree)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C)
    (hfloor : m - 1 ≤ ((Q.trace.state v i).fg.σ B.root).h)
    (hroot : top → ((Q.trace.state v i).fg.σ B.root).h = m - 1 →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) J B) :
    ((Q.trace.state v i).fg.σ C.root).h = ((Q.trace.state v i).fg.σ B.root).h →
      ((Q.trace.state v i).fg.σ B.root).h = hfront ∨
      (Q.trace.state v i).fg.hj < ((Q.trace.state v i).fg.σ B.root).h ∨
      ((Q.trace.state v i).fg.hj = ((Q.trace.state v i).fg.σ B.root).h ∧
        (Q.trace.state v i).fg.Anc (Q.trace.state v i).fg.J C) := by
  intro _
  have G := heldStoreGeometry S (fun n => (cfg.policies M n).toFGPolicy)
    Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have ht := Simulation.projectedTrace_time_nonneg S _ Q.run.2 Q.hn Q.valid i
  have hpre := fun q (hq : q < i) =>
    Simulation.projectedTrace_time_mono S _ Q.run.2 Q.hn Q.valid hq.le
  have hM := win.M_eq v i hv hlo hhi
  have hj := G.hj_lt_hmax v i _ ht hib hpre hv
  change (Q.trace.state v i).fg.hj < (Q.trace.state v i).fg.hmax at hj
  by_cases hh : (Q.trace.state v i).fg.hj < ((Q.trace.state v i).fg.σ B.root).h
  · exact Or.inr (Or.inl hh)
  · have he : (Q.trace.state v i).fg.hj = ((Q.trace.state v i).fg.σ B.root).h := by omega
    have htop : top := (win.top_iff v i hv hlo hhi).mp (by omega)
    have hJB := hroot htop (by omega)
    have hJC := G.lift_anc v i _ ht hib hpre hv J C (hJB.trans hBC) hC
    exact Or.inr (Or.inr ⟨he, (win.root_eq v i hv hlo hhi htop) ▸ hJC⟩)

/-- Window geometry supplies safe signing even at the top equality case;
the actual report then delivers this validator's row before the later call. -/
theorem final_window_report_row_delivered (Q : HealthyQueryAt S A V cfg M cap)
    {ΔF hold t c T af bf : Time} {hfront m : Nat} {top : Prop} {J : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) af bf m top J)
    (svc : Generic.Service Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst ΔF Q.deadline hold)
    (ht : AC.gbar Q.gst ≤ t)
    (hna : ∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt (max c (Q.trace.time j)) →
      Q.trace.SignAt y j att → Q.trace.time j < T → att.h ≤ hfront)
    {v p : Fin (Fintype.card V)} {i k : Nat} {B C P : Blk Q.params}
    (hv : Q.run.2.key v ∉ Q.run.2.faultyAt (max c (Q.trace.time i)))
    (hR : Generic.ReportAt Q.trace v i C)
    (hlo : af ≤ Q.trace.time i) (hhi : Q.trace.time i ≤ bf)
    (hit : Q.trace.time i ≤ t) (hiT : Q.trace.time i < T)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C)
    (hfloor : m - 1 ≤ ((Q.trace.state v i).fg.σ B.root).h)
    (hroot : top → ((Q.trace.state v i).fg.σ B.root).h = m - 1 →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) J B)
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hc : Q.trace.IsCall p k) (hdelivery : t + ΔF ≤ Q.trace.time k)
    (hkb : Q.trace.time k ≤ Q.deadline)
    (hvk : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hBk : B ∈ (Q.trace.state p k).fg.tree) (hCk : C ∈ (Q.trace.state p k).fg.tree)
    (hCP : (Q.trace.state p k).fg.Anc C P) (hBP : (Q.trace.state p k).fg.Anc B P)
    (heq : ((Q.trace.state p k).fg.σ B.root).h = ((Q.trace.state p k).fg.σ P.root).h) :
    ∃ att j r, Q.trace.SignAt v j att ∧ att.WellFormed ∧ att.val = v ∧
      att.h = ((Q.trace.state p k).fg.σ P.root).h ∧
      att.T = ((Q.trace.state p k).fg.σ P.root).Th ∧
      Q.trace.time j ≤ t ∧ r < k ∧ Q.trace.ProcessAttAt p r att := by
  have hib : Q.trace.time i ≤ Q.deadline :=
    hit.trans ((le_add_of_nonneg_right svc.deltaF.le).trans (hdelivery.trans hkb))
  have hh : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time i) :=
    fun hf => hv (Q.run.2.faultyAt_mono (le_max_right _ _) hf)
  have hr := Simulation.projectedTrace_localRun S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
  have hC := Generic.selected_report_held_of_geometry
    (heldStoreGeometry S _ Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S _ Q.run.2 Q.hn
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline)
    (hr.time_nonneg i) hib (fun _ hq => hr.time_mono hq.le) hh hR
  exact final_report_row_delivered Q svc ht hna hv hR hit hiT hBC
    (source_safe_kind Q win hh hlo hhi hib hC hBC hfloor hroot)
    hp hc hdelivery hkb hvk hBk hCk hCP hBP heq

/-- Per-validator report sources assemble the processed-row cover consumed by
own-round completeness. Source production and source-to-parent ancestry stay
explicit; neither selection nor renewal is inferred from a report's height. -/
theorem final_window_rows_cover (Q : HealthyQueryAt S A V cfg M cap)
    {ΔF hold t c T af bf : Time} {hfront m : Nat} {top : Prop} {J : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) af bf m top J)
    (svc : Generic.Service Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst ΔF Q.deadline hold)
    (ht : AC.gbar Q.gst ≤ t)
    (hna : ∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt (max c (Q.trace.time j)) →
      Q.trace.SignAt y j att → Q.trace.time j < T → att.h ≤ hfront)
    {p : Fin (Fintype.card V)} {k : Nat} {B P : Blk Q.params}
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hc : Q.trace.IsCall p k) (hdelivery : t + ΔF ≤ Q.trace.time k)
    (hkb : Q.trace.time k ≤ Q.deadline)
    (hBk : B ∈ (Q.trace.state p k).fg.tree)
    (hBP : (Q.trace.state p k).fg.Anc B P)
    (heq : ((Q.trace.state p k).fg.σ B.root).h = ((Q.trace.state p k).fg.σ P.root).h)
    (hsources : ∀ v, Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time k) →
      ∃ i C, Q.run.2.key v ∉ Q.run.2.faultyAt (max c (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace v i C ∧
        af ≤ Q.trace.time i ∧ Q.trace.time i ≤ bf ∧
        Q.trace.time i ≤ t ∧ Q.trace.time i < T ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C ∧
        m - 1 ≤ ((Q.trace.state v i).fg.σ B.root).h ∧
        (top → ((Q.trace.state v i).fg.σ B.root).h = m - 1 →
          Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) J B) ∧
        C ∈ (Q.trace.state p k).fg.tree ∧ (Q.trace.state p k).fg.Anc C P) :
    ∀ v, Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time k) →
      ∃ att, att.val = v ∧ att.h = ((Q.trace.state p k).fg.σ P.root).h ∧
        att.T = ((Q.trace.state p k).fg.σ P.root).Th ∧
        ∃ r < k, Q.trace.ProcessAttAt p r att := by
  intro v hvk
  obtain ⟨i, C, hv, hR, hlo, hhi, hit, hiT, hBC, hfloor, hroot, hCk, hCP⟩ :=
    hsources v hvk
  obtain ⟨att, _, r, _, _, hval, hh, hTh, _, hrk, hproc⟩ :=
    final_window_report_row_delivered Q win svc ht hna hv hR hlo hhi hit hiT
      hBC hfloor hroot hp hc hdelivery hkb hvk hBk hCk hCP hBP heq
  exact ⟨att, hval, hh, hTh, r, hrk, hproc⟩

end Consensus.Goldilocks.Dynasty.FinalProgress

end
