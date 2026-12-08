module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRowCover
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCandidateReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalEqualityReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalStepInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportAcquisition
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Lemmas.Tactic.Linarith
public section

/-! # The strict signing-time branch of native report supply -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

private theorem previous_slot_after_renewal (Q : HealthyQueryAt S A V cfg M cap)
    {u : Nat} {t : Time}
    (ht : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ t) :
    Q.params.ts u ≤ Q.params.ts ((Q.params.slot t : Int) - 1) := by
  have hd := Q.params.toParams.hΔ
  have hz : 0 ≤ Q.params.ts (u + 1 : Nat) := by
    simp only [AC.ACParams.ts]
    positivity
  have ht0 : 0 ≤ t := by linarith
  have hs := (AC.ts_le_iff_le_slot Q.params ht0 ((u + 1 : Nat) : Int)).mp
    (by linarith : Q.params.ts (u + 1 : Nat) ≤ t)
  exact (AC.ts_le_iff Q.params).mpr (by push_cast at hs; omega)

private theorem final_joined_after_renewal (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {i u : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hlo : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ Q.trace.time i)
    (hhi : Q.trace.time i ≤ Q.deadline) :
    AC.joined Q.params (Q.trace.projAC.state y i) (Q.trace.time i) := by
  apply Simulation.projectedTrace_joined_of_awake S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision hy
    (b := AC.gbar Q.gst)
  · exact hmargin.trans (previous_slot_after_renewal Q hlo)
  · intro t hgt hti
    rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff]
    have htd := hti.trans hhi
    exact ⟨Q.healthy.2.1.2 _ t hgt (htd.trans Q.deadline_bounded)
        (fun hf => hy (Q.run.2.faultyAt_mono hti hf)),
      (le_max_right Q.gst 0).trans hgt, htd.trans Q.deadline_bounded⟩

/-- A strict-later signing acquires a report from this validator, retaining
the source ancestry needed by per-validator row coverage. -/
theorem final_report_of_later_renewals_source (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {u : Nat} {B : Blk Q.params} {t' : Time}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst)
        (Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ)))
    (hpub : Q.params.toParams.IsPublic t')
    (hsign : S.sign (Model.pubOf Q.run.1) y t' = true)
    (hstrict : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < t')
    (hdeadline : t' ≤ Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ)
    (hbound : Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ Q.deadline)
    (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hrenew : ∀ i ell, Q.trace.projAC.CallAt y i ell → ell.call = .toFG →
      Q.trace.time i = t' → ∀ r, u ≤ r →
      Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
      ∃ j D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D ∧
        ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
          l ∈ (Q.trace.projAC.state y i).locks ∧
          X ∈ ell.frame.tree ∧ X.root = l.block ∧
          (ell.frame.viableAncestor X).root = C.root ∧ l.fast = true ∧ r ≤ l.slot ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C) :
    ∃ i R, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time i)) ∧
      Generic.ReportAt Q.trace y i R ∧
      Q.trace.time i = t' ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
  have hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t' :=
    fun hf => hy (Q.run.2.faultyAt_mono
      (hdeadline.trans (le_max_right _ _)) hf)
  have hgt : AC.gbar Q.gst ≤ t' := by
    have hs := (AC.ts_le_iff Q.params).mpr
      (show (u : Int) ≤ (u + 1 : Nat) by omega)
    have hd := Q.params.toParams.hΔ
    linarith
  have haw : Q.trace.awake y t' := by
    rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff]
    have htd := hdeadline.trans hbound
    exact ⟨Q.healthy.2.1.2 _ t' hgt (htd.trans Q.deadline_bounded) hyt,
      (le_max_right Q.gst 0).trans hgt, htd.trans Q.deadline_bounded⟩
  obtain ⟨i, ell, hc, hcall, ht⟩ := Simulation.projectedTrace_toFG_of_signing_time S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid hyt hpub haw hsign
  have hyi : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i) := ht ▸ hyt
  have hj := final_joined_after_renewal Q hyi hmargin
    (ht ▸ hstrict.le) (ht ▸ hdeadline.trans hbound)
  obtain ⟨R, hR, hBR⟩ := Simulation.projectedTrace_report_of_renewals_at S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
    hyi hc hcall hj (ht ▸ hstrict) (hrenew i ell hc hcall ht)
  refine ⟨i, R, ?_, ⟨ell, Compose.projAC_callAt.mp hc, hcall, ?_⟩, ht, hBR⟩
  · exact fun hf => hy (Q.run.2.faultyAt_mono
      (max_le_max_left _ (ht ▸ hdeadline)) hf)
  · rw [projectedTrace_projAC] at hR
    rw [projectedTrace_ac_state]
    simpa only [Simulation.nativeACTrace_time_eq, ← projectedTrace_time] using hR.2.2

/-- A signing strictly after the warm update supplies the reset consumer's
report. Healthy wakefulness discharges joining; renewal history and viability
remain internal suppliers, and honesty is charged at the reset snapshot too. -/
theorem final_report_of_later_renewals (Q : HealthyQueryAt S A V cfg M cap)
    {z y : Fin (Fintype.card V)} {k u : Nat} {B : Blk Q.params} {t' : Time}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time (k + 1)))
    (hB : B ∈ (Q.trace.state z (k + 1)).fg.tree)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst)
        (Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ)))
    (hpub : Q.params.toParams.IsPublic t')
    (hsign : S.sign (Model.pubOf Q.run.1) y t' = true)
    (hstrict : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < t')
    (hdeadline : t' ≤ Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ)
    (hbound : Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ Q.deadline)
    (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hrenew : ∀ i ell, Q.trace.projAC.CallAt y i ell → ell.call = .toFG →
      Q.trace.time i = t' → ∀ r, u ≤ r →
      Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
      ∃ j D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D ∧
        ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
          l ∈ (Q.trace.projAC.state y i).locks ∧
          X ∈ ell.frame.tree ∧ X.root = l.block ∧
          (ell.frame.viableAncestor X).root = C.root ∧ l.fast = true ∧ r ≤ l.slot ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C) :
    ∃ y i R, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time i)) ∧
      Generic.ReportAt Q.trace y i R ∧
      Q.trace.time i ≤ Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ ∧
      ((Q.trace.state z (k + 1)).fg.σ B.root).h ≤
        ((Q.trace.state y i).fg.σ R.root).h := by
  obtain ⟨i, R, hi, hR, ht, hBR⟩ := final_report_of_later_renewals_source Q
    hy hpub hsign hstrict hdeadline hbound hmargin hrenew
  have hm := Simulation.projectedTrace_time_mono S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid
  have hac := projectedTrace_acRun S (fun n => (cfg.policies M n).toFGPolicy)
    Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨ell, hc, hcall, hreport⟩ := hR
  have hyi : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i) :=
    fun hf => hi (Q.run.2.faultyAt_mono (le_max_right _ _) hf)
  have hf := Simulation.projectedTrace_call_frame S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn hc
  have hmem := AC.toFG_mem_frame hreport
  have hRheld : R ∈ (Q.trace.state y i).fg.tree := by
    rw [hf, Node.frame_eq, Goldilocks.Store.toFrame_tree] at hmem
    exact hmem.1
  have G := heldStoreGeometry S (fun n => (cfg.policies M n).toFGPolicy)
    Q.run.2 Q.hn (max (Q.trace.time (k + 1)) (Q.trace.time i)) Q.valid Q.noCollision
  have hanc := G.lift_anc y i _ (hac.localRun.time_nonneg i) (le_max_right _ _)
    (fun _ hq => hm hq.le) hyi B R hBR hRheld
  have hBheld : B ∈ (Q.trace.state y i).fg.tree := by
    by_cases he : B = R
    · simpa only [he] using hRheld
    · exact (hanc.mem he).1
  have heq := G.shared_state z (k + 1) _ y i _ (hac.localRun.time_nonneg _)
    (le_max_left _ _) (fun _ hq => hm hq.le) hz (hac.localRun.time_nonneg _)
    (le_max_right _ _) (fun _ hq => hm hq.le) hyi B hB hBheld
  refine ⟨y, i, R, hi, ⟨ell, hc, hcall, hreport⟩, ht ▸ hdeadline, ?_⟩
  rw [heq]
  rw [projectedTrace_state, Simulation.project_eq] at hanc ⊢
  exact store_ancestry_height (Simulation.nativeTrace_store_reachable S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn y i) hanc

/-- Acquire a report for each fixed signer by the inclusive signing deadline.
The boundary signing uses an actual selected update; later signing uses
renewal history at its actual source call, not the boundary update's frame. -/
theorem final_source_by_sign_gap (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {u : Nat} {B : Blk Q.params}
    {af bf : Time} {m : Nat} {top : Prop} {J : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hbf : bf ≤ Q.deadline)
    (hlo : af ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ)
    (hhi : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ bf)
    (hcut : Healing.cutZ Q.params.toParams Q.gst ≤
      Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ)
    (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hpub : Q.params.toParams.IsPublic
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ))
    (hbound : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ Q.deadline)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst)
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ)))
    (hequality : S.sign (Model.pubOf Q.run.1) y
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) = true →
      ∃ k ell, AC.UpdateAt Q.trace.projAC y k u ell ∧
        Q.trace.time k = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
        B ∈ ell.frame.viableTree ell.frame.tree ∧
        AC.getConfirmation Q.params (Q.trace.projAC.state y k) ell.frame u = some B ∧
        AC.fastSelect Q.params (Q.trace.projAC.state y k) ell.frame u B = some B ∧
        ell.frame.viableAncestor B = B ∧
        ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state y k).locks
          ell.frame (Q.trace.time k) B ∧ B ∈ ell.frame.viableHeads)
    (hrenew : ∀ t, Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < t →
      t ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ →
      ∀ i ell, Q.trace.projAC.CallAt y i ell → ell.call = .toFG →
      Q.trace.time i = t → ∀ r, u ≤ r →
      Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
      ∃ j D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D ∧
        ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
          l ∈ (Q.trace.projAC.state y i).locks ∧
          X ∈ ell.frame.tree ∧ X.root = l.block ∧
          (ell.frame.viableAncestor X).root = C.root ∧ l.fast = true ∧ r ≤ l.slot ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C) :
    ∃ i R, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time i)) ∧
      Generic.ReportAt Q.trace y i R ∧
      Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ Q.trace.time i ∧
      Q.trace.time i ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
  have hd := Q.params.toParams.hΔ
  have hb0 : 0 ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ := by
    simp only [AC.ACParams.ts]
    positivity
  obtain ⟨t, hbt, htb, hpt, hst⟩ :=
    (Obligations.signGapAt_of_assumptions A (Model.pubOf Q.run.1) Q.hn).of_public
      (y := y) hb0 hpub
  rcases hbt.eq_or_lt with heq | hstrict
  · have hs : S.sign (Model.pubOf Q.run.1) y
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) = true := heq ▸ hst
    obtain ⟨k, ell, hu, ht, hvi, hconf, hfast, hva, hnv, hhead⟩ := hequality hs
    have hk : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k) := by
      apply fun hf => hy (Q.run.2.faultyAt_mono ?_ hf)
      rw [ht]
      exact (by linarith : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤
        Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ).trans (le_max_right _ _)
    obtain ⟨i, R, hi, hR, htime, hBR⟩ := final_report_after_update_transport Q hk hu
      (ht ▸ hs) hvi hconf hfast hva hnv win hbf (ht ▸ hlo) (ht ▸ hhi)
      (ht ▸ hcut) hmargin hhead
    refine ⟨i, R, hi, hR, ?_, ?_, hBR⟩
    · exact (htime.trans ht).ge
    · rw [htime, ht]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
  · obtain ⟨i, R, hi, hR, ht, hBR⟩ := final_report_of_later_renewals_source Q
      hy hpt hst hstrict htb hbound hmargin (hrenew t hstrict htb)
    exact ⟨i, R, hi, hR, ht ▸ hbt, ht ▸ htb, hBR⟩

/-- The actual ready reader remains honest at every bounded reset observation. -/
theorem final_reader_honest (Q : HealthyQueryAt S A V cfg M cap) {t : Time}
    (ht : t ≤ Q.deadline) : Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt t := by
  intro hf
  have hh := Q.ready.1
  rw [Model.Run.point] at hh
  apply hh
  simpa only [HealthyQueryAt.readerKey, Equiv.apply_symm_apply] using
    Q.run.2.faultyAt_mono ht hf

/-- Source ancestry in an actual report gives the first honest proposal's
height bound, using honesty at its proposal clock, not a later successor clock. -/
theorem final_honest_proposal_report_height (Q : HealthyQueryAt S A V cfg M cap)
    {u : Nat} {z y : Fin (Fintype.card V)} {k i : Nat} {B R : Blk Q.params}
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hR : Generic.ReportAt Q.trace y i R)
    (hBR : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) :
    ((Q.trace.state z (k + 1)).fg.σ B.root).h ≤
      ((Q.trace.state y i).fg.σ R.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have ht : Q.trace.time k = Q.params.ts u := by
    change Q.trace.time k = Q.params.toParams.slotTime u
    simpa only [hp.slot] using hp.proposes.2.2
  have hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time k) := by
    intro hf
    exact hp.honest (Q.run.2.faultyAt_mono
      (ht ▸ le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf)
  obtain ⟨_, _, _, _, _, hB, _⟩ := final_honest_proposal_source Q hp
  have G := heldStoreGeometry S policy Q.run.2 Q.hn
    (max (Q.trace.time k) (Q.trace.time i)) Q.valid Q.noCollision
  obtain ⟨ell, hc, _, hreport⟩ := hR
  have hheld : R ∈ (Q.trace.state y i).fg.tree := by
    have hm := AC.toFG_mem_frame hreport
    rw [Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn hc,
      Node.frame_eq, Goldilocks.Store.toFrame_tree] at hm
    exact hm.1
  have ha := G.lift_anc y i _ (hr.time_nonneg i) (le_max_right _ _)
    (fun _ hq => hr.time_mono hq.le) hy B R hBR hheld
  have hBy : B ∈ (Q.trace.state y i).fg.tree := by
    by_cases he : B = R
    · simpa only [he] using hheld
    · exact (ha.mem he).1
  have heq := G.shared_state z (k + 1) (Q.trace.time k) y i (Q.trace.time i)
    (hr.time_nonneg k) (le_max_left _ _)
    (fun q hq => hr.time_mono (by omega)) hz
    (hr.time_nonneg i) (le_max_right _ _) (fun _ hq => hr.time_mono hq.le) hy B hB hBy
  rw [heq]
  rw [projectedTrace_state, Simulation.project_eq] at ha ⊢
  exact store_ancestry_height (Simulation.nativeTrace_store_reachable S policy
    Q.run.2 Q.hn y i) ha

/-- Reset warmup supplies the report clock bounds and a fixed honest reader;
selection and renewal evidence are still supplied separately. -/
theorem reset_report_timing (Q : HealthyQueryAt S A V cfg M cap)
    {af bf : Time} {s₀ u : Nat}
    (haf : Q.start + 4 * Q.params.Δ ≤ af)
    (hs : af ≤ Q.params.toParams.slotTime s₀) (hwu : s₀ + 2 * S.k ≤ u)
    (hgap : Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ bf) (hbf : bf ≤ Q.deadline) :
    af ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
    Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
    AC.gbar Q.gst ≤ Q.params.ts u ∧
    Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) ∧
    Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst)
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ)) := by
  have hsu : Q.params.toParams.slotTime s₀ ≤ Q.params.ts u := by
    change Q.params.ts (s₀ : Int) ≤ Q.params.ts (u : Int)
    exact (AC.ts_le_iff Q.params).mpr (by exact_mod_cast (show s₀ ≤ u by omega))
  have hnext := (AC.ts_le_iff Q.params).mpr
    (show (u : Int) ≤ (u + 1 : Nat) by omega)
  have hd := Q.params.toParams.hΔ
  have hz := Healing.cutZ_le Q.params Q.gst
  have hg : AC.gbar Q.gst + 19 * Q.params.Δ + 1 = Q.start := rfl
  have hcut : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts (u + 1 : Nat) +
      2 * Q.params.Δ := by linarith
  refine ⟨by linarith, hcut, by linarith, ?_, ?_⟩
  · refine ⟨4 * (u : Int) + 6, ?_⟩
    simp only [AC.ACParams.ts]
    push_cast
    ring
  · apply final_reader_honest Q
    apply max_le (final_cutZ_le_deadline Q)
    exact hgap.trans hbf

/-- An actual source report from the ready reader supplies the reset report
height. Native selection and renewal producers must supply this source. -/
theorem reset_report_of_source (Q : HealthyQueryAt S A V cfg M cap)
    {u : Nat} {z : Fin (Fintype.card V)} {k : Nat} {B : Blk Q.params}
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    (hs : ∃ i R, Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time i)) ∧
      Generic.ReportAt Q.trace Q.readerKey i R ∧
      Q.trace.time i ≤ Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) :
    ∃ y i R, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time i)) ∧
      Generic.ReportAt Q.trace y i R ∧
      Q.trace.time i ≤ Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ ∧
      ((Q.trace.state z (k + 1)).fg.σ B.root).h ≤
        ((Q.trace.state y i).fg.σ R.root).h := by
  obtain ⟨i, R, hi, hR, ht, hBR⟩ := hs
  refine ⟨Q.readerKey, i, R, hi, hR, ht, ?_⟩
  exact final_honest_proposal_report_height Q hp
    (fun hf => hi (Q.run.2.faultyAt_mono (le_max_right _ _) hf)) hR hBR

/-- Selection is only confirmation plus fastSelect at the actual fixed reader.
Geometry/no-veto, renewals and the report-to-parent bridge remain separate. -/
theorem final_acquired_report_row (Q : HealthyQueryAt S A V cfg M cap)
    {v p : Fin (Fintype.card V)} {u k : Nat} {B P : Blk Q.params}
    {af bf ΔF hold T : Time} {m hfront : Nat} {top : Prop} {J : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hbf : bf ≤ Q.deadline)
    (hlo : af ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ)
    (hgap : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ bf)
    (hcut : Healing.cutZ Q.params.toParams Q.gst ≤
      Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ)
    (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hpub : Q.params.toParams.IsPublic
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ))
    (hv : Q.run.2.key v ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst)
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ)))
    (hselection : ∀ {y : Fin (Fintype.card V)} {j : Nat},
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      ∀ {ell : ACLabel (goldilocksNode Q.params)},
      AC.UpdateAt Q.trace.projAC y j u ell →
      Q.trace.time j ≤ bf → B ∈ ell.frame.tree →
      AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame u = some B ∧
      AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame u B = some B)
    (hupdate : S.sign (Model.pubOf Q.run.1) v
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) = true →
      ∃ j ell, AC.UpdateAt Q.trace.projAC v j u ell ∧
        Q.trace.time j = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
        B ∈ ell.frame.viableTree ell.frame.tree ∧ ell.frame.viableAncestor B = B ∧
        ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state v j).locks
          ell.frame (Q.trace.time j) B ∧ B ∈ ell.frame.viableHeads)
    (hrenew : ∀ t, Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < t →
      t ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ →
      ∀ i ell, Q.trace.projAC.CallAt v i ell → ell.call = .toFG →
      Q.trace.time i = t → ∀ r, u ≤ r →
      Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
      ∃ j D CV, AC.FastUpdateAt Q.trace.projAC v j r D CV ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D ∧
        ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
          l ∈ (Q.trace.projAC.state v i).locks ∧
          X ∈ ell.frame.tree ∧ X.root = l.block ∧
          (ell.frame.viableAncestor X).root = C.root ∧ l.fast = true ∧ r ≤ l.slot ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C)
    (svc : Generic.Service Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst ΔF Q.deadline hold)
    (hna : ∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time j)) →
      Q.trace.SignAt y j att → Q.trace.time j < T → att.h ≤ hfront)
    (hbefore : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ < T)
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hc : Q.trace.IsCall p k)
    (hdelivery : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ + ΔF ≤ Q.trace.time k)
    (hkb : Q.trace.time k ≤ Q.deadline)
    (hvk : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hBk : B ∈ (Q.trace.state p k).fg.tree)
    (hBP : (Q.trace.state p k).fg.Anc B P)
    (heq : ((Q.trace.state p k).fg.σ B.root).h = ((Q.trace.state p k).fg.σ P.root).h)
    (hbridge : ∀ i C, Generic.ReportAt Q.trace v i C →
      Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ Q.trace.time i →
      Q.trace.time i ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C →
      m - 1 ≤ ((Q.trace.state v i).fg.σ B.root).h ∧
      (top → ((Q.trace.state v i).fg.σ B.root).h = m - 1 →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) J B) ∧
      C ∈ (Q.trace.state p k).fg.tree ∧ (Q.trace.state p k).fg.Anc C P) :
    ∃ att j r, Q.trace.SignAt v j att ∧ att.WellFormed ∧ att.val = v ∧
      att.h = ((Q.trace.state p k).fg.σ P.root).h ∧
      att.T = ((Q.trace.state p k).fg.σ P.root).Th ∧
      Q.trace.time j ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ ∧
      r < k ∧ Q.trace.ProcessAttAt p r att := by
  have hg : 0 ≤ (A.signGap : Time) * Q.params.Δ :=
    mul_nonneg (Nat.cast_nonneg _) Q.params.toParams.hΔ.le
  have hhi : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ bf := by linarith
  obtain ⟨i, C, hi, hR, hbi, hit, hBC⟩ := final_source_by_sign_gap Q win hbf hlo hhi
    hcut hmargin hpub (hgap.trans hbf) hv (by
      intro hs
      obtain ⟨j, ell, hu, ht, hvi, hva, hnv, hhead⟩ := hupdate hs
      have hj : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time j) := by
        intro hf
        apply hv
        apply Q.run.2.faultyAt_mono _ hf
        rw [ht]
        exact (le_add_of_nonneg_right hg).trans (le_max_right _ _)
      obtain ⟨hconf, hfast⟩ := hselection hj hu (ht ▸ hhi) hvi.1
      exact ⟨j, ell, hu, ht, hvi, hconf, hfast, hva, hnv, hhead⟩) hrenew
  obtain ⟨hfloor, hroot, hCk, hCP⟩ := hbridge i C hR hbi hit hBC
  apply final_window_report_row_delivered Q win svc
    (t := Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ)
    (by
      have hn := (AC.ts_le_iff Q.params).mpr
        (show (u : Int) ≤ (u + 1 : Nat) by omega)
      linarith [Q.params.toParams.hΔ])
    hna hi hR (hlo.trans hbi) (hit.trans hgap) hit (hit.trans_lt hbefore)
    hBC hfloor hroot hp hc hdelivery hkb hvk hBk hCk hCP hBP heq

/-- A report above a held anchor is above the anchor's actual self-entry.
Report acquisition remains separate from this entry transport. -/
theorem final_report_entry_ancestry (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {k : Nat} {t : Time} {B R : Blk Q.params}
    (ht : 0 ≤ t) (hb : t ≤ Q.deadline)
    (hle : ∀ q < k, Q.trace.time q ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hB : B ∈ (Q.trace.state y k).fg.tree)
    (hBR : Anc (Q.trace.HonestBlocksAt
      (fun u => {x | Q.run.2.key x ∉ Q.run.2.faultyAt u})) B R) :
    ∃ T ∈ (Q.trace.state y k).fg.tree,
      T.root = ((Q.trace.state y k).fg.σ B.root).Th ∧
      (Q.trace.state y k).fg.Anc T B ∧
      ((Q.trace.state y k).fg.σ T.root).h = ((Q.trace.state y k).fg.σ B.root).h ∧
      ((Q.trace.state y k).fg.σ T.root).Th = T.root ∧
      Anc (Q.trace.HonestBlocksAt
        (fun u => {x | Q.run.2.key x ∉ Q.run.2.faultyAt u})) T R := by
  have G := heldStoreGeometry S (fun n => (cfg.policies M n).toFGPolicy)
    Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  obtain ⟨⟨T, hT, hroot, hTB, hh, hTh⟩, _⟩ := G.entry y k t ht hb hle hy B hB
  have sub : (Q.trace.state y k).fg.tree ⊆ Q.trace.HonestBlocksAt
      (fun u => {x | Q.run.2.key x ∉ Q.run.2.faultyAt u}) := by
    intro C hC
    exact ⟨y, k, t, ht, hle, hy, hC⟩
  exact ⟨T, hT, hroot, hTB, hh, hTh.trans hroot.symm, (hTB.mono sub).trans hBR⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
