module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCandidateReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportAcquisition
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
public section

/-! # The strict signing-time branch of native report supply -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

private theorem previous_slot_after_renewal (Q : FinalQueryAt S A V cfg M)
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

private theorem final_joined_after_renewal (Q : FinalQueryAt S A V cfg M)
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

/-- A signing strictly after the warm update supplies the reset consumer's
report. Healthy wakefulness discharges joining; renewal history and viability
remain internal suppliers, and honesty is charged at the reset snapshot too. -/
theorem final_report_of_later_renewals (Q : FinalQueryAt S A V cfg M)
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
  obtain ⟨C, hC, hBC⟩ := Simulation.projectedTrace_candidate_of_renewals S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
    hyi (ht ▸ hstrict) (hrenew i ell hc hcall ht)
  obtain ⟨R, hR, hheight⟩ := final_candidate_report_height Q hz hyi hB hBC hc hcall hj hC
  refine ⟨y, i, R, ?_, hR, ht ▸ hdeadline, hheight⟩
  exact fun hf => hy (Q.run.2.faultyAt_mono
    (max_le_max_left _ (ht ▸ hdeadline)) hf)

end Consensus.Goldilocks.Dynasty.FinalProgress
end
