module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReportBridge
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReaderSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSignFrontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRowCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedFinalTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The final query's reset from native suppliers

Every input of `final_reset_of_native_sources` has a native producer: the reader's
source report from the warm proposal's renewals, and each voter's selection, boundary
update, renewal witness and signing frontier. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- **The final query has a reset inside its reset envelope**, with no premise beyond
the final query. -/
theorem final_reset_native_within (Q : FinalQueryAt S A V cfg M) :
    ∃ a, Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a ∧ a ≤ Q.start +
        (16 * (healthyDrainLen S Q.index : Time) +
          24 * ((Q.params.toParams.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) *
          Q.params.toParams.Δ + 4 * ((A.signGap : Time) * Q.params.toParams.Δ) := by
  have h := final_reset_within_of_native_sources Q
  dsimp only at h
  let P := Q.params.toParams
  have hΔ := P.hΔ
  have hTd : Q.start +
      (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
        4 * ((A.signGap : Time) * P.Δ) ≤ Q.deadline := by
    have hTq : Q.start +
        (16 * (healthyDrainLen S Q.index : Time) +
          24 * ((P.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * P.Δ +
          4 * ((A.signGap : Time) * P.Δ) ≤ Q.query := by
      simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q)
    have := Q.latency_bounded
    have hn : (0 : Time) ≤
        ((goldilocksContract A (contract_coefficients S A)).params.latency .final Q.index : Nat) :=
      Nat.cast_nonneg _
    change Q.query + _ * P.Δ ≤ Q.deadline at this
    nlinarith
  have hts (a : Nat) : P.slotTime a = Q.params.ts a := by
    rw [Q.params.slotTime_eq]; rfl
  have hsucc (a : Nat) : Q.params.ts (a + 1 : Nat) = Q.params.ts a + 4 * P.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hg0 : (0 : Time) ≤ (A.signGap : Time) * P.Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have hδ : 3 ≤ S.δt := by have := Obligations.signGap_δt A; omega
  refine h ?_ ?_
  · intro af bf m top J s₀ u z k B hlo hbf win hs hu hgap hp
    exact final_warm_reader_source_of_proposal Q hlo hs hu win hgap (hbf.le.trans hTd) hp
  intro af bf m top J s₀ u x z p kB kX B X q hlo hbf win hs₀ hu hux hx hB hX _ _ v hv
  have hdl : bf ≤ Q.deadline := hbf.le.trans hTd
  have hlo' : af ≤ Q.params.ts s₀ := hs₀.trans_eq (hts s₀)
  have hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀ := by
    have : Q.start + 4 * P.Δ ≤ Q.params.ts s₀ := hlo.trans hlo'
    change AC.gbar Q.gst + 19 * Q.run.1.ΔAC + 1 + 4 * P.Δ ≤ _ at this
    have := Q.run.1.ΔAC_pos
    change _ ≤ _; linarith
  have win' : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (Q.params.ts s₀) bf m top J :=
    ⟨fun y i hy h₁ h₂ => win.M_eq y i hy (hlo'.trans h₁) h₂,
      fun y i hy h₁ h₂ => win.top_iff y i hy (hlo'.trans h₁) h₂,
      fun y i hy h₁ h₂ => win.root_eq y i hy (hlo'.trans h₁) h₂⟩
  have hux' : u + S.δt ≤ x := hux
  have hsu : Q.params.ts s₀ ≤ Q.params.ts u :=
    (AC.ts_le_iff Q.params).mpr (by exact_mod_cast (show s₀ ≤ u by omega))
  have hu2x : Q.params.ts (u + 2 : Nat) ≤ Q.params.ts x :=
    (AC.ts_le_iff Q.params).mpr (by exact_mod_cast (show u + 2 ≤ x by omega))
  have hxb : Q.params.ts (x + 1 : Nat) + 2 * Q.params.Δ ≤ bf := by
    rw [← hts]; change P.slotTime (x + 1) + 2 * P.Δ ≤ bf; linarith
  have hu1x1 : Q.params.ts (u + 1 : Nat) ≤ Q.params.ts (x + 1 : Nat) :=
    (AC.ts_le_iff Q.params).mpr (by exact_mod_cast (show u + 1 ≤ x + 1 by omega))
  have hsu1 := hsucc u
  have hsu2 := hsucc (u + 1)
  have hsx := hsucc x
  have hub1 : Q.params.ts (u + 1 : Nat) + Q.params.Δ ≤ bf := by linarith
  have hub2 : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ bf := by linarith
  have hub6 : Q.params.ts u + 6 * Q.params.Δ ≤ bf := by linarith
  have hub0 : Q.params.ts u + Q.params.Δ ≤ bf := by linarith
  have hkX : Q.trace.time kX = Q.params.ts x := by rw [hX.proposes.2.2, hX.slot, hts]
  -- the old sign-gap endpoint is before the later proposal
  have hend : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ Q.params.ts x := by
    have hs := final_row_delivery_slack Q (t := P.slotTime (u + 1) + 2 * P.Δ +
      (A.signGap : Time) * P.Δ) hux' le_rfl
    rw [hts, hts] at hs
    have hF := (final_service Q).deltaF
    change _ + _ * P.Δ ≤ _; linarith
  have hvt : ∀ t, t ≤ Q.params.ts x → Q.run.2.key v ∉ Q.run.2.faultyAt t := fun t ht hf =>
    hv (Q.run.2.faultyAt_mono (ht.trans hkX.ge) hf)
  have hmargin : AC.gbar Q.gst ≤ Q.params.ts u := by linarith
  refine ⟨fun {_ _} hy {_} hu' hj hBt =>
      final_warm_update_selection Q hdl win' hm hu hub0 hB hy hu' hj hBt, ?_, ?_, ?_⟩
  · intro _
    obtain ⟨j, ell, hu', htj, hBv, _, _, hanc, hheads⟩ :=
      final_warm_boundary_update Q hdl win' hm hu hub6 hB (hvt _ (by linarith))
    refine ⟨j, ell, hu', htj, hBv, hanc, ?_, hheads⟩
    exact final_warm_update_no_veto Q hdl win' hm hu hub2 hB
      (hvt _ (by rw [htj]; linarith)) hu'.1 htj hBv.1
  · intro t hlt hle i ell hc _ hti r hur hr
    have hib : Q.trace.time i ≤ bf := by
      rw [hti]; have := hle.trans hend; linarith
    have hyi : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time i) :=
      hvt _ (by rw [hti]; exact hle.trans hend)
    refine final_renewal_reader_witness Q hyi hc (hti ▸ hlt) hmargin win hdl hib ?_ ?_ r hur hr
    · intro r' j lr hur' hr' hu'
      have htj : Q.trace.time j = Q.params.ts r' + 6 * Q.params.Δ := hu'.2.2.1
      have hji : Q.trace.time j ≤ Q.trace.time i := by rw [htj]; exact hr'.le
      exact final_warm_renewal_supply Q hdl win hm hu hlo' hub1 hB hur'
        (fun hf => hyi (Q.run.2.faultyAt_mono hji hf)) hu' (hji.trans hib)
    · intro r' hur' y q e hy hve hqi hes
      exact final_warm_later_votes_extend Q hdl win hm hu hlo' hub1 hB (r' + 1) (by omega)
        y q e hy hve (hqi.trans hib) hes
  · exact final_sign_frontier Q _

/-- **The final query has a reset before its query time**, with no premise beyond the
final query. -/
theorem final_reset_native (Q : FinalQueryAt S A V cfg M) :
    ∃ a, Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a ∧ a ≤ Q.query := by
  obtain ⟨a, ha, hat⟩ := final_reset_native_within Q
  exact ⟨a, ha, hat.trans (by
    simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q))⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
