module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReportBridge
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReaderSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSignFrontier
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRowCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedFinalTiming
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
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- **The final query has a reset inside its reset envelope**, with no premise beyond
the final query. -/
theorem final_reset_native_within (Q : HealthyQueryAt S A V cfg M cap) :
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
    exact hTq.trans Q.query_deadline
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
theorem final_reset_native (Q : HealthyQueryAt S A V cfg M cap) :
    ∃ a, Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a ∧ a ≤ Q.query := by
  obtain ⟨a, ha, hat⟩ := final_reset_native_within Q
  exact ⟨a, ha, hat.trans (by
    simpa only [mul_assoc] using (final_reset_budget Q).trans (final_reset_before_query Q))⟩

/-- A run has at most one reset. -/
private theorem reset_unique {Q : HealthyQueryAt S A V cfg M cap} {a a' : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (ha' : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a') : a = a' := by
  obtain ⟨⟨y, k, att, hy, hs, hh, hk⟩, hmin⟩ := ha
  obtain ⟨⟨y', k', att', hy', hs', hh', hk'⟩, hmin'⟩ := ha'
  exact le_antisymm (hk' ▸ hmin y' k' att' hy' hs' hh') (hk ▸ hmin' y k att hy hs hh)

/-- The reset of a final query is inside the deep-source quarantine, from the
reset alone. -/
theorem final_isReset_in_quarantine (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a) :
    Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a := by
  obtain ⟨a', ha', hle⟩ := final_reset_native_within Q
  obtain rfl := reset_unique ha ha'
  exact final_reset_in_quarantine Q (by simpa only [mul_assoc] using hle)

open Goldilocks.Obligations in
/-- **The reset drains before the query**: maturity reserves the reset envelope
and the drain after it, for the reset of the run (it is unique). -/
theorem final_drain_before_query (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a) :
    Healing.drainTime Q.params a ≤ Q.query := by
  obtain ⟨a', ha', hle⟩ := final_reset_native_within Q
  obtain rfl := reset_unique ha ha'
  obtain ⟨⟨_, k, _, _, _, _, hk⟩, _⟩ := ha
  have h0 : 0 ≤ a :=
    hk ▸ Simulation.projectedTrace_time_nonneg S _ Q.run.2 Q.hn Q.valid k
  have hslot := (AC.ts_le_iff_le_slot Q.params h0 (Q.params.slot a)).2 le_rfl
  have hm := Q.mature
  change max Q.gst 0 + ((19 + healMargin S A Q.index : Nat) : Time) *
    Q.run.1.ΔAC ≤ Q.query at hm
  change a ≤ max Q.gst 0 + 19 * Q.run.1.ΔAC + 1 +
    (16 * (healthyDrainLen S Q.index.1 : Time) +
      24 * ((S.δt + (Q.index.1 : Nat) - 1 : Nat) : Time) + 52) * Q.run.1.ΔAC +
    4 * ((A.signGap : Time) * Q.run.1.ΔAC) at hle
  rw [Healing.drainTime_eq]
  change 4 * Q.run.1.ΔAC * (((Q.params.slot a + 2 * S.k + 5 : Nat) : Int) : Time) ≤ Q.query
  change 4 * Q.run.1.ΔAC * (((Q.params.slot a : Nat) : Int) : Time) ≤ a at hslot
  have hsub : ((S.δt + (Q.index.1 : Nat) - 1 : Nat) : Time) ≤
      (S.δt : Time) + (Q.index.1 : Nat) := by
    exact_mod_cast Nat.sub_le _ _
  rw [healMargin_val] at hm
  rw [healthyDrainLen_val] at hle hm
  push_cast at hm hle hslot ⊢
  have hΔ : (1 : Time) ≤ Q.run.1.ΔAC := Q.run.1.ΔAC_pos
  have hk0 : (0 : Time) ≤ S.k := Nat.cast_nonneg _
  have hδ : (0 : Time) ≤ S.δt := Nat.cast_nonneg _
  have hx : (0 : Time) ≤ (Q.index.1 : Nat) := Nat.cast_nonneg _
  have hG : (0 : Time) ≤ A.signGap := Nat.cast_nonneg _
  have hΔ0 : (0 : Time) ≤ Q.run.1.ΔAC := by linarith
  have hδ6 : (6 : Time) ≤ S.δt := by
    have h3 : 3 * A.finalSlots ≤ S.δt := A.timeout
    have h2 : 2 ≤ A.finalSlots := by
      have := A.two_le_fgSlots
      simp only [ContractAssumptions.finalSlots, ContractAssumptions.fgDelay]
      omega
    exact_mod_cast (show 6 ≤ S.δt by omega)
  have hx1 : (1 : Time) ≤ ((Q.index.1 : Nat) : Time) := by exact_mod_cast Q.index.1.pos
  nlinarith [mul_le_mul_of_nonneg_right hsub hΔ0, mul_nonneg hk0 hΔ0,
    mul_le_mul_of_nonneg_right hδ6 hΔ0, mul_le_mul_of_nonneg_right hx1 hΔ0, mul_nonneg hG hΔ0]

open Goldilocks.Obligations in
/-- **The seed window after the drain is quarantined**: admission keeps the
deep-source quarantine open for `4X + 4 + G` delays after the reset's drain, where
`X` is the outer index and `G` the signing gap, so a seed proposed anywhere in the
first `X` slots after the drain is inside it together with its report window. -/
theorem final_seed_window_in_quarantine (Q : HealthyQueryAt S A V cfg M cap) {a t : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (ht : t ≤ Healing.drainTime Q.params a +
      (4 * ((Q.index.1 : Nat) : Time) + 4 + (A.signGap : Time)) * Q.params.Δ) :
    Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst t := by
  intro D hD
  have hadmit := Q.index.2 D (show S.deepDepth = some D from hD)
  obtain ⟨a', ha', hle⟩ := final_reset_native_within Q
  obtain rfl := reset_unique ha ha'
  obtain ⟨⟨_, k, _, _, _, _, hk⟩, _⟩ := ha
  have h0 : 0 ≤ a :=
    hk ▸ Simulation.projectedTrace_time_nonneg S _ Q.run.2 Q.hn Q.valid k
  have hslot := (AC.ts_le_iff_le_slot Q.params h0 (Q.params.slot a)).2 le_rfl
  have hz := Healing.lt_cutZ Q.params Q.gst
  rw [Healing.drainTime_eq] at ht
  change t ≤ 4 * Q.run.1.ΔAC * (((Q.params.slot a + 2 * S.k + 5 : Nat) : Int) : Time) +
    (4 * ((Q.index.1 : Nat) : Time) + 4 + (A.signGap : Time)) * Q.run.1.ΔAC at ht
  change 4 * Q.run.1.ΔAC * (((Q.params.slot a : Nat) : Int) : Time) ≤ a at hslot
  change a ≤ max Q.gst 0 + 19 * Q.run.1.ΔAC + 1 +
    (16 * (healthyDrainLen S Q.index.1 : Time) +
      24 * ((S.δt + (Q.index.1 : Nat) - 1 : Nat) : Time) + 52) * Q.run.1.ΔAC +
    4 * ((A.signGap : Time) * Q.run.1.ΔAC) at hle
  change max Q.gst 0 + 8 * Q.run.1.ΔAC < _ at hz
  change t ≤ Healing.cutZ Q.params.toParams Q.gst + 4 * D * Q.run.1.ΔAC
  have hfs : 18 + 3 * A.signGap ≤ 4 * S.δt := by
    have h3 : 3 * A.finalSlots ≤ S.δt := A.timeout
    have := A.two_le_fgSlots
    simp only [ContractAssumptions.finalSlots, ContractAssumptions.fgDelay] at h3
    omega
  have hmar : 11 + healMargin S A Q.index.1 ≤ 4 * D := hadmit
  rw [healMargin_val, healthyDrainLen_val] at hmar
  rw [healthyDrainLen_val] at hle
  have hsub : ((S.δt + (Q.index.1 : Nat) - 1 : Nat) : Time) ≤
      (S.δt : Time) + (Q.index.1 : Nat) - 1 := by
    have hx := Q.index.1.pos
    have : S.δt + (Q.index.1 : Nat) - 1 + 1 = S.δt + (Q.index.1 : Nat) := by omega
    have h' : (((S.δt + (Q.index.1 : Nat) - 1 : Nat) : Time)) + 1 =
        (S.δt : Time) + ((Q.index.1 : Nat) : Time) := by exact_mod_cast this
    linarith
  have hD : (11 : Time) + (16 * (2 * S.k + (Q.index.1 : Nat)) + 8 * S.k + 28 * S.δt +
      28 * (Q.index.1 : Nat) + 56 + 5 * A.signGap : Nat) ≤ 4 * (D : Time) := by
    exact_mod_cast hmar
  have hfs' : (18 : Time) + 3 * (A.signGap : Time) ≤ 4 * (S.δt : Time) := by exact_mod_cast hfs
  push_cast at ht hslot hle hD
  have hΔ : (1 : Time) ≤ Q.run.1.ΔAC := Q.run.1.ΔAC_pos
  have hΔ0 : (0 : Time) ≤ Q.run.1.ΔAC := by linarith
  have hx : (0 : Time) ≤ (Q.index.1 : Nat) := Nat.cast_nonneg _
  have hk0 : (0 : Time) ≤ S.k := Nat.cast_nonneg _
  have hG : (0 : Time) ≤ A.signGap := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hsub hΔ0, mul_le_mul_of_nonneg_right hD hΔ0,
    mul_le_mul_of_nonneg_right hfs' hΔ0, mul_nonneg hk0 hΔ0, mul_nonneg hx hΔ0,
    mul_nonneg hG hΔ0]

end Consensus.Goldilocks.Dynasty.FinalProgress
end
