module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReleaseGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedWire
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.HeldTick
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.DeadlineWake
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem row_service_at_processing_cut (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {τ Δ T : Time} {a : FG.Att (Fintype.card V)}
    (step : ∀ j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).IsCall y j →
      (projectedTrace S epochOf rho hn).time j ≤ T →
      (projectedTrace S epochOf rho hn).deadline y j τ Δ ≤ (projectedTrace S epochOf rho
          hn).time j →
      ∃ k < j, (projectedTrace S epochOf rho hn).ProcessAttAt y k a ∧
        (projectedTrace S epochOf rho hn).time k < (projectedTrace S epochOf rho
            hn).deadline y j τ Δ)
    {j : Nat} (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j)
    (hb : (projectedTrace S epochOf rho hn).time j ≤ T)
    (hd : (projectedTrace S epochOf rho hn).deadline y j τ Δ ≤
        (projectedTrace S epochOf rho hn).time j) :
    ∃ k ≤ j, (projectedTrace S epochOf rho hn).ProcessAttAt y k a ∧
      (projectedTrace S epochOf rho hn).time k < (projectedTrace S epochOf rho
          hn).deadline y k τ Δ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨k, hkj, hp, ht⟩ := step j hy hj hb hd
    by_cases hk : (projectedTrace S epochOf rho hn).time k <
        (projectedTrace S epochOf rho hn).deadline y k τ Δ
    · exact ⟨k, hkj.le, hp, hk⟩
    · have htime := projectedTrace_time_mono S epochOf rho hn hv hkj.le
      have hc : (projectedTrace S epochOf rho hn).IsCall y k := by
        rcases hp with hp | ⟨B, hp, _⟩ <;> exact ⟨_, hp⟩
      obtain ⟨l, hl, hprocess, hlt⟩ := ih k hkj
        (fun hf => hy (rho.faultyAt_mono htime hf)) hc (htime.trans hb) (le_of_not_gt hk)
      exact ⟨l, hl.trans hkj.le, hprocess, hlt⟩

/-- Native signed-row service uses the processing cut's own restart deadline.
Only a nonzero release hold requires source honesty and global wakefulness
after GST; immediate release uses the actual signing poll.
Well-formedness follows from the actual native signing call. -/
theorem signed_row_service_psync (hv : rho.ExecutionValid) {R : Nat}
    (hgap : ReleaseGapAt (S.params (pubOf E) hn).toParams (S.release (pubOf E)) R 0)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {x : Fin (Fintype.card V)} {i : Nat} {a : FG.Att (Fintype.card V)}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hs : (projectedTrace S epochOf rho hn).SignAt x i a)
    (hsource : R ≠ 0 → rho.key x ∉ rho.faultyAt
      (max ((projectedTrace S epochOf rho hn).time i) g + (R : Time) * E.ΔAC))
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j)
    (hb : (projectedTrace S epochOf rho hn).time j ≤ rho.horizon)
    (hawake : R ≠ 0 → ∀ v t, max g 0 ≤ t → t ≤ (projectedTrace S epochOf rho hn).time j →
      rho.point.HonestAt v t → E.awake v t = true)
    (hd : (projectedTrace S epochOf rho hn).deadline y j
      (max ((projectedTrace S epochOf rho hn).time i) g) (E.ΔFG + (R : Time) * E.ΔAC) ≤
      (projectedTrace S epochOf rho hn).time j) :
    ∃ k ≤ j, (projectedTrace S epochOf rho hn).ProcessAttAt y k a ∧
      (projectedTrace S epochOf rho hn).time k < (projectedTrace S epochOf rho hn).deadline y k
        (max ((projectedTrace S epochOf rho hn).time i) g) (E.ΔFG + (R : Time) * E.ΔAC) := by
  have hwf := projectedTrace_sign_wellFormed S epochOf rho hn hs
  let tr := projectedTrace S epochOf rho hn
  let τ := max (tr.time i) g
  let hold : Time := (R : Time) * E.ΔAC
  have hhold : 0 ≤ hold := mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le
  have hi0 := projectedTrace_time_nonneg S epochOf rho hn hv i
  have hτ0 : 0 ≤ τ := hi0.trans (le_max_left _ _)
  have hrow : rho.log.fgAtt (attObj (binding := S.vote) a) := by
    change isFGAtt (attObj (binding := S.vote) a)
    simp only [isFGAtt, IsAttObj, attObj]
  apply row_service_at_processing_cut S epochOf rho hn hv (τ := τ) (Δ := E.ΔFG + hold)
    (T := tr.time j) ?_ hy hj le_rfl hd
  intro q hq hc hqj hdead
  have hqb : tr.time q ≤ rho.horizon := hqj.trans hb
  obtain ⟨b, hτb, hdeq, haw⟩ := tr.deadline_awake_of_call
    (projectedTrace_time_mono S epochOf rho hn hv) hc
    (projectedTrace_awake_of_call S epochOf rho hn hv hc)
    (fun u hu huq hs hw => projectedTrace_restart_at_wake S epochOf rho hn hv hq hu huq hs hw)
    (fun k hk _ => projectedTrace_sleep_of_restart S epochOf rho hn hv hk) hτ0 (E.ΔFG + hold)
  have hbound : τ + hold ≤ tr.time q := by rw [hdeq] at hdead; linarith [E.ΔFG_pos]
  have hre : ∃ u ≤ τ + hold, rho.releases (rho.key x) (attObj (binding := S.vote) a) u ∧
      rho.point.HonestAt (rho.key x) u := by
    by_cases hR : R = 0
    · obtain ⟨t, hst, hts, hr⟩ := hgap x (tr.time i) hi0
      have hts' : t ≤ tr.time i := by
        simpa only [hR, Nat.cast_zero, zero_mul, add_zero] using hts
      have he : t = tr.time i := hts'.antisymm hst
      subst t
      exact ⟨tr.time i, by dsimp [τ]; linarith [le_max_left (tr.time i) g],
        projectedTrace_sign_released S epochOf rho hn hv hs hr, hx⟩
    · have hsourceAwake : rho.point.AwakeOnClosed (rho.key x) τ (τ + hold) := by
        intro t hτt hth
        exact hawake hR _ _ (max_le (by exact (le_max_right _ _).trans hτt)
          (hτ0.trans hτt)) (hth.trans (hbound.trans hqj))
          (fun hf => hsource hR (rho.faultyAt_mono hth hf))
      obtain ⟨u, hu, hr⟩ := projectedTrace_sign_released_by_gap S epochOf rho hn hv hgap hs
        hτ0 (le_max_left _ _) (hbound.trans hqb) (hsource hR) hsourceAwake
      exact ⟨u, hu, hr, fun hf => hsource hR (rho.faultyAt_mono hu hf)⟩
  obtain ⟨u, hub, hrelease, hu⟩ := hre
  let c := max u b
  have hbc : b ≤ c := le_max_right _ _
  have huc : u ≤ c := le_max_left _ _
  have hcb : c ≤ b + hold := max_le (hub.trans (by linarith)) (by linarith)
  have hgc : max c g = c := max_eq_left ((le_max_right _ _).trans (hτb.trans hbc))
  have hlt : c + E.ΔFG - 1 < tr.deadline y q τ (E.ΔFG + hold) := by rw [hdeq]; linarith
  have htime : c + E.ΔFG - 1 < tr.time q := hlt.trans_le hdead
  have held := hnet.fgAtts (rho.key x) _ u hrelease hu hrow (rho.key y) c huc
    (by rw [hgc]; exact htime.le.trans hqb) (by rw [hgc]; exact htime.le.trans hqb)
    (by rw [hgc]; exact fun hf => hq (rho.faultyAt_mono htime.le hf)) ?_
  · rw [hgc] at held
    obtain ⟨call, hcall⟩ := hc
    obtain ⟨k, hk, hp, ht⟩ := held_attestation_processed_before_reader S epochOf rho hn hv hwf held
      (by simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hcall) htime
    exact ⟨k, hk, by simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hp,
      ht.trans_lt hlt⟩
  · rw [hgc]
    intro t hct htd
    exact ((nativeTrace_awake_iff S epochOf rho hn y t).mp
      ((projectedTrace_awake S epochOf rho hn y t).mp (haw t (hbc.trans hct)
        (htd.trans htime.le)))).1

end Consensus.Goldilocks.Dynasty.Simulation

end
