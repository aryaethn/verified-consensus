module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFirstCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastViewCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The status step of the written locks, without a seed

`StatusCarryStepIH` over the written locks of floor `σ` (`WrittenAny r σ z`), assembled per cast
as in the seeded window version (`statusCarryStepIH_writtenAny`), with the seed's three uses taken
as inputs: the floor facts (`1 ≤ σ`, `g ≤ ts(σ − 1)`, the committee bound at `σ`), the finalized
case (`StatusFinalCase`) and the anchor with the induction hypothesis (`StatusAnchorInputIH`). The
readiness is derived from service (`statusReadyInput_writtenAny`) and the cover from the counted
ballot (`statusCoverAt_writtenAny`).

Over effective targets (`effTarget`), the status step is asked only of the written locks whose
effective target is the raw one (`WrittenRetained`: some honest exact-target ballot of the lock's
slot chose the target, or none exists); a demoted target is PENDING in effect and needs only
beacon ancestry. On that family the finalized case and the walk domain are unconditional in a frame
window (`statusFinalCase_warmFloor_eff`, `statusDomainInput_warmFloor_eff`), so the step
(`statusCarryStepIH_writtenRetained_warm`) takes only the anchor input. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The status step of the written locks of floor `σ`, with no seed.** -/
theorem statusCarryStepIH_writtenAny_warm {g z : Time} {σ : Nat} (hh : HealthyRun r g)
    (hn : NetService r g z) (hzH : z ≤ r.2.horizon) (hCH : CommitteeHonestHalf r σ)
    (hσ1 : 1 ≤ σ) (hgσ : g ≤ slotStart r (σ - 1))
    (hFin : StatusFinalCase r (WrittenAny r σ z) z)
    (hD : StatusDomainInput r (WrittenAny r σ z) z)
    (hA : StatusAnchorInputIH r (WrittenAny r σ z) z) :
    StatusCarryStepIH r (WrittenAny r σ z) z := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hC : RefinedCountedBefore r (WrittenAny r σ z) :=
    refinedCountedBefore_iff.mpr fun l n hl => by
      obtain ⟨hR, a, j, hj, ha, has, hla, -⟩ :=
        writtenAny_counted hv hnc hn hzH hh.2.2 hCH hσ1 hgσ hl
      exact ⟨hR, a, j, hj, ha, has, hla⟩
  have hReady := statusReadyInput_writtenAny hh hn hzH hCH hσ1 hgσ
  rw [statusCarryStepIH_iff]
  intro L n hL hst c j hc hjz hlt hab P hP hPr hroots hprev hnode hprior
  exact statusCarry_at_cast_of_parts hv hnc (castFrameStore_of_run hv) hC
    (honestTargetSlot_of_run hv hnc) hFin hD hReady hL hst hc hjz hlt hab hprior
    (statusAnchorInputIH_iff.mp hA L n hL hst c j hc hjz hlt hab P hP hPr hroots hprev hnode
      hprior)
    (statusCoverAt_writtenAny hv hnc hn hzH hh.2.2 hCH hσ1 hgσ hL hst hc hjz hlt hab hprev
      hprior)

/-- **The written locks of floor `σ` whose effective target is the raw target**: written by `z`
(`WrittenAny r σ z`) and chosen by its honest supporters (`SupportersChoseTarget`). -/
def WrittenRetained (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) (L : Lock) (n : Nat) :
    Prop :=
  WrittenAny r σ z L n ∧ SupportersChoseTarget r L

theorem writtenRetained_iff {σ : Nat} {z : Time} {L : Lock} {n : Nat} :
    WrittenRetained r σ z L n ↔ WrittenAny r σ z L n ∧ SupportersChoseTarget r L := Iff.rfl

/-- **The status step of a family of retained written locks at a warm floor of a frame window**
(`statusCarryStepIH_writtenRetained_warm` for any family `Q` inside `WrittenRetained`, such as
the retained locks with held provenance for slow members). -/
theorem statusCarryStepIH_of_writtenRetained_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {Q : Lock → Nat → Prop}
    (hQ : ∀ l n, Q l n → WrittenRetained r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n)
    (hA : StatusAnchorInputIH r Q (slotStart r N + 2 * r.1.ΔAC)) :
    StatusCarryStepIH r Q (slotStart r N + 2 * r.1.ΔAC) := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  set z := slotStart r N + 2 * r.1.ΔAC with hzdef
  set σ := s₀ + ep.k with hσdef
  have hσ1 : 1 ≤ σ := by omega
  have hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat) := by
    have h1 : slotStart r s₀ ≤ slotStart r (σ - 1) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (show s₀ ≤ σ - 1 by omega))
        (by linarith only [hΔ])
    have := le_max_left g 0
    change g ≤ slotStart r (σ - 1)
    linarith
  rw [statusCarryStepIH_iff]
  intro L n hLQ hst c j hc hjz hlt hab P hP hPr hroots hprev hnode hprior
  have hL := hQ L n hLQ
  have : Nonempty V := ⟨r.2.key c.signer⟩
  have hCH : CommitteeHonestHalf r σ := committeeHonestHalf_of_healthy_gst hv hh.2.2
    (hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ - 1 ≤ σ by omega))
      (by linarith only [hΔ])))
  have hC : RefinedCountedBefore r Q :=
    refinedCountedBefore_iff.mpr fun l n hl => by
      replace hl := hQ l n hl
      obtain ⟨hR, a, j, hj, ha, has, hla, -⟩ :=
        writtenAny_counted hv hnc hnet hb hh.2.2 hCH hσ1 hgσ hl.1
      exact ⟨hR, a, j, hj, ha, has, hla⟩
  have hReady : StatusReadyInput r Q z := by
    have h := statusReadyInput_writtenAny hh hnet hb hCH hσ1 hgσ
    rw [statusReadyInput_iff] at h ⊢
    exact fun L n hL => h L n (hQ L n hL).1
  -- the finalized case and the walk domain of a retained target, from the window
  have hFin : StatusFinalCase r Q z := by
    rw [statusFinalCase_iff]
    intro L n hL hst c j hc hjz hlt hab _ q hq hqe
    replace hL := hQ L n hL
    have he := effTarget_eq_of_chosen hL.2
    have h := statusFinalCase_warmFloor_eff hh hnet hb hW hg hL.1 (by rw [he]; exact hst) hc hjz
      hlt (by rw [he]; exact hab) hq hqe
    rwa [he] at h
  have hD : StatusDomainInput r Q z := by
    rw [statusDomainInput_iff]
    intro L n hL hst c j hc hjz hlt _ _ q hq hqe hroot a d hd
    replace hL := hQ L n hL
    have he := effTarget_eq_of_chosen hL.2
    have h := statusDomainInput_warmFloor_eff hh hnet hb hW hg hL.1 (by rw [he]; exact hst) hc
      hjz hlt hq hqe (by rw [he]; exact hroot) hd
    rwa [he] at h
  -- the cover at the cast (`statusCoverAt_writtenAny` over the retained family)
  have hCover : ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
          Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := by
    by_cases h1 : c.slot = L.slot + 1
    · exact statusFirstCover_iff.mp
        (statusFirstCover_writtenAny hv hnc hnet hb hh.2.2 hCH hσ1 hgσ) L n hL.1 hst c j hc hjz
        h1 hab
    · have hgL : g ≤ 4 * r.1.ΔAC * L.slot :=
        hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ - 1 ≤ L.slot by
          have := hL.1.2.1; omega)) (by linarith only [hΔ]))
      exact statusCoverLater_of_prior hv hnc hh.2.2 hnet hb hLQ hgL hst hc hjz (by omega) hprev
        hprior
  exact statusCarry_at_cast_of_parts hv hnc (castFrameStore_of_run hv) hC
    (honestTargetSlot_of_run hv hnc) hFin hD hReady hLQ hst hc hjz hlt hab hprior
    (statusAnchorInputIH_iff.mp hA L n hLQ hst c j hc hjz hlt hab P hP hPr hroots hprev hnode
      hprior) hCover

/-- **The status step of the retained written locks at a warm floor of a frame window.** For the
written locks of floor `s₀ + k` by `z = ts(N) + 2Δ` whose effective target is the raw target, the
status step (`StatusCarryStepIH`) from the anchor input with the induction hypothesis over the
same family (`StatusAnchorInputIH`); the finalized case and the walk domain come from the window
(`statusFinalCase_warmFloor_eff`, `statusDomainInput_warmFloor_eff`). -/
theorem statusCarryStepIH_writtenRetained_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hA : StatusAnchorInputIH r (WrittenRetained r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC)) :
    StatusCarryStepIH r (WrittenRetained r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) :=
  statusCarryStepIH_of_writtenRetained_warm hh hnet hb hW hg (fun _ _ h => h) hA

end Consensus.EpbsGoldilocks

end
