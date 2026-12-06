module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Later honest ballots extend the raw target of a retained non-PENDING written lock, given
status carry over the retained family. The PENDING walk anchor uses the holding evidence of the
individual source, not a carry hypothesis over the larger family of all written locks. -/
theorem runExtends_writtenRetainedHeld_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hSt : StatusCarryStepIH r (WrittenRetainedHeld r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC)) :
    ∀ l n, WrittenAnyHeld r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      SupportersChoseTarget r l → l.target.status ≠ .pending → ∀ a j, EmittedAt r a j →
        r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
          RunExtends r l.target a.target := by
  intro l n hl hchosen _ a j ha hjz hs
  let _ : Nonempty V := ⟨r.2.key a.signer⟩
  let σ := s₀ + ep.k
  let z := slotStart r N + 2 * r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  have hmono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by positivity)
  have hσ1 : 1 ≤ σ := by dsimp [σ]; omega
  have hlo : slotStart r s₀ ≤ slotStart r σ := hmono (Nat.le_add_right _ _)
  have hg₀ : g ≤ slotStart r s₀ := by linarith only [hg, hΔ, le_max_left g 0]
  have hgσ : g ≤ slotStart r (σ - 1) := hg₀.trans (hmono (by dsimp [σ]; omega))
  have hCH := committeeHonestHalf_of_healthy_gst hh.1.1 hh.2.2 (hg₀.trans hlo)
  have hQ : ∀ l n, WrittenRetainedHeld r σ z l n → WrittenAny r σ z l n :=
    fun _ _ h => (writtenRetained_iff.mp h.1).1
  have hAnc : ConfAnchorPendingNode r z (WrittenRetainedHeld r σ z) := by
    rw [confAnchorPendingNode_iff]
    rintro L m hL P hP hPr b i he hi hlt - hprior - q hq hqa aq dq hd hF
    exact pendingAnchor_of_writtenAnyHeld hh hnet hb hg ⟨hQ L m hL, hL.2⟩
      hP hPr he hi hlt hprior hq hqa hd hF
  exact (runExtends_of_writtenAnyIH hh.1.1 hh.1.2 hnet hb hh.2.2 hCH hσ1 hgσ hQ
    (fgAtCast_of_writtenAny hh.1.1 hh.1.2 hW hh.1
      (horizon_faults_below_intersection hh.2.2.2.1.1) hnet hb hh.2.2 hCH hσ1 hgσ hlo le_rfl hQ)
    (confWalkDomainPending_of_writtenAny_warm hh hnet hb hW hCH hσ1 hgσ hlo le_rfl hQ)
    hAnc hSt l n ⟨writtenRetained_iff.mpr ⟨hl.1, hchosen⟩, hl.2⟩ a j ha hjz hs).2

end Consensus.EpbsGoldilocks

end
