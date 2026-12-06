module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore

public section

/-! # The status step of the written locks, without a seed

`StatusCarryStepIH` over the written locks of floor `σ` (`WrittenAny r σ z`), assembled per cast
as in the seeded window version (`statusCarryStepIH_writtenAny`), with the seed's three uses taken
as inputs: the floor facts (`1 ≤ σ`, `g ≤ ts(σ − 1)`, the committee bound at `σ`), the finalized
case (`StatusFinalCase`) and the anchor with the induction hypothesis (`StatusAnchorInputIH`). The
readiness is derived from service (`statusReadyInput_writtenAny`) and the cover from the counted
ballot (`statusCoverAt_writtenAny`). -/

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

end Consensus.EpbsGoldilocks

end
