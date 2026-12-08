module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowHeldCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowRetainedCarry

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Later honest ballots in a served warm window extend the effective target of every written
lock with held provenance in the slow case. Retained non-PENDING targets use status carry;
all other effective targets need only beacon ancestry. -/
theorem x1Eff_of_window_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) :
    X1Eff r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) :=
  x1Eff_of_beacon_and_status hh.1.1 hh.1.2 (ballotAbove_writtenAnyHeld_warm hh hnet hb hW hg)
    (runExtends_writtenRetainedHeld_warm hh hnet hb hW hg
      (statusCarryStepIH_of_writtenRetained_warm hh hnet hb hW hg (fun _ _ h => h.1)
        (statusAnchorInputIH_writtenRetainedHeld hh hnet hb hW hg)))

end Consensus.EpbsGoldilocks

end
