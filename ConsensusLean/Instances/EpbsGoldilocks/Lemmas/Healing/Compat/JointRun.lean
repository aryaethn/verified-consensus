module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Post-reset fast locks lie on `P`'s line, with same-slot comparability from the run

`postResetFastOnCarrier_of_joint` with `SameSlotComparable` discharged from `NetService` by the
same-slot comparison of joint locks (`jointLocks_sameSlot_of_netService`). The one remaining named
input is the AC carry step (`LockCarryStep`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Post-reset fast locks lie on `P`'s line** in a drained run, from the committee fault bound
at the floor, a vote for `P`, the persistence of `P`'s line and the AC carry step. -/
theorem postResetFastOnCarrier_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : LockCarryStep r (resetHeight r g) (JointLock r ((g / (4 * r.1.ΔAC)).toNat + 3)))
    (hVoted : CarriedBallot r P z) (hLine : BallotsOnLine r P) :
    PostResetFastOnCarrier r g P :=
  postResetFastOnCarrier_of_joint hv hnc hD hP hF
    (sameSlotComparable_iff.mpr (jointLocks_sameSlot_of_netService hv hnc hD.2.2.2.1.1 hF
      (g_le_floor g _ (by have := r.1.ΔAC_pos; linarith))))
    hK hVoted hLine

end Consensus.EpbsGoldilocks

end
