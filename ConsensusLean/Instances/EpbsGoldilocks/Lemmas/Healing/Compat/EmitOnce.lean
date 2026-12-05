module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # Same-slot lock comparability under the network service

`EmitOnce` and `honestEmitsOnce_of_run` live in `Lemmas/Service/EmitOnce`, free of the
same-slot and write-run closure; here they discharge the named input of the same-slot lemmas. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Joint locks of one slot are comparable under the network service**: the relay inputs
from `NetService` (F2) and one emission per slot discharged. -/
theorem jointLocks_sameSlot_of_netService (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hnet : NetService r g z)
    (hF : CommitteeHonestHalf r σ) (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, JointLock r σ l₁ n₁ → JointLock r σ l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z →
      RootsComparable r l₁.target.root l₂.target.root :=
  jointLocks_sameSlot_roots hv hnc (regularRelayed_of_netService hv hnet)
    (optimisticRelayed_of_netService hv hnet) hF (honestEmitsOnce_of_run hv) hg

/-- **Source locks of one slot are comparable at the refined level under the network service**
(fast and slow locks held at cuts, and the joint locks). -/
theorem sourceLocks_sameSlot_of_netService (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hnet : NetService r g z)
    (hF : CommitteeHonestHalf r σ) (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, SourceLock r σ l₁ n₁ → SourceLock r σ l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z → NodesComparable r l₁.target l₂.target :=
  sourceLocks_sameSlot hv hnc (regularRelayed_of_netService hv hnet)
    (optimisticRelayed_of_netService hv hnet) hF (honestEmitsOnce_of_run hv) hg

end Consensus.EpbsGoldilocks

end
