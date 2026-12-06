module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- A predecessor-batch send by its timeout is due by the receiver's actual next-slot
HEAD cast, even if it casts at slot start. A restart at the predecessor slot start is allowed. -/
theorem restored_cast_prev_deadline (hv : (epbsSystem ep V).Valid r) {b₁ sent : Time}
    {y : V} {i p s : Nat} {v : HeadVote (Fintype.card V)}
    (cast : HonestHeadAt r y i p v) (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (send : sent ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) :
    deadline r y i (max sent b₁) r.1.ΔAC ≤ evtTime r i := by
  have hΔ := r.1.ΔAC_pos
  have hlen := (honestHeadAt_iff.mp cast).1
  have hcast : 4 * r.1.ΔAC * v.slot ≤ evtTime r i :=
    (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).1
  rw [slot] at hcast
  push_cast at hcast
  have hr := Family.deadline_le (r := r) (y := y) (k := i) (τ := max sent b₁)
    (δ := r.1.ΔAC) (S := 4 * r.1.ΔAC * s) (fun j hji hR => by
      obtain ⟨w, hw⟩ := Family.restart_event hv hR
      have ht : evtTime r j = w := Family.evtTime_of hw
      have hwt : w ≤ evtTime r i := ht ▸ Family.evtTime_le_evtTime hv hji hlen
      rw [ht]
      by_contra! hwa
      have hpred : 4 * r.1.ΔAC * s ≤ w - 1 := by unfold Time at *; omega
      have hnot := (hv.restart_at_wake y w (List.mem_of_getElem? hw)).2.2
      change r.2.point.env.awake y (w - 1) = false at hnot
      rw [awake (w - 1) hpred (by unfold Time at *; omega)] at hnot
      cases hnot)
  have hb : max (max sent b₁) (4 * r.1.ΔAC * s) ≤ 4 * r.1.ΔAC * s + r.1.ΔAC :=
    max_le (max_le send restore) (le_add_of_nonneg_right hΔ.le)
  exact hr.trans (by linarith)

end Consensus.EpbsGoldilocks

end
