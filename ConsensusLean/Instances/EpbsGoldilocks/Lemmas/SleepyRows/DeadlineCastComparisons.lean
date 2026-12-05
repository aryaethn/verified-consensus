module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # Comparisons at an honest deadline cast -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Both PTC comparisons concern the same recorded cast state. Network service
and GST by the predecessor slot suffice; no reset or frame-window invariant is needed. -/
theorem deadline_cast_ptc_of_service {g z : Time} (healthy : HealthyRun r g)
    (net : NetService r g z) {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)}
    (proposed : HonestProposal r i Q) (hQ : Q.slot = k + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (he : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hg : g ≤ slotStart r k)
    {A : State (Fintype.card V)} (cast : CastState r y j q h A)
    (pre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc) :
    let sp := params (Reads.atCut r y j)
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
      t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
    (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v) := by
  obtain ⟨_, _, _, _, _, _, _, _, post, _⟩ := castState_iff.mp cast
  have h0 : 0 ≤ slotStart r k := by
    have := r.1.ΔAC_pos
    change 0 ≤ 4 * r.1.ΔAC * (k : Time)
    positivity
  have restart {v : V} {l : Nat} (hr : RestartAt r v l) : evtTime r l ≤ slotStart r k := by
    obtain ⟨t, ht⟩ := restart_event healthy.1.1 hr
    rw [evtTime_of ht]
    exact (restart_event_le_gst_of_healthy healthy.1.1 healthy.2.2
      (List.mem_of_getElem? ht)).trans (max_le hg h0)
  exact deadline_ptc_of_relay healthy net proposed hQ hq he hs ht hy hz hg
    (fun _ _ hr => restart hr) (fun _ _ hr => restart hr) pre post

/-- In a drained slot, the predecessor starts after GST, so both PTC
comparisons follow from the drain's service. -/
theorem deadline_cast_ptc_of_drained {g a z : Time} {u : Nat} (healthy : HealthyRun r g)
    (drained : DrainedAt ep r g a u z) {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)}
    (proposed : HonestProposal r i Q) (hu : u ≤ Q.slot) (hQ : Q.slot = k + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (he : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) {A : State (Fintype.card V)} (cast : CastState r y j q h A)
    (pre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc) :
    let sp := params (Reads.atCut r y j)
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
      t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
    (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v) := by
  have hk := ep.two_le_k
  have hg : g ≤ slotStart r k := (gst_le_of_drained drained).trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega))
      (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le))
  exact deadline_cast_ptc_of_service healthy drained.2.2.2.1.1 proposed hQ hq he hs ht hy hz hg
    cast pre

end Consensus.EpbsGoldilocks

end
