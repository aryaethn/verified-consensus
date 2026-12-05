module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.SlowLocks

/-! # The reader's locks of recent slots are on the candidate's line

Obligation O1 of G4(b), slots `s` and later. At a cut before the regular read of slot `s`
(`ts(s+1) + 2Δ`), an honest reader holds no slow lock of slot `s` or later (`SlowLocks`), and
each of its fast locks of such a slot has a counted ballot of its slot above its target, signed
by a seat honest at the horizon (`refinedCountedBefore_of_run_horizon`). When every ballot of
slots `s` and later emitted before the cut by such a signer is comparable with the candidate `b`,
so is the lock's target: below a ballot above `b` it is a second ancestor of that ballot, and
below a ballot below `b` it is below `b`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A fast lock of a recent slot is on the candidate's line.** -/
theorem fastLock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s) {b : Node}
    {v : V} {n : Nat}
    (hLine : ∀ a j, j < n → EmittedAt r a j →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → s ≤ a.slot →
      NodesComparable r b a.target)
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hf : l.fast = true)
    (hs : s ≤ l.slot) : NodesComparable r b l.target := by
  have hJ : JointLock r s l n := jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
    ⟨hn, v, hvn, hl, hf, hs⟩))
  obtain ⟨-, a, j, hj, ha, has, hext, hah⟩ := refinedCountedBefore_of_run_horizon hv hF l n hJ
  rcases nodesComparable_iff.mp (hLine a j hj ha hah (has ▸ hs)) with h | h
  · exact nodesComparable_of_common hv hnc h hext
  · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hext h))

/-- **Every lock of a recent slot is on the candidate's line**, at a cut of an honest reader
whose ticks and deliveries before it are all before the regular read `ts(s+1) + 2Δ`. -/
theorem recentLock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s) {b : Node}
    {v : V} {n : Nat}
    (hLine : ∀ a j, j < n → EmittedAt r a j →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → s ≤ a.slot →
      NodesComparable r b a.target)
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hT : ∀ j < n, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hs : s ≤ l.slot) :
    NodesComparable r b l.target := by
  cases hf : l.fast with
  | true => exact fastLock_comparable hv hnc hF hLine hn hvn hl hf hs
  | false =>
    have := AC.slowBelow_iff.mp (Family.slowBelow_atCut r hv v hn s hT) l hl hf
    omega

end Consensus.EpbsGoldilocks

end
