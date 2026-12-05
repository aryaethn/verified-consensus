module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.SlowLocks

/-! # The reader's locks of recent slots are on the candidate's line

Obligation O1 of G4(b), slots `s` and later. At a cut before the regular read of slot `s`
(`ts(s+1) + 2Δ`), an honest reader holds no slow lock of slot `s` or later (`SlowLocks`), and
each of its fast locks of such a slot has a counted honest ballot of its slot above its target
(`refinedCountedBefore_of_run`, under the committee fault bound). When every honest ballot of
slots `s` and later emitted before the cut lies above the candidate `b`, the lock's target and
`b` are two ancestors of one node, so they are comparable in the honest tree. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A fast lock of a recent slot is on the candidate's line.** -/
theorem fastLock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s) {b : Node}
    {v : V} {n : Nat}
    (hAbove : ∀ a j, j < n → EmittedAt r a j → s ≤ a.slot → RunExtends r b a.target)
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hf : l.fast = true)
    (hs : s ≤ l.slot) : NodesComparable r b l.target := by
  have hJ : JointLock r s l n := jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
    ⟨hn, v, hvn, hl, hf, hs⟩))
  obtain ⟨-, a, j, hj, ha, has, hext⟩ :=
    refinedCountedBefore_iff.mp (refinedCountedBefore_of_run hv hF) l n hJ
  exact nodesComparable_of_common hv hnc (hAbove a j hj ha (has ▸ hs)) hext

/-- **Every lock of a recent slot is on the candidate's line**, at a cut of an honest reader
whose ticks and deliveries before it are all before the regular read `ts(s+1) + 2Δ`. -/
theorem recentLock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s) {b : Node}
    {v : V} {n : Nat}
    (hAbove : ∀ a j, j < n → EmittedAt r a j → s ≤ a.slot → RunExtends r b a.target)
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hT : ∀ j < n, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hs : s ≤ l.slot) :
    NodesComparable r b l.target := by
  cases hf : l.fast with
  | true => exact fastLock_comparable hv hnc hF hAbove hn hvn hl hf hs
  | false =>
    have := AC.slowBelow_iff.mp (Family.slowBelow_atCut r hv v hn s hT) l hl hf
    omega

end Consensus.EpbsGoldilocks

end
