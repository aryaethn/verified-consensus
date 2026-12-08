module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The proposer's latest locks against an earlier fast lock of the same slot

At the slot-`s` proposal read the proposer holds the locks of the cut before its event
(`Family.locks_proposalRead`), all of slot at most `s − 1` (`Family.lockSlot_proposalRead`). A
lock of slot `s − 1` held before `ts s` was written by a read made before `ts s`, so by an
optimistic read: a regular read of slot `s − 1` is recorded at `ts s + 2Δ` (`regular_event`).
Two optimistic writers of one slot are comparable in the honest tree
(`optimistic_optimistic_comparable`), and the comparison carries into the proposer's erased frame
(`runExtends_to_frame`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A writing read made before `ts(l.slot + 1) + 2Δ` is optimistic**: a regular read of slot
`l.slot` is recorded at `ts(l.slot + 1) + 2Δ`. -/
theorem writtenBy_optimistic_of_early (hv : (epbsSystem ep V).Valid r) {l : Lock} {n : Nat}
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} {x : Node} (h : WrittenBy r l n v j q x)
    (ht : r.2.cutTime (j + 1) < 4 * r.1.ΔAC * (l.slot + 1 : Nat) + 2 * r.1.ΔAC) :
    q.kind = .optimistic := by
  obtain ⟨-, -, -, hq, hqs, -, hc, -⟩ := writtenBy_iff.mp h
  rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
  · obtain ⟨-, -, -, hle, A, hR, -⟩ := Family.regular_event hv v hq hk
    have hq' := (AC.regTally_iff.mp hR).1
    change q.time = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at hq'
    rw [hqs] at hq'
    change q.time ≤ r.2.cutTime (j + 1) at hle
    linarith
  · exact hk

/-- **The proposer's locks of the previous slot are comparable with an earlier fast lock of that
slot.** Let `C` be proposed at event `i` with `0 < C.slot`, its proposer `v` honest at the cut
before the event, and `x` a lock of slot `C.slot − 1` held, fast, by a node honest at a cut `n`
before `ts(C.slot)`, of slot at least `σ`, under the committee bound from `σ`. At the proposal read
`L` of `v` at `t = ts(C.slot)`, every lock of `eraseState L.node.ac` of slot at least
`slot t − 1` rooted in the erased frame `Φ` is comparable with `x`'s target in `Φ`, when `x`'s
target is rooted in `Φ`. No lock of the read is of slot `C.slot` or later. -/
theorem proposerLocks_comparable_fast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    {i : Nat} {C : Beacon (Fintype.card V)} (hP : Proposed ep r i C) (hC : 0 < C.slot)
    (hvi : r.2.point.HonestAt (r.2.key C.proposer) (r.2.cutTime i))
    {x : Lock} {n : Nat} (hx : HonestFastLock r σ x n) (hxs : x.slot = C.slot - 1)
    (hxn : r.2.cutTime n < 4 * r.1.ΔAC * C.slot) :
    let v := r.2.key C.proposer
    let t : Time := 4 * r.1.ΔAC * C.slot
    let L := proposalRead ep r i v t
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    (∃ B ∈ Φ.tree, B.root = x.target.root) →
    ∀ l ∈ A.locks, (Family.params L).slot t - 1 ≤ l.slot →
      (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ x.target l.target ∨ Extends Φ l.target x.target := by
  intro v t L A Φ hxΦ l hl hls hlΦ
  obtain ⟨s, hs⟩ : ∃ s, C.slot = s + 1 := ⟨C.slot - 1, by omega⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have ht : t = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) := by
    change 4 * r.1.ΔAC * (C.slot : Int) = _; rw [hs]
  have he : r.2.events[i]? = some (Model.Event.tick v t) := hP.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hti : r.2.cutTime (i + 1) = t := Family.evtTime_of he
  have htH : t ≤ r.2.horizon := by
    have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hil)
    rw [show r.2.events[i] = .tick v t from Option.some.inj
      ((List.getElem?_eq_getElem hil).symm.trans he)] at h
    exact h.2
  -- The proposer's lock is held at the cut before its event, of slot exactly `s`.
  have hl' : l ∈ (Reads.atCut r v i).node.ac.locks := by
    rw [← Family.locks_proposalRead r hv ht he]; exact hl
  have hsl : (Family.params L).slot t = s + 1 := by
    rw [ht]; exact Family.slot_slotStart L s
  have hlub := ((AC.lockSlot_iff.mp (Family.lockSlot_proposalRead r hv ht he).1).2 l hl).1
  have hls' : l.slot = s := by omega
  -- Writers of both locks are optimistic.
  obtain ⟨v₂, j₂, q₂, x₂, hw₂, -⟩ := lock_writer_atCut hv hil.le hvi hl'
  obtain ⟨hn, w, hwn, hxl, -, hσ⟩ := honestFastLock_iff.mp hx
  obtain ⟨v₁, j₁, q₁, x₁, hw₁, -⟩ := lock_writer_atCut hv hn hwn hxl
  have hk₂ : q₂.kind = .optimistic := by
    refine writtenBy_optimistic_of_early hv hw₂ ?_
    have hj := (writtenBy_iff.mp hw₂).1
    have h1 := cutTime_le hv (show j₂ + 1 ≤ i + 1 by omega) (by omega)
    rw [hls']
    push_cast
    rw [hti, ht] at *
    push_cast at h1 ⊢
    linarith
  have hk₁ : q₁.kind = .optimistic := by
    refine writtenBy_optimistic_of_early hv hw₁ ?_
    have hj := (writtenBy_iff.mp hw₁).1
    have h1 := cutTime_le hv (show j₁ + 1 ≤ n by omega) hn
    rw [hxs, hs]
    push_cast
    rw [hs] at hxn
    push_cast at hxn
    linarith
  have hH : 4 * r.1.ΔAC * x.slot ≤ r.2.horizon := by
    rw [hxs, hs]
    rw [ht] at htH
    push_cast at htH ⊢
    nlinarith
  have hcmp := optimistic_optimistic_comparable hv hnc hF (honestEmitsOnce_of_run hv) hw₁ hw₂
    hk₁ hk₂ (hxs.trans (by omega)) hσ hH
  -- Carry the comparison into the proposer's erased frame.
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)
  have hsub := store_subset_honestBlocks hv hil.le hvi
  have hfg : (proposalRead ep r i v t).node.fg = (Reads.atCut r v i).node.fg := by
    rw [ht]; exact proposalRead_fg_eq_atCut r v i s
  have hroot : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
      ∃ X ∈ (Reads.atCut r v i).node.fg.toFrame.tree, X.root = y.root := by
    rintro y ⟨_, ⟨X, hX, rfl⟩, hXr⟩
    change X ∈ (proposalRead ep r i v t).node.fg.toFrame.tree at hX
    rw [hfg] at hX
    exact ⟨X, hX, hXr⟩
  have hΦ : Φ = eraseFrame (Reads.atCut r v i).node.fg.toFrame := by
    change eraseFrame (proposalRead ep r i v t).node.fg.toFrame = _
    rw [hfg]
  rw [hΦ]
  rcases nodesComparable_iff.mp hcmp with h | h
  · exact Or.inl (runExtends_to_frame hv hnc hr hsub (hroot _ hxΦ) (hroot _ hlΦ) h)
  · exact Or.inr (runExtends_to_frame hv hnc hr hsub (hroot _ hlΦ) (hroot _ hxΦ) h)

end Consensus.EpbsGoldilocks

end
