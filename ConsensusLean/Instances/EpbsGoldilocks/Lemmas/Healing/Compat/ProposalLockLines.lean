module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SharedViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # High joint locks held by a deadline cast are comparable with the proposal

The lock-lines input of item 5b (`attTargets_comparable_of_lockLines`): for an honest proposal in
a run drained at its slot, every high joint lock held at a cut up to the deadline cast of its slot
has its target root-comparable with the proposal (`lockLines_of_drained`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **High joint locks held by a deadline cast are root-comparable with the proposal**
(`hlines(B)` of `attTargets_comparable_of_lockLines`, the widened `FastLocksComparable`). For an
honest proposal `C` in a run drained at its slot, every high joint lock held at a cut up to
`ts(C.slot) + Δ` has its target root-comparable with `C`: two or more slots old by
`runExtends_proposal_of_highLock`, and younger by the named input `hnext`, the next-slot carry
over the same cuts at the block level (`NextSlotFastCarry` widened to the cast, root
comparability only; a lock of `C`'s own slot is not yet written there). -/
theorem lockLines_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hW : ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root)
    (hcz : slotStart r C.slot + r.1.ΔAC ≤ z)
    (hnext : ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      n ≤ r.2.events.length → r.2.cutTime n ≤ slotStart r C.slot + r.1.ΔAC →
      C.slot ≤ l.slot + 1 → RootsComparable r l.target.root C.root) :
    ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      n ≤ r.2.events.length → r.2.cutTime n ≤ slotStart r C.slot + r.1.ΔAC →
      RootsComparable r l.target.root C.root := by
  intro l n hl hn hnt
  have hx : ∃ R ∈ HonestBlocks r, R.root = l.target.root := by
    obtain ⟨x, k, hk, hxk, X, hX, hXr, -⟩ := highAt_iff.mp (highLock_iff.mp hl).2
    exact ⟨X, store_subset_honestBlocks hv hk hxk hX, hXr⟩
  by_cases h2 : l.slot + 2 ≤ C.slot
  · exact rootsComparable_of_runExtends hv hnc hx
      (runExtends_proposal_of_highLock hv hnc hD hAdm hC hs hij hCH hcut hy hz hW hl hn
        (hnt.trans hcz) h2)
  · exact hnext l n hl hn hnt (by omega)

/-- **Item 5b in a run drained at the proposal's slot**: the proposal's parent is a viable head of
every honest deadline cast of its slot, from `parentViable_of_cast_parentHigh` with
`AttSourcedByLock` from `attSourcedByLock_of_drained` and the lock lines from
`lockLines_of_drained`. Named inputs: `hW`, `hnext` (as in `lockLines_of_drained`) and
`ProposalParentHigh`. -/
theorem parentViable_of_cast_drained [Nonempty V] {g aR z : Time} (hH : HealthyRun r g)
    {i₀ s : Nat} {B : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR B.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hB : HonestProposal r (i₀ + 1) B) (hs : B.slot = s + 1) (hBH : B ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key B.proposer) (i₀ + 1))
    (hpy : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r (i₀ + 1)))
    (hW : ∃ a j, EmittedAt r a j ∧ B.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * B.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key B.proposer) (i₀ + 1)).node.fg.tree,
        (Reads.atCut r (r.2.key B.proposer) (i₀ + 1)).node.fg.Anc
          (Reads.atCut r (r.2.key B.proposer) (i₀ + 1)).node.fg.F Z ∧ Z.root = a.target.root)
    (hcz : slotStart r B.slot + r.1.ΔAC ≤ z)
    (hnext : ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      n ≤ r.2.events.length → r.2.cutTime n ≤ slotStart r B.slot + r.1.ΔAC →
      B.slot ≤ l.slot + 1 → RootsComparable r l.target.root B.root)
    {u : Nat} (hPH : ProposalParentHigh r g u z) (hu : u + 1 ≤ B.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hhs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hBq : B ∈ q.frame.tree) :
    ∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads := by
  have hv := hH.1.1
  have hnc := hH.1.2
  have hz : evtTime r (i₀ + 1) ≤ z := by
    rw [Proposed.evtTime_eq_slotStart hB.1]
    change slotStart r B.slot ≤ z
    linarith [r.1.ΔAC_pos]
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hcutj : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, hevj] using hevt
  have hlines := lockLines_of_drained hv hnc hD hAdm hB.1 hs rfl hBH hcut hpy hz hW hcz hnext
  refine parentViable_of_cast_parentHigh hH (attSourcedByLock_of_drained hv hnc hD) hPH hB hBH
    hu hcz hq hh hhs hy hBq fun k hk l hl => hlines l (k + 1) hl (by omega) ?_
  rw [← ht, ← hcutj]
  exact cutTime_le hv (by omega) (by omega)

end Consensus.EpbsGoldilocks

end
