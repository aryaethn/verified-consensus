module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

/-! # A prior native call's walk witness reaches a later cast before freeze

A block held by an honest node `v` in the FG store before one of its native calls at event
`i < j`, made by the previous slot's voting deadline, is in `v`'s FG store at a cut `k ≤ j`
strictly before the freeze of the HEAD cast at event `j` (`priorWalkWitness_stored_before_freeze`).
The call need not emit a HEAD ballot. The block's finalized ancestry at the cast is a premise. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A prior native call's walk witness is stored before the cast's freeze.** For an honest
HEAD cast `q` of slot `a.slot` at event `j` of `v`, a block `W` held in `v`'s FG store before
call `p` of an earlier event `i < j` of `v`, with `evtTime i ≤ ts(a.slot - 1) + Δ`, and
finalized-ancestry `hFb` at the cast, is in `v`'s FG store at a cut `k ≤ j` before the freeze. -/
theorem priorWalkWitness_stored_before_freeze (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {W : Beacon (Fintype.card V)}
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F W)
    (hs0 : 0 < a.slot) {i p : Nat} (hij : i < j)
    (hclock : evtTime r i ≤ slotStart r (a.slot - 1) + r.1.ΔAC)
    (hheld : W ∈ (fgBeforeCall r v i p).tree) :
    ∃ k ≤ j, W ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j)) a.slot := by
  obtain ⟨e, he, -⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hx : ∃ x i', i' ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i') ∧
      W ∈ (Reads.atCut r x i').node.fg.tree ∧
      r.2.cutTime i' ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC :=
    ⟨v, i + 1, by omega,
      fun hf => hvh (r.2.point.faultyAt_mono (Family.evtTime_le_evtTime hv hij.le hj) hf),
      (fgBeforeCall_tree_bounds v i p).2 hheld, hclock⟩
  obtain ⟨k, hkj, hW, hkt⟩ :=
    line_stored_before_cast_freeze hv hnet hvh hjz hq ha hg (by omega) hx hFb
  obtain ⟨hslot, hfreeze, -⟩ := cast_times hv hq ha hs0
  refine ⟨k, hkj, hW, ?_⟩
  rw [← hslot, hfreeze]
  exact hkt

end Consensus.EpbsGoldilocks

end
