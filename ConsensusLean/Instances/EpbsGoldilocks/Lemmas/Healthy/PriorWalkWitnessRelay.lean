module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.PriorWalkCastInputs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.WalkHeadWitness
import ConsensusLean.Lemmas.Tactic.Linarith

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

/-- **A viable prior-walk witness is stored before freeze.** In the fixed frame window, its
viability supplies the finalized ancestry required by the pre-freeze relay. -/
theorem priorWalkWitness_stored_before_freeze_of_frameWindow {g lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g hi)
    (hW : FrameWindow r lo hi M top J)
    {y : V} {i j p : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot)
    (hij : i < j) (hp : p < (eventLog r y i).length) (hil : lo ≤ evtTime r i)
    (hclock : evtTime r i ≤ slotStart r (a.slot - 1) + r.1.ΔAC)
    (hWt : W ∈ (fgBeforeCall r y i p).tree) (hWV : (fgBeforeCall r y i p).IsViable W) :
    ∃ k ≤ j, W ∈ (Reads.atCut r y k).node.fg.tree ∧
      r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) a.slot := by
  obtain ⟨hSend, hjt, -, -⟩ := head_cast_sends hh.1.1 hq hqa
  have hih := (Family.evtTime_le_evtTime hh.1.1 hij.le hSend.2.1).trans hjh
  have hF := priorWalk_floor_anc hh hW hq hqa hy hjl hjh hij hp hil hih hWt hWV
  exact priorWalkWitness_stored_before_freeze hh.1.1 hnet (hjt ▸ hy) hjh hq hqa hg hF hs hij
    hclock hWt

/-- **A viable prior-walk witness reaches the receiving frame before freeze.** The two facts
used to select the witness line are about the same block, not about equal replay states. -/
theorem priorWalkWitness_viable_in_cast {g lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g hi)
    (hW : FrameWindow r lo hi M top J)
    {y : V} {i j p : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot)
    (hij : i < j) (hp : p < (eventLog r y i).length) (hil : lo ≤ evtTime r i)
    (hclock : evtTime r i ≤ slotStart r (a.slot - 1) + r.1.ΔAC)
    (hWt : W ∈ (fgBeforeCall r y i p).tree) (hWV : (fgBeforeCall r y i p).IsViable W) :
    eraseBlock W ∈ q.frame.viableHeads ∧ W.slot < a.slot ∧
      ∃ k ≤ j, W ∈ (Reads.atCut r y k).node.fg.tree ∧
        r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) a.slot := by
  have hv := hh.1.1
  obtain ⟨hSend, hjt, hjlo, -⟩ := head_cast_sends hv hq hqa
  have hijt := Family.evtTime_le_evtTime hv hij.le hSend.2.1
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    (hjt ▸ hy) (r.2.point.faultyAt_mono hijt hf)
  obtain ⟨k, hkj, hWk, hfreeze⟩ := priorWalkWitness_stored_before_freeze_of_frameWindow hh hnet hW
    hq hqa hy hjl hjh hg hs hij hp hil hclock hWt hWV
  refine ⟨viable_witness_in_window_cast hh hW hp hyi hil (hijt.trans hjh) hWt hWV
    hq hqa hy hjl hjh (Or.inr (Family.fg_blocks_mono hv y hkj hWk)), ?_, k, hkj, hWk, hfreeze⟩
  by_contra! hslots
  have hΔ := r.1.ΔAC_pos
  have hbound := slotStart_le_of_held hv (isCall_of_log_index hp).1 hWt
  have hprod := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hslots)
    (show 0 ≤ 4 * r.1.ΔAC by linarith)
  have hprev : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
  unfold slotStart at hclock
  rw [hprev, mul_sub, mul_one] at hclock
  linarith

end Consensus.EpbsGoldilocks

end
