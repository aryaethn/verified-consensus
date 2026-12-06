module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RecordedDomainTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.PriorWalkWitnessRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.WalkHeadWitness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A recorded start below the caster's own timely viable block

Case (A) of the later-writer start: a block `W` that the caster `y` itself held before one of
its calls at an earlier event `i < j`, viable there, with the event strictly before the cast's
freeze, is a viable head of the cast frame stamped before the freeze, so a recorded start at or
below its PENDING node (or its EMPTY node) is in the recorded voter domain. No relay is needed:
`y`'s own store at the cut after `i` holds `W`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The caster's own timely viable block is a viable head of the cast frame below which the
recorded voter domain holds.** -/
theorem dq_below_own_viable {g lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r lo hi M top J)
    {y : V} {i j p : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hs : 0 < a.slot) (hij : i < j) (hp : p < (eventLog r y i).length)
    (hil : lo ≤ evtTime r i)
    (hfz : evtTime r i < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) a.slot)
    (hWt : W ∈ (fgBeforeCall r y i p).tree) (hWV : (fgBeforeCall r y i p).IsViable W)
    {A : State (Fintype.card V)} (hA : CastState r y j q a A) (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq)) :
    eraseBlock W ∈ q.frame.viableHeads ∧ ∀ x, Extends q.frame x ⟨W.root, .pending⟩ → dq x := by
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hSend, hjt, -, -⟩ := head_cast_sends hv hq hqa
  have hijt := Family.evtTime_le_evtTime hv hij.le hSend.2.1
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    (hjt ▸ hy) (r.2.point.faultyAt_mono hijt hf)
  have hWk : W ∈ (Reads.atCut r y (i + 1)).node.fg.tree := (fgBeforeCall_tree_bounds y i p).2 hWt
  have hvh := viable_witness_in_window_cast hh hW hp hyi hil (hijt.trans hjh) hWt hWV
    hq hqa hy hjl hjh (Or.inr (Family.fg_blocks_mono hv y (Nat.succ_le_of_lt hij) hWk))
  obtain ⟨hslot, hfreeze, -⟩ := cast_times hv hq hqa hs
  have hWs : W.slot < a.slot := by
    by_contra! hslots
    have hbound := slotStart_le_of_held hv (isCall_of_log_index hp).1 hWt
    have hprod := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hslots)
      (show 0 ≤ 4 * r.1.ΔAC by linarith)
    rw [← hslot, hfreeze] at hfz
    have hprev : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    rw [hprev, mul_sub, mul_one] at hfz
    linarith
  refine ⟨hvh, voter_domain_below_early_head hv hq hqa hs hA hΦ hd hvh hWs
    (Nat.succ_le_of_lt hij) hWk ?_⟩
  dsimp only
  rw [hslot]
  exact hfz

/-- **Case (A): a recorded start below the caster's own timely viable block.** The start
`aq` is at or below `W`'s PENDING node, or is `W`'s EMPTY node. -/
theorem walkStart_of_own_viable {g lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r lo hi M top J)
    {y : V} {i j p : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hs : 0 < a.slot) (hij : i < j) (hp : p < (eventLog r y i).length)
    (hil : lo ≤ evtTime r i)
    (hfz : evtTime r i < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) a.slot)
    (hWt : W ∈ (fgBeforeCall r y i p).tree) (hWV : (fgBeforeCall r y i p).IsViable W)
    {A : State (Fintype.card V)} (hA : CastState r y j q a A) (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (haq : ∃ B ∈ q.frame.tree, B.root = aq.root)
    (hpath : Extends q.frame aq ⟨W.root, .pending⟩ ∨ aq = ⟨W.root, .empty⟩) :
    dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq) := by
  obtain ⟨hvh, hline⟩ := dq_below_own_viable hh hW hq hqa hy hjl hjh hs hij hp hil hfz hWt hWV
    hA hΦ hd
  obtain ⟨-, -, -, -, -, -, hInput, -⟩ := castState_iff.mp hA
  exact walkStart_of_selected_line (W := eraseBlock W) hInput hΦ hd haq hline
    (hpath.imp id fun h => ⟨hvh, h⟩)

end Consensus.EpbsGoldilocks

end
