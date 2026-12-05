module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # An honest HEAD's target block is of its slot or earlier, PENDING in its own slot

`BlockSlots`: every AC block entry of a node is of a slot at most the slot of its stamp. A block
enters only through the AC block call of an accepted item, stamped at the node's clock, and an
item of a later slot is ignored on receipt (`Family.futureSlot`); erasure keeps the slot. So the
target block of an honest cast, held by the caster at the cast, is of the cast's slot or earlier.
-/

public section

namespace Consensus.EpbsGoldilocks

open Model Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- `slot` is monotone up to a nonnegative time; before time `0` it is `0`. -/
private theorem slot_le_of_le (sp : Goldilocks.AC.ACParams) {u τ : Time} (h : u ≤ τ) :
    sp.slot u ≤ sp.slot τ := by
  rcases le_or_gt 0 u with hu | hu
  · exact ProtocolBlocks.slot_mono sp hu h
  · have h0 : sp.slot u = 0 := by
      change Nat.findGreatest _ u.toNat = 0
      rw [Int.toNat_of_nonpos hu.le, Nat.findGreatest_zero]
    omega

variable {r : (epbsSystem ep V).Run}

/-- **An honest HEAD's target block is of its slot or earlier.** The caster holds the target
block after its cast (`emitted_target_held`), with an AC block entry stamped by the cast, whose
slot bounds the block's (`blockSlots_atCut`); the cast is in its slot's voting window. -/
theorem emitted_target_slot_le (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) :
    ∃ T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      T.root = a.target.root ∧ T.slot ≤ a.slot := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp hE
  obtain ⟨-, -, hlo, hhi⟩ := head_cast_sends hv hq hqa
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  let x := r.2.key a.signer
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  obtain ⟨u, hu, hut⟩ := Family.stored_block_entry hv x hjl le_rfl hT
  have hs := blockSlots_iff.mp (blockSlots_atCut r x (j + 1)) _ hu
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * a.slot := by positivity
  have hsj := slot_le_of_le (params (Reads.atCut r x (j + 1))) hut
  have hτ : (params (Reads.atCut r x (j + 1))).slot (evtTime r j) ≤ a.slot := by
    by_contra hc
    have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r x (j + 1)))
      (h0.trans hlo) ((a.slot : Int) + 1)).2 (by omega)
    change 4 * r.1.ΔAC * ((a.slot : Int) + 1) ≤ evtTime r j at h1
    linarith
  exact ⟨T, hT, hTr, (hs.trans hsj).trans hτ⟩

/-- **An honest HEAD's target is PENDING when its block is of the HEAD's slot.** The walk keeps a
block of the current slot PENDING (`chooseStatus`) except at its anchor, a live lock target or the
finalized root; and `present` keeps the status of a current-slot target. -/
theorem emitted_target_pending (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) {T : Beacon (Fintype.card V)}
    (hT : T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree)
    (hTr : T.root = a.target.root) (hslot : T.slot = a.slot) : a.target.status = .pending := by
  sorry

end Consensus.EpbsGoldilocks

end
