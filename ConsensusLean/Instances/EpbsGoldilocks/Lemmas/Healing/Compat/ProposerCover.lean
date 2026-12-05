module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Receipts of a previous-slot read at an honest proposal

The receipts behind the proposer-walk cover of NextSlotFastCarry: a block accepted, or an envelope
admitted, by an honest node before `ts(s) + 2Δ`, after the GST, is held by the proposer of slot
`s + 1` before `ts(s) + 3Δ` and kept in the proposal's read state (`proposalRead_block_entry`,
`proposalRead_envelope`). With `optimistic_tally_receipts` this resolves an optimistic writer's
supporters in the proposer's view. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The proposal's read state keeps the cut's AC block entries and envelope receipts**: the read
state is the slot-start tick duty on the clocked state (`dutyStep_tick_receipts`). -/
theorem proposalRead_receipts (hv : (epbsSystem ep V).Valid r) (v : V) (i : Nat) {t : Time}
    (ht : 0 ≤ t) :
    (∀ x ∈ (Reads.atCut r v i).node.ac.blocks,
        x ∈ (proposalRead ep r i v t).node.ac.blocks) ∧
      ∀ x ∈ (Reads.atCut r v i).node.ac.envelopes,
        x ∈ (proposalRead ep r i v t).node.ac.envelopes :=
  Family.dutyStep_tick_receipts r.2 ht v
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
      (Model.mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩ (blocks_erased hv v i)

/-- The proposal's timing at the read: its event is the slot start of `s + 1`, after every relay
deadline `max τ g + Δ` with `τ` and `g` before `ts(s) + 2Δ`, given the proposer's restarts by
`ts(s)`. -/
private theorem proposal_deadline {i s : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1) {τ g : Time}
    (hτ : max τ g < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s) :
    deadline r (r.2.key C.proposer) i (max τ g) r.1.ΔAC < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧
      evtTime r i = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  have hd := deadline_le (r := r) (y := r.2.key C.proposer) (k := i) (τ := max τ g)
    (δ := r.1.ΔAC) hrs
  have hm : max (max τ g) (4 * r.1.ΔAC * s) < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt hτ (by linarith)
  refine ⟨by linarith, ?_⟩
  rw [hti, hs]
  push_cast
  ring

/-- **A block accepted early by an honest node reaches the proposal's read state.** Let an
honest `w` (honest at the cut `i'` after its acceptance) accept `B` at an event `e < i'` before
`ts(s) + 2Δ`, with the GST by `ts(s)`. At the proposal `C` of slot `s + 1` (event `i`, a call of
its proposer, honest then and within the service horizon, its restarts by `ts(s)`), with `B` above
the proposer's finalized block in the honest tree, the proposal's read state has an AC entry of
`B`'s erasure stamped before `ts(s) + 3Δ`. -/
theorem proposalRead_block_entry (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {w : V} {i' e : Nat} {B : Beacon (Fintype.card V)}
    (hi' : i' ≤ r.2.events.length) (hw : r.2.point.HonestAt w (r.2.cutTime i'))
    (he : e < i') (hB : AcceptAt r w e B)
    (hearly : evtTime r e < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hF : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B) :
    ∃ u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC, (eraseBlock B, u) ∈
      (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac.blocks := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hwe : r.2.point.HonestAt w (evtTime r e) :=
    fun hf => hw (r.2.point.faultyAt_mono (hmono (e + 1) i' he hi') hf)
  have hτ : max (evtTime r e) g < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt hearly (by linarith)
  obtain ⟨hdl, hti⟩ := proposal_deadline hC hs hτ hrs
  obtain ⟨k, hki, hk, hkt⟩ := hnet.block w e B hwe (Or.inl hB) _ i hy hcall hz
    (by rw [hti]; linarith) hF
  have hil : i < r.2.events.length := hcall.1
  have hkt' : evtTime r k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
    lt_of_lt_of_le hkt ((deadline_mono hv hki _ _).trans hdl.le)
  have hki' : k < i := by
    rcases Nat.lt_or_eq_of_le hki with h | rfl
    · exact h
    · rw [hti] at hkt'; linarith
  obtain ⟨u, hu, hut⟩ := stored_block_entry hv (r.2.key C.proposer) (m := k) (m' := i)
    (by omega) hki' (accepted_mem_post hk)
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * C.slot := by positivity
  exact ⟨u, lt_of_le_of_lt hut hkt', (proposalRead_receipts hv _ i ht0).1 _ hu⟩

/-- **An envelope admitted early by an honest node reaches the proposal's read state** (the
network relay, `envelope_held_before_of_max`), received before `ts(s) + 3Δ`. -/
theorem proposalRead_envelope (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {w : V} {e : Nat} {P : Envelope (Fintype.card V)}
    (hwe : r.2.point.HonestAt w (evtTime r e)) (hP : SendOrAdmitAt r w e (.envelope P))
    (hearly : evtTime r e < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    ∃ u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC, (P, u) ∈
      (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac.envelopes := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hτ : max (evtTime r e) g < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt hearly (by linarith)
  obtain ⟨hdl, hti⟩ := proposal_deadline hC hs hτ hrs
  obtain ⟨u, hu, hP'⟩ := envelope_held_before_of_max hv hnet hwe hP hy hcall hz
    (T := 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) hdl.le (by rw [hti]; linarith)
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * C.slot := by positivity
  exact ⟨u, hu, (proposalRead_receipts hv _ i ht0).2 _ hP'⟩

end Consensus.EpbsGoldilocks

end
