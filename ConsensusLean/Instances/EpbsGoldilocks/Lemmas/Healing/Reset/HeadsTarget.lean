module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Honest HEADs of a proposal's slot target the proposal

Every HEAD of an honest proposal's slot `s`, emitted by a seat honest at the horizon, targets
`⟨Q, PENDING⟩` (`HeadsTargetProposal`; the warm-proposal HEAD unanimity, stock's proposal votes).
A HEAD of slot `s` is cast by `ts(s) + Δ` (`walkInput_of_head_cast`), so there are two cases.

* An early cast (before `ts(s) + Δ`) targets a block of its own slot in its frame (C-rows'
  `tryHead_early_slot`, named input `EarlyCastSlot`). That block is the proposal, the only block of
  slot `s` in an honest cast frame while the proposer is honest (`slot_succ_tree_unique`), and a
  target on a block of the HEAD's own slot is PENDING (C-rows' `emitted_target_pending`, named input
  `CurrentSlotPending`).
* A deadline cast (at `ts(s) + Δ`) targets the proposal by B's deadline replay
  (`deadline_walk_of_proposer_replay`, named input `DeadlineCastsTarget`).

The inputs are stated as their owners' conclusions, so this file builds on any branch carrying
`CastInput`, `ParentSplit` and `Ptc`. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Every honest HEAD of `Q`'s slot targets `⟨Q, PENDING⟩`.** -/
def HeadsTargetProposal (r : (epbsSystem ep V).Run) (Q : Beacon (Fintype.card V)) : Prop :=
  ∀ a j, EmittedAt r a j → a.slot = Q.slot →
    r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target = ⟨Q.root, .pending⟩

theorem headsTargetProposal_iff {Q : Beacon (Fintype.card V)} : HeadsTargetProposal r Q ↔
    ∀ a j, EmittedAt r a j → a.slot = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target = ⟨Q.root, .pending⟩ :=
  Iff.rfl

/-- **Named input (C-rows, `tryHead_early_slot`): an early cast targets a block of its slot.**
A HEAD recorded by a tally read before its slot's deadline targets the root of a block of the
HEAD's slot in the tally's frame. -/
def EarlyCastSlot (r : (epbsSystem ep V).Run) : Prop :=
  ∀ v j (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r v j → q.emittedHead = some h →
    let sp := Family.params (Reads.atCut r v j)
    q.time < sp.ts (sp.slot q.time) + sp.Δ →
    ∃ T ∈ q.frame.tree, T.root = h.target.root ∧ T.slot = h.slot

theorem earlyCastSlot_iff : EarlyCastSlot r ↔
    ∀ v j (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r v j → q.emittedHead = some h →
      let sp := Family.params (Reads.atCut r v j)
      q.time < sp.ts (sp.slot q.time) + sp.Δ →
      ∃ T ∈ q.frame.tree, T.root = h.target.root ∧ T.slot = h.slot := Iff.rfl

/-- **Named input (C-rows, `emitted_target_pending`): a target on a block of the HEAD's own slot
is PENDING.** -/
def CurrentSlotPending (r : (epbsSystem ep V).Run) : Prop :=
  ∀ (a : HeadVote (Fintype.card V)) j, EmittedAt r a j → ∀ T : Beacon (Fintype.card V),
    T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree → T.root = a.target.root →
    T.slot = a.slot → a.target.status = .pending

theorem currentSlotPending_iff : CurrentSlotPending r ↔
    ∀ (a : HeadVote (Fintype.card V)) j, EmittedAt r a j → ∀ T : Beacon (Fintype.card V),
      T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree → T.root = a.target.root →
      T.slot = a.slot → a.target.status = .pending := Iff.rfl

/-- **Named input (B, `deadline_walk_of_proposer_replay`): a deadline cast of `Q`'s slot targets
`⟨Q, PENDING⟩`.** Every honest HEAD of `Q`'s slot recorded by a tally read at `ts(Q.slot) + Δ`
targets the proposal (the second conjunct of `DeadlineReplay`). -/
def DeadlineCastsTarget (r : (epbsSystem ep V).Run) (Q : Beacon (Fintype.card V)) : Prop :=
  ∀ v j (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r v j → q.emittedHead = some h → h.slot = Q.slot →
    r.2.point.HonestAt v r.2.horizon → q.time = slotStart r Q.slot + r.1.ΔAC →
    h.target = ⟨Q.root, .pending⟩

theorem deadlineCastsTarget_iff {Q : Beacon (Fintype.card V)} : DeadlineCastsTarget r Q ↔
    ∀ v j (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r v j → q.emittedHead = some h → h.slot = Q.slot →
      r.2.point.HonestAt v r.2.horizon → q.time = slotStart r Q.slot + r.1.ΔAC →
      h.target = ⟨Q.root, .pending⟩ := Iff.rfl

/-- **Honest HEADs of an honest proposal's slot target it** (the warm-proposal HEAD unanimity),
from the early-cast and deadline-cast inputs. No synchrony is used beyond the inputs: a HEAD of
slot `s` is cast by `ts(s) + Δ`, and the proposer is honest then. -/
theorem honest_heads_target_proposal (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    (hearly : EarlyCastSlot r) (hpend : CurrentSlotPending r) (hdl : DeadlineCastsTarget r Q) :
    HeadsTargetProposal r Q := by
  intro a j hE has hah
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp hE
  obtain ⟨A, -, hs, hle, -⟩ := walkInput_of_head_cast r hv hq hqa
  have hsQ : (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time = Q.slot :=
    hs.symm.trans has
  have hdead : (Family.params (Reads.atCut r (r.2.key a.signer) j)).ts Q.slot +
      (Family.params (Reads.atCut r (r.2.key a.signer) j)).Δ = slotStart r Q.slot + r.1.ΔAC := by
    rfl
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨T, hT, hTr, hTs⟩ := hearly _ j q a hq hqa hlt
    obtain ⟨s, hs1⟩ : ∃ s, Q.slot = s + 1 := ⟨Q.slot - 1, by omega⟩
    have hqt : q.time ≤ slotStart r Q.slot + r.1.ΔAC := by
      rw [hsQ, hdead] at hle
      exact hle
    have hp : r.2.point.HonestAt (r.2.key Q.proposer) q.time :=
      fun hf => hQ.2 (r.2.point.faultyAt_mono hqt hf)
    have hTQ := slot_succ_tree_unique r hv hs1 hQ.1 hq hqa hp T hT (hTs.trans (has.trans hs1))
    have hroot : T.root = Q.root := by
      have h := congrArg (fun X : Beacon (Fintype.card V) => X.root) hTQ
      exact h
    obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
    obtain ⟨T', hT', hT'T⟩ := (tally_frame_retained r.2 hv _ j hjl q hq).2 hT
    have hT'r : T'.root = T.root := by
      have h := congrArg (fun X : Beacon (Fintype.card V) => X.root) hT'T
      exact h
    have hT's : T'.slot = T.slot := by
      have h := congrArg (fun X : Beacon (Fintype.card V) => X.slot) hT'T
      exact h
    have hst := hpend a j hE T' hT' (hT'r.trans hTr) (hT's.trans hTs)
    have ht : a.target = ⟨a.target.root, a.target.status⟩ := rfl
    rw [ht, hst, ← hTr, hroot]
  · exact hdl _ j q a hq hqa has hah (by rw [heq, hsQ, hdead])

end Consensus.EpbsGoldilocks

end
