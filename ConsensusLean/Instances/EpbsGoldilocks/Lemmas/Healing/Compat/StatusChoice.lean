module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StatusSelection

/-! # The walk's status choice at a split

At an older split (walk slot at least `B.slot + 2`) `chooseStatus` is `olderStatus`
(Spec/ForkChoice.lean:53-61, 67-80): a carried cover, a set of signers each with one resolved
ballot extending `⟨B, st⟩` and enough of them to outweigh the committee's remainder and the
cover's own equivocations, elects `st` (`chooseStatus_of_carried_cover`, from
`selectsFull_of_carried_cover`, StatusSelection.lean). A walk that reaches `B` undecided and elects
`st` there ends at or above `⟨B, st⟩` (`headWalk_status_at`). The fresh split
(`s = B.slot + 1`, with the PTC tie-break) is not covered here. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- **The older split elects the carried status.** -/
theorem chooseStatus_of_carried_cover {a : Node} {s : Nat} {B : Beacon n}
    {H V : Declaration n Node} {ptc : PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} (hs : B.slot + 2 ≤ s) (full : Bool) (S K : Finset (Fin n))
    (hSK : S ⊆ K) (hVK : V.participants ⊆ K)
    (hCarry : ∀ i ∈ S, ∃ v ∈ V.held, v.signer = i ∧ v ∈ V.support ∧
      Extends Φ ⟨B.root, if full then .full else .empty⟩ v.target)
    (hExclusive : ∀ x, Extends Φ ⟨B.root, .full⟩ x → ¬ Extends Φ ⟨B.root, .empty⟩ x)
    (hDom : dom ⟨B.root, if full then .full else .empty⟩)
    (hMargin : K.card + (S.filter fun i => 1 < (V.held.filter fun v => v.signer = i).card).card
      < 2 * S.card) :
    chooseStatus Φ a s B H ptc dom held id V = if full then .full else .empty := by
  unfold chooseStatus
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact selectsFull_of_carried_cover Φ B V dom full S K hSK hVK hCarry hExclusive hDom hMargin

/-- **A walk that elects `st` at `B` ends at or above `⟨B, st⟩`.** -/
theorem headWalk_status_at {a : Node} {s : Nat} {H V : Declaration n Node}
    {P : Beacon n → PtcCount n} {dom : Node → Prop} {held : Envelope n → Prop} {B : Beacon n}
    (hB : B ∈ Φ.tree) {st : Status} (hst : chooseStatus Φ a s B H (P B) dom held id V = st)
    (fuel : Nat) :
    Extends Φ ⟨B.root, st⟩ (headWalk Φ a s H P V dom held id fuel B .pending) := by
  classical
  let status : Status := if (Status.pending : Status) = .pending then
    chooseStatus Φ a s B H (P B) dom held id V else .pending
  have hs : status = st := (ite_eq_left_of_eq_true _ _ (eq_true rfl)).trans hst
  cases fuel with
  | zero =>
    rw [headWalk]
    change Extends Φ ⟨B.root, st⟩ ⟨B.root, status⟩
    rw [hs]
  | succ k =>
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let eligible (C : Beacon n) := C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
      ChildBinds B C status ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C)
    rw [headWalk]
    change Extends Φ ⟨B.root, st⟩
      (if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ a s H P V dom held id k h.choose .pending else ⟨B.root, status⟩)
    split
    · rename_i h
      have hC := h.choose_spec.1
      have hbind : ChildBinds B h.choose st := hs ▸ hC.2.2.1
      have hstep : Extends Φ ⟨B.root, st⟩ ⟨h.choose.root, .pending⟩ :=
        .single ⟨B, hB, rfl, Or.inr ⟨rfl, h.choose, hC.1, rfl, hbind⟩⟩
      exact hstep.trans (headWalk_extends a s H V P dom held k _ .pending hC.1)
    · rw [hs]

end Consensus.EpbsGoldilocks

end
