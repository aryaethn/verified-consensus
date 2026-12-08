module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticCastCover
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A previous-slot writer before the regular deadline supplies a strict cover of any ancestor
rooted in the next cast frame, even when the lock's target is absent from that frame. -/
theorem deadline_prefix_early_writer_cover {g z : Time} (hHealthy : HealthyRun r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {σ : Nat}
    (hCH : CommitteeHonestHalf r σ) {l : Lock} (hσ : σ ≤ l.slot) (hg : g ≤ slotStart r l.slot)
    {n e : Nat} {w : V} {p : Tally (Fintype.card V)} {a : Node}
    (hW : WrittenBy r l n w e p a)
    (hEarly : r.2.cutTime (e + 1) < 4 * r.1.ΔAC * (l.slot + 1 : Nat) + 2 * r.1.ΔAC)
    {x : Node} (hxl : RunExtends r x l.target)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = l.slot + 1)
    (hy : r.2.point.HonestAt y q.time) (hz : q.time ≤ z)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A)
    (hx : ∃ B ∈ q.frame.tree, B.root = x.root) :
    ∃ S E : Finset (Fin (Fintype.card V)),
      (∀ a ∈ S, a ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun c => c.signer = a).card ∨
          ∃ c ∈ q.heads.held, c.signer = a ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target)) ∧
      (∀ a ∈ S, 1 < (q.heads.held.filter fun c => c.signer = a).card → a ∈ E) ∧
      q.heads.participants.card + E.card < 2 * S.card := by
  obtain ⟨hv, hnc⟩ := hHealthy.1
  have hOpt := writtenBy_optimistic_of_early hv hW hEarly
  have hKey := emitted_signer_key hv hq hh
  subst y
  have hEmit : EmittedAt r h j := emittedAt_iff.mpr ⟨q, hq, hh, hy⟩
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hc : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, hev] using het
  obtain ⟨B, hB, hBr⟩ := hx
  obtain ⟨st, -, -, hSub, hFrame⟩ :=
    castFrameStore_iff.mp (castFrameStore_of_run hv) _ j q h hq hh (hc ▸ hy)
  obtain ⟨C, hC, hCB⟩ := hFrame ▸ hB
  have hBC : B.root = C.root := by
    change B.root = (eraseBlock C).root
    rw [hCB]
  have hCH' : CommitteeHonestHalf r l.slot :=
    committeeHonestHalf_iff.mpr fun s hs ht => committeeHonestHalf_iff.mp hCH s (hσ.trans hs) ht
  obtain ⟨S₀, -, hS, hBad⟩ := optimistic_cast_cover hv hnc hnet hzH hCH' hg le_rfl
    hW hOpt hxl (hSub hC.1) (hBC.symm.trans hBr) hEmit (hc ▸ hz) hs hq hh hy hCS hB hBC
  obtain ⟨-, -, -, -, -, -, hWI, -⟩ := castState_iff.mp hCS
  obtain ⟨q', hq', hHeads, -, -⟩ := walk_head_fields
    (sp := Family.params (Reads.atCut r (r.2.key h.signer) j)) A q.frame q.time
  rw [hWI] at hq'
  have hDecl : q.heads = _ := (congrArg Tally.heads (Option.some.inj hq')).trans hHeads
  rw [← hDecl] at hS hBad
  let S : Finset (Fin (Fintype.card V)) := S₀
  change (q.heads.participants.filter fun a => a ∉ S ∨
    1 < (q.heads.held.filter fun c => c.signer = a).card).card < S.card at hBad
  let E := S.filter fun a => 1 < (q.heads.held.filter fun c => c.signer = a).card
  have hSP : S ⊆ q.heads.participants := fun a ha => (hS a ha).1
  have hSplit : (q.heads.participants.filter fun a => a ∉ S ∨
      1 < (q.heads.held.filter fun c => c.signer = a).card) = (q.heads.participants \ S) ∪ E := by
    apply Finset.ext
    intro a
    constructor
    · intro ha
      obtain ⟨hp, hb⟩ := Finset.mem_filter.mp ha
      by_cases hs : a ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, hb.resolve_left (by simp [hs])⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hs⟩)
    · intro ha
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨hp, hs⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_filter.mpr ⟨hp, Or.inl hs⟩
      · obtain ⟨hs, hb⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hSP hs, Or.inr hb⟩
  have hDisjoint : Disjoint (q.heads.participants \ S) E :=
    Finset.disjoint_left.mpr fun a ha hb =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mp hb).1
  have hCount : ((q.heads.participants \ S) ∪ E).card < S.card := by
    rw [← hSplit]
    exact hBad
  rw [Finset.card_union_of_disjoint hDisjoint] at hCount
  have hCard := Finset.card_sdiff_add_card_eq_card hSP
  exact ⟨S, E, hS, fun a ha hEq => Finset.mem_filter.mpr ⟨ha, hEq⟩, by omega⟩

/-- A previous-slot lock in the proposal read has a writer before the regular deadline. -/
theorem deadline_prefix_same_slot_cover {g z : Time} (hHealthy : HealthyRun r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {i k σ : Nat}
    (hCH : CommitteeHonestHalf r σ) (hσ : σ ≤ k) (hg : g ≤ slotStart r k)
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    {l : Lock} (hls : l.slot = k)
    (hl : l ∈ (eraseState
      (proposalRead ep r i (r.2.key Q.proposer) (slotStart r Q.slot)).node.ac).locks)
    {x : Node} (hxl : RunExtends r x l.target)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time) (hz : q.time ≤ z)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A)
    (hx : ∃ B ∈ q.frame.tree, B.root = x.root) :
    ∃ S E : Finset (Fin (Fintype.card V)),
      (∀ a ∈ S, a ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun c => c.signer = a).card ∨
          ∃ c ∈ q.heads.held, c.signer = a ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target)) ∧
      (∀ a ∈ S, 1 < (q.heads.held.filter fun c => c.signer = a).card → a ∈ E) ∧
      q.heads.participants.card + E.card < 2 * S.card := by
  have hv := hHealthy.1.1
  have hΔ := r.1.ΔAC_pos
  have he : r.2.events[i]? = some (Model.Event.tick (r.2.key Q.proposer) (slotStart r Q.slot)) :=
    hQ.1.1
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have ht : r.2.cutTime (i + 1) = slotStart r Q.slot := Family.evtTime_of he
  have hti := (cutTime_le hv (Nat.le_succ i) hi).trans_eq ht
  have hProposer : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime i) :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono
      (hti.trans (Int.le_add_of_nonneg_right hΔ.le)) hf)
  have hStart : slotStart r Q.slot = 4 * r.1.ΔAC * (k + 1 : Nat) := by rw [hQs]; rfl
  have hlCut := (Family.locks_proposalRead r hv hStart he) ▸ hl
  obtain ⟨w, e, p, a, hW, -⟩ := lock_writer_atCut hv hi.le hProposer hlCut
  refine deadline_prefix_early_writer_cover hHealthy hnet hzH hCH (hls ▸ hσ) (hls ▸ hg)
    hW ?_ hxl hq hh (by omega) hy hz hCS hx
  have hle := cutTime_le hv (Nat.succ_le_of_lt (writtenBy_iff.mp hW).1) hi.le
  rw [hStart] at hti
  rw [hls]
  linarith

end Consensus.EpbsGoldilocks
end
