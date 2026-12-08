module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastLocksLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Pre-cast locks during a gap after a frozen report -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The line of a frozen report through the completed slots before an event. -/
def GapLineBefore (r : (epbsSystem ep V).Run) (L : Beacon (Fintype.card V)) (s j : Nat) : Prop :=
  ∀ c jc, jc < j → EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
    c.signer ∈ r.2.sel (.c1 c.slot) → L.slot ≤ c.slot → c.slot ≤ s →
    RunExtends r ⟨L.root, .pending⟩ c.target

theorem gapLineBefore_iff {L : Beacon (Fintype.card V)} {s j : Nat} :
    GapLineBefore r L s j ↔
      ∀ c jc, jc < j → EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
        c.signer ∈ r.2.sel (.c1 c.slot) → L.slot ≤ c.slot → c.slot ≤ s →
        RunExtends r ⟨L.root, .pending⟩ c.target := by rfl

open Classical in
/-- The completed-slot line and the earlier casts in the current slot suffice to compare the
pre-cast locks at or above the batch slot with the frozen report's line. -/
theorem castLocks_comparable_gap (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {L : Beacon (Fintype.card V)} {s : Nat} (hF : CommitteeHonestHalf r L.slot)
    {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hsig : r.2.key h.signer = v) (hs : L.slot ≤ s) (IH : GapLineBefore r L s j)
    (hCurrent : ∀ c jc, jc < j → EmittedAt r c jc →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.signer ∈ r.2.sel (.c1 c.slot) →
      c.slot = s + 1 → NodesComparable r ⟨L.root, .pending⟩ c.target)
    (hOpt : ∀ q' ∈ Reads.talliesAt r v j, q'.kind = .optimistic → s ≤ q'.slot →
      2 * ((r.2.sel (.c1 q'.slot)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats)
    {A : State (Fintype.card V)}
    (hlocks : ∀ l ∈ A.locks,
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
        (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
          LocalExtends (Reads.atCut r v (j + 1)) l.target x) ∧
        (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j + 1)).node.fg.tree,
          eraseBlock D = eraseBlock B) ∧
        ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads)
    (hOwn : ∀ u, (h, u) ∉ A.heads) :
    ∀ l ∈ A.locks, s ≤ l.slot → NodesComparable r ⟨L.root, .pending⟩ l.target := by
  have hFs : CommitteeHonestHalf r s := committeeHonestHalf_iff.mpr fun k hk =>
    committeeHonestHalf_iff.mp hF k (hs.trans hk)
  refine castLocks_comparable_gen hv hnc hFs hjl hvh hq hh hhs hsig ?_ hOpt hlocks hOwn
  intro c jc hjc hc hcH hseat hcs
  by_cases hle : c.slot ≤ s
  · exact nodesComparable_iff.mpr (Or.inl (gapLineBefore_iff.mp IH c jc hjc hc hcH hseat
      (hs.trans hcs) hle))
  · have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
    obtain ⟨-, -, -, hhi⟩ := head_cast_sends hv hq hh
    rw [hhs] at hhi
    push_cast at hhi
    have hjt : evtTime r j < 4 * r.1.ΔAC * (s + 2 : Nat) := by push_cast; linarith
    have hmax := emittedAt_slot_le hv hc ((Family.evtTime_le_evtTime hv hjc.le hjl).trans_lt hjt)
    exact hCurrent c jc hjc hc hcH hseat (by omega)

end Consensus.EpbsGoldilocks

end
