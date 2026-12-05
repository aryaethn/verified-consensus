module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastLockOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastFrameAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover

/-! # The recorded cast anchor is below the current proposal

Proposition (1) of the start-prefix pair, the ePBS mirror of stock's
`vote_anchor_below_of_earlier_heads_at`: the anchor `aq` recorded by an honest cast's walk is below
the current proposal's PENDING node in the cast frame. The cast's own walk input has its live
rooted locks below the proposal (`walkInput_locks_below_of_carry`), the proposal is above the
frame's finalized root (`proposal_above_castRoot`), and the recorded anchor is the anchor after
unlocking that input (`walk_anchor_below`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **The recorded cast anchor is below the proposal.** Under the premises of
`walkInput_locks_below_of_carry` (honest cast and tally, the committee bound, the honest proposal
`Q` of the cast slot, the earlier-ballot induction, the fast-lock comparability, lock expiry and
the slow proposal carry), with `Q`'s block in the cast frame, the anchor `aq` that the cast's walk
records is below `⟨Q.root, PENDING⟩` in the cast frame. -/
theorem cast_anchor_below_proposal (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hj : j + 1 ≤ r.2.events.length)
    (hy : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    (hF : 2 * ((r.2.sel (.c1 a.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats) {Q : Beacon (Fintype.card V)}
    (hQ : Q ∈ HonestBlocks r) (hQs : Q.slot = a.slot)
    (hIH : ∀ b k, k < j → EmittedAt r b k → b.slot = a.slot → b.target = ⟨Q.root, .pending⟩)
    (hFast : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot →
        NodesComparable r ⟨Q.root, .pending⟩ l.target)
    (hExpiry : ∀ l ∈ (Reads.atCut r v j).node.ac.locks,
      l.expiry ≤ l.slot + (Family.params (Reads.atCut r v j)).k)
    (hSlowProposalCarry : ∀ (l : Lock), l.fast = false → Q.slot ≤ l.expiry →
      Q.slot - (Family.params (Reads.atCut r v j)).k ≤ l.slot → l.slot + 2 ≤ Q.slot →
      ∀ i p x, RegularRead r v i p l.slot x → RunExtends r l.target x →
        RunExtends r l.target ⟨Q.root, .pending⟩)
    (hQroot : ∃ B ∈ q.frame.tree, B.root = Q.root)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq)) :
    Extends q.frame aq ⟨Q.root, .pending⟩ := by
  obtain ⟨A, hA, hlocks⟩ := walkInput_locks_below_of_carry hv hnc hq ha hy hF hQ hQs hIH hFast
    hExpiry hSlowProposalCarry (fun x hx hp => runExtends_in_cast hv hnc hq ha hj hy hp hx hQroot)
  exact walk_anchor_below hA hqd (proposal_above_castRoot hv hq ha hQroot) hlocks

end Consensus.EpbsGoldilocks

end
