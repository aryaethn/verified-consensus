module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf

/-! # `NextSlotFastCarry` without the supported-target disjunction

`nextSlotFastCarry_of_frameDomain` (`Compat/ProposerCover`) asks, besides each previous-slot lock's
target line (`hlock`), that every supported target of every slot-`s` tally be above or below the
proposer's finalized block (`hF`). That premise quantifies over faulty support and is not needed:
the lock writer's optimistic supporters refine the lock's target, so when the target's honest
blocks are above the finalized block theirs are too (`prevSlotLock_comparable`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **`NextSlotFastCarry` from the proposer-walk cover, the domain asked only at a target held
above the proposer's finalized block, without `hF`**: `nextSlotFastCarry_of_frameDomain` with
`prevSlotLock_comparable` in place of `proposal_extends_prevSlot_lock`. -/
theorem nextSlotFastCarry_of_frameDomain_noF (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (slotStart r C.slot + r.1.ΔAC))
    (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {gH : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) gH r)
    (hgH : gH ≤ 4 * r.1.ΔAC * s)
    (hlock : ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
      r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r C.slot →
      l ∈ (Reads.atCut r w n).node.ac.locks → l.slot + 1 = C.slot →
      let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      let sp := Family.params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      ((∀ D ∈ HonestBlocks r, D.root = l.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) ∧
      ((∃ R ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, R.root = l.target.root ∧
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
            (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R) →
        ∀ x, Extends Φ x l.target → AC.domain sp A Φ Φ.tree x)) :
    NextSlotFastCarry r C := by
  refine nextSlotFastCarry_iff.mpr fun w n hn hwn hnt l hl hlf hls => ?_
  have hpos : 0 < C.slot := by omega
  obtain ⟨hFl, hD⟩ := hlock w n l hn hwn hnt hl hls
  have : Nonempty V := ⟨r.2.key C.proposer⟩
  have ht : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1]
    rfl
  have hyi : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i) := fun hf =>
    hy (r.2.faultyAt_mono (ht ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have hCH := honestProposal_mem_honestBlocks hv hnc ⟨hC, hy⟩ hpos
  exact prevSlotLock_comparable hv hnc hnet hC hs hyi (proposal_isCall hC hpos) hz hrs hg
    hE hHalf hCH hn hwn hnt hl hlf (committeeHonestHalf_of_healthy_gst hv hH hgH) le_rfl
    (by omega) hFl hD

end Consensus.EpbsGoldilocks

end
