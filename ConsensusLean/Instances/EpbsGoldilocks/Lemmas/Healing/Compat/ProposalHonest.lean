module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Model.Laws

/-! # An honest proposal is an honest block

An honest proposal held by its proposer after the proposing event is in `HonestBlocks`
(D3's `honestBlocks_of_proposal_held`, Outcome/Ancestry.lean, in a leaf). The held premise is
lane A's composite of the proposer's own block call being accepted (`ownBlockAt_accepted`) and
logged at the proposal event (`ownBlockAt_of_proposal`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest proposal held after its event is an honest block.** -/
theorem proposal_mem_honestBlocks (hv : (epbsSystem ep V).Valid r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hheld : B ∈ (Reads.atCut r (r.2.key B.proposer) (i + 1)).node.fg.tree) :
    B ∈ HonestBlocks r := by
  have hi := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have ht : evtTime r i = slotStart r B.slot := by
    simp only [evtTime, Model.Run.cutTime, hB.1.1]
    rfl
  have hnonneg : 0 ≤ evtTime r i := ht.symm ▸ (hv.in_horizon _ (List.mem_of_getElem? hB.1.1)).1
  have htime : evtTime r i ≤ slotStart r B.slot + r.1.ΔAC :=
    ht.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le
  refine ⟨r.2.key B.proposer, i + 1, evtTime r i, hi, hnonneg, ?_,
    fun hf => hB.2 (r.2.faultyAt_mono htime hf), hheld⟩
  intro k hk
  exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    (k + 1) (i + 1) (by omega) hi

end Consensus.EpbsGoldilocks

end
