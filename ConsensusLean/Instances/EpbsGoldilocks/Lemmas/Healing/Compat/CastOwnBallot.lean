module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

/-! # The ballot of a HEAD cast

An optimistic read in the cast's event is in the cast's clock slot.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- An optimistic read in the HEAD cast's event has the cast's clock slot. -/
theorem optimistic_slot_le_cast (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r v j)
    (hk : q'.kind = .optimistic) :
    q'.slot ≤ (Family.params (Reads.atCut r v j)).slot q.time := by
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, he] using ht
  have ht' := (tally_frame_retained r.2 hv v j hj q' hq').1
  have hs := (AC.optTally_iff.mp (Family.optimistic_event hv v hq' hk)).1
  rw [hs, ht', hcut]

end Consensus.EpbsGoldilocks

end
