module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- The exact AC call emits the HEAD; seeing it received is not a cast witness. -/
def HonestHeadAt (r : (epbsSystem ep V).Run) (y : V) (i p : Nat)
    (v : HeadVote (Fintype.card V)) : Prop :=
  i < r.2.events.length ∧ r.2.point.HonestAt y (evtTime r i) ∧
    ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
      ∃ m ∈ ℓ.emits, m.msg = .head v

/-- An honest HEAD is backed by the emission in its indexed AC entry. -/
theorem honestHeadAt_iff {y : V} {i p : Nat} {v : HeadVote (Fintype.card V)} :
    HonestHeadAt r y i p v ↔
      i < r.2.events.length ∧ r.2.point.HonestAt y (evtTime r i) ∧
        ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
          ∃ m ∈ ℓ.emits, m.msg = .head v := by
  rfl

end Consensus.EpbsGoldilocks
