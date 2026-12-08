module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry

/-! # The read facts of Sleepy inclusion

`SleepyReadInputs` from the cast carry's `headExtends` and the two held-proposal facts: the
next-slot carry and the deadline replay inputs (`DeadlineCastInputsSubset`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The read facts of inclusion**, given the next-slot carry and the deadline replay inputs of
a held proposal; every later-slot honest HEAD extends a confirmation by the cast carry
(`headExtends`). -/
theorem sleepyReadInputs_of_sleepy
    (nextSlotCarry : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      (∀ a j, EmittedAt r a j → a.slot = B.slot → RunExtends r ⟨B.root, .pending⟩ a.target) →
      (∃ a j, EmittedAt r a j ∧ a.slot = B.slot) →
      ∀ b k, EmittedAt r b k → b.slot = B.slot + 1 →
        RunExtends r ⟨B.root, .pending⟩ b.target)
    (deadlineCast : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      DeadlineCastInputsSubset r i B) :
    SleepyReadInputs ep V :=
  SleepyReadInputs.of_record headExtends nextSlotCarry deadlineCast

end Consensus.EpbsGoldilocks

end
