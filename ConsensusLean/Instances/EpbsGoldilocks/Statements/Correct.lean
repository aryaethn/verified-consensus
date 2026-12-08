module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

/-! # ePBS Goldilocks is correct: the certified headline

The closed form of G4(a) (`EpbsGoldilocksCorrect`, Statements/Protocol), quantified over every
parameter set and every finite validator type, together with the always and any-network rows
(`EpbsSafetyUnrestricted`). It is the one ePBS statement the comparator certifies
(`Challenge.lean`); the other ePBS claims stay proved lemmas (`docs/decisions.md` §"Trusted
surface and Challenge scope"). This module holds only that closed statement, because every closed
`Prop` of a milestone statements module is a comparator root. -/

namespace Consensus.EpbsGoldilocks

/-- **ePBS Goldilocks is correct.** For every parameter set `ep` and every finite validator type
`V`, including the empty type: if the timeout is at least three times the number of FG slots, the
direct ePBS family run by the general execution model is an L0 `CorrectProtocol` at `epbsContract
ep` with no restriction of its valid runs; and, with no bound on the timeout, the laws, non-framing,
nesting and final monotonicity hold on every valid run, and accountable safety up to hash collisions
(`EpbsSafetyUnrestricted`). At least two FG slots is the standing bound of every `EpbsParams`
(`two_le_fgSlots`). The body is the two statements with their binders; no further hypothesis. -/
def EpbsGoldilocksCorrectAll : Prop :=
  ∀ (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V],
    EpbsGoldilocksCorrect (V := V) ep ∧ EpbsSafetyUnrestricted (V := V) ep

end Consensus.EpbsGoldilocks

end
