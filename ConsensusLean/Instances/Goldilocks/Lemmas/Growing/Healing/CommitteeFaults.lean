module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.GoldilocksBridge
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CommitteeFaults

public section

/-! # CS2 at a slot committee from the committee fault bound

`CommitteeFaultsUpTo.committee_cs2_at`: with `βK ≤ 1/2`, the committee fault bound leaves fewer
than half of a slot-`s` committee of `committeeSize` members faulty at every `d ∈ [0, b]`, for a
slot starting from `ḡ` by `b`. It reads only the fault bound, the fraction, the committee size at
`s` and its positivity; the finite reset record (`ResetPremisesUpTo.committee_cs2_at`) and the
reset-free committee half bound (`committeeHalf_of_committeeFaults`) both take it.
-/

namespace Consensus.Goldilocks.Generic

open AC (ACParams gbar)

variable {sp : ACParams}

/-- **CS2 at a slot committee** from the committee fault bound: fewer than half of the slot-`s`
committee is faulty at any `d ∈ [0, b]`, for a slot starting from `ḡ` by `b`. -/
theorem CommitteeFaultsUpTo.committee_cs2_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    {H : Time → Set (Fin sp.n)} {g b : Time}
    (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b) (hβ : βK ≤ 1 / 2)
    (hpos : 0 < sp.committeeSize) {s : Nat}
    (hsize : ((dictOfTime sp cm).committee s).ncard = sp.committeeSize)
    (hgs : gbar g ≤ sp.ts s) (hsb : sp.ts s ≤ b) {d : Time} (hd0 : 0 ≤ d) (hdb : d ≤ b) :
    2 * ((dictOfTime sp cm).committee s ∩ (H d)ᶜ).ncard < sp.committeeSize := by
  exact Consensus.ProtocolBlocks.committee_cs2_at hcf hβ hpos hsize hgs hsb hd0 hdb

end Consensus.Goldilocks.Generic

end
