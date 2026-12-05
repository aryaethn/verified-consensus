module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget

/-! # The window seed: one unanimous honest proposal near the window start

`EarlySeed r s₀`, the named seed input of the window suppliers: some honest proposal of the window's
first `k` slots has all of its own slot's honest HEADs targeting it. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input `EarlySeed`: one unanimous honest proposal near the window start.** Some honest
proposal `B` of the window's first `k` slots (`s₀ ≤ B.slot ≤ s₀ + k`) has all of its own slot's
honest HEADs targeting it. Open (adversarial checks §29): nothing in the window premises forces the
first warm proposals onto one line. -/
def EarlySeed (r : (epbsSystem ep V).Run) (s₀ : Nat) : Prop :=
  ∃ i B, HonestProposal r i B ∧ HeadsTargetProposal r B ∧ s₀ ≤ B.slot ∧ B.slot ≤ s₀ + ep.k

theorem earlySeed_iff {s₀ : Nat} : EarlySeed r s₀ ↔
    ∃ i B, HonestProposal r i B ∧ HeadsTargetProposal r B ∧ s₀ ≤ B.slot ∧
      B.slot ≤ s₀ + ep.k := Iff.rfl

end Consensus.EpbsGoldilocks

end
