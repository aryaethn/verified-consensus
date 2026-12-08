module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.FrameWindow

public section

/-! # The sequential pigeonhole and the frame data of a constant key

Two facts over observations `(y, i)` (a node and a cut) selected by an eligibility predicate
`mem y i`. Eligibility may change between cuts: in the static application it is honesty
(`y ∈ H`), in the growing one honesty at the time of the cut.

* `exists_const_window_seq_of_mem`: a bounded key with pairwise lag between eligible observations
  is constant over the eligible cuts of a window.
  The frame data of a constant milestone key are `Generic.frameData_of_frameKey_eq`. -/

namespace Consensus.Goldilocks.Healing

/-- **Sequential pigeonhole over eligible observations.** A key in `[base, base + m]` with lag `Δ`
and a window length `len v` per key value `v`. Attempt `j` starts at `lo + S j`, with
`S j = ∑_{i<j} (len (base + i) + Δ)`, and tests the window `[lo + S j + Δ, lo + S (j + 1)]` for
the value `base + j`. If the test fails, some eligible observation has a key above `base + j` in
that window, so after the lag every eligible observation does. Thus one of the `m + 1` attempts
succeeds: some value `v` holds at every eligible cut of a window of length `len v` that ends by
`lo + S (v - base + 1)`. No witness must remain eligible after supplying its lower bound. -/
theorem exists_const_window_seq_of_mem {α : Type*} (mem : α → Nat → Prop) (time : Nat → Time)
    (key : α → Nat → Nat) (base m : Nat) (len : Nat → Time) {lo Δ T : Time}
    (hlen : ∀ v, 0 ≤ len v) (hΔ : 0 ≤ Δ)
    (hrange : ∀ y i, mem y i → lo ≤ time i → time i < T →
      base ≤ key y i ∧ key y i ≤ base + m)
    (hlag : ∀ x z i k, mem x i → mem z k → lo ≤ time i → time i < T →
      time i + Δ ≤ time k → time k < T → key x i ≤ key z k)
    (hT : lo + ∑ j ∈ Finset.range (m + 1), (len (base + j) + Δ) < T) :
    ∃ v, base ≤ v ∧ v ≤ base + m ∧ ∃ a, lo + Δ ≤ a ∧
      a + len v ≤ lo + ∑ j ∈ Finset.range (v - base + 1), (len (base + j) + Δ) ∧
      ∀ y i, mem y i → a ≤ time i → time i ≤ a + len v → key y i = v := by
  exact Consensus.ProtocolBlocks.exists_const_window_seq_of_mem mem time key base m len hlen hΔ
    hrange hlag hT

end Consensus.Goldilocks.Healing

end
