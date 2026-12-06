module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists

/-! # Slow lock supporters at honest cuts

Every slow lock of an honest cut has a target below an honest HEAD emitted at a strictly
earlier event. A slow lock written at slot `s'` is below each regular result of its window
`(s' - k, s']` (`slowLock_window_atCut`), and those results come from `k` consecutive slots.
A slot `j` is good when `ts j + 2Δ ≤ b₀` (pre-stop service delivers its honest ballots before
`ts j + 2Δ`) or `j ≥ j₁` (post-stop service does). At a good slot the ready holders are among
the regular tally's participants, so its strict-majority result has a supporter outside the
outage-charged seats (`outage_vote_signer_counts` at the tally), an honest early slot-`j`
HEAD above the result. Bad slot starts lie in `(b₀ - 2Δ, b₁ - Δ)`, so at most `k - 1` of the
window's slots are bad. Slot `j₁ - 1` is not good: its ballots are cast before `b₁`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **A slow lock of an honest cut is below an earlier honest HEAD.** -/
theorem restored_slow_lock_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁) :
    ∀ (y : V) (i : Nat), HonestCut r y i →
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, l.fast = false →
      ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < i ∧ EmittedAt r b m ∧
        RunExtends r l.target b.target := by
  sorry

end Consensus.EpbsGoldilocks.Correct

end
