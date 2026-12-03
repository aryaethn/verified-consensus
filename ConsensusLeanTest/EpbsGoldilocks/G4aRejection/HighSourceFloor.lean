module
public import ConsensusLean.Init
public import Mathlib.Tactic.Linarith
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # X4: the slot floor of sources of attestations above `resetHeight`

An honest attestation of height above `H = resetHeight g` is sourced by `toFG` from the signer's
own live fast lock. Its target block `W` has height above `H` (the source is an ancestor of the
live target, which is an ancestor of the written target, and FG height is monotone along
ancestry). A node honest at the signing is honest at `resetCut = ts σ` (`σ = slot(g) + 3`), and FG
stores only grow, so the writer did not hold `W` at any time `≤ resetCut`. Writing a lock needs
its target block in the writer's frame. The two arithmetic facts below then exclude every lock
slot below `σ`.

* `optimistic_written_early`: an optimistic lock of slot `l ≤ σ − 1` is written before
  `ts l + 2Δ < ts σ`.
* `regular_needs_honest`: a regular fast lock of batch `σ − 1` (written at `ts σ + 2Δ`) needs a
  strict majority of resolved support extending its target. With fewer than half the committee
  faulty by the horizon (Healthy, `c1(σ−1)` observed after `g`), some honest-at-horizon seat cast
  such a vote, holding `W`, at or before `ts(σ−1) + Δ < ts σ`. Regular locks of batches `≤ σ − 2`
  are written at `≤ ts(σ−1) + 2Δ < ts σ`.

So every such source lock has slot `≥ σ`, the floor of `PostResetFastOnCarrier`, and the joint
induction needs no `σ₀ < σ`. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.HighSourceFloor

/-- Slot starts at `4Δ`: the optimistic window of any slot `< σ` closes before `ts σ`. -/
theorem optimistic_written_early (Δ : Int) (hΔ : 0 < Δ) (l σ : Nat) (hl : l + 1 ≤ σ) :
    4 * Δ * l + 2 * Δ < 4 * Δ * σ := by
  have h1 : (l : Int) + 1 ≤ σ := by exact_mod_cast hl
  have h2 : 4 * Δ * ((l : Int) + 1) ≤ 4 * Δ * σ := mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

/-- Regular locks of batches `≤ σ − 2` are written at `ts(b+1) + 2Δ < ts σ`. -/
theorem regular_written_early (Δ : Int) (hΔ : 0 < Δ) (b σ : Nat) (hb : b + 2 ≤ σ) :
    4 * Δ * (b + 1 : Nat) + 2 * Δ < 4 * Δ * σ := by
  have h1 : ((b + 1 : Nat) : Int) + 1 ≤ σ := by push_cast; exact_mod_cast hb
  have h2 : 4 * Δ * (((b + 1 : Nat) : Int) + 1) ≤ 4 * Δ * σ :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

/-- A strict majority of participants extending `y`, with fewer faulty seats than honest
voters, includes an honest vote for `y`: `score ≤ honestY + faultyVoting`, `participants ≥
honest + faultyVoting`, `faultyVoting ≤ faulty < honest`. -/
theorem regular_needs_honest (score part honest honestY faultyV faulty : Nat)
    (hmaj : part < 2 * score) (hscore : score ≤ honestY + faultyV) (hpart : honest + faultyV ≤ part)
    (hfv : faultyV ≤ faulty) (hf : faulty < honest) : 0 < honestY := by
  omega

end Consensus.EpbsGoldilocks.Test.G4aRejection.HighSourceFloor

end
