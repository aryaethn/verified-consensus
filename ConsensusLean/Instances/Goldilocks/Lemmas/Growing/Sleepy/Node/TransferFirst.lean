module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.TransferLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.VoteFrame
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Optimistic
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.TransferFirst
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the first transfer step

`first_transfer_step_at`: at a slot-`(s+1)` vote of a node honest at its cut `i ≤ b`, an origin
within `b` of label `s`, compatible with every member of the healed family of label at most `s`,
that the earlier slot-`(s+1)` votes of nodes honest at them extend, is extended by the vote. The
frozen witness at the vote (S3) is a premise, supplied from the origin's honest supporter
(`vote_frame_at` from genesis); the live locks compare through their writes
(`vote_locks_compatible_at`); a result or an optimistic selection transfers, counted at the
voter's cut. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **First transfer under growing faults**: an origin `C` within `b` of label `s ≥ σ₀` (its
slot count and service available) has a supporter (`honest_supporter_at`), so it is in the vote's
viable voter tree or below `fc_root` (`hframe`); below `fc_root` the vote extends `C`, otherwise a
result transfers (the writer honest at its update, the voter at its vote) and an optimistic
selection transfers with the committee counts `2 |K σ ∩ (H t_i)ᶜ| < committeeSize` at `σ = s, s + 1`
counted at the voter's cut. -/
theorem first_transfer_step_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {g : Time} {rL rO s : Nat} (hs₀ : σ₀ ≤ s)
    (hsa : a + κ ≤ sp.ts s) {y : Fin sp.n}
    {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b)
    (hlive : ∀ l ∈ AC.liveLocks sp e.readPoint.locks ℓ.frame (tr.time i), l.slot ≤ s →
      rL ≤ l.slot)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hC : OriginWithin tr H C s b)
    (hCc : ∀ C' j, HealedOrigin tr H g rL rO C' j b → j ≤ s →
      Compatible (tr.HonestBlocksAt H) C C')
    (hframe : (∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg C) →
      C ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
        Anc (tr.HonestBlocksAt H) C ℓ.frame.F)
    (hE : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) C) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg C :=
  SleepyKernel.first_transfer_step_at hrun stock_tickCalendar
    (goldilocks_ac_projection_from hrun hnc) (honestBlocksAt_coherent hrun hnc)
    (SleepyKernel.stock_geometry hrun hnc b) hKB hsync hBK hs₀ hsa hy hc hs hib
    hlive hC hCc hframe hE

end Consensus.Goldilocks.Compose.Growing

end
