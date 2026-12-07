module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.TransferLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.VoteFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.TransferLater
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the later transfer step

`later_transfer_step_at`: at a slot-`(s+1)` vote of a node honest at its cut `i ≤ b`, a block `B`
held while honest, compatible with every member of the healed family within `b` of label at most
`s`, that every slot-`s` vote of a node honest at it extends and that the earlier slot-`(s+1)`
votes of nodes honest at them extend, is extended by the vote (the frozen witness `hframe` from a
slot-`s` voter still honest at `t_s + Δ`, `vote_locks_compatible_at`, and the batch counted at
the voter's cut, `vote_extends_of_batch_at`).

`honest_batch_carry_at` carries every slot-`s` vote of a node honest at it to the vote, each voter
its own writer, honest at its vote and at its acceptance of the head. The per-writer carry
is the node transport's `carryAt_of_writer_at`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **Later batch under growing faults**: a slot-`s` voter honest at `t_s + Δ` (the slot count
there, `s ≥ σ₀`) gives the frame witness (`hframe`); below `fc_root` the vote extends `B`,
otherwise the batch of every slot-`s` vote, carried and counted at the voter's cut, with the live
locks compatible with `B` (`vote_locks_compatible_at`). -/
theorem later_transfer_step_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {g : Time} {rL rO s : Nat} (hs₀ : σ₀ ≤ s)
    (hsa : a + κ ≤ sp.ts s) {y : Fin sp.n}
    {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b)
    (hlive : ∀ l ∈ AC.liveLocks sp e.readPoint.locks ℓ.frame (tr.time i), l.slot ≤ s →
      rL ≤ l.slot)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBc : ∀ C j, HealedOrigin tr H g rL rO C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C)
    (hframe : (∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) →
      B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
        Anc (tr.HonestBlocksAt H) B ℓ.frame.F)
    (hall : ∀ x k e', HVoteAt tr H x k e' → e'.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hE : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B :=
  SleepyKernel.later_transfer_step_at hrun stock_tickCalendar
    (goldilocks_ac_projection_from hrun hnc) (honestBlocksAt_coherent hrun hnc)
    (SleepyKernel.stock_geometry hrun hnc b) hKB hsync hBK hs₀ hsa hy hc hs hib
    hlive hBc hframe hall hE

end Consensus.Goldilocks.Compose.Growing

end
