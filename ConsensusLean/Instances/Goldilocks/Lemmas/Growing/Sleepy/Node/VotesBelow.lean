module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.TransferFirst
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.TransferLater
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VotesBelow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC

public section

/-! # Goldilocks under `Sleepy` with growing faults: extending the vote frontier

`votes_below_succ_at`: `P_{s+1}` and `V_s` up to `b` give `V_{s+1}` up to `b` over the healed
family, by strong induction on the cut of a slot-`(s+1)` vote of a node honest at it (the first
bad vote), with the first and later transfer steps. The step needs the slot count and the service
for slot `s`, an origin floor at most `s` (an origin of label `s` is then a member), the live locks
of slot at most `s` at the votes from the lock floor on (`hlive`), and the frozen witness at the
votes (`hframe`, S3 for a member of label at most `s` with an honest slot-`s` supporter). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **Extending the vote frontier under growing faults**: the first slot-`(s+1)` vote (of a node
honest at it) at a time `≤ b` that fails to extend a member of the healed family within `b` of
label `j ≤ s` does not exist. For `j < s` the later step applies to the member, with `V_s` for
every slot-`s` vote (cast before the vote's cut); for `j = s` the first step applies to the origin
above the member (a member, as `rO ≤ s`); both with the earlier slot-`(s+1)` votes from the
induction on the cut. -/
theorem votes_below_succ_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {g : Time} {rL rO s : Nat} (hs₀ : σ₀ ≤ s)
    (hrO : rO ≤ s)
    (hsa : a + κ ≤ sp.ts s)
    (hlive : ∀ y i ℓ e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e → e.msg.slot = s + 1 →
      tr.time i ≤ b → ∀ l ∈ AC.liveLocks sp e.readPoint.locks ℓ.frame (tr.time i), l.slot ≤ s →
        rL ≤ l.slot)
    (hframe : ∀ y i ℓ e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e → e.msg.slot = s + 1 →
      tr.time i ≤ b → ∀ B j, HealedOrigin tr H g rL rO B j b → j ≤ s →
      (∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) →
      B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
        Anc (tr.HonestBlocksAt H) B ℓ.frame.F)
    (hP : HealedOriginsBelow tr H g rL rO (s + 1) b) (hV : HealedVotesBelow tr H g rL rO s b) :
    HealedVotesBelow tr H g rL rO (s + 1) b :=
  SleepyKernel.votes_below_succ_at hrun stock_tickCalendar
    (goldilocks_ac_projection_from hrun hnc) (honestBlocksAt_coherent hrun hnc)
    (SleepyKernel.stock_geometry hrun hnc b) hKB hsync hBK hs₀ hrO hsa hlive hframe hP hV

end Consensus.Goldilocks.Compose.Growing

end
