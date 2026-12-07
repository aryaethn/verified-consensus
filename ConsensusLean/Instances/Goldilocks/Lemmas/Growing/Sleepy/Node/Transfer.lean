module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC

public section

/-! # Goldilocks under `Sleepy` with growing faults: the transfer of votes

* `vote_extends_of_batch_at`: at a slot-`(s+1)` vote of a node honest at its cut `i`, the slot-`s`
  voters still honest at `tr.time i` are a counted batch, so the vote extends `B` (the static
  `vote_extends_of_counted_batch` on the prefix through `tr.time i`).
The prefix of the growing run is a static AC run (`acRun_upTo`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- A slot-`s` vote of a node honest at it precedes every cut at a time `≥ t_{s+1}`. -/
theorem vote_cut_lt {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {x : Fin sp.n} {j : Nat} {e' : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x j e')
    {s : Nat} (hes : e'.msg.slot = s) {i : Nat} (hi : sp.ts ((s + 1 : Nat) : Int) ≤ tr.time i) :
    tr.time j < sp.ts ((s + 1 : Nat) : Int) ∧ j < i := by
  exact SleepyKernel.vote_cut_lt (goldilocks_ac_projection_from hrun hnc) hv hes hi

/-- Lift the static counted batch through the receiving cut. The batch is still honest there;
the cover includes the still-honest slot voters and the compromised committee members. -/
theorem vote_extends_of_counted_batch_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {K : AC.CommitteeDict sp.n} (hTK : AC.CommitteeTAt K tr.projAC H)
    {s : Nat} {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hviab : AC.ViableAtVote ℓ e (s + 1) B)
    {SX W : Set (Fin sp.n)} (hSXH : SX ⊆ H (tr.time i))
    (hSXv : ∀ x ∈ SX, ∃ j e', HVoteAt tr H x j e' ∧ e'.msg.slot = s)
    (hall : ∀ x ∈ SX, ∀ j e', HVoteAt tr H x j e' → e'.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hW : ∀ x j e', HVoteAt tr H x j e' → x ∈ H (tr.time i) → e'.msg.slot = s → x ∈ W)
    (hWc : K.committee s ∩ (H (tr.time i))ᶜ ⊆ W) (hcount : W.ncard < 2 * SX.ncard)
    (hcarry : AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s
      {v | ∃ x ∈ SX, ∃ j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = s})
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  exact SleepyKernel.vote_extends_of_counted_batch_at
    (goldilocks_ac_projection_from hrun hnc) hTK hy hc hs hviab
    hSXH hSXv hall hW hWc hcount hcarry hlocks

/-- **The later batch** under growing faults: at a slot-`(s+1)` vote of a node honest at its cut
`i ≤ b`, for a slot `s ≥ σ₀` (its slot count available), if every earlier slot-`s` vote by a node
honest at it extends `B` and is carried, and every live lock is compatible with `B`, the vote
extends `B`. The batch is the slot-`s` voters still honest at `d = tr.time i`, which outnumber the
compromised members of the slot-`s` committee (`faults_lt_voters`, `d ≤ t_s + 5Δ`); a merged voter
not honest at `d` is such a member (T); the static counted batch applies on the prefix through
`d`. -/
theorem vote_extends_of_batch_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {b : Time} {σ₀ : Nat} (hBK : CommitteeBoundsFrom tr H K σ₀ b) {s : Nat}
    (hs₀ : σ₀ ≤ s) {y : Fin sp.n}
    {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hviab : AC.ViableAtVote ℓ e (s + 1) B)
    (hall : ∀ x j e', j < i → HVoteAt tr H x j e' → e'.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hcarry : AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s
      {v | ∃ x j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = s})
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  exact SleepyKernel.vote_extends_of_batch_at hrun stock_tickCalendar
    (goldilocks_ac_projection_from hrun hnc) hKB hBK hs₀ hy hc hs hib hviab hall hcarry hlocks

end Consensus.Goldilocks.Compose.Growing

end
