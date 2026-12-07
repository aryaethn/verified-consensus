module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.CompatibleSides
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.FrontierCompare

public section

/-! # Goldilocks under `Sleepy` with growing faults: origins of one label, and `P_{s+1}`

The growing-fault forms of the comparison part of `Compose/Sleepy/Compare`. Two origins of one
label `s` within `b` are compatible (`same_label_compatible_at`), each side read at its own cut:

* **result / result, result / optimistic** (relay only): a writer of a result honest at its
  update (`t_s + 6Δ`) counts more than half of its pool's voters, without equivocation, for its
  result; every vote the other writer released while honest (in `[t_s, t_s + 2Δ)`) reaches it,
  so the other side's validators are voters there and none counts for an incompatible result;
* **optimistic / optimistic**: the optimistic voters of each check number at least three quarters
  of the committee size (`3 · committeeSize ≤ 4 · |optimisticVoters|`) and are members of the
  slot-`s` committee `K s` (P), so the two sets share at least half of `K s`; fewer than half of
  `K s` are compromised by the later check `d` (`2 · |K s ∩ (H d)ᶜ| < |K s|`), so they share a
  validator honest at `d`, whose one slot-`s` vote is in both pools.

`origins_below_succ_at`: `P_s` and `V_s` up to `b` give `P_{s+1}` up to `b` over the healed
family, through the honest supporter of a member's origin (`honest_supporter_at`), for a label `s`
whose slot count and service are available. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **A result and an optimistic selection of one label are compatible** (relay only), the writer
honest at its update within `b`, the checker honest at its check. -/
theorem result_optimistic_compatible_at
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {s : Nat}
    (ha : a ≤ sp.ts s)
    {X x : Fin sp.n} {i i' : Nat} (hX : X ∈ H (tr.time i)) (hib : tr.time i ≤ b)
    (hx : x ∈ H (tr.time i')) {C C' : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV CV' : Set (Vote sp.n)} (hR : AC.ResultAt tr.projAC X i s C CV)
    (hO : AC.OptimisticLockAt tr.projAC x i' s C' CV') :
    Compatible (tr.HonestBlocksAt H) C C' := by
  exact SleepyKernel.result_optimistic_compatible_at
    (goldilocks_ac_projection_from hrun hnc) hKB.hP hKB.hsize
    ⟨hsync.message, hsync.acRelay⟩ ha hX hx hR hO hib

/-- **Two origins within `b` of one label `s ≥ σ₀` are compatible** (RR, RO, OO), each read at its
own cut; the shared validator of two optimistic selections is honest at the later check. -/
theorem same_label_compatible_at
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {C C' : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hs₀ : σ₀ ≤ s) (ha : a ≤ sp.ts s) (hC : OriginWithin tr H C s b)
    (hC' : OriginWithin tr H C' s b) :
    Compatible (tr.HonestBlocksAt H) C C' := by
  exact SleepyKernel.same_label_compatible_at hrun (goldilocks_ac_projection_from hrun hnc)
    hKB hsync hBK hs₀ ha hC hC'

/-- **Extending the healed frontier up to `b`**: `P_s` and `V_s` up to `b` give `P_{s+1}` up to
`b`, for a label `s` whose slot count and service are available (`σ₀ ≤ s`, `a ≤ t_s`). Each member
of label `s` is below an origin of its label (`HealedOrigin.below_origin`); a member of label
`s` and one of a label `j < s` are both below the head of that origin's honest supporter
(`honest_supporter_at`, then `V_s`); members of label `s` compare through their origins
(`same_label_compatible_at`). -/
theorem origins_below_succ_at
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {g : Time} {rL rO s : Nat} (hs : σ₀ ≤ s)
    (ha : a ≤ sp.ts s)
    (hP : HealedOriginsBelow tr H g rL rO s b) (hV : HealedVotesBelow tr H g rL rO s b) :
    HealedOriginsBelow tr H g rL rO (s + 1) b := by
  exact SleepyKernel.origins_below_succ_at hrun stock_tickCalendar
    (goldilocks_ac_projection_from hrun hnc) (honest_blocks_coherent hrun hnc)
    hKB hsync hBK hs ha hP hV

end Consensus.Goldilocks.Compose.Growing

end
