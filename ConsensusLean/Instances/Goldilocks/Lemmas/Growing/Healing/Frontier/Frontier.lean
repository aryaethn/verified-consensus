module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Seed
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.VoteFrame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Induction
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.FrontierSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.FrontierBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The healed frontier after a hand-over

The sleepy label induction (`frontier_at`) run from the hand-over seed instead of genesis, over the
healed family at the floors `(r, r + k − 1)`, through any bound `b ≥ T`.

* `HandoverCore.frontier_upTo`: the seed's frontier through `σ + 1` up to `T` is the frontier
  through `σ + 1` up to every `b ≥ T`: every family member of label `≤ σ` is written by
  `t_σ + 6Δ ≤ T`, and every vote of a slot `≤ σ + 1` is cast before `t_{σ+2} = t_σ + 8Δ ≤ T`.
* `healed_frontier_at`: `frontier_at` from `s₀ = σ + 1` with the counts from `r`, the service
  from `ḡ` (`ḡ + 2Δ ≤ t_r ≤ t_{σ+1}`), the drain bound on the live locks
  (`handover_live_lock_label_at`) and the seeded frozen witness (`seeded_vote_frame_at`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}

variable {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}

/-! ### The seed through `b` -/

/-- **The seed's frontier holds through any bound `b ≥ T`**: every member of a label `≤ σ` is
written by `t_σ + 6Δ ≤ T`, and every honest vote of a slot `≤ σ + 1` is cast before
`t_{σ+2} = t_σ + 8Δ ≤ T`. -/
theorem HandoverCore.frontier_upTo (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time} :
    HealedOriginsBelow tr H g r (r + sp.k - 1) (σ + 1) b ∧
      HealedVotesBelow tr H g r (r + sp.k - 1) (σ + 1) b := by
  exact SleepyKernel.frontier_seed_at hrun (goldilocks_ac_projection_from hrun hnc)
    hseed.timing.1 hseed.frontier

/-! ### The healed frontier -/

/-- The committee counts from `σ₀` give the committee counts from every `σ₁ ≥ σ₀`. -/
private theorem CommitteeBoundsFrom.of_le {K : AC.CommitteeDict sp.n} {σ₀ σ₁ : Nat} {b : Time}
    (h : CommitteeBoundsFrom tr H K σ₀ b) (hσ : σ₀ ≤ σ₁) : CommitteeBoundsFrom tr H K σ₁ b :=
  ⟨fun s d hs => h.slotK s d (hσ.trans hs), fun s d hs => h.twoK s d (hσ.trans hs)⟩

/-- **The healed frontier from the floor through the horizon** (at the floors
`(r, r + k − 1)`): from the hand-over seed, with the reset service and the slot counts
from `r` through `b ≥ T`, every finite frontier of the healed family holds up to `b`. The label
induction (`frontier_at`) starts at `σ + 1`: the seed's frontier holds up to `b`
(`HandoverCore.frontier_upTo`); `r + k − 1 ≤ σ + 1`; the service is the sleepy service from `ḡ`
with the seed's catch-up (`sleepyServiceFrom_of_reset`, `ḡ + 2Δ ≤ t_r ≤ t_{σ+1}`); the live locks
at the votes after `σ` have labels `≥ r` (`handover_live_lock_label_at`); the frozen witness is
`seeded_vote_frame_at`. -/
theorem healed_frontier_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {T : Time} {r σ : Nat} (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK))
      {b : Time}
    (hTb : T ≤ b) (hsvc : Healing.Growing.ACResetService tr H g ΔF)
    (hB : SleepyBoundsFrom tr H r b) (hcv : ChainConvictedBelowUpTo tr H b)
    {K : AC.CommitteeDict sp.n} (hK : CommitteeFacts tr H K)
    (hKB : CommitteeBoundsFrom tr H K r b) :
    ∀ s, HealedOriginsBelow tr H g r (r + sp.k - 1) s b ∧
      HealedVotesBelow tr H g r (r + sp.k - 1) s b := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨-, hrσ, hgr⟩ := hseed.timing
  have hsync := sleepyServiceFrom_of_reset hrun hsvc hseed.catchRun (b := b) (by linarith)
  have htr := ts_le_ts (sp := sp) (show r ≤ σ + 1 by omega)
  refine frontier_at hrun hnc hK hsync (hKB.of_le (show r ≤ σ + 1 by omega)) le_rfl (by omega)
    (by linarith) (fun s hs y i ℓ e hy hc hes _ l hl _ =>
      handover_live_lock_label_at hseed hy hc (by omega) l hl)
    (fun s hs hP y i ℓ e hy hc hes hib B j hBm hj hw =>
      seeded_vote_frame_at hrun hnc hseed hTb hsvc hB hcv hs hP hy hc hes hib hBm hj hw hK hKB)
    (hseed.frontier_upTo hrun hnc)

end Consensus.Goldilocks.Compose.Growing

end
