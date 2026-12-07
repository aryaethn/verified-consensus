module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeedRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.SupplierFrames
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Guarded relay from a historical honest acceptance to a later honest call

Source and recipient are read on separate local prefixes. The reset service transports
post-GST acceptances; the growing Catch contract transports acceptances before the GST.
-/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- An old honest acceptance reaches a bounded honest call above its finalization guard. -/
theorem reset_accept_frame_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {q j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hx : x ∈ H (tr.time q)) (ha : tr.projAC.AcceptAt x q B)
    (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    (hcall : tr.projAC.CallAt y j ell) (hjb : tr.time j ≤ b)
    (hg : AC.gbar g + 2 * sp.Δ ≤ tr.time j)
    (hjoin : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ tr.time j)
    (hq : tr.time q + sp.Δ ≤ tr.time j)
    (hF : Anc (tr.HonestBlocksAt H) ell.frame.F B) : B ∈ ell.frame.tree := by
  exact Compose.Growing.SleepyKernel.reset_accept_frame_at
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl)
    hp.run.time_nonneg hp.run.time_mono hp.run.antitone
    (KernelProof.reset_syncACAt hp le_rfl)
    (fun _ _ hy hb hk => hp.restart_le_before_at hy (Compose.projAC_restartAt.mp hk) hb)
    (fun _ _ _ hx ha hq _ _ _ hy hc hg hF =>
      Consensus.Goldilocks.Growing.LocalRun.acCatchAt hp.run.toLocalRun
        hp.catchUp hx ha hq hy hc hg hF)
    hx ha hy hcall hjb hg hjoin hq hF

/-- A historically held frame block reaches a bounded honest recipient above its guard. -/
theorem reset_frame_relay_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {q j : Nat} {ellx elly : ACLabel (goldilocksNode sp)}
    (hx : x ∈ H (tr.time q)) (hy : y ∈ H (tr.time j))
    (hcx : tr.projAC.CallAt x q ellx) (hcy : tr.projAC.CallAt y j elly)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ ellx.frame.tree)
    (hjb : tr.time j ≤ b) (hg : AC.gbar g + 2 * sp.Δ ≤ tr.time j)
    (hjoin : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ tr.time j)
    (hq : tr.time q + sp.Δ ≤ tr.time j)
    (hF : Anc (tr.HonestBlocksAt H) elly.frame.F B) : B ∈ elly.frame.tree := by
  exact Compose.Growing.SleepyKernel.reset_frame_relay_at
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl)
    hp.run.time_nonneg hp.run.time_mono hp.run.antitone
    (KernelProof.reset_syncACAt hp le_rfl)
    (fun _ _ hy hb hk => hp.restart_le_before_at hy (Compose.projAC_restartAt.mp hk) hb)
    (fun _ _ _ hx ha hq _ _ _ hy hc hg hF =>
      Consensus.Goldilocks.Growing.LocalRun.acCatchAt hp.run.toLocalRun
        hp.catchUp hx ha hq hy hc hg hF)
    hx hy hcx hcy hB hjb hg hjoin hq hF

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
