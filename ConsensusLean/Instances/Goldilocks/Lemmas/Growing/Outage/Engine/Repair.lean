module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Query
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Reader
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Induction
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Step
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageGateSlot
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage under growing faults: the repair of a ready reader's read

`Compose.Growing.outage_lock_protected`: on a node trace, from the lock module's premise package
`D` and post-stop service, a block below the protected block `P` is below the read of every
reader ready at a strict read point from `b₁ + 9Δ`. The lock invariant comes from the restored-vote
step (`outage_lock_inv_at`, `outage_s5_step_at`, the receiver service from post-stop service), the
reader's latest gate from E0–E4 (`outage_reader_gate_at`), and the read from the reader bridge
(`outage_reader_bridge_at`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **Protection on a node trace**: from the premise package `D` and post-stop service, every
block below `P` is below the read of a reader ready at a strict read point from `b₁ + 9Δ`, with
the population count at the read time and the committee counts up to it. -/
theorem outage_lock_protected (D : OutageLockPremises tr H proposer dg ini)
    (hpost : Consensus.Goldilocks.Generic.PostStopService tr H D.b₁)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : Anc (tr.HonestBlocksAt H) B D.P)
    {b c t : Time} (hc : Regimes.catchUp sp ≤ c) (hrec : D.b₁ + 9 * sp.Δ ≤ t)
    {y : Fin sp.n} {j : Nat} (hR : Consensus.Goldilocks.Generic.ReadyReadPoint tr H b c y j t)
    (hstrict : t < tr.time j) (hBt : SleepyBoundsFrom tr H 0 t)
    (hBK : ∀ d ≤ t, CommitteeBoundsFrom tr H D.K 0 d) :
    Anc (tr.HonestBlocksAt H) B (Regimes.readAfter tr y j t) := by
  have hb₁ : 0 ≤ D.b₁ := by
    have := ts_natCast_nonneg (sp := sp) D.j₀
    have := sp.toParams.hΔ
    linarith [D.hj₀.1, D.hb₀]
  obtain ⟨G⟩ := outage_reader_gate_at D.hrun hb₁ hc hrec hR hstrict
  have hinv := outage_lock_inv_at D (outage_s5_step_at D fun y =>
    Simulation.receiverServiceAfterAt_of_postStop D.hrun hpost y)
  exact outage_reader_bridge_at D hpost hinv hB hR.1.1 hR.1.2.2.1 G hBt hBK

end Consensus.Goldilocks.Compose.Growing

end
