module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Step
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedBridge
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInduction

public section

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- Receiver service closes the selected outage invariant, including late votes
and unpolluted results, without additional primitive premises. -/
theorem outage_lock_inv_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC) :
    ∀ i, OutageLockInvWith D i := by
  apply outage_lock_inv_at_with D
  · intro i hinv y e hv hs
    exact outage_s5_step_at_with D hS i hinv hv hs
  · intro i hinv y k hk hy m C CV hR hm
    exact hinv.result_compatible_at_with D hk.le hy hR hm

/-- The selected reader bridge with the cut invariant and restored votes
discharged by the outage induction. -/
theorem outage_reader_bridge_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : Anc (tr.HonestBlocksAt H) B D.P)
    {y : Fin sp.n} {j : Nat} {t : Time} (hy : y ∈ H t) (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    (G : OutageReaderGate tr H D.b₁ y j t)
    (hBK : ∀ d ≤ t, CommitteeBoundsFrom tr H D.K 0 d) :
    Anc (tr.HonestBlocksAt H) B (Regimes.readAfter tr y j t) :=
  outage_reader_bridge_at_with D hS (outage_lock_inv_with D hS)
    (restored_votes_extend_at_with D hS (outage_lock_inv_with D hS)) hB hy ht0 hth G hBK

/-- Bounded strict reads preserve the protected prefix from service alone;
the invariant and restored-vote conclusions are no longer caller obligations. -/
theorem outage_lock_protected_from_service_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : Anc (tr.HonestBlocksAt H) B D.P)
    {b c t : Time} (hc : Regimes.catchUp sp ≤ c) (hrec : D.b₁ + 9 * sp.Δ ≤ t)
    {y : Fin sp.n} {j : Nat} (hR : Generic.ReadyReadPoint tr H b c y j t)
    (hstrict : t < tr.time j) (hth : t ≤ horizon)
    (hBK : ∀ d ≤ t, CommitteeBoundsFrom tr H D.K 0 d) :
    Anc (tr.HonestBlocksAt H) B (Regimes.readAfter tr y j t) :=
  outage_lock_protected_with D hS (outage_lock_inv_with D hS)
    (restored_votes_extend_at_with D hS (outage_lock_inv_with D hS))
    hB hc hrec hR hstrict hth hBK

end Consensus.Goldilocks.Compose.Growing

end
