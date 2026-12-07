module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.ServedRead
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.SeedCandidacy

import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Order
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Head

public section

/-! # Goldilocks under `Sleepy` with growing faults: confirmed reads and the effective record

The read facts for a reader honest at the read time `t`: the state of `y` before cut `i`, every
earlier cut at a time `≤ t ≤ b`, `y ∈ H t`.

* `confirmed_read_on_chain_at`: a confirmed read is held while honest and is on the chain of the
  origins within `b` (an ancestor of the effective record, which is the record's block or `Σ.F`);
* `SleepyInvariantUpTo.read_compatible_at`: two such reads are compatible;
* `SleepyInvariantUpTo.effective_record_mono_at`: the effective record only extends;
* `ready_read_record_at`: the ready read is the effective record. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- The tree of such a reader is held while honest. -/
theorem tree_subset_at {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
  fun _ hX => ⟨y, i, t, ht0, hi, hy, hX⟩

/-- **A confirmed read is on the origin chain**: the confirmed output of a reader honest at `t`
(every earlier cut at or before `t ≤ b`), at any time `u`, is held while honest and on the chain of
the origins within `b`. -/
theorem confirmed_read_on_chain_at {b : Time} (hinv : SleepyInvariantUpTo tr H b)
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr) {y : Fin sp.n}
    {i : Nat} {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b)
    (hy : y ∈ H t) (u : Time) :
    (goldilocksNode sp).confirmed (tr.state y i).ac (Node.frame (tr.state y i)) u ∈
        tr.HonestBlocksAt H ∧
      OnOriginChainWithin tr H
        ((goldilocksNode sp).confirmed (tr.state y i).ac (Node.frame (tr.state y i)) u) b := by
  exact SleepyKernel.confirmed_read_on_chain_at (honestBlocksAt_coherent hrun hnc)
    (SleepyKernel.stock_geometry hrun hnc b) hinv ht0 hi htb hy u

/-- **Confirmed reads are compatible**: the confirmed outputs of two readers, each honest at its
read time within `b` (every earlier cut at or before it), at any times, are compatible inside the
blocks held while honest. -/
theorem SleepyInvariantUpTo.read_compatible_at {b : Time} (hinv : SleepyInvariantUpTo tr H b)
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {y y' : Fin sp.n}
    {i i' : Nat} {t t' : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b)
    (hy : y ∈ H t) (ht0' : 0 ≤ t') (hi' : ∀ k < i', tr.time k ≤ t') (htb' : t' ≤ b)
    (hy' : y' ∈ H t') (u u' : Time) :
    Compatible (tr.HonestBlocksAt H)
      ((goldilocksNode sp).confirmed (tr.state y i).ac (Node.frame (tr.state y i)) u)
      ((goldilocksNode sp).confirmed (tr.state y' i').ac (Node.frame (tr.state y' i')) u') := by
  exact SleepyKernel.read_compatible_at (honestBlocksAt_coherent hrun hnc)
    (SleepyKernel.stock_geometry hrun hnc b) hinv ht0 hi htb hy ht0' hi' htb' hy' u u'

/-- **The effective record only extends**: for a reader honest at `t' ≤ b` with every cut before
`j` at or before `t'`, the effective record (the record's block if the frame holds it, else `Σ.F`)
before `j` extends the one before `i ≤ j`, inside the blocks held while honest. -/
theorem SleepyInvariantUpTo.effective_record_mono_at {b : Time} (hinv : SleepyInvariantUpTo tr H b)
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr) {y : Fin sp.n}
    {i j : Nat} {t' : Time} (hij : i ≤ j) (ht0 : 0 ≤ t') (hj : ∀ k < j, tr.time k ≤ t')
    (ht'b : t' ≤ b) (hy : y ∈ H t') :
    Anc (tr.HonestBlocksAt H)
      ((AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (Node.frame (tr.state y i)).F)
      ((AC.lookup (Node.frame (tr.state y j)) (tr.state y j).ac.latestConfirmed).getD
        (Node.frame (tr.state y j)).F) := by
  exact SleepyKernel.effective_record_mono_at hrun (goldilocks_ac_projection_from hrun hnc)
    (honestBlocksAt_coherent hrun hnc) (SleepyKernel.stock_geometry hrun hnc b)
    hinv hij ht0 hj ht'b hy

/-- A node ready at `t ≥ 0` (catch-up `18Δ`, honest at `t`) is awake and joined at `t` (the static
`ready_implies_joined` on the prefix through `t`). -/
theorem ready_awake_joined_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n}
    {t : Time} (ht0 : 0 ≤ t) (hready : Regimes.Growing.ReadyAt tr H (Regimes.catchUp sp) y t) :
    tr.awake y t ∧ tr.JoinedAt y t := by
  exact Obligations.Growing.ready_implies_joined_at hrun.toLocalRun hready.1 ht0
    (by simp only [Regimes.catchUp]; linarith [sp.toParams.hΔ]) hready.2

/-- **The ready read is the effective record.** At a read point `(j, t)` with `0 ≤ t ≤ b` of a
node ready at `t` (honest at `t`): when the frame holds the block `R` named by the record,
`readAfter y j t = R`; otherwise it is `Σ.F`. The latest-view count is charged at `t`. -/
theorem ready_read_record_at {ΔF b : Time} {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hinv : SleepyInvariantUpTo tr H b)
    (hsync : SleepyServiceBefore tr H ΔF b) {K : AC.CommitteeDict sp.n}
    (hKB : CommitteeFacts tr H K) (hBK : CommitteeBoundsFrom tr H K 0 b) {y : Fin sp.n}
    {j : Nat} {t : Time} (hrp : Regimes.ReadPoint tr j t) (ht0 : 0 ≤ t)
    (hready : Regimes.Growing.ReadyAt tr H (Regimes.catchUp sp) y t) (htb : t ≤ b) :
    (∃ R ∈ (Node.frame (tr.state y j)).tree,
        R.root = (tr.state y j).ac.latestConfirmed ∧ Regimes.readAfter tr y j t = R) ∨
      ((¬ ∃ R ∈ (Node.frame (tr.state y j)).tree,
          R.root = (tr.state y j).ac.latestConfirmed) ∧
        Regimes.readAfter tr y j t = (tr.state y j).fg.F) := by
  have hy : y ∈ H t := hready.1
  have hΦ : FrameOK (Node.frame (tr.state y j)) :=
    Store.frame_realization _ _ _ _ (Healing.Growing.fg_reachable_at hrun ht0 hrp.1 hy)
  by_cases hin : ∃ R ∈ (Node.frame (tr.state y j)).tree,
      R.root = (tr.state y j).ac.latestConfirmed
  · obtain ⟨R, hR, hRr⟩ := hin
    obtain ⟨hc, hs⟩ := read_head_support_at hinv hrun hnc hsync hy ht0 htb
      hKB hBK hrp.1 hrp.2
      (ready_awake_joined_at hrun ht0 hready)
      ⟨hR, hRr⟩
    exact Or.inl ⟨R, hR, hRr, AC.acConfirmed_eq hΦ hR hRr (AC.anc_acHead hΦ hR hc hs)⟩
  · exact Or.inr ⟨hin, AC.acConfirmed_eq_F hΦ fun ⟨R, hR, hr⟩ => hin ⟨R, hR, hr⟩⟩

end Consensus.Goldilocks.Compose.Growing

end
