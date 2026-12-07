module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock

public section

/-! # Held locks linked to their native AC writes -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

theorem lock_write_at {sp : ACParams}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    ∀ l ∈ (tr.state y i).ac.locks, ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block ∧
      ∃ B, LockWithin tr H B l.slot t ∧ Anc (tr.HonestBlocksAt H) L B := by
  have hr := (acRun.upTo ht0).localRun
  have hsA : (tr.projAC.upTo t).state y i = (tr.state y i).ac := by
    rw [← RunTrace.upTo_projAC, projAC_stateWith (run.upTo ht0).toLocalRun hy i,
      Trace.upTo_state tr y hi]
  intro l hl
  obtain ⟨L, hL, hLr⟩ := held_lock_mem run coherent store ht0 htb hi hy l hl
  have hLU : L ∈ tr.HonestBlocksAt H := ⟨y, i, t, ht0, hi, hy, hL⟩
  have hl' : l ∈ ((tr.projAC.upTo t).state y i).locks := by rw [hsA]; exact hl
  have hw : ∃ j < i, ∃ B, ((∃ CV, AC.FastLockAt (tr.projAC.upTo t) y j l.slot B CV) ∨
      AC.SlowLockAt (tr.projAC.upTo t) y j l.slot B) ∧
      ∃ L' ∈ tr.HonestBlocksAt H, L'.root = l.block ∧ Anc (tr.HonestBlocksAt H) L' B := by
    cases hf : l.fast
    · obtain ⟨j, hj, B, h, hB⟩ := AC.slow_lock_provenance hr acRun.vstart hy i l hl' hf
      exact ⟨j, hj, B, Or.inr h, hB⟩
    · obtain ⟨j, hj, B, CV, h, hB⟩ := AC.fast_lock_provenance hr acRun.vstart hy i l hl' hf
      exact ⟨j, hj, B, Or.inl ⟨CV, h⟩, hB⟩
  obtain ⟨j, _, B, h, L', hL', hL'r, hL'B⟩ := hw
  obtain rfl : L' = L := coherent.1 hL' hLU (hL'r.trans hLr.symm)
  have hjt : tr.time j ≤ t ∧ ((∃ CV, AC.FastLockAt tr.projAC y j l.slot B CV) ∨
      AC.SlowLockAt tr.projAC y j l.slot B) := by
    rcases h with ⟨CV, h⟩ | h
    · obtain ⟨hjt, h⟩ := (AC.upTo_fastLockAt run.time_mono).mp h
      exact ⟨hjt, Or.inl ⟨CV, h⟩⟩
    · obtain ⟨hjt, h⟩ := slowLockAt_of_upTo run.time_mono h
      exact ⟨hjt, Or.inr h⟩
  exact ⟨L', hL, hLr, B, lockWithin_iff.2 ⟨y, j, run.antitone hjt.1 hy, hjt.1, hjt.2⟩,
    hL'B⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
