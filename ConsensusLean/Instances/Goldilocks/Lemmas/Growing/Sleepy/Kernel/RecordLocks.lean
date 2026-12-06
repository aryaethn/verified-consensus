module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo

public section

/-! # Joint provenance at a bounded held observation -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}

/-- Restriction at the held observation supplies both record and lock provenance
from the shared cut induction, without a cache budget. -/
theorem held_good_state
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (coherent : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    RecordLocks.Good
      (RecordLocks.RecOK (tr.upTo t) (H t) (tr.state y i).fg.tree i)
      (RecordLocks.LockOK (tr.upTo t) (H t) (tr.state y i).fg.tree i)
      (tr.state y i).ac := by
  have sub : (tr.upTo t).HonestBlocks (H t) ⊆ tr.HonestBlocksAt H :=
    RunTrace.honestBlocks_upTo_subset run.time_mono ht
  have h := RecordLocks.good_state (run.upTo ht) (coherent.mono sub)
    (bound := i)
    (fun z hz k hk => by
      rw [Trace.upTo_state tr z (fun q hq => hi q (hq.trans hk))]
      exact store.frameOK z k t ht htb (fun q hq => hi q (hq.trans hk)) hz)
    (fun z hz => by
      rw [Trace.upTo_state tr z (by omega)]
      exact (store.genesis z 0 t ht htb (by omega) hz).1)
    hy le_rfl
  rwa [Trace.upTo_state tr y hi] at h

/-- Every held lock names a block in its holder's tree. Honesty is charged at
the explicit held observation, not at a later call. -/
theorem held_lock_mem
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (coherent : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (l : AC.Lock) (hl : l ∈ (tr.state y i).ac.locks) :
    ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block := by
  have h := RecordLocks.good_iff.1 (held_good_state run coherent store ht htb hi hy)
  obtain ⟨L, hL, hr, _⟩ := RecordLocks.lockOK_iff.1 (h.2 l hl)
  exact ⟨L, hL, hr⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
