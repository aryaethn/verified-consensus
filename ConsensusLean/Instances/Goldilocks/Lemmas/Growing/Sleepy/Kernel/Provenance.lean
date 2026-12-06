module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Facts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.SourceProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo

public section

/-! # Provenance at bounded honest observations

Restriction retains the selected law and original origin supplier. Cache
honesty is charged at the same bounded horizon as the prefix.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- The shared cut induction at an explicit bounded observation, for all
holders and signers honest at that observation. -/
theorem held_provenance_prefix (facts : Facts law labels b proposer dg H tr ini)
    {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) :
    (∀ y ∈ H t,
      SourceProvenance.Before (tr := tr.upTo t) (H := H t) i (tr.state y i).fg.F ∧
      SourceProvenance.Before (tr := tr.upTo t) (H := H t) i (tr.state y i).fg.J) ∧
    (∀ y ∈ H t, ∀ ℓ C, AC.ToFGAt (tr.upTo t).projAC y i ℓ C →
      SourceProvenance.Before (tr := tr.upTo t) (H := H t) i C) ∧
    (∀ x ∈ H t, ∀ a, (tr.upTo t).SignAt x i a →
      ∃ E ∈ (tr.upTo t).HonestBlocks (H t), E.root = a.T ∧
        SourceProvenance.Before (tr := tr.upTo t) (H := H t) i E) := by
  have state (y : Fin sp.n) {k : Nat} (hk : k ≤ i) :
      (tr.upTo t).state y k = tr.state y k :=
    Trace.upTo_state tr y (fun q hq => hi q (hq.trans_le hk))
  have times (k : Nat) (hk : k ≤ i) : ∀ q < k, tr.time q ≤ t :=
    fun q hq => hi q (hq.trans_le hk)
  have h := SourceProvenance.provenance_at (facts.run.upTo ht)
    (facts.coherent.mono (RunTrace.honestBlocks_upTo_subset facts.run.time_mono ht))
    (facts.sources t ht) (bound := i)
    (fun y hy k hk => by
      rw [state y hk]
      exact facts.store.frameOK y k t ht htb (times k hk) hy)
    (fun y hy => by
      rw [state y (Nat.zero_le i)]
      exact (facts.store.genesis y 0 t ht htb (times 0 (Nat.zero_le i)) hy).1)
    (fun y hy k hk => by
      rw [state y hk]
      have h := facts.store.cache y k t ht htb (times k hk) hy
      exact ⟨h.1, h.2.1⟩)
    (fun y hy k hk X hX => by
      rw [state y hk] at hX ⊢
      exact facts.cacheHonest y k t t ht (times k hk) hy le_rfl htb X hX)
    (fun y hy k hk B hB => by
      rw [state y hk] at hB ⊢
      obtain ⟨⟨E, hE, hr, hEB, _, hT⟩, _, _⟩ :=
        facts.store.entry y k t ht htb (times k hk) hy B hB
      exact ⟨E, hE, hr, hEB, hT⟩) le_rfl
  simpa only [state _ le_rfl] using h

/-- A signed row before a bounded observation names genesis or an ancestor
of an actual growing-run origin before the signing cut. -/
theorem signed_row_before (facts : Facts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hk : tr.time k ≤ t) (hx : x ∈ H t) {a : FG.Att sp.n} (ha : tr.SignAt x k a) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = a.T ∧
      (E.root = sp.genesisRoot ∨
        ∃ C s, OriginBefore tr H C s k ∧ Anc (tr.HonestBlocksAt H) E C) := by
  have hsub : (tr.upTo t).HonestBlocks (H t) ⊆ tr.HonestBlocksAt H :=
    RunTrace.honestBlocks_upTo_subset facts.run.time_mono ht
  obtain ⟨E, hE, hr, hB⟩ :=
    (held_provenance_prefix facts ht htb
      (fun q hq => (facts.run.time_mono hq.le).trans hk)).2.2 x hx a
        ((RunTrace.upTo_signAt tr).2 ⟨hk, ha⟩)
  refine ⟨E, hsub hE, hr, ?_⟩
  rcases SourceProvenance.before_iff.1 hB with hg | ⟨C, s, hC, hEC⟩
  · exact Or.inl hg
  · exact Or.inr ⟨C, s, originBefore_of_upTo facts.run hC, hEC.mono hsub⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
