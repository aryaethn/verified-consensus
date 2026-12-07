module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts

public section

/-! # Voter viability from historically authenticated rows

Every relevant row names an ancestor of the held block. A row crossing the
predecessor height therefore forces that block above the voter's height floor.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- Cache and crossing rows below a held block establish its own viability,
not merely the existence of a viable descendant. -/
theorem held_viable_of_rows {sp : ACParams}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (GoodRow : FG.Att sp.n → Prop)
    (cacheRows : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set _),
      X.root = sp.genesisRoot ∨ ∃ Z ∈ (tr.state y i).fg.tree,
        ∃ a ∈ Z.fgPayload, GoodRow a ∧ a.T = X.root)
    (rows : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        GoodRow a ∧ a.T = ((tr.state y i).fg.σ E.root).Th)
    {B : (goldilocksNode sp).Blk} (hB : B ∈ (tr.state y i).fg.tree)
    (sources : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload,
      GoodRow a → ∀ E ∈ (tr.state y i).fg.tree, E.root = a.T →
        Anc (tr.HonestBlocksAt H) E B) :
    (tr.state y i).fg.IsViable B := by
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, t, ht, hi, hy, h⟩
  have cache := facts.store.cache y i t ht htb hi hy
  have lift := facts.store.lift_anc y i t ht htb hi hy
  have height := facts.store.height y i t ht htb hi hy
  have chain := facts.store.chain y i t ht htb hi hy
  have hJB : (tr.state y i).fg.Anc (tr.state y i).fg.J B := by
    rcases cacheRows (tr.state y i).fg.J (by simp) with hg | ⟨Z, hZ, a, ha, hav, haT⟩
    · have heq := facts.coherent.1 (sub cache.2.1)
        (sub (facts.store.genesis y i t ht htb hi hy).1) hg
      rw [heq]
      exact (facts.store.genesis y i t ht htb hi hy).2.2.2.2 B hB
    · exact lift _ _ (sources Z hZ a ha hav _ cache.2.1 haT.symm) hB
  have pred : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ B.root).h := by
    by_contra hn
    obtain ⟨W, hW, hWh⟩ := cache.2.2.2.2.2.1
    obtain ⟨E, hE, hEW, hEh, hET⟩ := facts.store.entry_at_height y i t ht htb hi hy W hW
      ((tr.state y i).fg.hmax - 1) (by have := (chain B hB).1; omega) (by omega)
    obtain ⟨Z, hZ, a, ha, hav, haT⟩ := rows E hE W hW hEW (by omega)
    have hEB := lift E B (sources Z hZ a ha hav E hE (haT.trans hET).symm) hB
    have := (height E B hEB).1
    omega
  change _ ∨ (_ ∧ _)
  by_cases hh : (tr.state y i).fg.hmax ≤ ((tr.state y i).fg.σ B.root).h
  · exact Or.inl hh
  · exact Or.inr ⟨by omega, Or.inr hJB⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
