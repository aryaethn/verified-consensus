module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Facts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum

public section

/-! # Base facts from independent selected suppliers -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- Assemble base facts before constructing any sleepy invariant or arming.
The cache budget is read at its actual later horizon, not the held cut. -/
theorem selected_facts {sp : ACParams} {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
    {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (pairing : EventPairing labels) (calendar : TickCalendar labels)
    (eventLaws : SelectedEventLaws tr H labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H))
    (store : Generic.HeldStoreGeometry b tr H)
    (sources : ∀ d, 0 ≤ d → AttestSources (H d) (tr.upTo d))
    (quorum : Generic.SelectedQuorumFacts K tr H)
    (budget : ∀ y i t d cfg Q root j,
      0 ≤ t → (∀ k < i, tr.time k ≤ t) → y ∈ H t → t ≤ d → d ≤ b →
      quorum.Counted y i cfg Q root j → quorum.CacheBudget cfg d) :
    Facts law labels b proposer dg H tr ini := by
  refine ⟨run, pairing, calendar, eventLaws, acRun, coherent, store, sources, ?_⟩
  intro y i t d ht hi hy htd hdb X hX
  rcases quorum.cache_quorum y i t ht hi hy X hX with hg | ⟨cfg, Q, j, hc, hv⟩
  · exact Or.inl hg
  obtain ⟨v, hvQ, hvH⟩ := quorum.cache_honest y i cfg Q X.root j d hc
    (budget y i t d cfg Q X.root j ht hi hy htd hdb hc)
  obtain ⟨Z, hZ, a, ha, hav, haT⟩ := hv v hvQ
  exact Or.inr ⟨v, hvH, Z, hZ, a, ha, hav, haT⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
