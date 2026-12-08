module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Facts
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves

public section

/-! # Sleepy suppliers with authenticated historical cache rows -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- Cache witnesses retain an actual earlier signature and honesty at that
signature, independently of the reader's later observation. -/
structure HistoricalFacts {sp : ACParams}
    (law : OnBlockLaw sp.toParams (Payload sp.n))
    (labels : RunTrace.EventLabels (goldilocksNode sp)) (b : Time)
    (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n))
    (H : Time → Set (Fin sp.n)) (tr : GoldilocksTrace sp)
    (ini : Fin sp.n → (goldilocksNode sp).State) : Prop where
  run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini
  pairing : EventPairing labels
  calendar : TickCalendar labels
  eventLaws : SelectedEventLaws tr H labels
  acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini
  coherent : Coherent (tr.HonestBlocksAt H)
  store : Generic.HeldStoreGeometry b tr H
  sources : ∀ d, 0 ≤ d → AttestSources (H d) (tr.upTo d)
  cacheSigned : ∀ y i t, 0 ≤ t → t ≤ b →
    (∀ q < i, tr.time q ≤ t) → y ∈ H t →
    ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set (goldilocksNode sp).Blk),
      X.root = sp.genesisRoot ∨
        ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
          a.T = X.root ∧ ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)

/-- Later-honest cache rows authenticate at their actual acceptance, and
permanent compromise transfers honesty backward to their signing cuts. -/
theorem Facts.historical {sp : ACParams}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
    {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (facts : Facts law labels b proposer dg H tr ini) :
    HistoricalFacts law labels b proposer dg H tr ini := by
  refine ⟨facts.run, facts.pairing, facts.calendar, facts.eventLaws, facts.acRun,
    facts.coherent, facts.store, facts.sources, ?_⟩
  intro y i t ht htb hi hy X hX
  rcases facts.cacheHonest y i t t ht hi hy le_rfl htb X hX with
    hg | ⟨v, hv, Z, hZ, a, ha, hav, haT⟩
  · exact Or.inl hg
  have hva : a.val ∈ H t := hav ▸ hv
  obtain ⟨j, hji, hs⟩ := Generic.held_att_signed_at_with facts.run.toLocalRun
    ht hi hy ⟨Z, hZ, ha⟩ hva
  exact Or.inr ⟨Z, hZ, a, ha, haT, j, hji, hs, facts.run.antitone (hi j hji) hva⟩

/-- Historical signatures instantiate the shared row predicate used by
frozen-frame geometry, without a new supplier premise. -/
theorem HistoricalFacts.cache_rows {sp : ACParams}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
    {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) :
    ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set _),
      X.root = sp.genesisRoot ∨ ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        (∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)) ∧ a.T = X.root := by
  intro X hX
  rcases facts.cacheSigned y i t ht htb hi hy X hX with hg | ⟨Z, hZ, a, ha, haT, hs⟩
  · exact Or.inl hg
  · exact Or.inr ⟨Z, hZ, a, ha, hs, haT⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
