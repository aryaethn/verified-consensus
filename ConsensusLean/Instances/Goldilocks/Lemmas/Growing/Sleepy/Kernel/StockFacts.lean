module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Facts
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Growing.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.TargetProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SelectedEvents
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC

public section

/-! # Stock producer of the shared sleepy base facts -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- The stock adapters need only the existing run, collision and cache budget
premises, without the sleepy invariant or any arming conclusion. The cache rows are target votes
(`TargetProvenance.cache_target_quorum`), not progress rows. -/
theorem stock_facts {sp : ACParams} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}
    (run : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    (budget : ∀ d, 0 ≤ d → d ≤ b → 2 * (H d)ᶜ.ncard < sp.n) :
    Facts (OnBlockLaw.stock sp.toParams (Payload sp.n)) (tr.stockLabels proposer dg)
      b proposer dg H tr ini := by
  refine ⟨run, stock_eventPairing,
    stock_tickCalendar, stock_selectedEventLaws run,
    goldilocks_ac_projection_from run hnc, honest_blocks_coherent run hnc,
    stock_geometry run hnc b, (fun d hd => stock_attestSources (run.upTo hd).toLocalRun), ?_⟩
  intro y i t d ht hi hy htd hdb X hX
  rcases Store.TargetProvenance.cache_target_quorum
      (Healing.Growing.fg_reachable_at run ht hi hy) X hX with
      hg | ⟨Q, hQ, hv⟩
  · exact Or.inl hg
  have honest : ∃ v ∈ Q, v ∈ H d := by
    by_contra hn
    have hsub : (Q : Set (Fin sp.n)) ⊆ (H d)ᶜ := fun v hv hh => hn ⟨v, hv, hh⟩
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hc
    have hbudget := budget d (ht.trans htd) hdb
    have hq : sp.toParams.fg.q = (2 * sp.n + 2) / 3 := rfl
    omega
  obtain ⟨v, hvQ, hvH⟩ := honest
  obtain ⟨Z, hZ, a, ha, hav, haT, -⟩ := hv v hvQ
  exact Or.inr ⟨v, hvH, Z, hZ, a, ha, hav, haT⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
