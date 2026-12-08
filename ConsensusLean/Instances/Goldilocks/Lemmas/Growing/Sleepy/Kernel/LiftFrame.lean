module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo

public section

/-! # Origin events and honest blocks of a selected prefix -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State} {d : Time}

theorem resultAt_mem_frame {FGP : Type} {trS : AC.GTrace sp FGP}
    {X : Fin sp.n} {i s : Nat} {C : AC.Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (h : AC.ResultAt trS X i s C CV) : ∃ ℓ, trS.CallAt X i ℓ ∧ C ∈ ℓ.frame.tree := by
  obtain ⟨ℓ, hu, hC, -⟩ := h
  exact ⟨ℓ, hu.1, (AC.deepest_mem hC).1.1⟩

theorem origin_mem_upTo
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {x : Fin sp.n} (hx : x ∈ H d) {k s : Nat} (hkd : tr.time k ≤ d)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (h : AC.ResultAt tr.projAC x k s C CV ∨ AC.OptimisticLockAt tr.projAC x k s C CV) :
    C ∈ (tr.upTo d).HonestBlocks (H d) := by
  rcases h with h | h
  · obtain ⟨ℓ, hc, hC⟩ := resultAt_mem_frame h
    exact mem_upTo_of_frame run hx hkd hc hC
  · obtain ⟨ℓ, A, hpt, -, hsel, -⟩ := h
    exact mem_upTo_of_frame run hx hkd hpt.1 (AC.optimisticSelect_mem_tree hsel)

theorem originWithin_of_upTo
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} {d' : Time}
    (h : Compose.OriginWithin (tr.upTo d) (H d) C s d') : OriginWithin tr H C s d' := by
  obtain ⟨x, hx, k, CV, hk, hO⟩ := Compose.originWithin_iff.1 h
  rw [RunTrace.upTo_projAC] at hO
  rcases hO with hO | hO
  · obtain ⟨hkd, hO⟩ := (AC.upTo_resultAt run.time_mono).mp hO
    exact OriginWithin.of_result (run.antitone hkd hx) hk hO
  · obtain ⟨hkd, hO⟩ := (AC.upTo_optimisticLockAt run.time_mono).mp hO
    exact OriginWithin.of_optimistic (run.antitone hkd hx) hk hO

theorem originWithin_upTo_mem
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (h : Compose.OriginWithin (tr.upTo d) (H d) C s d) :
    C ∈ (tr.upTo d).HonestBlocks (H d) := by
  obtain ⟨x, hx, k, CV, hk, hO⟩ := Compose.originWithin_iff.1 h
  rw [RunTrace.upTo_projAC] at hO
  refine origin_mem_upTo run hx hk (s := s) (CV := CV) ?_
  rcases hO with hO | hO
  · exact Or.inl ((AC.upTo_resultAt run.time_mono).mp hO).2
  · exact Or.inr ((AC.upTo_optimisticLockAt run.time_mono).mp hO).2

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
