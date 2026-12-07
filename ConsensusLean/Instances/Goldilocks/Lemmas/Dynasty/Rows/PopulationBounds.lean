module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CommitteeBounds
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Full participation specializes the native selected count to the population
count at its original clamped look-ahead deadline. -/
theorem native_fault_bound_at (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {a b : Time} (hb : b ≤ rho.horizon)
    (hsl : rho.point.SleepyOn (1 / 2) (Regimes.catchUp (S.params (Model.pubOf E) hn))
      (5 * (S.params (Model.pubOf E) hn).Δ) a b)
    {t : Time} (ht : 0 ≤ t) (hat : a ≤ t) (htb : t ≤ b) :
    (projectedTrace S P rho hn).FaultBoundAt
      (fun d => {y | rho.key y ∉ rho.faultyAt d}) t
      (min (t + 5 * (S.params (Model.pubOf E) hn).Δ) b) := by
  have hΔ := (S.params (Model.pubOf E) hn).toParams.hΔ
  have heta : rho.point.EtaSleepyOn (1 / 2) 0
      (Regimes.catchUp (S.params (Model.pubOf E) hn))
      (5 * (S.params (Model.pubOf E) hn).Δ) a b :=
    fun u hau hub => EnvPoint.etaReadyAbove_zero_iff.2 (hsl u hau hub)
  have h := native_committee_count S P rho hn hv hcol (Sel := fun _ => Finset.univ)
    le_rfl (by dsimp [Regimes.catchUp]; linarith) le_rfl hb
    (heta.committee_univ le_rfl (by norm_num) (by norm_num)) ht hat htb
    ⟨rho.key ⟨0, hn⟩, Finset.mem_univ _⟩
  simpa only [RunTrace.FaultBoundAt, Finset.coe_univ, Set.preimage_univ,
    Set.univ_inter, Set.mem_ofPred_eq] using h

/-- The native population supplies the half, slot and late counts through the
same finite horizon, using the shared count-shape arithmetic unchanged. -/
theorem native_population_bounds (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {a b : Time} (hb : b ≤ rho.horizon)
    (hsl : rho.point.SleepyOn (1 / 2) (Regimes.catchUp (S.params (Model.pubOf E) hn))
      (5 * (S.params (Model.pubOf E) hn).Δ) a b)
    {σ₀ : Nat}
    (hσ : a ≤ (S.params (Model.pubOf E) hn).ts σ₀ + (S.params (Model.pubOf E) hn).Δ)
    (hab : a ≤ max b 0) :
    Compose.Growing.SleepyBoundsFrom (projectedTrace S P rho hn)
      (fun d => {y | rho.key y ∉ rho.faultyAt d}) σ₀ b := by
  apply Obligations.Growing.sleepyBoundsFrom_of_faultBoundAt
    (H := fun d => {y | rho.key y ∉ rho.faultyAt d})
    (fun _ _ hst _ hy hf => hy (rho.faultyAt_mono hst hf)) hσ hab
  exact fun _ ht hat htb => native_fault_bound_at S P rho hn hv hcol hb hsl ht hat htb

end Consensus.Goldilocks.Dynasty
end
