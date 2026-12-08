module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CommitteeBounds
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- η-sleepy population participation specializes the native selected count to the
population count at its original clamped look-ahead deadline. -/
theorem native_fault_bound_at_eta (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {θ : ℚ} {η c W a b : Time} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf E) hn).Δ ≤ W) (hb : b ≤ rho.horizon)
    (hsl : rho.point.EtaSleepyOn θ η c W a b)
    {t : Time} (ht : 0 ≤ t) (hat : a ≤ t) (htb : t ≤ b) :
    (projectedTrace S epochOf rho hn).FaultBoundAt
      (fun d => {y | rho.key y ∉ rho.faultyAt d}) t
      (min (t + 5 * (S.params (Model.pubOf E) hn).Δ) b) := by
  have h := native_committee_count S epochOf rho hn hv hcol (Sel := fun _ => Finset.univ)
    hθ hc le_rfl hb (hsl.committee_univ hW hθ1 (by linarith)) ht hat htb
    ⟨rho.key ⟨0, hn⟩, Finset.mem_univ _⟩
  simpa only [RunTrace.FaultBoundAt, Finset.coe_univ, Set.preimage_univ,
    Set.univ_inter, Set.mem_ofPred_eq] using h

/-- Full participation specializes the native selected count to the population
count at its original clamped look-ahead deadline: `native_fault_bound_at_eta` at
look-back zero. -/
theorem native_fault_bound_at (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {a b : Time} (hb : b ≤ rho.horizon)
    (hsl : rho.point.SleepyOn (1 / 2) (Regimes.catchUp (S.params (Model.pubOf E) hn))
      (5 * (S.params (Model.pubOf E) hn).Δ) a b)
    {t : Time} (ht : 0 ≤ t) (hat : a ≤ t) (htb : t ≤ b) :
    (projectedTrace S epochOf rho hn).FaultBoundAt
      (fun d => {y | rho.key y ∉ rho.faultyAt d}) t
      (min (t + 5 * (S.params (Model.pubOf E) hn).Δ) b) := by
  have hΔ := (S.params (Model.pubOf E) hn).toParams.hΔ
  exact native_fault_bound_at_eta S epochOf rho hn hv hcol (η := 0) le_rfl (by norm_num)
    (by dsimp [Regimes.catchUp]; linarith) le_rfl hb
    (fun u hau hub => EnvPoint.etaReadyAbove_zero_iff.2 (hsl u hau hub)) ht hat htb

/-- The native η-sleepy population supplies the half, slot and late counts through the
same finite horizon, using the shared count-shape arithmetic unchanged. -/
theorem native_population_bounds_eta (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {θ : ℚ} {η c W a b : Time} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf E) hn).Δ ≤ W) (hb : b ≤ rho.horizon)
    (hsl : rho.point.EtaSleepyOn θ η c W a b)
    {σ₀ : Nat}
    (hσ : a ≤ (S.params (Model.pubOf E) hn).ts σ₀ + (S.params (Model.pubOf E) hn).Δ)
    (hab : a ≤ max b 0) :
    Compose.Growing.SleepyBoundsFrom (projectedTrace S epochOf rho hn)
      (fun d => {y | rho.key y ∉ rho.faultyAt d}) σ₀ b := by
  apply Obligations.Growing.sleepyBoundsFrom_of_faultBoundAt
    (H := fun d => {y | rho.key y ∉ rho.faultyAt d})
    (fun _ _ hst _ hy hf => hy (rho.faultyAt_mono hst hf)) hσ hab
  exact fun _ ht hat htb =>
    native_fault_bound_at_eta S epochOf rho hn hv hcol hθ hθ1 hc hW hb hsl ht hat htb

/-- The native population supplies the half, slot and late counts through the
same finite horizon: `native_population_bounds_eta` at look-back zero. -/
theorem native_population_bounds (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {a b : Time} (hb : b ≤ rho.horizon)
    (hsl : rho.point.SleepyOn (1 / 2) (Regimes.catchUp (S.params (Model.pubOf E) hn))
      (5 * (S.params (Model.pubOf E) hn).Δ) a b)
    {σ₀ : Nat}
    (hσ : a ≤ (S.params (Model.pubOf E) hn).ts σ₀ + (S.params (Model.pubOf E) hn).Δ)
    (hab : a ≤ max b 0) :
    Compose.Growing.SleepyBoundsFrom (projectedTrace S epochOf rho hn)
      (fun d => {y | rho.key y ∉ rho.faultyAt d}) σ₀ b := by
  have hΔ := (S.params (Model.pubOf E) hn).toParams.hΔ
  exact native_population_bounds_eta S epochOf rho hn hv hcol (η := 0) le_rfl (by norm_num)
    (by dsimp [Regimes.catchUp]; linarith) le_rfl hb
    (fun u hau hub => EnvPoint.etaReadyAbove_zero_iff.2 (hsl u hau hub)) hσ hab

end Consensus.Goldilocks.Dynasty
end
