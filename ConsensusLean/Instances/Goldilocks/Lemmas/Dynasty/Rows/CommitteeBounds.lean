module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.CommitteeBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SleepyCommitteeCount
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Order
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.TraceDefs
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native readiness supplies arbitrary-time joining, without requiring a call
at the observation time. -/
theorem native_ready_joined (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {c t : Time} {y : Fin (Fintype.card V)} (ht : 0 ≤ t) (hth : t ≤ rho.horizon)
    (hc : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hr : rho.point.Ready c (rho.key y) t) :
    (projectedTrace S epochOf rho hn).awake y t ∧
      (projectedTrace S epochOf rho hn).JoinedAt y t := by
  have hl := Simulation.projectedTrace_localRun S epochOf rho hn hv hcol
  have hy : ∀ u, u ≤ t → rho.key y ∉ rho.faultyAt u :=
    fun _ hu hf => hr.1 (rho.faultyAt_mono hu hf)
  refine Compose.ready_implies_joined_of_cuts hl.time_mono
    (fun k hk hkt => hl.sleep_of_restart y k (hy _ hkt) hk) ?_ ht hc ?_
  · intro u hu hut hp hw
    obtain ⟨j, x, f, hj⟩ := hl.tick_of_awake y u (hy _ hut) hu hp hw
    obtain ⟨hnj, htj, _, _, hlj⟩ := hj.2.1 0 (List.length_pos_iff.2 hj.1)
    simp only [Nat.add_zero] at hnj htj hlj
    exact ⟨j, ⟨_, hnj, hlj⟩, htj⟩
  · intro u hlu hut
    apply (projectedTrace_awake S epochOf rho hn y u).mpr
    exact (Simulation.nativeTrace_awake_iff S epochOf rho hn y u).mpr
      ⟨hr.2 u hlu hut, (le_max_left _ _).trans hlu, hut.trans hth⟩

/-- The native selected committee count is the shared retained-engine count. -/
theorem native_committee_count (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {Sel : Time → Finset V} {θ : ℚ} {η c W a b : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf E) hn).Δ ≤ W) (hb : b ≤ rho.horizon)
    (hsl : rho.point.CommitteeSleepyOn Sel θ η c W a b)
    {t : Time} (ht : 0 ≤ t) (hat : a ≤ t) (htb : t ≤ b) (hne : (Sel t).Nonempty) :
    (rho.key ⁻¹' ↑(Sel t) ∩
      {y | rho.key y ∉ rho.faultyAt (min (t + 5 * (S.params (Model.pubOf E) hn).Δ) b)}ᶜ).ncard <
    (rho.key ⁻¹' ↑(Sel t) ∩
      {y | rho.key y ∉ rho.faultyAt (min (t + 5 * (S.params (Model.pubOf E) hn).Δ) b) ∧
        (projectedTrace S epochOf rho hn).awake y t ∧
        (projectedTrace S epochOf rho hn).JoinedAt y t}).ncard := by
  apply Generic.sleepy_committee_count rho rho.key
    (fun d => {y | rho.key y ∉ rho.faultyAt d})
    (fun y u => (projectedTrace S epochOf rho hn).awake y u ∧
      (projectedTrace S epochOf rho hn).JoinedAt y u)
    (fun _ _ _ => Iff.rfl) hθ hW hb hsl hat htb
    (by have := (S.params (Model.pubOf E) hn).toParams.hΔ; linarith) ?_ hne
  intro v hr
  apply native_ready_joined S epochOf rho hn hv hcol ht (htb.trans hb) hc
  simpa only [Equiv.apply_symm_apply] using hr

include hn in
/-- The native role selections are nonempty because the setup requires a
positive committee denominator at every nonempty population. -/
theorem native_voteK_nonempty (hv : rho.ExecutionValid) (s : Nat) :
    ((voteK S epochOf rho).committee s).Nonempty := by
  apply Set.nonempty_of_ncard_ne_zero
  rw [voteK_ncard S epochOf rho hn hv]
  exact (S.committeeSize_pos (Model.pubOf E) hn).ne'

omit [DecidableEq V] in
/-- The actual selected native keys, mapped through the run's PKI, are exactly
the native dictionary's slot committee. -/
theorem native_voteK_selection (t : Time) (y : Fin (Fintype.card V)) :
    y ∈ (voteK S epochOf rho).committee ((S.params (Model.pubOf E) hn).slot t) ↔
      rho.key y ∈ (rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot t))).map
        rho.key.toEmbedding := by
  rw [((voteK S epochOf rho).bindsSel_iff rho S.vote.voteRole).mp (voteK_bindsSel S epochOf rho)]
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- Slot bounds use the actual native committee dictionary and role selection,
with no committee matching or nonemptiness ledger left to discharge. -/
theorem native_committee_bounds (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {θ : ℚ} {η c W a b : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf E) hn).Δ ≤ W) (hb : b ≤ rho.horizon)
    (hsl : rho.point.CommitteeSleepyOn
      (fun t => (rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot t))).map
        rho.key.toEmbedding) θ η c W a b)
    {σ₀ : Nat}
    (hσ : a ≤ (S.params (Model.pubOf E) hn).ts σ₀ + (S.params (Model.pubOf E) hn).Δ)
    (hab : a ≤ max b 0) :
    Compose.Growing.CommitteeBoundsFrom (projectedTrace S epochOf rho hn)
      (fun d => {y | rho.key y ∉ rho.faultyAt d}) (voteK S epochOf rho) σ₀ b := by
  refine Compose.Growing.SleepyKernel.committee_bounds_of_count
    (fun _ _ hst _ hy hf => hy (rho.faultyAt_mono hst hf)) ?_ ?_ hσ hab
  · intro y t h
    exact ⟨h.1, (Compose.projAC_joinedAt_iff
      (tr := projectedTrace S epochOf rho hn)
      (Simulation.projectedTrace_time_nonneg S epochOf rho hn hv) y t).mp h.2⟩
  · intro t ht hat htb
    have hKS : (voteK S epochOf rho).committee ((S.params (Model.pubOf E) hn).slot t) =
        rho.key ⁻¹' ↑((rho.sel
          (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot t))).map rho.key.toEmbedding) :=
      Set.ext fun y => (native_voteK_selection S epochOf rho hn t y).trans Iff.rfl
    obtain ⟨y, hy⟩ := native_voteK_nonempty S epochOf rho hn hv
      ((S.params (Model.pubOf E) hn).slot t)
    rw [hKS]
    exact native_committee_count S epochOf rho hn hv hcol hθ hc hW hb hsl ht hat htb
      ⟨rho.key y, (native_voteK_selection S epochOf rho hn t y).mp hy⟩

/-- Native committee participation from time zero supplies the full run's slot
bounds at the actual role selection. -/
theorem native_sleepy_committee_bounds (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {θ : ℚ} {c W : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf E) hn).Δ ≤ W)
    (hsl : rho.point.CommitteeSleepyOn
      (fun t => (rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot t))).map
        rho.key.toEmbedding) θ 0 c W 0 rho.horizon) :
    Compose.Growing.CommitteeBoundsFrom (projectedTrace S epochOf rho hn)
      (fun d => {y | rho.key y ∉ rho.faultyAt d}) (voteK S epochOf rho) 0 rho.horizon := by
  apply native_committee_bounds S epochOf rho hn hv hcol hθ hc hW le_rfl hsl
  · have := (S.params (Model.pubOf E) hn).toParams.hΔ
    simp only [AC.ACParams.ts, Nat.cast_zero, mul_zero]
    linarith
  · exact le_max_right _ _

end Consensus.Goldilocks.Dynasty
end
