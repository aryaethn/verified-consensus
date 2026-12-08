module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CommitteeBounds
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The outage population on the native dynasty run

`native_outage_population`: the holders and opponents at the window end `z ≤ horizon`, read
through the run's key bijection on the actual point retained through `z`, with every fact the
outage lock premises need: both are honest at `z`, they are disjoint, the holders are awake on
the proof window, every key honest at `z` and awake in it is one of the two, and at every slot
start in the look-back window the selected committee has fewer dishonest or opponent members
than holders. Only the window end and the shifted committee participation are read; no binding
of the trace to the point at other times is needed. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- **The native outage population**: at a window end `z ≤ horizon` and a window start `a` that
covers the look-back `η` and the catch-up `c`, the holders (ready at `z` on the point retained
through `z`) and the opponents (awake in the look-back window and not holders), read through the
run's keys, meet the lock premises' population facts, from the shifted committee participation
at the actual role selection. -/
theorem native_outage_population (hv : rho.ExecutionValid)
    {θ : ℚ} {η c L z a : Time} (hθ : 1 / 2 ≤ θ) (hη : 0 < η) (hL : 0 ≤ L)
    (hz0 : 0 ≤ z) (hz : z ≤ rho.horizon) (ha0 : 0 ≤ a)
    (haη : max 0 (z - η) ≤ a) (hac : max 0 (z - c - 1) ≤ a)
    (hsl : ∀ δ : Time, 0 ≤ δ → δ ≤ η → rho.point.CommitteeSleepyOn
      (fun t => (rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot
        (max 0 (t - δ))))).map rho.key.toEmbedding) θ η c L 0 rho.horizon) :
    rho.key ⁻¹' ↑((rho.point.retain z).readyAt c z) ⊆ {y | rho.key y ∉ rho.faultyAt z} ∧
    rho.key ⁻¹' ↑((rho.point.retain z).awakeIn (max 0 (z - η)) z \
        (rho.point.retain z).readyAt c z) ⊆ {y | rho.key y ∉ rho.faultyAt z} ∧
    Disjoint (rho.key ⁻¹' ↑((rho.point.retain z).readyAt c z))
      (rho.key ⁻¹' ↑((rho.point.retain z).awakeIn (max 0 (z - η)) z \
        (rho.point.retain z).readyAt c z)) ∧
    (∀ x ∈ rho.key ⁻¹' ↑((rho.point.retain z).readyAt c z), ∀ u, a ≤ u → u ≤ z →
      (projectedTrace S epochOf rho hn).awake x u) ∧
    (∀ x u, a ≤ u → u ≤ z → rho.key x ∉ rho.faultyAt z →
      (projectedTrace S epochOf rho hn).awake x u →
      x ∈ rho.key ⁻¹' ↑((rho.point.retain z).readyAt c z) ∪
        rho.key ⁻¹' ↑((rho.point.retain z).awakeIn (max 0 (z - η)) z \
          (rho.point.retain z).readyAt c z)) ∧
    ∀ m : Nat, max 0 (z - η) ≤ (S.params (Model.pubOf E) hn).ts m →
      (S.params (Model.pubOf E) hn).ts m ≤ z →
      ((voteK S epochOf rho).committee m ∩ ({y | rho.key y ∉ rho.faultyAt z}ᶜ ∪
        rho.key ⁻¹' ↑((rho.point.retain z).awakeIn (max 0 (z - η)) z \
          (rho.point.retain z).readyAt c z))).ncard <
        ((voteK S epochOf rho).committee m ∩
          rho.key ⁻¹' ↑((rho.point.retain z).readyAt c z)).ncard := by
  have hawake : ∀ x u, (projectedTrace S epochOf rho hn).awake x u ↔
      E.awake (rho.key x) u = true ∧ 0 ≤ u ∧ u ≤ rho.horizon := fun x u =>
    (projectedTrace_awake S epochOf rho hn x u).trans (Simulation.nativeTrace_awake_iff S epochOf
        rho hn x u)
  refine ⟨keyed_holders_subset (sp := S.params (Model.pubOf E) hn) rho.point rho.key
      (H := fun t => {y | rho.key y ∉ rho.faultyAt t}) (z := z) fun _ h => h,
    keyed_opponents_subset (sp := S.params (Model.pubOf E) hn) rho.point rho.key
      (H := fun t => {y | rho.key y ∉ rho.faultyAt t}) (z := z) fun _ h => h,
    keyed_holders_disjoint (sp := S.params (Model.pubOf E) hn) rho.point rho.key, ?_, ?_, ?_⟩
  · intro x hx u hau huz
    exact (hawake x u).mpr ⟨keyed_holder_awake (sp := S.params (Model.pubOf E) hn) rho.point
      rho.key hac hx hau huz,
      ha0.trans hau, huz.trans hz⟩
  · intro x u hau huz hx haw
    exact keyed_classify (sp := S.params (Model.pubOf E) hn) rho.point rho.key haη hau huz hx
      ((hawake x u).mp haw).1
  · intro m hm hmz
    have hΔ := (S.params (Model.pubOf E) hn).toParams.hΔ
    have hslot : (S.params (Model.pubOf E) hn).slot ((S.params (Model.pubOf E) hn).ts m) = m :=
      AC.slot_of_mem _ m le_rfl (by rw [AC.ts_succ]; linarith)
    have hKm : (voteK S epochOf rho).committee m = rho.key ⁻¹'
        ↑((rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot
          ((S.params (Model.pubOf E) hn).ts m)))).map rho.key.toEmbedding) := by
      ext y
      have h := native_voteK_selection S epochOf rho hn ((S.params (Model.pubOf E) hn).ts m) y
      rw [hslot] at h
      rw [Set.mem_preimage, Finset.mem_coe, hslot]
      exact h
    obtain ⟨y, hy⟩ := native_voteK_nonempty S epochOf rho hn hv m
    have hne : ((rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot
        ((S.params (Model.pubOf E) hn).ts m)))).map rho.key.toEmbedding).Nonempty :=
      ⟨rho.key y, by rw [hKm] at hy; exact hy⟩
    have hhalf : ∀ δ : Time, 0 ≤ δ → δ ≤ η → rho.point.CommitteeSleepyOn
        (fun t => (rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot
          (max 0 (t - δ))))).map rho.key.toEmbedding) (1 / 2) η c L 0 rho.horizon := by
      intro δ h0 hδ t ht htb hnt
      have h := hsl δ h0 hδ t ht htb hnt
      dsimp only at h ⊢
      split_ifs at h ⊢ <;>
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hθ (by positivity)) h
    rw [hKm]
    exact keyed_opponents_lt_at (sp := S.params (Model.pubOf E) hn) rho.point rho.key
      (H := fun t => {y | rho.key y ∉ rho.faultyAt t})
      (cm := fun t => (rho.sel (S.vote.voteRole
        ((S.params (Model.pubOf E) hn).slot t))).map rho.key.toEmbedding)
      (η := η) (c := c) (L := L) (z := z) (t := (S.params (Model.pubOf E) hn).ts m)
      (fun _ => Iff.rfl) hη hL hz0 hz hhalf hne hm hmz

end Consensus.Goldilocks.Dynasty
end
