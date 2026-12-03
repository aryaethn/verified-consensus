module
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.RetainedCount
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Population
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Growing/Outage/Population.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks
open Goldilocks.Compose Goldilocks.Generic

open Goldilocks.AC (ACParams)
open Goldilocks.Generic

variable {sp : ACParams}

theorem outage_retained_count {H : Time → Set (Fin sp.n)} {p : EnvPoint (Fin sp.n)}
    {A : NodeAC sp.toParams} {tr : RunTrace A}
    (hanti : Antitone H) (hb : RunPointBinding tr H p)
    {η c t d e : Time} (htd : t ≤ d)
    (hjoin : ∀ y, y ∈ H t → (∀ u, max 0 (t - c - 1) ≤ u → u ≤ t → tr.awake y u) →
      tr.awake y t ∧ tr.JoinedAt y t)
    (hde : d ≤ e) (S : Finset (Fin sp.n))
    (h : (1 / 2 : ℚ) * ((((p.retain e).readyAt c t ∪
      (p.retain e).awakeIn (max 0 (t - η)) t ∪ (p.retain e).faultyAt t) ∩ S).card : ℚ) <
      (((p.retain e).readyAt c t ∩ S).card : ℚ)) :
    ((S : Set (Fin sp.n)) ∩ (H d)ᶜ).ncard <
      ((S : Set (Fin sp.n)) ∩ {y | y ∈ H d ∧ tr.awake y t ∧ tr.JoinedAt y t}).ncard := by
  classical
  have hlt := EnvPoint.opponents_inter_lt_of_retain S hde h
  have hsub : p.faultyAt d ∩ S ⊆
      (((p.retain d).awakeIn (max 0 (t - η)) t \ (p.retain d).readyAt c t) ∪
        (p.retain d).faultyAt t) ∩ S :=
    Finset.inter_subset_inter (Finset.subset_union_right) (Finset.Subset.refl _)
  have hf := (Finset.card_le_card hsub).trans_lt hlt
  apply retained_count_of_join hanti hb htd hjoin S
  have hfq : ((p.faultyAt d ∩ S).card : ℚ) < ((p.retain d).readyAt c t ∩ S).card := by
    exact_mod_cast hf
  push_cast
  linarith

/-- **The slot-committee count of the shifted outage family over any node's run**: the
selection at `t_s` has fewer members faulty at `d` than members honest at `d` and awake and
joined at `t_s + δ`, for every shift `δ ∈ [0, η]` and every `d ∈ [t_s + δ, t_s + δ + 5Δ]`
within `b`, from antitone honesty and a joining law. -/
theorem outage_committee_count {A : NodeAC sp.toParams} {tr : RunTrace A}
    {H : Time → Set (Fin sp.n)} (hanti : Antitone H)
    {p : EnvPoint (Fin sp.n)} (hb : RunPointBinding tr H p)
    {cm : Time → Finset (Fin sp.n)} {η c : Time} (hη0 : 0 < η)
    (hjoin : ∀ y t, y ∈ H t → 0 ≤ t →
      (∀ u, max 0 (t - c - 1) ≤ u → u ≤ t → tr.awake y u) →
      tr.awake y t ∧ tr.JoinedAt y t)
    (hK : ∀ δ, 0 ≤ δ → δ ≤ η →
      p.CommitteeSleepyOn (fun t => cm (max 0 (t - δ))) (1 / 2) η c
        (5 * sp.Δ) 0 p.horizon)
    {b : Time} (hbh : b ≤ p.horizon) {s : Nat} (hne : (cm (sp.ts s)).Nonempty)
    {δ d : Time} (hδ0 : 0 ≤ δ) (hδη : δ ≤ η) (htd : sp.ts s + δ ≤ d) (hdb : d ≤ b)
    (hdl : d ≤ sp.ts s + δ + 5 * sp.Δ) :
    ((cm (sp.ts s) : Set (Fin sp.n)) ∩ (H d)ᶜ).ncard <
      ((cm (sp.ts s) : Set (Fin sp.n)) ∩
        {y | y ∈ H d ∧ tr.awake y (sp.ts s + δ) ∧ tr.JoinedAt y (sp.ts s + δ)}).ncard := by
  have hs0 : 0 ≤ sp.ts s := by simp only [ACParams.ts]; have := sp.toParams.hΔ; positivity
  have ht0 : 0 ≤ sp.ts s + δ := add_nonneg hs0 hδ0
  have hsel : max 0 (sp.ts s + δ - δ) = sp.ts s := by
    simp only [add_sub_cancel_right, max_eq_right hs0]
  have h := hK δ hδ0 hδη (sp.ts s + δ) ht0 (htd.trans (hdb.trans hbh))
    (by simpa only [hsel] using hne)
  dsimp only at h
  rw [ite_eq_right (not_le.mpr hη0), hsel] at h
  exact outage_retained_count hanti hb htd (fun y hy hw => hjoin y _ hy ht0 hw)
    (le_min hdl (hdb.trans hbh)) (cm (sp.ts s)) h

end Consensus.ProtocolBlocks

end
