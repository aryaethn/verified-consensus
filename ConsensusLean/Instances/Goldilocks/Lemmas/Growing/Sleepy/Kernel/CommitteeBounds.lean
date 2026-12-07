module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

/-- Slot bounds are arithmetic consequences of the same selected count.
Only joining's projection equality is supplied by the execution adapter. -/
theorem committee_bounds_of_count {sp : AC.ACParams} {tr : GoldilocksTrace sp}
    {H : Time → Set (Fin sp.n)} {K : AC.CommitteeDict sp.n} {a b : Time} {σ₀ : Nat}
    (hanti : Antitone H)
    (joined : ∀ y t, tr.awake y t ∧ tr.JoinedAt y t →
      tr.projAC.awake y t ∧ AC.JoinedAt tr.projAC y t)
    (hcnt : ∀ t, 0 ≤ t → a ≤ t → t ≤ b →
      (K.committee (sp.slot t) ∩ (H (min (t + 5 * sp.Δ) b))ᶜ).ncard <
        (K.committee (sp.slot t) ∩ {y | y ∈ H (min (t + 5 * sp.Δ) b) ∧
          tr.awake y t ∧ tr.JoinedAt y t}).ncard)
    (hσ : a ≤ sp.ts σ₀ + sp.Δ) (hab : a ≤ max b 0) :
    CommitteeBoundsFrom tr H K σ₀ b := by
  have hΔ := sp.toParams.hΔ
  have hts1 : ∀ s : Nat, sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := fun s => by
    simp only [AC.ACParams.ts]; push_cast; ring
  refine ⟨fun s d hs h1 hdb h6 => ?_, fun s d hs h0 hdb h2 => ?_⟩
  · have hσs := Compose.ts_le_ts (sp := sp) hs
    have h0 : 0 ≤ sp.ts s := by unfold AC.ACParams.ts; positivity
    have hsl : sp.slot (sp.ts s + sp.Δ) = s :=
      AC.slot_of_mem sp s (by linarith) (by rw [hts1]; linarith)
    have h := hcnt (sp.ts s + sp.Δ) (by linarith) (by linarith) (h1.trans hdb)
    rw [hsl] at h
    have hdd : d ≤ min (sp.ts s + sp.Δ + 5 * sp.Δ) b := le_min (by linarith) hdb
    exact (Set.ncard_le_ncard (Set.inter_subset_inter_right _
      (Set.compl_subset_compl.2 (hanti hdd)))).trans_lt (h.trans_le (Set.ncard_le_ncard
        fun y ⟨hyK, hyH, hyw⟩ => ⟨hyK, hanti hdd hyH, joined y _ hyw⟩))
  · have hσs := Compose.ts_le_ts (sp := sp) hs
    have hs0 : 0 ≤ sp.ts s := by unfold AC.ACParams.ts; positivity
    have hb0 : 0 ≤ b := by linarith
    have hab' : a ≤ b := (le_max_iff.mp hab).elim id fun h => h.trans hb0
    set t := min (sp.ts s + sp.Δ) b with ht
    have htl : sp.ts s ≤ t := le_min (by linarith) (by linarith)
    have htu : t ≤ sp.ts s + sp.Δ := min_le_left _ _
    have hsl : sp.slot t = s := AC.slot_of_mem sp s htl (by rw [hts1]; linarith)
    have h := hcnt t (by linarith) (le_min (by linarith) hab') (min_le_right _ _)
    rw [hsl] at h
    have hdd : d ≤ min (t + 5 * sp.Δ) b := by
      refine le_min ?_ hdb
      rw [ht, ← min_add_add_right]
      exact le_min (by linarith) (by linarith)
    have hle : (K.committee s ∩ (H d)ᶜ).ncard ≤
        (K.committee s ∩ (H (min (t + 5 * sp.Δ) b))ᶜ).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.compl_subset_compl.2 (hanti hdd)))
    have h2 := AC.cs2_of_cs _ (fun _ hy => hy.1) h
    omega

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
