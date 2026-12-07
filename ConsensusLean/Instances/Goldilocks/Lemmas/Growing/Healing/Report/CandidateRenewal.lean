module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams)

/-- A completed renewal no older than the preceding two slots exists after
the first renewal deadline. -/
theorem completed_renewal_slot {sp : ACParams} {t : Time} {u : Nat}
    (ht : 0 ≤ t) (hlo : sp.ts (u + 1 : Nat) + 2 * sp.Δ < t) :
    ∃ r, u ≤ r ∧ sp.ts r + 6 * sp.Δ < t ∧ sp.slot t ≤ r + 2 := by
  have hΔ := sp.toParams.hΔ
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).2 (by exact_mod_cast hpq)
  have hstep (a : Nat) : sp.ts (a + 1 : Nat) = sp.ts a + 4 * sp.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  set σ := sp.slot t
  have hσlo : sp.ts σ ≤ t := (AC.ts_le_iff_le_slot sp ht _).2 le_rfl
  have huσ : u + 1 ≤ σ := by
    by_contra hn
    have hσhi : t < sp.ts (σ + 1 : Nat) := by
      by_contra hn'
      have := (AC.ts_le_iff_le_slot sp ht ((σ + 1 : Nat) : Int)).1 (not_lt.1 hn')
      omega
    have := hts (show σ + 1 ≤ u + 1 by omega)
    linarith
  obtain ⟨r, hur, hupd, hσr⟩ : ∃ r, u ≤ r ∧ sp.ts r + 6 * sp.Δ < t ∧ σ ≤ r + 2 := by
    by_cases hlate : sp.ts σ + 2 * sp.Δ < t
    · refine ⟨σ - 1, by omega, ?_, by omega⟩
      have h := hstep (σ - 1)
      rw [show σ - 1 + 1 = σ by omega] at h
      linarith
    · have hu2 : u + 2 ≤ σ := by
        by_contra hn
        have he : σ = u + 1 := by omega
        rw [he] at hlate
        exact hlate hlo
      refine ⟨σ - 2, by omega, ?_, by omega⟩
      have h1 := hstep (σ - 2)
      have h2 := hstep (σ - 1)
      rw [show σ - 2 + 1 = σ - 1 by omega] at h1
      rw [show σ - 1 + 1 = σ by omega] at h2
      linarith
  exact ⟨r, hur, hupd, hσr⟩

/-- Choose the latest completed renewal window and extract its live candidate.
The update, interval viability and candidate suppliers are independent of FG
execution, honesty and arming conventions. -/
theorem candidate_of_renewal_suppliers {sp : ACParams} {FGP : Type}
    {tr : AC.GTrace sp FGP} {U : Set (AC.Blk sp.n FGP)}
    {y : Fin sp.n} {i u : Nat} {P : AC.Blk sp.n FGP}
    {ell : ACLabel (AC.goldilocksAC sp FGP)}
    (hm : Monotone tr.time) (ht : 0 ≤ tr.time i)
    (hlo : sp.ts (u + 1 : Nat) + 2 * sp.Δ < tr.time i)
    (Viable : Nat → Nat → AC.Blk sp.n FGP → Prop)
    (hupdate : ∀ r, u ≤ r → sp.ts r + 6 * sp.Δ < tr.time i →
      ∃ j D CV, AC.FastUpdateAt tr y j r D CV ∧ Anc U P D ∧ Viable r j D)
    (hcandidate : ∀ r j D CV, u ≤ r → j < i →
      AC.FastUpdateAt tr y j r D CV → Anc U P D → Viable r j D →
      sp.slot (tr.time i) ≤ r + 2 →
      ∃ B ∈ AC.toFGCandidates sp (tr.state y i) ell.frame (tr.time i), Anc U P B) :
    ∃ B ∈ AC.toFGCandidates sp (tr.state y i) ell.frame (tr.time i), Anc U P B := by
  obtain ⟨r, hur, hupd, hσr⟩ := completed_renewal_slot ht hlo
  obtain ⟨j, D, CV, hfu, hPD, hv⟩ := hupdate r hur hupd
  have hji : j < i := by
    obtain ⟨ellj, C, hu, _⟩ := hfu
    by_contra hn
    have := hm (show i ≤ j by omega)
    linarith [hu.2.2.1]
  exact hcandidate r j D CV hur hji hfu hPD hv hσr

end Consensus.Goldilocks.Healing.Growing

end
