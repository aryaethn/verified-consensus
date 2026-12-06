module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLocks

public section

/-! # Slow sources compared with older stored locks

The native AC provenance supplies a result in the slow writer's window for
each live lock label. Only bounded same-label compatibility is supplied by
the caller; its timing policy stays outside the kernel.
-/

namespace Consensus.Goldilocks.AC.Growing

/-- Stored-lock provenance on a native honest prefix, retaining the original
block universe and the origin writer's honesty at its own cut. -/
theorem stored_lock_below_origin_at
    {sp : ACParams} {FGP : Type} {tr : GTrace sp FGP}
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
    {proposer : Nat → Fin sp.n} {ini : Fin sp.n → ACState sp.n}
    (hac : ACRun proposer tr H U ini) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {l : Lock} (hl : l ∈ (tr.state y i).locks) :
    ∃ L ∈ U, L.root = l.block ∧ ∃ O, Anc U L O ∧ ∃ k < i, ∃ CV,
      y ∈ H (tr.time k) ∧
      (ResultAt tr y k l.slot O CV ∨ OptimisticLockAt tr y k l.slot O CV) := by
  have hm := hac.localRun.time_mono
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  rw [← Trace.upTo_state tr y (d := tr.time i) fun _ hq => hm hq.le] at hl
  obtain ⟨L, hL, hLr, O, hLO, k, hki, CV, hO⟩ :=
    lock_below_origin hr.localRun hac.vstart hy i l hl
  exact ⟨L, hL, hLr, O, hLO, k, hki, CV, hac.localRun.antitone (hm hki.le) hy,
    hO.imp (fun h => ((upTo_resultAt hm).mp h).2)
      (fun h => ((upTo_optimisticLockAt hm).mp h).2)⟩

/-- A slow source compares with older live stored locks when each result in
its window compares with an ordinary origin at the same label. -/
theorem slow_stored_locks_of_same_label
    {sp : ACParams} {FGP : Type} {tr : GTrace sp FGP}
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
    {proposer : Nat → Fin sp.n} {ini : Fin sp.n → ACState sp.n}
    (hac : ACRun proposer tr H U ini)
    {x y : Fin sp.n} {r s i : Nat} {b : Time}
    (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time i))
    {D : Blk sp.n FGP} (hslow : SlowLockAt tr x r s D)
    (hrb : tr.time r ≤ b) (hib : tr.time i ≤ b)
    (hi : s + 1 ≤ sp.slot (tr.time i))
    (hcompare : ∀ n, s + 1 ≤ n + sp.k → n ≤ s →
      ∀ q R RV, x ∈ H (tr.time q) → tr.time q ≤ b → ResultAt tr x q n R RV →
      ∀ k O CV, y ∈ H (tr.time k) → tr.time k ≤ b →
      (ResultAt tr y k n O CV ∨ OptimisticLockAt tr y k n O CV) → Compatible U R O) :
    ∀ l ∈ (tr.state y i).locks, sp.slot (tr.time i) ≤ l.slot + sp.k → l.slot ≤ s →
      ∀ Y ∈ U, Y.root = l.block → Compatible U Y D := by
  have hm := hac.localRun.time_mono
  have hU := hac.localRun.coherent
  have hrr := hac.upTo (hac.localRun.time_nonneg r)
  intro l hl hlive hle Y hY hYr
  obtain ⟨L, hL, hLr, O, hLO, k, hki, CV, hyk, hO⟩ :=
    stored_lock_below_origin_at hac hy hl
  obtain rfl : Y = L := hU.1 hY hL (hYr.trans hLr.symm)
  have hslow' : SlowLockAt (tr.upTo (tr.time r)) x r s D := by
    obtain ⟨ell, C, hu, hconf, hdeep⟩ := hslow
    have hst := Trace.upTo_state tr x (d := tr.time r) (i := r) fun _ hq => hm hq.le
    refine ⟨ell, C, (upTo_updateAt hm).mpr ⟨le_rfl, hu⟩, ?_, ?_⟩
    · rwa [hst]
    · simpa only [hst, Trace.upTo_time] using hdeep
  obtain ⟨q, R, RV, hR, hDR⟩ := slow_window_resultsU (hr := hrr.localRun.toU)
    hac.vstart hx hslow' l.slot (by omega) hle
  obtain ⟨hqr, hR⟩ := (upTo_resultAt hm).mp hR
  have hcomp := hcompare l.slot (by omega) hle q R RV
    (hac.localRun.antitone hqr hx) (hqr.trans hrb) hR k O CV
    hyk ((hm hki.le).trans hib) hO
  rcases hcomp with h | h
  · exact anc_total hU hLO (hDR.trans h)
  · exact anc_total hU (hLO.trans h) hDR

end Consensus.Goldilocks.AC.Growing

end
