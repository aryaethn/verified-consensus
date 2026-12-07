module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.SlowStoredLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLocks

public section

/-! # Result prefixes compared with older stored locks

Older source compatibility and equal-label origin compatibility are the only
comparison inputs. Native lock provenance is read at the honest holder's cut.
-/

namespace Consensus.Goldilocks.AC.Growing

/-- Earlier source compatibility and same-label origin compatibility compare
every live stored lock through a result label with an ancestor of that result. -/
theorem result_prefix_stored_locks_of_sources
    {sp : ACParams} {FGP : Type} {tr : GTrace sp FGP}
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
    {proposer : Nat → Fin sp.n} {ini : Fin sp.n → ACState sp.n}
    (hac : ACRun proposer tr H U ini)
    {y : Fin sp.n} {i s : Nat} {b : Time} {B C : Blk sp.n FGP}
    (hy : y ∈ H (tr.time i)) (hib : tr.time i ≤ b) (hBC : Anc U B C)
    (hi : s + 1 ≤ sp.slot (tr.time i))
    (hearlier : ∀ n, s + 1 ≤ n + sp.k → n < s →
      ∀ q D, y ∈ H (tr.time q) → tr.time q ≤ b →
      ((∃ CV, FastLockAt tr y q n D CV) ∨ SlowLockAt tr y q n D) → Compatible U C D)
    (hsame : ∀ q O CV, y ∈ H (tr.time q) → tr.time q ≤ b →
      (ResultAt tr y q s O CV ∨ OptimisticLockAt tr y q s O CV) → Compatible U C O) :
    ∀ l ∈ (tr.state y i).locks, sp.slot (tr.time i) ≤ l.slot + sp.k → l.slot ≤ s →
      ∀ Y ∈ U, Y.root = l.block → Compatible U Y B := by
  have hm := hac.localRun.time_mono
  have hU := hac.localRun.coherent
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have down : ∀ {L D}, Anc U L D → Compatible U C D → Compatible U L B := by
    intro L D hLD hCD
    rcases hCD with h | h
    · exact anc_total hU hLD (hBC.trans h)
    · exact anc_total hU (hLD.trans h) hBC
  intro l hl hlive hle Y hY hYr
  rcases hle.lt_or_eq with hls | hls
  · rw [← Trace.upTo_state tr y (d := tr.time i) fun _ hq => hm hq.le] at hl
    cases hf : l.fast
    · obtain ⟨q, hqi, D, hslow, L, hL, hLr, hLD⟩ :=
        slow_lock_provenance hr.localRun hac.vstart hy i l hl hf
      obtain rfl : Y = L := hU.1 hY hL (hYr.trans hLr.symm)
      obtain ⟨ell, R, hu, hconf, hdeep⟩ := hslow
      obtain ⟨hqd, hu⟩ := (upTo_updateAt hm).mp hu
      have hstate := Trace.upTo_state tr y (d := tr.time i) (i := q)
        fun _ hk => (hm hk.le).trans hqd
      have hslow' : SlowLockAt tr y q l.slot D := by
        refine ⟨ell, R, hu, ?_, ?_⟩
        · rwa [hstate] at hconf
        · simpa only [hstate, Trace.upTo_time] using hdeep
      exact down hLD (hearlier l.slot (by omega) hls q D
        (hac.localRun.antitone (hm hqi.le) hy) ((hm hqi.le).trans hib) (Or.inr hslow'))
    · obtain ⟨q, hqi, D, CV, hfast, L, hL, hLr, hLD⟩ :=
        fast_lock_provenance hr.localRun hac.vstart hy i l hl hf
      obtain rfl : Y = L := hU.1 hY hL (hYr.trans hLr.symm)
      exact down hLD (hearlier l.slot (by omega) hls q D
        (hac.localRun.antitone (hm hqi.le) hy) ((hm hqi.le).trans hib)
        (Or.inl ⟨CV, ((upTo_fastLockAt hm).mp hfast).2⟩))
  · obtain ⟨L, hL, hLr, O, hLO, q, hqi, CV, hyq, hO⟩ :=
      stored_lock_below_origin_at hac hy hl
    obtain rfl : Y = L := hU.1 hY hL (hYr.trans hLr.symm)
    rw [hls] at hO
    exact down hLO (hsame q O CV hyq ((hm hqi.le).trans hib) hO)

end Consensus.Goldilocks.AC.Growing

end
