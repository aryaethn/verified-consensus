module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.OldSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Old read-point locks at honest voting cuts

The voter's local provenance is retained through its cast. Each earlier write is
therefore honest at its own cut, without any honesty premise after the cast.
-/

namespace Consensus.Goldilocks.Healing.Growing.ProposalImpl

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- Run-parametric form of `vote_old_lock_source_before_at`, from the AC run of
the trace with its historical honest blocks. -/
theorem vote_old_lock_source_before_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {j u : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y j ell e) (hes : e.msg.slot = u)
    (hR : drainTime sp a ≤ sp.ts u)
    {l : AC.Lock} (hl : l ∈ e.readPoint.locks) (hne : l.slot ≠ u)
    (hlive : sp.slot (tr.time j) ≤ l.slot + sp.k)
    {L : AC.Blk sp.n (List (FG.Att sp.n))}
    (hL : L ∈ ell.frame.tree) (hLr : L.root = l.block) :
    ∃ r D, r < j ∧ cleanLabel sp a + sp.k + 2 ≤ l.slot ∧ l.slot < u ∧
      y ∈ H (tr.time r) ∧
      ((∃ CV, AC.FastLockAt tr.projAC y r l.slot D CV) ∨
        AC.SlowLockAt tr.projAC y r l.slot D) ∧
      Anc (tr.HonestBlocksAt H) (ell.frame.viableAncestor L) D := by
  have hm := hac.localRun.time_mono
  have ht := hac.localRun.time_nonneg j
  have hr := (hac.upTo ht).localRun
  have hc' : AC.CastAt (tr.projAC.upTo (tr.time j)) y j ell e :=
    AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hr hy hc'.1
  have hslot : sp.slot (tr.time j) = u :=
    ((AC.castAt_specU hr.toU hy hc').2.1).symm.trans hes
  have hclean : cleanLabel sp a + sp.k + 2 ≤ l.slot := by
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff sp).mp hR
    rw [hslot] at hlive
    rw [Healing.cleanLabel_eq]
    omega
  have hu : 0 < u := by
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff sp).mp hR
    omega
  obtain ⟨l₀, hl₀, hs, B, hB, hBr, L', hL', hL'r, hLB⟩ :=
    AC.readPoint_locks_below_stored hr hy hc'
      (by change 0 < sp.slot (tr.time j); rw [hslot]; exact hu) l hl
      (by change l.slot ≠ sp.slot (tr.time j); simpa only [hslot] using hne)
  obtain rfl : L' = L := hPhi.coherent.1 hL' hL (hL'r.trans hLr.symm)
  obtain ⟨r, hrj, D, hraw, X, hX, hXr, hXD⟩ :
      ∃ r < j, ∃ D,
        ((∃ CV, AC.FastLockAt (tr.projAC.upTo (tr.time j)) y r l₀.slot D CV) ∨
          AC.SlowLockAt (tr.projAC.upTo (tr.time j)) y r l₀.slot D) ∧
        ∃ X ∈ tr.HonestBlocksAt H, X.root = l₀.block ∧ Anc (tr.HonestBlocksAt H) X D := by
    cases hf : l₀.fast with
    | false =>
      obtain ⟨r, hrj, D, hslow, hX⟩ := AC.slow_lock_provenance hr hac.vstart hy j l₀ hl₀ hf
      exact ⟨r, hrj, D, Or.inr hslow, hX⟩
    | true =>
      obtain ⟨r, hrj, D, CV, hfast, hX⟩ :=
        AC.fast_lock_provenance hr hac.vstart hy j l₀ hl₀ hf
      exact ⟨r, hrj, D, Or.inl ⟨CV, hfast⟩, hX⟩
  obtain rfl : X = B := hr.coherent.1 hX (hPhiU hB) (hXr.trans hBr.symm)
  have hrtime := hm hrj.le
  have hraw₀ : (∃ CV, AC.FastLockAt tr.projAC y r l₀.slot D CV) ∨
      AC.SlowLockAt tr.projAC y r l₀.slot D := by
    rcases hraw with ⟨CV, hf⟩ | hs
    · exact Or.inl ⟨CV, (AC.upTo_fastLockAt hm).mp hf |>.2⟩
    · rcases hs with ⟨ell', C, hu, hC, hslow⟩
      have hst : (tr.projAC.upTo (tr.time j)).state y r = tr.projAC.state y r :=
        Trace.upTo_state tr.projAC y (i := r) (fun _ hq => (hm hq.le).trans hrtime)
      simp only [Trace.upTo_time, hst] at hslow hC
      exact Or.inr ⟨ell', C, (AC.upTo_updateAt hm).mp hu |>.2, hC, hslow⟩
  have hle : l₀.slot ≤ u := by
    have hts : sp.ts l₀.slot ≤ tr.time r := by
      rcases hraw₀ with ⟨CV, hf⟩ | ⟨ell', C, hu, _⟩
      · exact ts_le_of_fastLock_atWith hac.localRun.time_nonneg hf
      · have ht' : tr.time r = sp.ts l₀.slot + 6 * sp.Δ := hu.2.2.1
        rw [ht']
        have := sp.toParams.hΔ
        linarith
    have := (AC.ts_le_iff_le_slot sp ht l₀.slot).mp (hts.trans hrtime)
    change ((l₀.slot : Nat) : Int) ≤ (sp.slot (tr.time j) : Int) at this
    rw [hslot] at this
    omega
  refine ⟨r, D, hrj, hclean, by omega, hac.localRun.antitone hrtime hy, hs ▸ hraw₀, ?_⟩
  exact (Anc.mono hPhiU ((AC.anc_viableAncestor ell.frame L').trans hLB)).trans hXD

/-- Non-current live read-point locks descend from an earlier clean raw write. -/
theorem vote_old_lock_source_before_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {j u : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y j ell e) (hes : e.msg.slot = u)
    (hR : drainTime sp a ≤ sp.ts u)
    {l : AC.Lock} (hl : l ∈ e.readPoint.locks) (hne : l.slot ≠ u)
    (hlive : sp.slot (tr.time j) ≤ l.slot + sp.k)
    {L : AC.Blk sp.n (List (FG.Att sp.n))}
    (hL : L ∈ ell.frame.tree) (hLr : L.root = l.block) :
    ∃ r D, r < j ∧ cleanLabel sp a + sp.k + 2 ≤ l.slot ∧ l.slot < u ∧
      y ∈ H (tr.time r) ∧
      ((∃ CV, AC.FastLockAt tr.projAC y r l.slot D CV) ∨
        AC.SlowLockAt tr.projAC y r l.slot D) ∧
      Anc (tr.HonestBlocksAt H) (ell.frame.viableAncestor L) D :=
  vote_old_lock_source_before_atWith
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl)
    hy hc hes hR hl hne hlive hL hLr

end Consensus.Goldilocks.Healing.Growing.ProposalImpl

end
