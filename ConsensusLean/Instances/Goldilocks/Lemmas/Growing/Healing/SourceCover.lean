module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCoverDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.OldSources
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # High reports under the high-source cover -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {g ΔF a b : Time} {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {hold : Time}

/-- A high report is a stored high origin, or on the healed chain under the cover. -/
theorem ResetPremisesUpTo.high_source_cover_at
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {z : Fin sp.n} {r : Nat} (hzz : z ∈ H (max (cutZ sp.toParams g) (tr.time r)))
    {ell : ACLabel (goldilocksNode sp)} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hrep : AC.ToFGAt tr.projAC z r ell C) (hrb : tr.time r ≤ b)
    (hhC : HZ tr H g + 1 ≤ ((tr.state z r).fg.σ C.root).h) :
    (∃ io < r, ∃ jo O D CV, HighOrigin tr H g z io jo O ∧ tr.time io ≤ b ∧
        AC.FastLockAt tr.projAC z io jo D CV ∧ Anc (tr.HonestBlocksAt H) C O ∧
        Anc (tr.HonestBlocksAt H) O D) ∨
    (HighSourceCover tr H g a b ∧
      Compose.Growing.OnHealedChain tr H g (healedLockFloor sp a) (healedOriginFloor sp a) C
        b) := by
  by_cases hq : ∀ D, sp.deepDepth = some D → tr.time r ≤ cutZ sp.toParams g + 4 * D * sp.Δ
  · exact Or.inl (hp.high_report_origin_of_quarantine_at hzz hrep hrb hhC hq)
  right
  push Not at hq
  obtain ⟨D, hD, hlt⟩ := hq
  rcases hp.deepCover D hD with hbq | hc
  · exact absurd (hrb.trans hbq) (not_le.2 hlt)
  have hdrain : drainTime sp a ≤ tr.time r := by
    linarith [hc.drain_le D hD, sp.toParams.hΔ]
  have hz := hp.run.antitone (le_max_right _ _) hzz
  have ha0 : 0 ≤ a := by
    linarith [lt_cutZ sp g, AC.gbar_nonneg g, hp.cutZ_lt_reset_at, sp.toParams.hΔ]
  have haR : a ≤ drainTime sp a := by
    have ha' : a < sp.ts ((sp.slot a : Int) + 1) := not_le.1 fun h => by
      have := (AC.ts_le_iff_le_slot sp ha0 _).1 h
      omega
    apply ha'.le.trans
    rw [drainTime_eq]
    exact (AC.ts_le_iff sp).2 (by push_cast; omega)
  obtain hf | hf := ProposalImpl.finalized_below_high_origin_or_covered_at hp hz
    (haR.trans hdrain) hrb
  · obtain ⟨x, i, j, O, ho, _, hib, hFO⟩ := hf
    exact ⟨hc, Compose.Growing.deep_source_on_healed_chain_at hp.run hp.noColl hz hdrain hrb
      (Compose.Growing.onHealedChain_iff.2 ⟨O, j, .of_high hib ho, hFO⟩) hrep⟩
  · obtain ⟨_, O, j, hO, _, hFO⟩ := coveredUpTo_iff.1 hf
    exact ⟨hc, Compose.Growing.deep_source_on_healed_chain_at hp.run hp.noColl hz hdrain hrb
      (Compose.Growing.onHealedChain_iff.2 ⟨O, j, hO, hFO⟩) hrep⟩

/-- A high report is below a stored high origin, or on the healed chain under the cover. -/
theorem ResetPremisesUpTo.high_or_covered_at
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {z : Fin sp.n} {r : Nat} (hzz : z ∈ H (max (cutZ sp.toParams g) (tr.time r)))
    {ell : ACLabel (goldilocksNode sp)} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hrep : AC.ToFGAt tr.projAC z r ell C) (hrb : tr.time r ≤ b)
    (hhC : HZ tr H g + 1 ≤ ((tr.state z r).fg.σ C.root).h) :
    HighOrCovered tr H g a b C := by
  apply highOrCovered_iff.2
  rcases hp.high_source_cover_at hzz hrep hrb hhC with
    ⟨_, _, _, O, _, _, ho, hiob, _, hCO, _⟩ | hc
  · exact Or.inl ⟨z, _, _, O, ho, hiob, hCO⟩
  · exact Or.inr hc

end Consensus.Goldilocks.Healing.Growing

end
