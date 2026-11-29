module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Resolution, latest-view windows and head-score properties -/

namespace Consensus.Goldilocks.AC

variable {n : Nat} {FGP : Type}

/-- Resolution below a cutoff supplies a timely head and both timely stamps. -/
theorem resolutionTime_elim {A : ACState n} {Φ : Frm n FGP} {v : Vote n} {T : ETime}
    (h : resolutionTime A Φ v < T) :
    (∃ H ∈ Φ.tree, H.root = v.head ∧ H.slot ≤ v.slot) ∧
      resolutionTime A Φ v = max (A.voteStamp v) (A.blockStamp v.head) ∧
      A.voteStamp v < T ∧ A.blockStamp v.head < T := by
  unfold resolutionTime at h
  split at h
  · exact (not_lt_of_ge le_top h).elim
  · rename_i H hl
    obtain ⟨hH, hr⟩ := lookup_eq_some hl
    split_ifs at h with hs
    · exact (not_lt_of_ge le_top h).elim
    · exact ⟨⟨H, hH, hr, Nat.le_of_not_gt hs⟩,
        by simp only [resolutionTime, hl, ite_eq_right hs], max_lt_iff.mp h⟩

/-- In a well-formed frame, timely stamps and a timely head suffice for resolution. -/
theorem resolutionTime_lt_iff {A : ACState n} {Φ : Frm n FGP} (hΦ : FrameOK Φ)
    {v : Vote n} {T : ETime} : resolutionTime A Φ v < T ↔
      (∃ H ∈ Φ.tree, H.root = v.head ∧ H.slot ≤ v.slot) ∧
      A.voteStamp v < T ∧ A.blockStamp v.head < T := by
  refine ⟨fun h => ⟨(resolutionTime_elim h).1, (resolutionTime_elim h).2.2⟩, ?_⟩
  rintro ⟨⟨H, hH, hr, hs⟩, hv, hb⟩
  unfold resolutionTime
  split
  · rename_i hl
    exact absurd ⟨H, hH, hr⟩ (lookup_eq_none hl)
  · rename_i H' hl
    obtain ⟨hH', hr'⟩ := lookup_eq_some hl
    have he := hΦ.coherent.1 hH' hH (hr'.trans hr.symm)
    subst H'
    simp only [ite_eq_right (Nat.not_lt.mpr hs)]
    exact max_lt hv hb

/-- A head from a later slot cannot resolve. -/
theorem resolutionTime_eq_top_of_slot_lt {A : ACState n} {Φ : Frm n FGP}
    (hΦ : FrameOK Φ) {v : Vote n} {H : Blk n FGP} (hH : H ∈ Φ.tree)
    (hr : H.root = v.head) (hs : v.slot < H.slot) : resolutionTime A Φ v = ⊤ := by
  by_contra h
  obtain ⟨⟨H', hH', hr', hs'⟩, -⟩ := resolutionTime_elim (lt_top_iff_ne_top.mpr h)
  have := hΦ.coherent.1 hH' hH (hr'.trans hr.symm)
  subst H'
  omega

variable (sp : ACParams)

/-- The latest label is characterised by its half-open vote window. -/
theorem latestView_snd_eq_iff {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    (ht0 : 0 ≤ t) {L : Int} : (latestView sp A Φ t).2 = L ↔
      sp.ts L + 2 * sp.Δ ≤ t ∧ t < sp.ts L + 6 * sp.Δ := by
  have hlo := (ts_le_iff_le_slot sp ht0 (sp.slot t)).mpr le_rfl
  have hhi : t < sp.ts ((sp.slot t : Int) + 1) :=
    lt_of_not_ge (fun h => by have := (ts_le_iff_le_slot sp ht0 _).mp h; omega)
  have hΔ := sp.toParams.hΔ
  simp only [latestView]
  split_ifs with h
  · constructor
    · rintro rfl
      refine ⟨h, ?_⟩
      simp only [ACParams.ts] at hhi ⊢
      nlinarith
    · rintro ⟨hl, hu⟩
      have hl' : L ≤ sp.slot t := (ts_le_iff_le_slot sp ht0 L).mp (by linarith)
      by_contra hn
      have hL : L + 1 ≤ sp.slot t := by omega
      have hmul := mul_le_mul_of_nonneg_left hL (four_delta_pos sp).le
      simp only [ACParams.ts] at h hu
      nlinarith
  · constructor
    · rintro rfl
      simp only [ACParams.ts] at hlo h ⊢
      constructor <;> nlinarith
    · rintro ⟨hl, hu⟩
      have hl' : L ≤ sp.slot t := (ts_le_iff_le_slot sp ht0 L).mp (by linarith)
      have hne : L ≠ sp.slot t := by intro he; rw [he] at hl; exact h hl
      have hL : L + 1 ≤ sp.slot t := by omega
      by_contra hn
      have hL' : L + 2 ≤ sp.slot t := by omega
      have hmul := mul_le_mul_of_nonneg_left hL' (four_delta_pos sp).le
      simp only [ACParams.ts] at hlo hu
      nlinarith

/-- Scores agree whenever their equivocators and supporters agree. -/
theorem headScore_congr {Φ Ψ : Frm sp.n FGP} {V W : View sp.n} {s s' : Int}
    {B C : Blk sp.n FGP} (he : equivocators V.votes = equivocators W.votes)
    (hs : supporters Φ V s B = supporters Ψ W s' C) :
    headScore sp Φ V s B = headScore sp Ψ W s' C := by
  simp only [headScore, he, hs]

/-- Every supporter contributes to the head score. -/
theorem supporters_ncard_le_headScore {Φ : Frm sp.n FGP} {V : View sp.n} {s : Int}
    {B : Blk sp.n FGP} : (supporters Φ V s B).ncard ≤ headScore sp Φ V s B := by
  simp only [headScore]
  omega

/-- Comparing blocks in one view cancels the common equivocator contribution. -/
theorem headScore_lt_headScore_iff {Φ : Frm sp.n FGP} {V : View sp.n} {s : Int}
    {B C : Blk sp.n FGP} : headScore sp Φ V s B < headScore sp Φ V s C ↔
      (supporters Φ V s B).ncard < (supporters Φ V s C).ncard := by
  simp only [headScore, Nat.add_lt_add_iff_left]

end Consensus.Goldilocks.AC

end
