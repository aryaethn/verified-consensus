module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the old origins of a slot

The old origins of slot `s` (`OldOrigin`, by nodes honest at their event): the origins a
slot-`s` proposal's walk passes, and their placement within a horizon containing `t_s`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- **The old origins of slot `s`**: the regular origins of labels at most `s − 2` and the
optimistic origins of labels at most `s − 1`, each by a node honest at its event. -/
def OldOrigin (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (s : Nat)
    (O : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  ∃ x k m CV, x ∈ H (tr.time k) ∧ ((AC.ResultAt tr.projAC x k m O CV ∧ m + 2 ≤ s) ∨
    (AC.OptimisticLockAt tr.projAC x k m O CV ∧ m + 1 ≤ s))

theorem oldOrigin_iff {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} : OldOrigin tr H s O ↔
    ∃ x k m CV, x ∈ H (tr.time k) ∧ ((AC.ResultAt tr.projAC x k m O CV ∧ m + 2 ≤ s) ∨
      (AC.OptimisticLockAt tr.projAC x k m O CV ∧ m + 1 ≤ s)) := Iff.rfl

/-- **The old origins of slot `s` of label at least `ρ`**: those of `OldOrigin` whose label is
`≥ ρ` (all of them at `ρ = 0`). -/
def OldOriginAbove (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (ρ s : Nat)
    (O : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  ∃ x k m CV, x ∈ H (tr.time k) ∧ ρ ≤ m ∧ ((AC.ResultAt tr.projAC x k m O CV ∧ m + 2 ≤ s) ∨
    (AC.OptimisticLockAt tr.projAC x k m O CV ∧ m + 1 ≤ s))

theorem oldOriginAbove_iff {ρ s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} :
    OldOriginAbove tr H ρ s O ↔ ∃ x k m CV, x ∈ H (tr.time k) ∧ ρ ≤ m ∧
      ((AC.ResultAt tr.projAC x k m O CV ∧ m + 2 ≤ s) ∨
        (AC.OptimisticLockAt tr.projAC x k m O CV ∧ m + 1 ≤ s)) := Iff.rfl

/-- The old origins are those above `0`. -/
theorem oldOrigin_iff_above {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} :
    OldOrigin tr H s O ↔ OldOriginAbove tr H 0 s O := by
  rw [oldOrigin_iff, oldOriginAbove_iff]
  exact ⟨fun ⟨x, k, m, CV, hx, h⟩ => ⟨x, k, m, CV, hx, Nat.zero_le _, h⟩,
    fun ⟨x, k, m, CV, hx, _, h⟩ => ⟨x, k, m, CV, hx, h⟩⟩

/-- Old origins of label at least `ρ` are within every horizon containing the slot's proposal
time, over selected execution. -/
theorem OldOriginAbove.within_with {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {ini}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {ρ s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {b : Time}
    (h : OldOriginAbove tr H ρ s O) (hb : sp.ts s ≤ b) :
    ∃ m < s, ρ ≤ m ∧ OriginWithin tr H O m b := by
  obtain ⟨x, k, m, CV, hx, hρ, ⟨hR, hm⟩ | ⟨hO, hm⟩⟩ := oldOriginAbove_iff.1 h
  · refine ⟨m, by omega, hρ, originWithin_iff.2 ⟨x, k, CV, hx, ?_, Or.inl hR⟩⟩
    obtain ⟨ℓ, hu, _⟩ := hR
    have ht : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
    have hs : (m : Int) + 2 ≤ s := by exact_mod_cast hm
    have hΔ := sp.toParams.hΔ
    simp only [ACParams.ts] at hb ht
    linarith only [hb, ht, sp.toParams.hΔ, mul_le_mul_of_nonneg_left hs sp.toParams.hΔ.le]
  · refine ⟨m, by omega, hρ, originWithin_iff.2 ⟨x, k, CV, hx, ?_, Or.inr hO⟩⟩
    obtain ⟨ℓ, A, _, hs, _⟩ := hO
    change sp.slot (tr.time k) = m at hs
    have ht : tr.time k < sp.ts s := by
      by_contra ht
      have hle := (AC.ts_le_iff_le_slot sp (run.time_nonneg k) (s : Int)).1 (le_of_not_gt ht)
      rw [hs] at hle
      omega
    exact ht.le.trans hb

/-- Old origins of label at least `ρ` are within every horizon containing the slot's proposal
time. -/
theorem OldOriginAbove.within {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {ρ s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {b : Time}
    (h : OldOriginAbove tr H ρ s O) (hb : sp.ts s ≤ b) :
    ∃ m < s, ρ ≤ m ∧ OriginWithin tr H O m b :=
  h.within_with hrun hb

/-- Old origins are within every horizon containing the slot's proposal time, over selected
execution. -/
theorem OldOrigin.within_with {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {ini}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {b : Time}
    (h : OldOrigin tr H s O) (hb : sp.ts s ≤ b) :
    ∃ m < s, OriginWithin tr H O m b :=
  let ⟨m, hm, _, hO⟩ := (oldOrigin_iff_above.1 h).within_with run hb
  ⟨m, hm, hO⟩

/-- Old origins are within every horizon containing the slot's proposal time. -/
theorem OldOrigin.within {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {b : Time}
    (h : OldOrigin tr H s O) (hb : sp.ts s ≤ b) :
    ∃ m < s, OriginWithin tr H O m b :=
  h.within_with hrun hb

end Consensus.Goldilocks.Compose.Growing

end
