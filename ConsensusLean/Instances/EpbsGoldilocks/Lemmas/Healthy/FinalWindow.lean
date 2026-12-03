module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.FinalHealHorizon
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section

/-! # Timing of the four final-window duties

Progress supplies duties, not proposals. The last duty leaves a full AC delay before
the read deadline, so all four proposer honesty holds are unclamped.
-/

namespace Consensus.EpbsGoldilocks

open Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

private def finalRecurrence (ep : EpbsParams) (X : ℕ+) : Recurrence :=
  ⟨⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩, X, 1⟩

private theorem finalRecurrence_len (X : ℕ+) : (finalRecurrence ep X).len = X + 3 * ep.fgSlots := by
  unfold finalRecurrence Recurrence.len Pattern.span
  have h₂ : 2 * ep.fgSlots ≤ 3 * ep.fgSlots := by omega
  have h₁ : ep.fgSlots ≤ 3 * ep.fgSlots := by omega
  simp [max_eq_right h₂, max_eq_right h₁]

/-- The final recurrence yields four duties strictly after the query. Every selected key
is ready at its anchor and remains honest a full AC delay after it. -/
theorem final_window_duties {X : ℕ+} {start t stop : Time}
    (hprog : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) .final X start stop r)
    (ht : max start 0 ≤ t)
    (hstop : t + (epbsSystem ep V).lat (epbsContract ep) .final X r ≤ stop)
    (hhor : t + (epbsSystem ep V).lat (epbsContract ep) .final X r ≤ r.2.horizon) :
    ∃ s : Nat, t < slotStart r s ∧
      slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤
        t + (epbsSystem ep V).lat (epbsContract ep) .final X r ∧
      ∀ j : Fin 4, let u := s + (j : Nat) * ep.fgSlots
        (r.2.sel (.proposer u)).Nonempty ∧
          ∀ k ∈ r.2.sel (.proposer u), ReadyRead ep r (r.2.key k) (slotStart r u) ∧
            r.2.point.HonestAt (r.2.key k) (slotStart r u + r.1.ΔAC) := by
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  let G : TimeGrid := ⟨4 * Δ, Int.mul_pos (by decide) hΔ⟩
  let ρ := finalRecurrence ep X
  have hgrid (s : Nat) : G.slotTime s = slotStart r s := by
    change (s : Time) * (4 * Δ) = 4 * Δ * s
    exact mul_comm _ _
  have hlat : (epbsSystem ep V).lat (epbsContract ep) .final X r =
      (ρ.len : Time) * G.slotLen + Δ := by
    change ((4 * ((X : Nat) + 3 * ep.fgSlots) + 1 : Nat) : Time) * Δ =
      (ρ.len : Time) * (4 * Δ) + Δ
    rw [finalRecurrence_len]
    push_cast
    ring
  have hrec : PatternRecurrence r.2.point r.2.key (fun s => r.2.sel (.proposer s)) G ρ
      ((epbsSystem ep V).cDur (epbsContract ep) r) start stop := hprog
  have hdeadline := hhor
  rw [hlat] at hstop hhor
  have hfit : t + (ρ.len : Time) * G.slotLen ≤ t + ((ρ.len : Time) * G.slotLen + Δ) :=
    add_le_add_right (le_add_of_nonneg_right hΔ.le) t
  obtain ⟨s, hs, hgap, hready⟩ := hrec t ht (hfit.trans hstop) (hfit.trans hhor)
  have hlast : G.slotTime (s + 3 * ep.fgSlots) + Δ ≤
      t + (epbsSystem ep V).lat (epbsContract ep) .final X r := by
    rw [hlat, finalRecurrence_len]
    change (s : Time) * (4 * Δ) ≤ t + (X : Nat) * (4 * Δ) at hgap
    change ((s + 3 * ep.fgSlots : Nat) : Time) * (4 * Δ) + Δ ≤
      t + ((((X : Nat) + 3 * ep.fgSlots : Nat) : Time) * (4 * Δ) + Δ)
    push_cast
    linarith only [hgap]
  refine ⟨s, (hgrid s) ▸ hs, (hgrid _) ▸ hlast, ?_⟩
  intro j
  have hj : (j : Nat) * ep.fgSlots ∈ ρ.pattern.offsets := by
    fin_cases j <;> simp [ρ, finalRecurrence]
  obtain ⟨hne, hk⟩ := hready _ hj
  refine ⟨hne, fun k hks => ?_⟩
  obtain ⟨hr, hh⟩ := hk k hks
  let u := s + (j : Nat) * ep.fgSlots
  have hu : u ≤ s + 3 * ep.fgSlots := Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by have := j.isLt; omega)) _
  have hmono : G.slotTime u ≤ G.slotTime (s + 3 * ep.fgSlots) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hu) G.slotLen_pos.le
  have huH : G.slotTime u + Δ ≤ r.2.horizon :=
    (add_le_add_left hmono Δ).trans (hlast.trans hdeadline)
  change r.2.point.HonestAt (r.2.key k) (min (G.slotTime u + 1 * Δ) r.2.horizon) at hh
  rw [one_mul, min_eq_left huH, hgrid] at hh
  have hu0 : 0 ≤ G.slotTime u := mul_nonneg (Int.natCast_nonneg _) G.slotLen_pos.le
  have hub : G.slotTime u ≤ r.2.horizon := le_trans (le_add_of_nonneg_right hΔ.le) huH
  exact ⟨⟨(hgrid u) ▸ hu0, (hgrid u) ▸ hub, (hgrid u) ▸ hr⟩, hh⟩

/-- The first final query leaves room for the reset budget extended by the
ProtocolBlocks horizon reserve of `12 * fgSlots - 2` delays. -/
theorem final_reset_horizon_fit (X : ℕ+) (g : Time) (hspan : 3 * ep.fgSlots ≤ ep.timeout) :
    (epbsSystem ep V).ready (epbsContract ep) g r +
        ((resetCoeff ep X : Time) + (12 * (ep.fgSlots : Time) - 2)) * r.1.ΔAC ≤
      (epbsSystem ep V).heal (epbsContract ep) .final X g r := by
  have hspan' : 3 * (ep.fgSlots : Time) ≤ ep.timeout := by exact_mod_cast hspan
  have hfit := ProtocolBlocks.final_heal_horizon_fit
    (Ld := 2 * (ep.k : Time) + (X : Nat)) r.1.ΔAC_pos
    (Int.natCast_nonneg ep.k) (Int.natCast_nonneg (X : Nat)) hspan'
  have hcoeff : (resetCoeff ep X : Time) =
      16 * (2 * (ep.k : Time) + (X : Nat)) + 24 * ep.timeout + 24 * (X : Nat) + 40 := by
    unfold resetCoeff
    push_cast
    ring
  rw [hcoeff]
  change max g 0 + 19 * r.1.ΔAC + 1 + _ ≤ max g 0 +
    ((40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 : Nat) : Time) * r.1.ΔAC
  push_cast
  convert add_le_add_right hfit (max g 0 + 19 * r.1.ΔAC) using 1 <;> ring

end Consensus.EpbsGoldilocks

end
