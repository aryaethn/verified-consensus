module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions

public section

/-! # The Goldilocks AC tick schedule -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

open Classical in
/-- A joined node tries to vote at `ts + Δ` and confirms the previous slot at `ts + 2Δ`. -/
theorem acOnTick_eq_phases (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) :
    acOnTick sp self A Φ t =
      if ¬ joined sp A t then (A, [])
      else
        let s := sp.slot t
        let vote := if t = sp.ts s + sp.Δ then tryVote sp self A Φ t else (A, [])
        let post := if t = sp.ts s + 2 * sp.Δ ∧ 0 < s then
          updateConfirmation sp vote.1 Φ t (s - 1) else vote.1
        (post, vote.2) := by
  rfl

open Classical in
/-- The state effects are those of the enabled vote and confirmation phases. -/
theorem acOnTick_state_eq_phases (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acOnTick sp self A Φ t).1 =
      if ¬ joined sp A t then A
      else
        let s := sp.slot t
        let B := if t = sp.ts s + sp.Δ then (tryVote sp self A Φ t).1 else A
        if t = sp.ts s + 2 * sp.Δ ∧ 0 < s then
          updateConfirmation sp B Φ t (s - 1) else B := by
  rw [acOnTick_eq_phases]
  dsimp only
  split_ifs <;> rfl

open Classical in
/-- The confirmation phase does not contribute emissions. -/
theorem acOnTick_emissions_eq (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acOnTick sp self A Φ t).2 =
      if joined sp A t ∧ t = sp.ts (sp.slot t) + sp.Δ then (tryVote sp self A Φ t).2 else [] := by
  rw [acOnTick_eq_phases]
  by_cases hj : joined sp A t
  · rw [ite_eq_right (not_not.mpr hj)]
    dsimp only
    by_cases ht : t = sp.ts (sp.slot t) + sp.Δ
    · rw [ite_eq_left ht, ite_eq_left ⟨hj, ht⟩]
    · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.2)]
  · rw [ite_eq_left hj, ite_eq_right (fun h => hj h.1)]

/-- A tick with an emission is a joined node's voting-phase tick. -/
theorem acOnTick_vote_phase {self : Fin sp.n} {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} (h : (acOnTick sp self A Φ t).2 ≠ []) :
    joined sp A t ∧ t = sp.ts (sp.slot t) + sp.Δ := by
  by_contra hn
  exact h (by rw [acOnTick_emissions_eq, ite_eq_right hn])

end Consensus.Goldilocks.AC

end
