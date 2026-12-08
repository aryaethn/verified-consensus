module
public import ConsensusLean.Spec.Blocks.Progress
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowPlacement

public section

/-! # Goldilocks Obligations: two-query placement of the seed and the window (route A)

Pure time and slot arithmetic on the results of `PatternRecurrence`. Query 1 at
`t₁ = max(max start 0, slotTime(u_min) − 1)` returns the seed slot `u ≥ u_min`; query 2 at `q`
returns the window start `s₀`. Under the placement condition `(P)`,
`t₁ + (gap + δt)·slotLen ≤ q + slotLen`, the seed is at least `δt` slots before the window:
`u + δt ≤ s₀`. Query 1 fits whenever query 2 fits.

No producer is assumed: the duties are `HonestReadyIn`, not proposals (duty → proposal is the
adapter's step). -/

namespace Consensus.Goldilocks.Obligations

open Consensus.Blocks

variable {V : Type} [Fintype V]

/-- `slotTime` is order-reflecting. -/
private theorem slot_le_of_slotTime_le (G : TimeGrid) {s s' : Slot}
    (h : G.slotTime s ≤ G.slotTime s') : s ≤ s' := by
  unfold TimeGrid.slotTime at h
  have := G.slotLen_pos
  have h' : (s : Int) ≤ s' := le_of_mul_le_mul_right h this
  exact_mod_cast h'

/-- **Query 1 fits when query 2 fits.** Under `(P)`, a pattern read from `t₁` ends by the end of
the pattern read from `q`. -/
private theorem query_one_fit (G : TimeGrid) (ρ : Recurrence) {δt : Nat} {t₁ q : Time}
    (hP : t₁ + (((ρ.gap : Nat) + δt : Nat) : Time) * G.slotLen ≤ q + G.slotLen) :
    t₁ + (ρ.len : Time) * G.slotLen ≤ q + (ρ.len : Time) * G.slotLen := by
  have hL := G.slotLen_pos
  have hg : (1 : Time) ≤ ((ρ.gap : Nat) : Time) := by exact_mod_cast ρ.gap.pos
  unfold Recurrence.len
  push_cast at hP ⊢
  linarith [mul_le_mul_of_nonneg_right hg hL.le, mul_nonneg (Int.natCast_nonneg δt) hL.le]

/-- **Two-query placement.** Query 1 at `t₁ = max(max start 0, slotTime(u_min) − 1)` gives a seed
slot `u ≥ u_min`, `0 < u`, strictly after `t₁` (`t₁ < slotTime u`), with its offset-0 duty; query 2
at `q ≥ max start 0` gives the window start `s₀` with all its duties. Under `(P)`, `u + δt ≤ s₀`;
the window's pattern ends by `q + len·slotLen`. Only the fit of query 2 is assumed
(`query_one_fit`). -/
theorem two_query_placement {p : EnvPoint V} {key : Fin (Fintype.card V) ≃ V}
    {sel : Slot → Finset (Fin (Fintype.card V))} {G : TimeGrid} {ρ : Recurrence}
    {c start stop : Time} (hrec : PatternRecurrence p key sel G ρ c start stop)
    (h0 : 0 ∈ ρ.pattern.offsets) {u_min δt : Nat} {q : Time}
    (hP : max (max start 0) (G.slotTime u_min - 1) +
      (((ρ.gap : Nat) + δt : Nat) : Time) * G.slotLen ≤ q + G.slotLen)
    (hq : max start 0 ≤ q) (hstop : q + (ρ.len : Time) * G.slotLen ≤ stop)
    (hhor : q + (ρ.len : Time) * G.slotLen ≤ p.horizon) :
    ∃ u s₀ : Slot, u_min ≤ u ∧ 0 < u ∧ u + δt ≤ s₀ ∧
      max (max start 0) (G.slotTime u_min - 1) < G.slotTime u ∧
      G.slotTime u ≤ max (max start 0) (G.slotTime u_min - 1) +
        ((ρ.gap : Nat) : Time) * G.slotLen ∧
      HonestReadyIn p key sel u c (G.slotTime u) ((ρ.hold : Time) * p.env.ΔAC) ∧
      q < G.slotTime s₀ ∧ G.slotTime s₀ ≤ q + ((ρ.gap : Nat) : Time) * G.slotLen ∧
      G.slotTime (s₀ + ρ.pattern.span) ≤ q + (ρ.len : Time) * G.slotLen ∧
      ∀ j ∈ ρ.pattern.offsets, HonestReadyIn p key sel (s₀ + j) c (G.slotTime (s₀ + j))
        ((ρ.hold : Time) * p.env.ΔAC) := by
  exact Consensus.ProtocolBlocks.two_query_placement hrec h0 hP hq hstop hhor

end Consensus.Goldilocks.Obligations

end
