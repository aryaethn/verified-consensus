module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs

public section

/-! # The higher-report escape and slot induction under it

`HigherReportBy`: a node honest at its report and at `c_z` reports, by a horizon, a descendant
of a block at a strictly greater height. `extend_slots_or_escape` is the slot induction of the
post-drain renewal: a property of slot `u + 1`, carried from the slots `u + 1 … m` to `m + 1`
whenever the escape fails, holds through `N`, unless the escape holds. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g : Time}

/-- **The higher-report escape by `T`**: a node honest at its report and at `c_z` reports, by
`T`, a descendant of `P` at a strictly greater height than `P` (in its store at the report). -/
def HigherReportBy (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (g : Time)
    (P : AC.Blk sp.n (List (FG.Att sp.n))) (T : Time) : Prop :=
  ∃ x q e C, x ∈ H (max (cutZ sp.toParams g) (tr.time q)) ∧ AC.ToFGAt tr.projAC x q e C ∧
    tr.time q ≤ T ∧ Anc (tr.HonestBlocksAt H) P C ∧
    ((tr.state x q).fg.σ P.root).h < ((tr.state x q).fg.σ C.root).h

/-- `HigherReportBy` unfolded. -/
theorem higherReportBy_iff {P : AC.Blk sp.n (List (FG.Att sp.n))} {T : Time} :
    HigherReportBy tr H g P T ↔ ∃ x q e C, x ∈ H (max (cutZ sp.toParams g) (tr.time q)) ∧
      AC.ToFGAt tr.projAC x q e C ∧ tr.time q ≤ T ∧ Anc (tr.HonestBlocksAt H) P C ∧
      ((tr.state x q).fg.σ P.root).h < ((tr.state x q).fg.σ C.root).h :=
  Iff.rfl

/-- The escape persists to later horizons. -/
theorem HigherReportBy.mono {P : AC.Blk sp.n (List (FG.Att sp.n))} {T T' : Time}
    (h : HigherReportBy tr H g P T) (hT : T ≤ T') : HigherReportBy tr H g P T' :=
  let ⟨x, q, e, C, hx, hto, hq, hPC, hh⟩ := h
  ⟨x, q, e, C, hx, hto, hq.trans hT, hPC, hh⟩

/-- **Slot induction under an escape.** A property `V` of slot `u + 1` (when `u + 1 ≤ N`),
carried from the slots `u + 1 … m` to `m + 1 ≤ N` whenever the escape `E` fails, holds at every
slot from `u + 1` through `N`, or `E` holds. -/
theorem extend_slots_or_escape {E : Prop} {u N : Nat} {V : Nat → Prop}
    (base : u + 1 ≤ N → V (u + 1))
    (step : ¬E → ∀ m, u + 1 ≤ m → m + 1 ≤ N → (∀ s, u + 1 ≤ s → s ≤ m → V s) → V (m + 1)) :
    E ∨ ∀ r, u + 1 ≤ r → r ≤ N → V r := by
  by_cases hE : E
  · exact Or.inl hE
  refine Or.inr fun r hr => ?_
  suffices hall : r ≤ N → ∀ s, u + 1 ≤ s → s ≤ r → V s from fun hrN => hall hrN r hr le_rfl
  induction r, hr using Nat.le_induction with
  | base =>
    intro hN s hs1 hs2
    obtain rfl : s = u + 1 := by omega
    exact base hN
  | succ m hum ih =>
    intro hmN s hs1 hs2
    rcases Nat.lt_or_ge s (m + 1) with hlt | hge
    · exact ih (by omega) s hs1 (by omega)
    · obtain rfl : s = m + 1 := by omega
      exact step hE m hum hmN (ih (by omega))

end Consensus.Goldilocks.Healing.Growing

end
