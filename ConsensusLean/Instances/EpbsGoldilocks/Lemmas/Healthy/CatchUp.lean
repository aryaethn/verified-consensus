module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

/-! # Healthy catch-up: honest readers are awake since the healthy start

Under Healthy from `g`, every validator honest at a represented time `u` has been awake
throughout `[max g 0, u]`: honesty at `u` is honesty at every earlier time, and Healthy
participation wakes every honest validator from `max g 0` on. So under `AlignedStart` of slot `s`
an honest reader at `u ≥ ts(s)` has been awake since a time at most `ts(s)`, which is the
catch-up hypothesis G3's `HonestRead` reader needs in place of `ReadyRead`. Once
`u ≥ max g 0 + cDur + 1` (with `cDur = 19ΔAC`) the reader is ready outright. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest reader under Healthy has been awake since the healthy start.** -/
theorem awake_since_of_healthy {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {v : V} {u : Time} (h : HonestRead r v u) :
    ((epbsSystem ep V).pt r).AwakeOnClosed v (max g 0) u := by
  intro w hw hwu
  refine hH.2.1.2 v w hw (hwu.trans h.2.1) ?_
  intro hf
  exact h.2.2.1 (((epbsSystem ep V).pt r).faultyAt_mono hwu hf)

/-- **An honest reader under Healthy is ready once the catch-up has elapsed since the healthy
start.** -/
theorem readyRead_of_healthy {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {v : V} {u : Time} (h : HonestRead r v u)
    (hu : max g 0 + (epbsSystem ep V).cDur (epbsContract ep) r + 1 ≤ u) :
    ReadyRead ep r v u := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun w hw hwu => awake_since_of_healthy hH h w ?_ hwu⟩
  have hgu : g ≤ u - (epbsSystem ep V).cDur (epbsContract ep) r - 1 := by
    rw [sub_sub, le_sub_iff_add_le, ← add_assoc]
    exact (add_le_add (add_le_add (le_max_left g 0) le_rfl) le_rfl).trans hu
  exact le_trans (max_le (le_max_of_le_right hgu) (le_max_left _ _)) hw

/-- **The catch-up under an aligned start.** Under `AlignedStart` of slot `s`, an honest reader at
a time `u` has been awake since a time at most `max (ts(s) − ΔAC) 0`, and is ready once
`u ≥ ts(s) + 19ΔAC + 1`. -/
theorem catchUp_of_alignedStart {s : Nat} (hA : AlignedStart ep r s) {v : V} {u : Time}
    (h : HonestRead r v u) :
    ((epbsSystem ep V).pt r).AwakeOnClosed v (max (4 * r.1.ΔAC * s - r.1.ΔAC) 0) u ∧
      (4 * r.1.ΔAC * s + 19 * r.1.ΔAC + 1 ≤ u → ReadyRead ep r v u) := by
  obtain ⟨⟨g, hg, hH⟩, -⟩ := hA
  have hle : max g 0 ≤ max (4 * r.1.ΔAC * s - r.1.ΔAC) 0 := max_le_max hg le_rfl
  refine ⟨fun w hw hwu => awake_since_of_healthy hH h w (hle.trans hw) hwu, fun hu => ?_⟩
  refine readyRead_of_healthy hH h ?_
  have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
  have hΔ := r.1.ΔAC_pos
  have hs : (0 : Time) ≤ 4 * r.1.ΔAC * s :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  rw [hc]
  have h1 : max g 0 ≤ 4 * r.1.ΔAC * s := max_le (hg.trans (sub_le_self _ hΔ.le)) hs
  calc max g 0 + 19 * r.1.ΔAC + 1 ≤ 4 * r.1.ΔAC * s + 19 * r.1.ΔAC + 1 := by
        gcongr
    _ ≤ u := hu

end Consensus.EpbsGoldilocks

end
