module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Cmp

@[expose] public section

/-! # Healthy kit: HK is synchronous, Healthy from `0`, and Sleepy

No validator is ever faulty and both are always awake, so every validator is ready at every time
of `[0, 18]` (`readyRead_H`). Every release reaches the other node at its own time (`DelivAll`),
so every message an honest node sends is held by every node at the send time: HK is synchronous
(`psync_H`), Healthy from GST `0` (`healthy_H`) and Sleepy (`sleepy_H`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

variable {hz : Nat}

theorem honest_H (v : VH) (t : Time) : (RHof hz).2.point.HonestAt v t := Finset.notMem_empty _

theorem readyRead_H {v : VH} {t : Time} (h0 : 0 ≤ t) (h18 : t ≤ hz) : ReadyRead epH (RHof hz) v t :=
  ⟨h0, h18, honest_H v t, fun _ _ _ => rfl⟩

theorem honestRead_H' {v : VH} {t : Time} (h0 : 0 ≤ t) (h18 : t ≤ hz) : HonestRead (RHof hz) v t :=
  ⟨h0, h18, honest_H v t, fun _ _ _ => rfl⟩

theorem noWake_H (v : VH) (u : Time) : ¬ Wakes envH v u := fun hw => by cases hw.2

theorem other_ne {v w : VH} (h : w ≠ v) : w = other v := by
  revert v w; decide

theorem receives_H (h : HKOkOf hz) {v : VH} {o : PH.Object} {t : Time}
    (hr : (RHof hz).2.releases v o t) :
    (RHof hz).2.receives (other v) o t := by
  obtain ⟨i, hs, ho⟩ := hr
  have hmem : (v, t, o) ∈ relOf w0 (esOf hz) := by
    rcases hs with he | ⟨p, he⟩
    · exact mem_relOf_of h.1 he ho
    · exact mem_relOf_of h.1 he ho
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (h.2.2.2.2 _ hmem)
  exact ⟨j, hj⟩

/-- A message an honest node sends at `t` is held at every later `d` by every node. -/
theorem held_H (h : HKOkOf hz) (w : VH) (m : (epbsSystem epH VH).Obs) (v : VH) (t d : Time)
    (hm : ((epbsSystem epH VH).log (RHof hz)).sent v m t) (htd : t ≤ d) :
    CommLog.Held (RHof hz).2.point ((epbsSystem epH VH).log (RHof hz)) w m d := by
  obtain ⟨o, rfl, hr⟩ := hm
  refine ⟨t, htd, ?_, fun u _ _ => noWake_H w u⟩
  by_cases hw : w = v
  · subst hw; exact Or.inl ⟨o, rfl, hr⟩
  · rw [other_ne hw]; exact Or.inr ⟨o, rfl, receives_H h hr⟩

theorem psync_H (h : HKOkOf hz) (g : Time) :
    ((epbsSystem epH VH).log (RHof hz)).PSync (RHof hz).2.point g := by
  have hpos : ∀ a : Time, a ≤ max a g + 1 - 1 := fun a => by
    rw [Int.add_sub_cancel]; exact le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · intro v m t hs _ _ w a hta _ _ _ _
    exact held_H h w m v t _ hs (le_trans hta (hpos a))
  · intro v m t hs _ _ w a hta _ _ _ _
    exact held_H h w m v t _ hs (le_trans hta (hpos a))
  · intro u x τ _ _ _ hx; exact absurd hx List.not_mem_nil

theorem readyAt_H (p : EnvPoint VH) (hp : p.env = envH) (hf : ∀ u, p.faultyAt u = ∅)
    (c t : Time) : p.readyAt c t = Finset.univ := by
  classical
  ext v
  simp only [EnvPoint.readyAt, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨by simp [EnvPoint.HonestAt, hf], fun _ _ _ => by rw [hp]; rfl⟩

theorem healthy_H (h : HKOkOf hz) :
    (epbsSystem epH VH).Healthy (epbsProgress epH VH).toExternal (epbsContract epH) 0
      (RHof hz) := by
  refine ⟨psync_H h 0, ⟨?_, fun _ _ _ _ _ => rfl⟩, ?_, ?_⟩
  · change ((∅ : Finset VH).card : ℚ) < 1 / 3 * Fintype.card VH
    simp
  · change (1 : Time) ≤ ((4 * 2 - 6 : Nat) : Time) * 1; decide
  · intro t _ _ hK
    change (((∅ : Finset VH) ∩ _).card : ℚ) < 1 / 2 * _
    simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
    have := Finset.card_pos.2 hK
    positivity

theorem sleepy_H (h : HKOkOf hz) :
    (epbsSystem epH VH).Sleepy (epbsProgress epH VH).toExternal (epbsContract epH) (RHof hz) := by
  refine ⟨psync_H h 0, fun t _ _ => ?_, fun t _ _ hK => ?_⟩
  · unfold EnvPoint.ReadyAbove
    rw [readyAt_H _ rfl (fun _ => rfl)]
    change (1 / 2 : ℚ) * (((Finset.univ : Finset VH).card : ℕ) + ((∅ : Finset VH).card : ℕ) : ℚ) <
      (((Finset.univ : Finset VH).card : ℕ) : ℚ)
    simp
  · simp only [le_refl, ↓reduceIte]
    rw [readyAt_H _ rfl (fun _ => rfl), Finset.univ_inter]
    change (1 / 2 : ℚ) * ((_ + ((∅ : Finset VH) ∩ _).card : ℕ) : ℚ) < _
    simp only [Finset.empty_inter, Finset.card_empty, add_zero]
    have : (0 : ℚ) < _ := Nat.cast_pos.2 (Finset.card_pos.2 hK)
    rw [one_div_mul_eq_div]
    exact half_lt_self this

end Consensus.EpbsGoldilocks.Healthy

end
