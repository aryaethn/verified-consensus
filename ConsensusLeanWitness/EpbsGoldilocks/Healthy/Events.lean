module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Aligned

@[expose] public section

/-! # Healthy kit: the events of one time

`evs z` are the events of time `z + 1`; the `k`-th of them is event `cutH z + k` of HK
(`esH_at`), with the world before it `simW (worldH z) ((evs z).take k)` (`simW_at`). Reads of a
single delivery are then decided on one time unit of the run. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The events of time `z + 1`. -/
noncomputable def evs (z : Nat) : List Ev := (genT (worldH z) ((z + 1 : Nat) : Time)).2

/-- The `k`-th event of time `z + 1`. -/
noncomputable def evAt (z k : Nat) : Ev := ((evs z)[k]?).getD (.tick v0 0)

variable {hz : Nat}

theorem esH_split2 {z : Nat} (hzz : z < hz) :
    ∃ rest, esOf hz = (gen w0 (timesTo z)).2 ++ (evs z ++ rest) := by
  let W := (gen w0 (timesTo z)).1
  let t : Time := ((z + 1 : Nat) : Time)
  refine ⟨(gen (genT W t).1
    (((List.range (hz - 1 - z)).map (fun k => z + 2 + k)).map Int.ofNat)).2, ?_⟩
  unfold esOf
  rw [range_split hzz, gen_append]
  simp only [gen]
  rfl

theorem esH_at {z k : Nat} (hzz : z < hz) (hk : k < (evs z).length) :
    (esOf hz)[cutH z + k]? = some (evAt z k) := by
  obtain ⟨rest, he⟩ := esH_split2 hzz
  have hk' : (evs z)[k]? = some (evAt z k) := by
    unfold evAt; rw [List.getElem?_eq_getElem hk]; rfl
  rw [he, List.getElem?_append_right (by unfold cutH; omega)]
  unfold cutH
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hk]
  exact hk'

theorem simW_at {z k : Nat} (hzz : z < hz) (hk : k ≤ (evs z).length) :
    simW w0 ((esOf hz).take (cutH z + k)) = simW (worldH z) ((evs z).take k) := by
  obtain ⟨rest, he⟩ := esH_split2 hzz
  rw [he, List.take_append]
  unfold cutH
  rw [List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.take_append_of_le_length hk,
    simW_append, gen_sim]
  rfl

/-- Whether an event is a send slot of `v` at `u`: its tick or a delivery to it. -/
def sendsB (v : VH) (u : Time) : Ev → Bool
  | .tick w t => w == v && t == u
  | .deliver w _ t => w == v && t == u
  | .restart _ _ => false

theorem sendsAt_of {i : Nat} {e : Ev} (he : (esOf hz)[i]? = some e) {v : VH} {u : Time}
    (hs : sendsB v u e = true) : (RHof hz).2.SendsAt v i u := by
  change (runH (esOf hz) hz).events[i]? = _ ∨ ∃ o, (runH (esOf hz) hz).events[i]? = _
  change (esOf hz)[i]? = _ ∨ ∃ o, (esOf hz)[i]? = _
  rw [he]
  cases e with
  | tick w t =>
    simp only [sendsB, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, rfl⟩ := hs; exact Or.inl rfl
  | deliver w o t =>
    simp only [sendsB, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, rfl⟩ := hs; exact Or.inr ⟨o, rfl⟩
  | restart w t => cases hs

theorem talliesAt_at (h : HKOkOf hz) {z k : Nat} (hzz : z < hz) (hk : k < (evs z).length)
    (v : VH) : Reads.talliesAt (RHof hz) v (cutH z + k) =
      talW (simW (worldH z) ((evs z).take k)) (evAt z k) v := by
  rw [talliesAt_eq h (esH_at hzz hk), simW_at hzz hk.le]

theorem releasesAt_at (h : HKOkOf hz) {z k : Nat} (hzz : z < hz) (hk : k < (evs z).length) :
    (RHof hz).2.releasesAt (cutH z + k) =
      (stepE (simW (worldH z) ((evs z).take k)) (evAt z k)).2 := by
  change (runH (esOf hz) hz).releasesAt _ = _
  rw [releasesAt_sim h.1 (esH_at hzz hk), simW_at hzz hk.le]

end Consensus.EpbsGoldilocks.Healthy

end
