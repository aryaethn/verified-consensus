module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Reads

@[expose] public section

/-! # Healthy kit: single events of HK

Each time `z + 1 ≤ hz` opens with `v0`'s tick, then `v1`'s (`esH_ticks`). The reads of one event
(`Reads.atCut`, `Reads.talliesAt`, `releasesAt`) are those of the symbolic world before it and the
one symbolic step (`atCut_eq`, `talliesAt_eq`), so the bundles decide them on that step alone. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

variable {hz : Nat}

theorem genT_events (w : Wd) (t : Time) :
    (genT w t).2 = .tick 0 t :: .tick 1 t :: ((genT w t).2.drop 2) := rfl

theorem range_split {z : Nat} (hzz : z < hz) : (List.range (hz + 1)).map Int.ofNat = timesTo z ++
    (((z + 1 : Nat) : Time) ::
      ((List.range (hz - 1 - z)).map (fun k => z + 2 + k)).map Int.ofNat) := by
  unfold timesTo
  have h19 : hz + 1 = (z + 1) + ((hz - 1 - z) + 1) := by omega
  rw [h19, List.range_add, List.map_append]
  congr 1
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left; intro a _; congr 1; omega

/-- The first two events after the cut of time `z` are the ticks of time `z + 1`. -/
theorem esH_ticks {z : Nat} (hzz : z < hz) : ∃ rest, esOf hz = (gen w0 (timesTo z)).2 ++
    (.tick 0 ((z + 1 : Nat) : Time) :: .tick 1 ((z + 1 : Nat) : Time) :: rest) := by
  let W := (gen w0 (timesTo z)).1
  let t : Time := ((z + 1 : Nat) : Time)
  refine ⟨(genT W t).2.drop 2 ++
    (gen (genT W t).1 (((List.range (hz - 1 - z)).map (fun k => z + 2 + k)).map Int.ofNat)).2, ?_⟩
  unfold esOf
  rw [range_split hzz, gen_append]
  simp only [gen]
  rw [genT_events]
  rfl

theorem esH_tick0 {z : Nat} (hzz : z < hz) :
    (esOf hz)[cutH z]? = some (.tick 0 ((z + 1 : Nat) : Time)) := by
  obtain ⟨rest, he⟩ := esH_ticks hzz
  rw [he]; unfold cutH; simp

theorem esH_tick1 {z : Nat} (hzz : z < hz) :
    (esOf hz)[cutH z + 1]? = some (.tick 1 ((z + 1 : Nat) : Time)) := by
  obtain ⟨rest, he⟩ := esH_ticks hzz
  rw [he]; unfold cutH; simp

theorem simW_take_succ {i : Nat} {e : Ev} (he : (esOf hz)[i]? = some e) :
    simW w0 ((esOf hz).take (i + 1)) = (stepE (simW w0 ((esOf hz).take i)) e).1 := by
  rw [List.take_add_one, he, Option.toList_some, simW_append]; rfl

theorem simW_tick0 {z : Nat} (hzz : z < hz) :
    simW w0 ((esOf hz).take (cutH z + 1)) =
      (stepE (worldH z) (.tick 0 ((z + 1 : Nat) : Time))).1 := by
  rw [simW_take_succ (esH_tick0 hzz), simW_cutH (by omega)]

theorem atCut_eq (h : HKOkOf hz) (v : VH) (i : Nat) :
    Reads.atCut (RHof hz) v i =
      (simW w0 ((esOf hz).take i) v).S.loc (simW w0 ((esOf hz).take i) v).rc := by
  change ((runH (esOf hz) hz).stateBefore i v).st = _
  rw [stateBefore_hk h]; rfl

/-- The tallies an event adds at `v`, in execution order. -/
noncomputable def talW (w : Wd) (e : Ev) (v : VH) : List (Tally spH.n) :=
  let pre := (w v).S.ac.tallies
  let post := ((stepE w e).1 v).S.ac.tallies
  (post.take (post.length - pre.length)).reverse

theorem talliesAt_eq (h : HKOkOf hz) {i : Nat} {e : Ev} (he : (esOf hz)[i]? = some e) (v : VH) :
    Reads.talliesAt (RHof hz) v i = talW (simW w0 ((esOf hz).take i)) e v := by
  unfold Reads.talliesAt
  rw [atCut_eq h, atCut_eq h, simW_take_succ he]
  rfl

end Consensus.EpbsGoldilocks.Healthy

end
