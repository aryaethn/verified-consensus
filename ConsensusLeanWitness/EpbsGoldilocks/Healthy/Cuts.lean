module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HKRun

@[expose] public section

/-! # Healthy kit: the cuts at the end of each time

`cutH z` is the number of events of HK at times up to `z`; the world there is `worldH z`, the
generator's world after time `z` (`stateBefore_cutH`). With `EndOk`, part of the kernel check,
`cutH z` is the trace's end cut of `z` (`endCut_eq`), so `localAt` at `z` reads `worldH z`. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

theorem simW_append (w : Wd) (l₁ l₂ : List Ev) : simW w (l₁ ++ l₂) = simW (simW w l₁) l₂ :=
  List.foldl_append ..

theorem bfs_sim (t : Time) : ∀ (n : Nat) (w : Wd) (q : List (VH × PH.Object)),
    simW w (bfs t n w q).2 = (bfs t n w q).1
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | n + 1, w, (v, o) :: q => by
    simp only [bfs]
    rw [simW_cons]
    exact bfs_sim t n _ _

theorem genT_sim (w : Wd) (t : Time) : simW w (genT w t).2 = (genT w t).1 := by
  simp only [genT]
  rw [simW_cons, simW_cons]
  exact bfs_sim _ _ _ _

theorem gen_append (w : Wd) : ∀ (l₁ l₂ : List Time),
    gen w (l₁ ++ l₂) = ((gen (gen w l₁).1 l₂).1, (gen w l₁).2 ++ (gen (gen w l₁).1 l₂).2)
  | [], l₂ => by simp [gen]
  | t :: l₁, l₂ => by
    simp only [List.cons_append, gen]
    rw [gen_append _ l₁ l₂]
    simp [List.append_assoc]

theorem gen_sim : ∀ (w : Wd) (ts : List Time), simW w (gen w ts).2 = (gen w ts).1
  | _, [] => rfl
  | w, t :: ts => by
    simp only [gen]
    rw [simW_append, genT_sim, gen_sim]

/-- The times up to `z`. -/
def timesTo (z : Nat) : List Time := (List.range (z + 1)).map Int.ofNat

/-- The generator's world at the end of time `z`. -/
noncomputable def worldH (z : Nat) : Wd := (gen w0 (timesTo z)).1

/-- The cut at the end of time `z`. -/
noncomputable def cutH (z : Nat) : Nat := (gen w0 (timesTo z)).2.length

variable {hz : Nat}

theorem esH_split {z : Nat} (hzz : z < hz + 1) :
    ∃ rest, esOf hz = (gen w0 (timesTo z)).2 ++ rest := by
  have : (List.range (hz + 1)).map Int.ofNat = timesTo z ++
      ((List.range (hz - z)).map (fun k => z + 1 + k)).map Int.ofNat := by
    unfold timesTo
    rw [← List.map_append, ← List.range_add]
    congr 2; omega
  refine ⟨(gen (gen w0 (timesTo z)).1
    (((List.range (hz - z)).map (fun k => z + 1 + k)).map Int.ofNat)).2, ?_⟩
  unfold esOf
  rw [this, gen_append]

theorem take_cutH {z : Nat} (hzz : z < hz + 1) :
    (esOf hz).take (cutH z) = (gen w0 (timesTo z)).2 := by
  obtain ⟨rest, he⟩ := esH_split hzz
  rw [he]; unfold cutH; simp

theorem simW_cutH {z : Nat} (hzz : z < hz + 1) : simW w0 ((esOf hz).take (cutH z)) = worldH z := by
  rw [take_cutH hzz]; exact gen_sim _ _

theorem stateBefore_cutH (h : HKOkOf hz) {z : Nat} (hzz : z < hz + 1) :
    (runH (esOf hz) hz).stateBefore (cutH z) = ndW (worldH z) := by
  rw [stateBefore_hk h, simW_cutH hzz]

/-- The trace's end cut of each time to the horizon `hz` is `cutH`. -/
def EndOkOf (hz : Nat) : Prop := ∀ z ∈ List.range (hz + 1),
  Nat.findGreatest (fun i => (runH (esOf hz) hz).cutTime i ≤ (z : Time)) (esOf hz).length = cutH z

noncomputable instance (hz : Nat) : Decidable (EndOkOf hz) := by unfold EndOkOf; infer_instance

/-- The end cuts of HK. -/
abbrev EndOk : Prop := EndOkOf 18

theorem endCut_eq (he : EndOkOf hz) {z : Nat} (hzz : z < hz + 1) :
    ((epbsSystem epH VH).trace (RHof hz)).endCut (z : Time) = cutH z :=
  he z (List.mem_range.2 hzz)

end Consensus.EpbsGoldilocks.Healthy

end
