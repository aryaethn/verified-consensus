module
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Step4

@[expose] public section

/-! # The silent singleton run: the invariant at every cut

The facts of the tick of time `4` (`inv_event4`) persist through the tick of time `5`
(`run_facts`). Every cut satisfies the invariant (`inv_cut`) and every released object is good in
the phase after its event (`released_good`). -/

namespace Consensus.EpbsGoldilocks.Singleton

open Goldilocks Kit Model

/-- The facts the witness uses: the proposal, the envelope and the sample at time `4`, and the
invariant after the ticks of time `4` and `5`. -/
theorem run_facts : ∃ u ≤ (4 : Time), ∃ (P : Envelope pub1.n) (cs cs' : List (Wire.Object pub1.n)),
    (P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input) ∧
    Inv it1 true 4 (Rs (R4 u) (run1.stateBefore 5 0).seen) (run1.stateBefore 5 0).st ∧
    Inv it1 true 5 (Rs (R4 u) (run1.stateBefore 6 0).seen) (run1.stateBefore 6 0).st ∧
    (show P1.Object from o4 k0 cs) ∈ run1.releasesAt 4 ∧
    (show P1.Object from oEnv P cs') ∈ run1.releasesAt 4 ∧
    (∀ o ∈ run1.releasesAt 4, ObjGood it1 true o) ∧
    ∀ o ∈ run1.releasesAt 5, ObjGood it1 true o := by
  obtain ⟨u, hu, P, cs, cs', hP, h4, hr1, hr2, hg⟩ := inv_event4
  have h5 := h4.tick (t := 5) (by decide) (fun _ => by decide) (fun h => by cases h)
    (fun d hd R L hL => hL.act_basic (fun h => by cases h) (duties_basic 5 (by omega) d hd))
  refine ⟨u, hu, P, cs, cs', hP, h4, ?_, hr1, hr2, hg, ?_⟩
  · rw [node_succ 5 (by decide)]; exact h5.1
  · rw [releasesAt_eq 5 (by decide)]; exact h5.2

theorem inv_cut : ∀ i ≤ 6, ∃ ph T R, Inv it1 ph T R (run1.stateBefore i 0).st := by
  obtain ⟨u, -, P, cs, cs', -, h4, h5, -⟩ := run_facts
  intro i hi
  rcases (show i ≤ 4 ∨ i = 5 ∨ i = 6 by omega) with hi | rfl | rfl
  · exact ⟨_, _, _, inv_slot0 i hi⟩
  · exact ⟨_, _, _, h4⟩
  · exact ⟨_, _, _, h5⟩

theorem released_good : ∀ i < 6, ∀ o ∈ run1.releasesAt i, ObjGood it1 (decide (4 ≤ i)) o := by
  obtain ⟨u, -, P, cs, cs', -, -, -, -, -, hg4, hg5⟩ := run_facts
  intro i hi o ho
  rcases (show i < 4 ∨ i = 4 ∨ i = 5 by omega) with hi4 | rfl | rfl
  · rw [releasesAt_eq i hi] at ho
    have h := inv_slot0 i hi4.le
    have hT : (if i = 0 then (0 : Time) else ((i - 1 : Nat) : Int)) ≤ ((i : Nat) : Int) := by
      split
      · exact Int.natCast_nonneg i
      · exact Int.ofNat_le.2 (Nat.sub_le i 1)
    have := (h.tick (t := i) hT (by simp) (fun _ => Or.inl (slot_lt4 i hi4))
      (fun d hd R L hL => hL.act_basic (fun _ => Or.inl (slot_lt4 i hi4))
        (duties_basic i (by omega) d hd))).2 o ho
    exact this.mono
  · exact hg4 o ho
  · exact hg5 o ho

end Consensus.EpbsGoldilocks.Singleton
