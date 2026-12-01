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

/-- The node holds its own envelope `P4`, first received at time `4`, at the cut after the tick
of time `4` and at the final cut; every envelope it holds at the final cut is `P4`, stamped from
time `4`. -/
theorem run1_envelopeReceipts :
    (P4, (4 : Time)) ∈ (Reads.atCut R1 0 5).node.ac.envelopes ∧
    (P4, (4 : Time)) ∈ (Reads.atCut R1 0 R1.2.events.length).node.ac.envelopes ∧
    ∀ P τ, (P, τ) ∈ (Reads.atCut R1 0 R1.2.events.length).node.ac.envelopes → P = P4 ∧ 4 ≤ τ := by
  obtain ⟨u, -, P, cs, cs', -, h5, h6, -⟩ := run_facts
  have hit := h6.item rfl
  have key : ∀ P τ, (P, τ) ∈ (run1.stateBefore 6 0).st.node.ac.envelopes → P = P4 ∧ 4 ≤ τ := by
    intro P τ hm
    obtain ⟨-, hb, h4⟩ := h6.env _ hm
    refine ⟨?_, h4⟩
    obtain ⟨s, sl, r, d⟩ := P
    obtain ⟨-, e1, e2, e3⟩ := hb
    change sl = it1.slot at e1
    change r = B1.root at e2
    change d = it1.header.bid.digest at e3
    rw [hit.slot] at e1
    rw [hit.bid] at e3
    subst e1 e2 e3
    rw [show s = k0 from fin1_eq s]
    rfl
  have e : R1.2.events.length = 6 := evs_length
  rw [e]
  exact ⟨h5.reqE _ List.mem_cons_self, h6.reqE _ List.mem_cons_self, key⟩

end Consensus.EpbsGoldilocks.Singleton
