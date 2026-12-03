module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Step4

@[expose] public section

/-! # The long two-validator run: the invariant at every cut

The facts of the tick of time `4` (`inv_event4`) persist through the ticks of times `5` to `14`
(`run_facts`, `inv_late`): those ticks only vote, tally and attest, since validator `0` does not
propose slots `2` and `3`. Every cut satisfies the invariant (`inv_cut`) and every released
object is good in the phase after its event (`released_good`). -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Goldilocks Kit Model

/-- A duty of times `5` to `14` that validator `0` executes is a basic one; the proposals of
slots `2` and `3` belong to validator `1`. -/
theorem duties_late (t : Nat) (h5 : 5 ≤ t) (h14 : t ≤ 14) : ∀ d ∈ P1.duties t,
    run1.ownKey 0 ∈ run1.sel (P1.role d) →
    d = .tick (t : Int) ∨ d = .receive (t : Int) ∨ d = .release ∨ d = .attest ∨
      d = .retry ∨ ∃ s, d = .offer s := by
  intro d hd hsel
  have key : ∀ (l : List Duty), (∀ d ∈ l, (d = .tick (t : Int) ∨ d = .receive (t : Int) ∨
      d = .release ∨ d = .attest ∨ d = .retry ∨ ∃ s, d = .offer s) ∨ ∃ s, s ≠ 1 ∧ d = .propose s) →
      P1.duties t = l →
      d = .tick (t : Int) ∨ d = .receive (t : Int) ∨ d = .release ∨ d = .attest ∨
        d = .retry ∨ ∃ s, d = .offer s := by
    intro l hl he
    rcases hl d (he ▸ hd) with h | ⟨s, hs, rfl⟩
    · exact h
    · exfalso
      change run1.ownKey 0 ∈ sel1 (.proposer s) at hsel
      simp only [sel1, hs, ↓reduceIte, Finset.mem_singleton] at hsel
      exact absurd hsel (by decide)
  rcases (show t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨
      t = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key [.tick 5, .receive 5, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 6, .offer 2, .receive 6, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 7, .receive 7, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 8, .propose 2, .receive 8, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 9, .receive 9, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 10, .offer 3, .receive 10, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 11, .receive 11, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 12, .propose 3, .receive 12, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 13, .receive 13, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 14, .offer 4, .receive 14, .release, .attest, .retry] (by simp) rfl

/-- A tick of times `5` to `14` keeps the phase-`1` invariant. -/
theorem Inv.tick_late {R : Req} {nd : Model.Node P1} {T : Time}
    (h : Inv it1 true T (Rs R nd.seen) nd.st) {t : Nat} (hT : T ≤ t) (h5 : 5 ≤ t)
    (h14 : t ≤ 14) :
    Inv it1 true t (Rs R (run1.tick nd 0 t).1.seen) (run1.tick nd 0 t).1.st ∧
      ∀ o ∈ (run1.tick nd 0 t).2, ObjGood it1 true o :=
  h.tick hT (fun _ => ⟨by exact_mod_cast (show 4 ≤ t by omega), by exact_mod_cast h14⟩)
    (fun h => by cases h)
    (fun d hd hsel R L hL => hL.act_basic (fun h => by cases h) (duties_late t h5 h14 d hd hsel))

/-- The facts the witness uses: the proposal, the envelope and the sample at time `4`, and the
invariant after the ticks of time `4` and `5`. -/
theorem run_facts : ∃ u ≤ (4 : Time), ∃ (P : Envelope pub1.n) (cs cs' : List (Wire.Object pub1.n)),
    (P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input ∧ P.signer = k0) ∧
    Inv it1 true 4 (Rs (R4 u) (run1.stateBefore 5 0).seen) (run1.stateBefore 5 0).st ∧
    Inv it1 true 5 (Rs (R4 u) (run1.stateBefore 6 0).seen) (run1.stateBefore 6 0).st ∧
    (show P1.Object from o4 k0 cs) ∈ run1.releasesAt 4 ∧
    (show P1.Object from oEnv P cs') ∈ run1.releasesAt 4 ∧
    (∀ o ∈ run1.releasesAt 4, ObjGood it1 true o) ∧
    ∀ o ∈ run1.releasesAt 5, ObjGood it1 true o := by
  obtain ⟨u, hu, P, cs, cs', hP, h4, hr1, hr2, hg⟩ := inv_event4
  have h5 := h4.tick_late (t := 5) (by decide) le_rfl (by decide)
  refine ⟨u, hu, P, cs, cs', hP, h4, ?_, hr1, hr2, hg, ?_⟩
  · rw [node_succ 5 (by decide)]; exact h5.1
  · rw [releasesAt_eq 5 (by decide)]; exact h5.2

/-- The phase-`1` invariant at the cuts after the ticks of times `5` to `14`. -/
theorem inv_late : ∃ u ≤ (4 : Time), ∀ j, j ≤ 9 →
    Inv it1 true ((j + 5 : Nat) : Int) (Rs (R4 u) (run1.stateBefore (j + 6) 0).seen)
      (run1.stateBefore (j + 6) 0).st ∧
    ∀ o ∈ run1.releasesAt (j + 5), ObjGood it1 true o := by
  obtain ⟨u, hu, -, -, -, -, -, h6, -, -, -, g5⟩ := run_facts
  refine ⟨u, hu, fun j => ?_⟩
  induction j with
  | zero => intro _; exact ⟨h6, g5⟩
  | succ j ih =>
    intro hj
    have h := (ih (by omega)).1
    have := h.tick_late (t := j + 6) (Int.ofNat_le.2 (by omega)) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [show j + 1 + 6 = (j + 6) + 1 by omega, node_succ (j + 6) (by omega)]
      exact this.1
    · rw [show j + 1 + 5 = j + 6 by omega, releasesAt_eq (j + 6) (by omega)]
      exact this.2

theorem inv_cut : ∀ i ≤ 15, ∃ ph T R, Inv it1 ph T R (run1.stateBefore i 0).st := by
  obtain ⟨u, -, P, cs, cs', -, h4, -⟩ := run_facts
  obtain ⟨u', -, hl⟩ := inv_late
  intro i hi
  rcases (show i ≤ 4 ∨ i = 5 ∨ 6 ≤ i by omega) with hi | rfl | hi
  · exact ⟨_, _, _, inv_slot0 i hi⟩
  · exact ⟨_, _, _, h4⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 6 := ⟨i - 6, by omega⟩
    exact ⟨_, _, _, (hl j (by omega)).1⟩

theorem released_good : ∀ i < 15, ∀ o ∈ run1.releasesAt i, ObjGood it1 (decide (4 ≤ i)) o := by
  obtain ⟨u, -, P, cs, cs', -, -, -, -, -, hg4, -⟩ := run_facts
  obtain ⟨u', -, hl⟩ := inv_late
  intro i hi o ho
  rcases (show i < 4 ∨ i = 4 ∨ 5 ≤ i by omega) with hi4 | rfl | hi5
  · rw [releasesAt_eq i hi] at ho
    have h := inv_slot0 i hi4.le
    have hT : (if i = 0 then (0 : Time) else ((i - 1 : Nat) : Int)) ≤ ((i : Nat) : Int) := by
      split
      · exact Int.natCast_nonneg i
      · exact Int.ofNat_le.2 (Nat.sub_le i 1)
    have := (h.tick (t := i) hT (by simp) (fun _ => Or.inl (slot_lt4 i hi4))
      (fun d hd _ R L hL => hL.act_basic (fun _ => Or.inl (slot_lt4 i hi4))
        (duties_basic i (by omega) d hd))).2 o ho
    exact this.mono
  · exact hg4 o ho
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 5 := ⟨i - 5, by omega⟩
    rw [show decide (4 ≤ j + 5) = true from decide_eq_true (by omega)]
    exact (hl j (by omega)).2 o ho

/-- The invariant at the final cut. -/
theorem inv_final : ∃ u ≤ (4 : Time),
    Inv it1 true 14 (Rs (R4 u) (run1.stateBefore 15 0).seen) (run1.stateBefore 15 0).st := by
  obtain ⟨u, hu, hl⟩ := inv_late
  exact ⟨u, hu, (hl 9 le_rfl).1⟩

/-- The node holds its own envelope `P4`, first received at time `4`, at the cut after the tick
of time `4` and at the final cut; every envelope it holds at the final cut is `P4`, stamped from
time `4`. -/
theorem run1_envelopeReceipts :
    (P4, (4 : Time)) ∈ (Reads.atCut R1 0 5).node.ac.envelopes ∧
    (P4, (4 : Time)) ∈ (Reads.atCut R1 0 R1.2.events.length).node.ac.envelopes ∧
    ∀ P τ, (P, τ) ∈ (Reads.atCut R1 0 R1.2.events.length).node.ac.envelopes → P = P4 ∧ 4 ≤ τ := by
  obtain ⟨u, -, P, cs, cs', -, h5, -⟩ := run_facts
  obtain ⟨u', -, h15⟩ := inv_final
  have hit := h15.item rfl
  have key : ∀ P τ, (P, τ) ∈ (run1.stateBefore 15 0).st.node.ac.envelopes → P = P4 ∧ 4 ≤ τ := by
    intro P τ hm
    obtain ⟨-, hb, h4⟩ := h15.env _ hm
    refine ⟨?_, h4⟩
    obtain ⟨s, sl, r, d⟩ := P
    obtain ⟨e0, e1, e2, e3⟩ := hb
    change sl = it1.slot at e1
    change r = B1.root at e2
    change d = it1.header.bid.digest at e3
    change s = it1.header.bid.builder at e0
    rw [hit.slot] at e1
    rw [hit.bid] at e3 e0
    subst e0 e1 e2 e3
    rfl
  have e : R1.2.events.length = 15 := evs_length
  rw [e]
  exact ⟨h5.reqE _ List.mem_cons_self, h15.reqE _ List.mem_cons_self, key⟩

end Consensus.EpbsGoldilocks.MultiNode.LongRun

end
