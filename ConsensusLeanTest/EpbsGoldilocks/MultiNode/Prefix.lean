module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Propose

@[expose] public section

/-! # The two-node run: the first twelve cuts

For every continuation `ys` of `evC0`, both nodes satisfy the invariant at every cut through `12`
(`inv0_*`, `inv1_*`), every object released by the first twelve events is good
(`released_good0`), `k1` bids `bid1` (`bid1_builder`, `oBid_released`), `k0` proposes `oItem`
(`oItem_released`), and `k1` releases an envelope binding `B2` at the delivery of `oItem`
(`env_released`). -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

variable (ys : List (Event V2 P2.Object))

/-! ## Events -/

theorem evget (i : Nat) (hi : i < 12) : (runE (evC0 ++ ys)).events[i]? = evC0[i]? :=
  evC0_get hi

theorem step_other {i : Nat} {e : Event V2 P2.Object} (he : (runE (evC0 ++ ys)).events[i]? = some e)
    {v : V2} (hv : e.node ≠ v) :
    (runE (evC0 ++ ys)).stateBefore (i + 1) v = (runE (evC0 ++ ys)).stateBefore i v := by
  rw [Run.stateBefore_succ _ he]
  cases e with
  | tick w t => exact Function.update_of_ne (Ne.symm hv) _ _
  | deliver w o t => exact Function.update_of_ne (Ne.symm hv) _ _
  | restart w t => exact Function.update_of_ne (Ne.symm hv) _ _

variable {ys}

theorem step_tick {i t : Nat} {v : V2} (he : (runE (evC0 ++ ys)).events[i]? = some (tk v t))
    {it : Wire.Item pub2.n} {ph : Bool} {T : Time} {R : Req}
    (h : Inv bid1 it (base2.ownKey v) ph T (Rs R ((runE (evC0 ++ ys)).stateBefore i v).seen)
      ((runE (evC0 ++ ys)).stateBefore i v).st) (ht5 : t ≤ 5)
    (h2 : t = 2 → v = 0) (h4 : t = 4 → v = 1) (hT : T ≤ t)
    (hph : ph = true → 4 ≤ (t : Time) ∧ (t : Time) ≤ 5)
    (hs0 : ph = false → sp2.slot t = 0 ∨ (t : Int) = 4) :
    Inv bid1 it (base2.ownKey v) ph t
        (Rs R ((runE (evC0 ++ ys)).stateBefore (i + 1) v).seen)
        ((runE (evC0 ++ ys)).stateBefore (i + 1) v).st ∧
      ∀ o ∈ (runE (evC0 ++ ys)).releasesAt i, ObjGood bid1 it ph o := by
  rw [stateBefore_tick he, itp rfl, releasesAt_tick he]
  exact h.tick_basic ht5 h2 h4 hT hph hs0

theorem step_tick_snap {i t : Nat} {v : V2}
    (he : (runE (evC0 ++ ys)).events[i]? = some (tk v t))
    {it : Wire.Item pub2.n} {ph : Bool} {T : Time} {R : Req}
    (h : Inv bid1 it (base2.ownKey v) ph T (Rs R ((runE (evC0 ++ ys)).stateBefore i v).seen)
      ((runE (evC0 ++ ys)).stateBefore i v).st) (ht5 : t ≤ 5)
    (h2 : t = 2 → v = 0) (h4 : t = 4 → v = 1) (hT : T ≤ t)
    (hph : ph = true → 4 ≤ (t : Time) ∧ (t : Time) ≤ 5)
    (hs0 : ph = false → sp2.slot t = 0 ∨ (t : Int) = 4) :
    Inv bid1 it (base2.ownKey v) ph t
        (Rs {R with
            envT := (t : Time)
            envs := ((runE (evC0 ++ ys)).stateBefore i v).st.node.ac.envelopes}
          ((runE (evC0 ++ ys)).stateBefore (i + 1) v).seen)
        ((runE (evC0 ++ ys)).stateBefore (i + 1) v).st ∧
      ∀ o ∈ (runE (evC0 ++ ys)).releasesAt i, ObjGood bid1 it ph o := by
  rw [stateBefore_tick he, itp rfl, releasesAt_tick he]
  exact h.tick_basic_snap ht5 h2 h4 hT hph hs0

variable (ys)

theorem e0 : (runE (evC0 ++ ys)).events[0]? = some (tk 0 0) := by
  rw [evget ys 0 (by decide)]; rfl
theorem e1 : (runE (evC0 ++ ys)).events[1]? = some (tk 1 0) := by
  rw [evget ys 1 (by decide)]; rfl
theorem e2 : (runE (evC0 ++ ys)).events[2]? = some (tk 0 1) := by
  rw [evget ys 2 (by decide)]; rfl
theorem e3 : (runE (evC0 ++ ys)).events[3]? = some (tk 1 1) := by
  rw [evget ys 3 (by decide)]; rfl
theorem e4 : (runE (evC0 ++ ys)).events[4]? = some (tk 0 2) := by
  rw [evget ys 4 (by decide)]; rfl
theorem e5 : (runE (evC0 ++ ys)).events[5]? = some (tk 1 2) := by
  rw [evget ys 5 (by decide)]; rfl
theorem e6 : (runE (evC0 ++ ys)).events[6]? = some (.deliver 0 oBidE ((2 : Nat) : Int)) := by
  rw [evget ys 6 (by decide)]; rfl
theorem e7 : (runE (evC0 ++ ys)).events[7]? = some (tk 0 3) := by
  rw [evget ys 7 (by decide)]; rfl
theorem e8 : (runE (evC0 ++ ys)).events[8]? = some (tk 1 3) := by
  rw [evget ys 8 (by decide)]; rfl
theorem e9 : (runE (evC0 ++ ys)).events[9]? = some (tk 0 4) := by
  rw [evget ys 9 (by decide)]; rfl
theorem e10 : (runE (evC0 ++ ys)).events[10]? = some (tk 1 4) := by
  rw [evget ys 10 (by decide)]; rfl
theorem e11 : (runE (evC0 ++ ys)).events[11]? = some (.deliver 1 oItemE ((4 : Nat) : Int)) := by
  rw [evget ys 11 (by decide)]; rfl

theorem inv_zero (v : V2) :
    Inv bid1 it2 (base2.ownKey v) false 0 (Rs R0 ((runE (evC0 ++ ys)).stateBefore 0 v).seen)
      ((runE (evC0 ++ ys)).stateBefore 0 v).st :=
  inv_init bid1 it2 v

theorem fls {α : Prop} : false = true → α := fun h => by cases h

/-! ## Node `k1` through its bid -/

theorem inv1_5 :
    Inv bid1 it2 k1 false 1 (Rs R0 ((runE (evC0 ++ ys)).stateBefore 5 1).seen)
        ((runE (evC0 ++ ys)).stateBefore 5 1).st := by
  have h1 : Inv bid1 it2 k1 false 0 (Rs R0 ((runE (evC0 ++ ys)).stateBefore 1 1).seen)
      ((runE (evC0 ++ ys)).stateBefore 1 1).st := by
    rw [step_other ys (e0 ys) (by decide)]; exact inv_zero ys 1
  have h2 := (step_tick (e1 ys) h1 (by decide) (by decide) (by decide) (by decide) fls
    (fun _ => Or.inl (by decide))).1
  have h3 : Inv bid1 it2 k1 false 0 (Rs R0 ((runE (evC0 ++ ys)).stateBefore 3 1).seen)
      ((runE (evC0 ++ ys)).stateBefore 3 1).st := by
    rw [step_other ys (e2 ys) (by decide)]; exact h2
  have h4 := (step_tick (e3 ys) h3 (by decide) (by decide) (by decide) (by decide) fls
    (fun _ => Or.inl (by decide))).1
  rw [step_other ys (e4 ys) (by decide)]; exact h4

theorem L1t_key : L1t.key = k1 := by
  have h := inv1_5 []
  rw [stateBefore_A [] (by decide)] at h
  have h0 : Inv bid1 it2 k1 false 2 (Rs R0 nd1c.seen) nd1c.st := h.clock (by decide) fls
  exact (Inv.dutyStep (v := 1) (d := .tick ((2 : Nat) : Int)) (fun _ => Or.inl (by decide))
    (fun _ => h0) (fun _ => h0.act_tick (fun _ => Or.inl (by decide)))).1.key

theorem bid1_builder : bid1.builder = k1 := L1t_key

/-- The requirements of `k1` after its bid. -/
noncomputable def R1b : Req := {R0 with offered := [(bid1, bid1.digest)]}

/-- The requirements of `k1` after the delivery of `oItem`. -/
noncomputable def R1c (u : Time) : Req :=
  {R1b with
    blocks := (B2, 4) :: R1b.blocks
    obs := (payloadId B2, u) :: R1b.obs
    envReq := (P2env, 4) :: R1b.envReq}

theorem inv1_6 :
    Inv bid1 it2 k1 false 2 (Rs R1b ((runE (evC0 ++ ys)).stateBefore 6 1).seen)
        ((runE (evC0 ++ ys)).stateBefore 6 1).st ∧
      (∀ o ∈ (runE (evC0 ++ ys)).releasesAt 5, ObjGood bid1 it2 false o) ∧
      oBidE ∈ (runE (evC0 ++ ys)).releasesAt 5 := by
  have h := inv1_5 ys
  rw [stateBefore_A ys (by decide)] at h
  obtain ⟨h1, h2, h3⟩ := tick_offer h
  rw [stateBefore_tick (e5 ys), itp rfl, releasesAt_tick (e5 ys), stateBefore_A ys (by decide)]
  exact ⟨h1, h2, h3⟩

/-! ## Node `k0` -/

/-- The requirements of `k0` after the delivery of the bid, and after its proposal. -/
noncomputable def R0b : Req := {R0 with offers := [bid1], seen := [oBid]}

noncomputable def R0c : Req := {R0b with blocks := [(B2, 4)]}

theorem oBid_unseen : oBidE ∉ closure ((runE (evC0 ++ ys)).stateBefore 6 0).seen := by
  refine not_mem_view (fun r h => ?_) (by intro h; cases h) (fun i hi p t hd => ?_)
  · injection h with h; exact k0_ne_k1 h.symm
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e0] at hd; cases hd
    · rw [e1] at hd; cases hd
    · rw [e2] at hd; cases hd
    · rw [e3] at hd; cases hd
    · rw [e4] at hd; cases hd
    · rw [e5] at hd; cases hd

theorem chain0 :
    (∀ i ≤ 12, ∃ ph T R, Inv bid1 it2 k0 ph T R ((runE (evC0 ++ ys)).stateBefore i 0).st ∧
      (ph = true → 10 ≤ i)) ∧
    (∀ i ∈ [0, 2, 4, 6, 7], ∀ o ∈ (runE (evC0 ++ ys)).releasesAt i, ObjGood bid1 it2 false o) ∧
    (∀ o ∈ (runE (evC0 ++ ys)).releasesAt 9, ObjGood bid1 it2 true o) ∧
    ItemOK bid1 it2 ∧ oBid ∈ cs2 ∧ (∀ c ∈ cs2, ObjGood bid1 it2 false c) ∧
    oItemE ∈ (runE (evC0 ++ ys)).releasesAt 9 ∧
    Inv bid1 it2 k0 true 4 (Rs R0c ((runE (evC0 ++ ys)).stateBefore 12 0).seen)
      ((runE (evC0 ++ ys)).stateBefore 12 0).st := by
  have c0 := inv_zero ys 0
  obtain ⟨c1, g0⟩ := step_tick (e0 ys) c0 (by decide) (by decide) (by decide) (by decide) fls
    (fun _ => Or.inl (by decide))
  have c2 : Inv bid1 it2 k0 false 0 (Rs R0 ((runE (evC0 ++ ys)).stateBefore 2 0).seen)
      ((runE (evC0 ++ ys)).stateBefore 2 0).st := by
    rw [step_other ys (e1 ys) (by decide)]; exact c1
  obtain ⟨c3, g2⟩ := step_tick (e2 ys) c2 (by decide) (by decide) (by decide) (by decide) fls
    (fun _ => Or.inl (by decide))
  have c4 : Inv bid1 it2 k0 false 1 (Rs R0 ((runE (evC0 ++ ys)).stateBefore 4 0).seen)
      ((runE (evC0 ++ ys)).stateBefore 4 0).st := by
    rw [step_other ys (e3 ys) (by decide)]; exact c3
  obtain ⟨c5, g4⟩ := step_tick (e4 ys) c4 (by decide) (fun _ => rfl) (by decide) (by decide) fls
    (fun _ => Or.inl (by decide))
  have c6 : Inv bid1 it2 k0 false 2 (Rs R0 ((runE (evC0 ++ ys)).stateBefore 6 0).seen)
      ((runE (evC0 ++ ys)).stateBefore 6 0).st := by
    rw [step_other ys (e5 ys) (by decide)]; exact c5
  have hd6 := deliver_bid c6 (oBid_unseen ys) bid1_builder
  have c7 : Inv bid1 it2 k0 false 2 (Rs R0b ((runE (evC0 ++ ys)).stateBefore 7 0).seen)
      ((runE (evC0 ++ ys)).stateBefore 7 0).st := by
    rw [stateBefore_deliver (e6 ys), itp rfl]; exact hd6.1
  have g6 : ∀ o ∈ (runE (evC0 ++ ys)).releasesAt 6, ObjGood bid1 it2 false o := by
    rw [releasesAt_deliver (e6 ys)]; exact hd6.2
  obtain ⟨c8, g7⟩ := step_tick (e7 ys) c7 (by decide) (by decide) (by decide) (by decide) fls
    (fun _ => Or.inl (by decide))
  have c9 : Inv bid1 it2 k0 false 3 (Rs R0b ((runE (evC0 ++ ys)).stateBefore 9 0).seen)
      ((runE (evC0 ++ ys)).stateBefore 9 0).st := by
    rw [step_other ys (e8 ys) (by decide)]; exact c8
  have c9' := c9
  rw [stateBefore_B ys (by decide)] at c9'
  obtain ⟨hit, hbo, hcs, h10, g9, r9⟩ := tick_propose c9' List.mem_cons_self List.mem_cons_self
    bid1_builder
  have c10 : Inv bid1 it2 k0 true 4 (Rs R0c ((runE (evC0 ++ ys)).stateBefore 10 0).seen)
      ((runE (evC0 ++ ys)).stateBefore 10 0).st := by
    rw [stateBefore_tick (e9 ys), itp rfl, stateBefore_B ys (by decide)]; exact h10
  have hrel9 : (runE (evC0 ++ ys)).releasesAt 9 =
      (base2.tick (runB.stateBefore 9 0) 0 (4 : Nat)).2 := by
    rw [releasesAt_tick (e9 ys), stateBefore_B ys (by decide)]
  have c11 : Inv bid1 it2 k0 true 4 (Rs R0c ((runE (evC0 ++ ys)).stateBefore 11 0).seen)
      ((runE (evC0 ++ ys)).stateBefore 11 0).st := by
    rw [step_other ys (e10 ys) (by decide)]; exact c10
  have c12 : Inv bid1 it2 k0 true 4 (Rs R0c ((runE (evC0 ++ ys)).stateBefore 12 0).seen)
      ((runE (evC0 ++ ys)).stateBefore 12 0).st := by
    rw [step_other ys (e11 ys) (by decide)]; exact c11
  refine ⟨fun i hi => ?_, fun i hi => ?_, hrel9 ▸ g9, hit, hbo, hcs, hrel9 ▸ r9, c12⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, _, _, c0, fls⟩, ⟨_, _, _, c1, fls⟩, ⟨_, _, _, c2, fls⟩, ⟨_, _, _, c3, fls⟩,
      ⟨_, _, _, c4, fls⟩, ⟨_, _, _, c5, fls⟩, ⟨_, _, _, c6, fls⟩, ⟨_, _, _, c7, fls⟩,
      ⟨_, _, _, c8, fls⟩, ⟨_, _, _, c9, fls⟩, ⟨_, _, _, c10, fun _ => le_rfl⟩,
      ⟨_, _, _, c11, fun _ => by decide⟩, ⟨_, _, _, c12, fun _ => by decide⟩]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    exacts [g0, g2, g4, g6, g7]

/-! ## Node `k1` -/

theorem chain1 :
    (∀ i ≤ 12, ∃ ph T R, Inv bid1 it2 k1 ph T R ((runE (evC0 ++ ys)).stateBefore i 1).st ∧
      (ph = true → 10 ≤ i)) ∧
    (∀ i ∈ [1, 3, 5, 8, 10], ∀ o ∈ (runE (evC0 ++ ys)).releasesAt i, ObjGood bid1 it2 false o) ∧
    (∀ o ∈ (runE (evC0 ++ ys)).releasesAt 11, ObjGood bid1 it2 true o) ∧
    oBidE ∈ (runE (evC0 ++ ys)).releasesAt 5 ∧
    ∃ u ≤ (4 : Time), ∃ cs, oEnvE cs ∈ (runE (evC0 ++ ys)).releasesAt 11 ∧
      Inv bid1 it2 k1 true 4
        (Rs (R1c u)
          ((runE (evC0 ++ ys)).stateBefore 12 1).seen)
        ((runE (evC0 ++ ys)).stateBefore 12 1).st := by
  have c0 := inv_zero ys 1
  have c1 : Inv bid1 it2 k1 false 0 (Rs R0 ((runE (evC0 ++ ys)).stateBefore 1 1).seen)
      ((runE (evC0 ++ ys)).stateBefore 1 1).st := by
    rw [step_other ys (e0 ys) (by decide)]; exact c0
  obtain ⟨c2, g1⟩ := step_tick (e1 ys) c1 (by decide) (by decide) (by decide) (by decide) fls
    (fun _ => Or.inl (by decide))
  have c3 : Inv bid1 it2 k1 false 0 (Rs R0 ((runE (evC0 ++ ys)).stateBefore 3 1).seen)
      ((runE (evC0 ++ ys)).stateBefore 3 1).st := by
    rw [step_other ys (e2 ys) (by decide)]; exact c2
  obtain ⟨c4, g3⟩ := step_tick (e3 ys) c3 (by decide) (by decide) (by decide) (by decide) fls
    (fun _ => Or.inl (by decide))
  have c5 := inv1_5 ys
  obtain ⟨c6, g5, r5⟩ := inv1_6 ys
  have c7 : Inv bid1 it2 k1 false 2 (Rs R1b ((runE (evC0 ++ ys)).stateBefore 7 1).seen)
      ((runE (evC0 ++ ys)).stateBefore 7 1).st := by
    rw [stateBefore_deliver (e6 ys), itn (by decide)]; exact c6
  have c8 : Inv bid1 it2 k1 false 2 (Rs R1b ((runE (evC0 ++ ys)).stateBefore 8 1).seen)
      ((runE (evC0 ++ ys)).stateBefore 8 1).st := by
    rw [step_other ys (e7 ys) (by decide)]; exact c7
  obtain ⟨c9, g8⟩ := step_tick (e8 ys) c8 (by decide) (by decide) (by decide) (by decide) fls
    (fun _ => Or.inl (by decide))
  have c10 : Inv bid1 it2 k1 false 3 (Rs R1b ((runE (evC0 ++ ys)).stateBefore 10 1).seen)
      ((runE (evC0 ++ ys)).stateBefore 10 1).st := by
    rw [step_other ys (e9 ys) (by decide)]; exact c9
  obtain ⟨c11, g10⟩ := step_tick (e10 ys) c10 (by decide) (by decide) (fun _ => rfl) (by decide)
    fls (fun _ => Or.inr rfl)
  rw [show (10 + 1 : Nat) = 11 from rfl] at c11
  obtain ⟨-, -, -, hit, hbo, hcs, -, -⟩ := chain0 ys
  obtain ⟨u, hu, cs, h12, g11, r11⟩ := deliver_item c11 hit bid1_builder hbo hcs
    List.mem_cons_self
  have c12 : Inv bid1 it2 k1 true 4
      (Rs (R1c u)
        ((runE (evC0 ++ ys)).stateBefore 12 1).seen)
      ((runE (evC0 ++ ys)).stateBefore 12 1).st := by
    rw [stateBefore_deliver (e11 ys), itp rfl]; exact h12
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, r5, u, hu, cs, ?_, c12⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, _, _, c0, fls⟩
    · exact ⟨_, _, _, c1, fls⟩
    · exact ⟨_, _, _, c2, fls⟩
    · exact ⟨_, _, _, c3, fls⟩
    · exact ⟨_, _, _, c4, fls⟩
    · exact ⟨_, _, _, c5, fls⟩
    · exact ⟨_, _, _, c6, fls⟩
    · exact ⟨_, _, _, c7, fls⟩
    · exact ⟨_, _, _, c8, fls⟩
    · exact ⟨_, _, _, c9, fls⟩
    · exact ⟨_, _, _, c10, fls⟩
    · exact ⟨_, _, _, c11, fls⟩
    · exact ⟨_, _, _, c12, fun _ => by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    exacts [g1, g3, g5, g8, g10]
  · rw [releasesAt_deliver (e11 ys)]; exact g11
  · rw [releasesAt_deliver (e11 ys)]; exact r11

end Consensus.EpbsGoldilocks.MultiNode
