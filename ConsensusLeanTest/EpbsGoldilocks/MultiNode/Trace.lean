module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Prefix

@[expose] public section

/-! # The two-node run: the run and the invariant at every cut

The envelope `oEnvD` is one `k1` releases at the delivery of `oItem` (event `11`). The run `run2`
continues `evC0` with the delivery of the sample `oObs` and of `oEnvD` to `k0` at time `4`
(events `12`, `13`), then the ticks of time `5` (`14`, `15`). Both nodes satisfy the invariant at
every cut (`inv_cut`), every released object is good (`released_good`), and both nodes hold `B2`
from time `4` with a sample of its payload by time `4` (`k0_final`, `k1_final`). -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

theorem exists_env : ∃ cs, oEnvE cs ∈ (runE evC0).releasesAt 11 := by
  obtain ⟨-, -, -, -, u, -, cs, h, -⟩ := chain1 []
  rw [List.append_nil] at h
  exact ⟨cs, h⟩

/-- The objects carried by the envelope `k1` releases, and that envelope. -/
noncomputable def csEnv : List (Wire.Object pub2.n) := exists_env.choose

noncomputable def oEnvD : Wire.Object pub2.n := oEnv csEnv

noncomputable abbrev oEnvDE : P2.Object := oEnvD

/-- The events after `evC0`. -/
noncomputable def restC : List (Event V2 P2.Object) :=
  [.deliver 0 oObsE ((4 : Nat) : Int), .deliver 0 oEnvDE ((4 : Nat) : Int)] ++ ticks 5

/-- The run. -/
noncomputable abbrev run2 : Run F2 env2 := runE (evC0 ++ restC)

/-- The system run. -/
noncomputable abbrev R2 : (epbsSystem ep2 V2).Run := ⟨env2, run2⟩

theorem evC_eq : evC0 ++ restC = [tk 0 0, tk 1 0, tk 0 1, tk 1 1, tk 0 2, tk 1 2,
    .deliver 0 oBidE ((2 : Nat) : Int), tk 0 3, tk 1 3, tk 0 4, tk 1 4,
    .deliver 1 oItemE ((4 : Nat) : Int), .deliver 0 oObsE ((4 : Nat) : Int),
    .deliver 0 oEnvDE ((4 : Nat) : Int), tk 0 5, tk 1 5] := rfl

theorem evC_length : (evC0 ++ restC).length = 16 := by rw [evC_eq]; rfl

theorem oEnvD_released : oEnvDE ∈ run2.releasesAt 11 := by
  rw [releasesAt_E evC0 restC (by rw [evC0_length]; decide)]
  exact exists_env.choose_spec

theorem e12 : run2.events[12]? = some (.deliver 0 oObsE ((4 : Nat) : Int)) := by
  change (evC0 ++ restC)[12]? = _; rw [evC_eq]; rfl
theorem e13 : run2.events[13]? = some (.deliver 0 oEnvDE ((4 : Nat) : Int)) := by
  change (evC0 ++ restC)[13]? = _; rw [evC_eq]; rfl
theorem e14 : run2.events[14]? = some (tk 0 5) := by
  change (evC0 ++ restC)[14]? = _; rw [evC_eq]; rfl
theorem e15 : run2.events[15]? = some (tk 1 5) := by
  change (evC0 ++ restC)[15]? = _; rw [evC_eq]; rfl

theorem oObs_unseen : oObsE ∉ closure (run2.stateBefore 12 0).seen := by
  refine not_mem_view (fun r h => by cases h) (by intro h; cases h) (fun i hi p t hd => ?_)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e0 restC] at hd; cases hd
  · rw [e1 restC] at hd; cases hd
  · rw [e2 restC] at hd; cases hd
  · rw [e3 restC] at hd; cases hd
  · rw [e4 restC] at hd; cases hd
  · rw [e5 restC] at hd; cases hd
  · rw [e6 restC] at hd
    cases hd
    intro d hd' heq
    rcases hd'.cases with rfl | ⟨x, hx, -⟩
    · cases heq
    · cases hx
  · rw [e7 restC] at hd; cases hd
  · rw [e8 restC] at hd; cases hd
  · rw [e9 restC] at hd; cases hd
  · rw [e10 restC] at hd; cases hd
  · rw [e11 restC] at hd; cases hd

theorem oEnvD_unseen : oEnvDE ∉ closure (run2.stateBefore 13 0).seen := by
  refine not_mem_view (fun r h => by cases h) (by intro h; cases h) (fun i hi p t hd => ?_)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e0 restC] at hd; cases hd
  · rw [e1 restC] at hd; cases hd
  · rw [e2 restC] at hd; cases hd
  · rw [e3 restC] at hd; cases hd
  · rw [e4 restC] at hd; cases hd
  · rw [e5 restC] at hd; cases hd
  · rw [e6 restC] at hd
    cases hd
    intro d hd' heq
    rcases hd'.cases with rfl | ⟨x, hx, -⟩
    · cases heq
    · cases hx
  · rw [e7 restC] at hd; cases hd
  · rw [e8 restC] at hd; cases hd
  · rw [e9 restC] at hd; cases hd
  · rw [e10 restC] at hd; cases hd
  · rw [e11 restC] at hd; cases hd
  · rw [e12] at hd
    cases hd
    intro d hd' heq
    rcases hd'.cases with rfl | ⟨x, hx, -⟩
    · cases heq
    · cases hx

/-! ## The last cuts -/

/-- The requirements of `k0` after its sample. -/
noncomputable def R0d (u : Time) : Req := {R0c with obs := (payloadId B2, u) :: R0c.obs}

/-- The requirements of `k0` after the envelope. -/
noncomputable def R0f (u : Time) : Req := {R0d u with envReq := (P2env, 4) :: (R0d u).envReq}

/-- The requirements of `k0` after its tick of time `5`, with the snapshot of its envelopes. -/
noncomputable def R0e (u : Time) : Req :=
  {R0f u with envT := ((5 : Nat) : Int), envs := (run2.stateBefore 14 0).st.node.ac.envelopes}

/-- The requirements of `k1` after its tick of time `5`, with the snapshot of its envelopes. -/
noncomputable def R1e (u : Time) : Req :=
  {R1c u with envT := ((5 : Nat) : Int), envs := (run2.stateBefore 15 1).st.node.ac.envelopes}

theorem final0 : ∃ u ≤ (4 : Time),
    Inv bid1 it2 k0 true 4 (Rs (R0d u) (run2.stateBefore 13 0).seen) (run2.stateBefore 13 0).st ∧
    Inv bid1 it2 k0 true 4 (Rs (R0f u) (run2.stateBefore 14 0).seen) (run2.stateBefore 14 0).st ∧
    Inv bid1 it2 k0 true 5 (Rs (R0e u) (run2.stateBefore 15 0).seen) (run2.stateBefore 15 0).st ∧
    Inv bid1 it2 k0 true 5 (Rs (R0e u) (run2.stateBefore 16 0).seen) (run2.stateBefore 16 0).st ∧
    (∀ o ∈ run2.releasesAt 12, ObjGood bid1 it2 true o) ∧
    (∀ o ∈ run2.releasesAt 13, ObjGood bid1 it2 true o) ∧
    (∀ o ∈ run2.releasesAt 14, ObjGood bid1 it2 true o) := by
  obtain ⟨-, -, -, -, -, -, -, c12⟩ := chain0 restC
  obtain ⟨u, hu, h13, g12⟩ := deliver_obs c12 oObs_unseen
  have c13 : Inv bid1 it2 k0 true 4 (Rs (R0d u) (run2.stateBefore 13 0).seen)
      (run2.stateBefore 13 0).st := by
    rw [stateBefore_deliver e12, itp rfl]; exact h13
  obtain ⟨-, -, g11, -⟩ := chain1 restC
  have henv : ObjGood bid1 it2 true oEnvD := g11 _ oEnvD_released
  have hd13 := deliver_env c13 henv oEnvD_unseen
  have c14 : Inv bid1 it2 k0 true 4 (Rs (R0f u) (run2.stateBefore 14 0).seen)
      (run2.stateBefore 14 0).st := by
    rw [stateBefore_deliver e13, itp rfl]; exact hd13.1
  obtain ⟨c15, g14⟩ := step_tick_snap e14 c14 (by decide) (by decide) (by decide) (by decide)
    (fun _ => ⟨by decide, by decide⟩) (fun h => by cases h)
  rw [show (14 + 1 : Nat) = 15 from rfl] at c15
  change Inv bid1 it2 k0 true 5 (Rs (R0e u) (run2.stateBefore 15 0).seen)
    (run2.stateBefore 15 0).st at c15
  have c16 : Inv bid1 it2 k0 true 5 (Rs (R0e u) (run2.stateBefore 16 0).seen)
      (run2.stateBefore 16 0).st := by
    rw [step_other restC e15 (by decide)]; exact c15
  refine ⟨u, hu, c13, c14, c15, c16, ?_, ?_, g14⟩
  · rw [releasesAt_deliver e12]; exact g12
  · rw [releasesAt_deliver e13]; exact hd13.2

theorem final1 : ∃ u ≤ (4 : Time),
    Inv bid1 it2 k1 true 4 (Rs (R1c u) (run2.stateBefore 12 1).seen) (run2.stateBefore 12 1).st ∧
    Inv bid1 it2 k1 true 4 (Rs (R1c u) (run2.stateBefore 13 1).seen) (run2.stateBefore 13 1).st ∧
    Inv bid1 it2 k1 true 4 (Rs (R1c u) (run2.stateBefore 14 1).seen) (run2.stateBefore 14 1).st ∧
    Inv bid1 it2 k1 true 4 (Rs (R1c u) (run2.stateBefore 15 1).seen) (run2.stateBefore 15 1).st ∧
    Inv bid1 it2 k1 true 5 (Rs (R1e u) (run2.stateBefore 16 1).seen) (run2.stateBefore 16 1).st ∧
    (∀ o ∈ run2.releasesAt 15, ObjGood bid1 it2 true o) := by
  obtain ⟨-, -, -, -, u, hu, -, -, c12⟩ := chain1 restC
  have c13 : Inv bid1 it2 k1 true 4 (Rs (R1c u) (run2.stateBefore 13 1).seen)
      (run2.stateBefore 13 1).st := by
    rw [stateBefore_deliver e12, itn (by decide)]; exact c12
  have c14 : Inv bid1 it2 k1 true 4 (Rs (R1c u) (run2.stateBefore 14 1).seen)
      (run2.stateBefore 14 1).st := by
    rw [stateBefore_deliver e13, itn (by decide)]; exact c13
  have c15 : Inv bid1 it2 k1 true 4 (Rs (R1c u) (run2.stateBefore 15 1).seen)
      (run2.stateBefore 15 1).st := by
    rw [step_other restC e14 (by decide)]; exact c14
  obtain ⟨c16, g15⟩ := step_tick_snap e15 c15 (by decide) (by decide) (by decide) (by decide)
    (fun _ => ⟨by decide, by decide⟩) (fun h => by cases h)
  exact ⟨u, hu, c12, c13, c14, c15, c16, g15⟩

/-! ## Every cut -/

theorem fin2_cases (v : V2) : v = 0 ∨ v = 1 := by revert v; decide

theorem inv_cut : ∀ i ≤ 16, ∀ v : V2, ∃ ph T R,
    Inv bid1 it2 (base2.ownKey v) ph T R (run2.stateBefore i v).st ∧ (ph = true → 10 ≤ i) := by
  intro i hi v
  obtain ⟨u0, -, d13, d14, d15, d16, -⟩ := final0
  obtain ⟨u1, -, f12, f13, f14, f15, f16, -⟩ := final1
  rcases (by omega : i ≤ 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16) with hi | rfl | rfl | rfl | rfl
  · rcases fin2_cases v with rfl | rfl
    · exact (chain0 restC).1 i hi
    · exact (chain1 restC).1 i hi
  all_goals rcases fin2_cases v with rfl | rfl
  exacts [⟨_, _, _, d13, fun _ => by decide⟩, ⟨_, _, _, f13, fun _ => by decide⟩,
    ⟨_, _, _, d14, fun _ => by decide⟩, ⟨_, _, _, f14, fun _ => by decide⟩,
    ⟨_, _, _, d15, fun _ => by decide⟩, ⟨_, _, _, f15, fun _ => by decide⟩,
    ⟨_, _, _, d16, fun _ => by decide⟩, ⟨_, _, _, f16, fun _ => by decide⟩]

/-- Every object released at event `i` is good in phase `9 ≤ i`. -/
theorem released_good : ∀ i < 16, ∀ o ∈ run2.releasesAt i,
    ObjGood bid1 it2 (decide (9 ≤ i)) o := by
  intro i hi o ho
  obtain ⟨-, g0, g9, -⟩ := chain0 restC
  obtain ⟨-, g1, g11, -⟩ := chain1 restC
  obtain ⟨-, -, -, -, -, -, g12, g13, g14⟩ := final0
  obtain ⟨-, -, -, -, -, -, -, g15⟩ := final1
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g0 0 (by simp) o ho
  · exact g1 1 (by simp) o ho
  · exact g0 2 (by simp) o ho
  · exact g1 3 (by simp) o ho
  · exact g0 4 (by simp) o ho
  · exact g1 5 (by simp) o ho
  · exact g0 6 (by simp) o ho
  · exact g0 7 (by simp) o ho
  · exact g1 8 (by simp) o ho
  · exact g9 o ho
  · exact (g1 10 (by simp) o ho).mono
  · exact g11 o ho
  · exact g12 o ho
  · exact g13 o ho
  · exact g14 o ho
  · exact g15 o ho

end Consensus.EpbsGoldilocks.MultiNode
