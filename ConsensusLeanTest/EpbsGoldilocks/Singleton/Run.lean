module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics

@[expose] public section

/-! # The silent singleton run: definition and validity

One validator (`V = Fin 1`), `Δ = 1`, every seat its own, awake and honest throughout, horizon
`5`. The run is its ticks at `0, …, 5`: nothing is delivered and nothing is submitted. The hash
is an injection, so no collision is observed. `run1_valid`, `run1_noExcuse`. -/

namespace Consensus.EpbsGoldilocks.Singleton

open Model

/-- One validator, singleton seats, genesis root `0`. -/
def ep1 : EpbsParams where
  k := 2
  two_le_k := le_rfl
  fgSlots := 2
  two_le_fgSlots := le_rfl
  timeout := 6
  genesisRoot := 0
  headSeats := 1
  ptcSeats := 1
  headSeats_pos := one_pos
  ptcSeats_pos := one_pos

abbrev V1 := Fin 1

def env1 : Env V1 := ⟨1, one_pos, 1, one_pos, fun _ _ => true⟩

noncomputable abbrev F1 := epbsFamily ep1
noncomputable abbrev P1 := protoOf F1 env1

/-- An injective hash. -/
noncomputable def hash1 : Wire.Item (Model.pubOf env1).n → Nat :=
  (Countable.exists_injective_nat (Wire.Item (Model.pubOf env1).n)).choose

theorem hash1_injective : Function.Injective hash1 :=
  (Countable.exists_injective_nat (Wire.Item (Model.pubOf env1).n)).choose_spec

/-- The tick of time `t`. -/
noncomputable def ev (t : Nat) : Event V1 P1.Object := .tick 0 (t : Int)

noncomputable def evs : List (Event V1 P1.Object) := (List.range 6).map ev

noncomputable def run1 : Run F1 env1 where
  faultyAt _ := ∅
  faultyAt_mono _ _ _ := le_rfl
  horizon := 5
  events := evs
  key := Equiv.refl _
  sel _ := Finset.univ
  submit _ _ := []
  relay _ _ := []
  hash := hash1
  issue q := q.2.2.elim
  verify _ _ := false

/-- The system run. -/
noncomputable abbrev R1 : (epbsSystem ep1 V1).Run := ⟨env1, run1⟩

theorem evs_get (i : Nat) (hi : i < 6) : run1.events[i]? = some (ev i) := by
  simp [run1, evs, hi]

theorem evs_length : run1.events.length = 6 := by simp [run1, evs]

theorem mem_evs {e : Event V1 P1.Object} : e ∈ run1.events ↔ ∃ t < 6, e = ev t := by
  simp [run1, evs, eq_comm]

theorem no_deliver {v : V1} {o : P1.Object} {t : Time} {i : Nat} :
    run1.events[i]? ≠ some (.deliver v o t) := by
  intro h
  have hi : i < 6 := evs_length ▸ (List.getElem?_eq_some_iff.1 h).1
  rw [evs_get i hi] at h
  cases h

theorem run1_valid : run1.ExecutionValid where
  horizon_nonneg := by decide
  sorted := by
    simp only [run1, evs, List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} (h : a < b) => ?_) List.pairwise_lt_range
    left; simp only [ev, Event.time]; exact_mod_cast h
  nodup := by
    simp only [run1, evs]
    refine (List.nodup_range).map (fun a b h => ?_)
    simp only [ev, Event.tick.injEq, true_and] at h; exact_mod_cast h
  in_horizon e he := by
    obtain ⟨t, ht, rfl⟩ := mem_evs.1 he
    change (0 : Int) ≤ (t : Int) ∧ (t : Int) ≤ 5
    omega
  honest_only _ _ := by simp [run1]
  tick_total v t h0 h5 _ _ := by
    have h5' : t ≤ 5 := h5
    refine mem_evs.2 ⟨t.toNat, (Int.toNat_lt h0).2
      (lt_of_le_of_lt h5' (by decide : (5 : Int) < ((6 : Nat) : Int))), ?_⟩
    rw [Fin.fin_one_eq_zero v]
    change Event.tick 0 t = Event.tick 0 ((t.toNat : Nat) : Int)
    rw [Int.toNat_of_nonneg h0]
  tick_awake _ _ _ := rfl
  deliver_awake _ _ _ _ := rfl
  restart_at_wake v t h := by
    obtain ⟨_, _, h⟩ := mem_evs.1 h; cases h
  wake_restart _ _ _ _ _ h := by cases h.2
  unforgeable i _ _ _ h := absurd h no_deliver
  selValid r := by
    change (selection ep1 1 r).Admits Finset.univ
    cases r <;> simp [SelSpec.Admits, selection, ep1]
  credentials := ⟨⟨fun q => q.2.2.elim, fun _ _ d => d.elim⟩, fun i _ _ _ h => absurd h no_deliver⟩

theorem run1_noExcuse : ¬ (epbsSystem ep1 V1).Excuse R1 := by
  rintro ⟨x, y, hxy, -, -, h⟩
  exact hxy (hash1_injective h)

end Consensus.EpbsGoldilocks.Singleton
