module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics

@[expose] public section

/-! # The long two-validator run: definition and validity

Two honest validators (`V = Fin 2`), `Δ = 1`, horizon `14`. Validator `0` is awake throughout,
holds every C1 and PTC seat and proposes slot `1`; validator `1` is never awake and proposes
every other slot, so no block after slot `1` exists. The run is validator `0`'s ticks at
`0, …, 14`: nothing is delivered and nothing is submitted. The hash is an injection, so no
collision is observed. `run1_valid`, `run1_noExcuse`. This is the singleton witness of
`Singleton/` with the horizon extended to `t + 10Δ` for the slot-`1` proposal. -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Model

/-- Singleton seats, genesis root `0`. -/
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

abbrev V1 := Fin 2

/-- Validator `0` is always awake, validator `1` never. -/
def env1 : Env V1 := ⟨1, one_pos, 1, one_pos, fun v _ => decide (v = 0)⟩

noncomputable abbrev F1 := epbsFamily ep1
noncomputable abbrev P1 := protoOf F1 env1

/-- An injective hash. -/
noncomputable def hash1 : Wire.Item (Model.pubOf env1).n → Nat :=
  (Countable.exists_injective_nat (Wire.Item (Model.pubOf env1).n)).choose

theorem hash1_injective : Function.Injective hash1 :=
  (Countable.exists_injective_nat (Wire.Item (Model.pubOf env1).n)).choose_spec

/-- The tick of time `t`. -/
noncomputable def ev (t : Nat) : Event V1 P1.Object := .tick 0 (t : Int)

noncomputable def evs : List (Event V1 P1.Object) := (List.range 15).map ev

/-- Validator `0` holds the seats and proposes slot `1`; validator `1` proposes the others. -/
def sel1 : Role → Finset (Fin (Model.pubOf env1).n)
  | .c1 _ | .ptc _ => {⟨0, by decide⟩}
  | .proposer s => if s = 1 then {⟨0, by decide⟩} else {⟨1, by decide⟩}
  | _ => Finset.univ

noncomputable def run1 : Run F1 env1 where
  faultyAt _ := ∅
  faultyAt_mono _ _ _ := le_rfl
  horizon := 14
  events := evs
  key := Equiv.refl _
  sel := sel1
  submit _ _ := []
  relay _ _ := []
  hash := hash1
  issue q := q.2.2.elim
  verify _ _ := false

/-- The system run. -/
noncomputable abbrev R1 : (epbsSystem ep1 V1).Run := ⟨env1, run1⟩

theorem evs_get (i : Nat) (hi : i < 15) : run1.events[i]? = some (ev i) := by
  simp [run1, evs, hi]

theorem evs_length : run1.events.length = 15 := by simp [run1, evs]

theorem mem_evs {e : Event V1 P1.Object} : e ∈ run1.events ↔ ∃ t < 15, e = ev t := by
  simp [run1, evs, eq_comm]

theorem no_deliver {v : V1} {o : P1.Object} {t : Time} {i : Nat} :
    run1.events[i]? ≠ some (.deliver v o t) := by
  intro h
  have hi : i < 15 := evs_length ▸ (List.getElem?_eq_some_iff.1 h).1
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
    change (0 : Int) ≤ (t : Int) ∧ (t : Int) ≤ 14
    omega
  honest_only _ _ := by simp [run1]
  tick_total v t h0 h5 _ ha := by
    have h5' : t ≤ 14 := h5
    refine mem_evs.2 ⟨t.toNat, (Int.toNat_lt h0).2
      (lt_of_le_of_lt h5' (by decide : (14 : Int) < ((15 : Nat) : Int))), ?_⟩
    obtain rfl : v = 0 := by simpa [env1] using ha
    change Event.tick 0 t = Event.tick 0 ((t.toNat : Nat) : Int)
    rw [Int.toNat_of_nonneg h0]
  tick_awake v t h := by
    obtain ⟨_, _, h⟩ := mem_evs.1 h; cases h; rfl
  deliver_awake _ _ _ h := absurd h (fun h' => by
    obtain ⟨_, _, h'⟩ := mem_evs.1 h'; cases h')
  restart_at_wake v t h := by
    obtain ⟨_, _, h⟩ := mem_evs.1 h; cases h
  wake_restart v t _ _ _ h := by
    have h1 := h.1; have h2 := h.2
    simp only [env1, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
    exact absurd h1 h2
  unforgeable i _ _ _ h := absurd h no_deliver
  selValid r := by
    change (selection ep1 2 r).Admits (sel1 r)
    cases r <;> simp only [SelSpec.Admits, selection, ep1, sel1]
    all_goals first | rfl | (split <;> rfl)
  credentials := ⟨⟨fun q => q.2.2.elim, fun _ _ d => d.elim⟩, fun i _ _ _ h => absurd h no_deliver⟩

theorem run1_noExcuse : ¬ (epbsSystem ep1 V1).Excuse R1 := by
  rintro ⟨x, y, hxy, -, -, h⟩
  exact hxy (hash1_injective h)

end Consensus.EpbsGoldilocks.MultiNode.LongRun
