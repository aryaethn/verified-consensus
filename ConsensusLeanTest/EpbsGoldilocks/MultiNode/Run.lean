module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
public import ConsensusLean.Lemmas.Model.Canonical.Events

@[expose] public section

/-! # The two-node run: parameters and the base run

Two validators (`V = Fin 2`, keys `k0` and `k1`), `Δ = 1`, both awake and honest throughout,
horizon `5`. Key `k0` holds every committee seat and proposes every slot; key `k1` is the
designated builder of every slot, the only one whose collateral covers a bid, and the only eager
builder. The base run has no events; the run of the witness (`MultiNode/Stages`) adds its
events with `withEvents`. The hash is an injection, so no collision is observed. -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Model

/-- Two validators: only key `1` can bid, and it is eager. -/
def ep2 : EpbsParams where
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
  collateral k := if k = 1 then 1 else 0
  eager k := decide (k = 1)

abbrev V2 := Fin 2

def env2 : Env V2 := ⟨1, one_pos, 1, one_pos, fun _ _ => true⟩

noncomputable abbrev F2 := epbsFamily ep2
noncomputable abbrev P2 := protoOf F2 env2

/-- The public parameters and the AC clock of the run. -/
noncomputable abbrev pub2 : Model.Public := Model.pubOf env2

noncomputable abbrev sp2 : Goldilocks.AC.ACParams := clock ep2 pub2 (by decide)

noncomputable abbrev ac2 : Goldilocks.NodeAC sp2.toParams := epbsAC sp2

/-- The two keys. -/
def k0 : Fin pub2.n := ⟨0, by decide⟩

def k1 : Fin pub2.n := ⟨1, by decide⟩

theorem k0_ne_k1 : k0 ≠ k1 := by decide

/-- Key `0` holds every seat and proposes; key `1` is the designated builder. -/
noncomputable def sel2 : Role → Finset (Fin pub2.n)
  | .c1 _ | .ptc _ | .proposer _ => {k0}
  | .designated _ => {k1}
  | _ => Finset.univ

/-- An injective hash. -/
noncomputable def hash2 : Wire.Item pub2.n → Nat :=
  (Countable.exists_injective_nat (Wire.Item pub2.n)).choose

theorem hash2_injective : Function.Injective hash2 :=
  (Countable.exists_injective_nat (Wire.Item pub2.n)).choose_spec

/-- The base run: no fault, no transaction, no event. -/
noncomputable def base2 : Run F2 env2 where
  faultyAt _ := ∅
  faultyAt_mono _ _ _ := le_rfl
  horizon := 5
  events := []
  key := Equiv.refl _
  sel := sel2
  submit _ _ := []
  relay _ _ := []
  hash := hash2
  issue q := q.2.2.elim
  verify _ _ := false

theorem ownKey_zero : base2.ownKey 0 = k0 := rfl

theorem ownKey_one : base2.ownKey 1 = k1 := rfl

theorem sel_univ {r : Role} (h : r = .builder ∨ r = .fg ∨ r = .localDuty) (k : Fin pub2.n) :
    k ∈ base2.sel r := by
  rcases h with rfl | rfl | rfl <;> exact Finset.mem_univ k

theorem sel_valid : base2.SelValid := by
  intro r
  change (selection ep2 2 r).Admits (sel2 r)
  cases r <;> simp only [SelSpec.Admits, selection, ep2, sel2] <;> rfl

theorem mempool_nil (v : V2) (t : Time) : mempool base2.inbox v t = [] := by
  unfold mempool
  split
  · rfl
  · simp [Run.inbox, base2]

/-- The tick of node `v` at time `t`. -/
noncomputable def tk (v : V2) (t : Nat) : Event V2 P2.Object := .tick v (t : Int)

/-- The two ticks of time `t`. -/
noncomputable def ticks (t : Nat) : List (Event V2 P2.Object) := [tk 0 t, tk 1 t]

end Consensus.EpbsGoldilocks.MultiNode
