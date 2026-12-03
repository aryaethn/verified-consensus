module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Chain
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics

@[expose] public section

/-! # Healthy kit: parameters

Two validators (`V = Fin 2`, keys `k0` and `k1`), `Δ = ΔFG = 1`, both honest and awake throughout.
Both keys hold both C1 seats and both PTC seats of every slot (`headSeats = ptcSeats = 2`); `k0`
proposes the odd slots and `k1` the even ones. Only `k1` can bid (`collateral`), and it waits
(`eager = false`, `builderDelay = 0`). The hash of an item is its slot,
so the beacon of the slot-`s` item has root `s + 1` and genesis has root `0`. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Model

def epH : EpbsParams where
  k := 2
  two_le_k := le_rfl
  fgSlots := 2
  two_le_fgSlots := le_rfl
  timeout := 6
  genesisRoot := 0
  headSeats := 2
  ptcSeats := 2
  headSeats_pos := two_pos
  ptcSeats_pos := two_pos
  collateral k := if k = 1 then 1 else 0

abbrev VH := Fin 2

def envH : Env VH := ⟨1, one_pos, 1, one_pos, fun _ _ => true⟩

noncomputable abbrev FH := epbsFamily epH
noncomputable abbrev PH := protoOf FH envH
abbrev pubH : Model.Public := Model.pubOf envH
abbrev N : Nat := pubH.n

theorem N_eq : N = 2 := rfl

noncomputable abbrev spH : Goldilocks.AC.ACParams := clock epH pubH (by decide)
noncomputable abbrev acH : Goldilocks.NodeAC spH.toParams := epbsAC spH

def k0 : Fin N := ⟨0, by decide⟩
def k1 : Fin N := ⟨1, by decide⟩

/-- Both keys hold every seat; `k0` proposes the odd slots, `k1` the even ones. -/
def selH : Role → Finset (Fin N)
  | .proposer s => if s % 2 = 1 then {k0} else {k1}
  | _ => Finset.univ

/-- The hash of an item is its slot: one item per slot is observed. -/
def hashH (i : Wire.Item N) : Nat := i.slot

abbrev Blk := Beacon spH.n
abbrev Obj := Wire.Object N

/-- Genesis. -/
noncomputable abbrev G : Blk := spH.toParams.genesisBlock acH.genesisPayload

theorem G_root : G.root = 0 := rfl

end Consensus.EpbsGoldilocks.Healthy

end
