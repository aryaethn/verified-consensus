module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client

@[expose] public section

/-! # adv2: the final seed needs a timeout gap, not an `fgSlots` gap (scratch)

The FG of the `G4aRejection/FGWithhold` fixtures: four validators, `q = 3`, genesis root `0`,
FG timeout `δt = 20` (ePBS `clock` sets `δt := ep.timeout`, `Spec/Family.lean:40`). Validator
`2` is faulty and withholds; `0, 1, 3` are honest. Before GST, honest `3` targeted a competing
height-2 entry `A'` (root 12), so its record has `target 2 = A'`.

* `a_state`, `c_state`: `A` (root 11, slot 1) enters height 2. `C` (root 13, slot 5) carries the
  height-2 targets of `0, 1` and the faulty `2`, plus `3`'s timeout naming `A`. Height 1 is
  finalized and `A` is justified, so `C` enters height 3 with entry `C`.
* `three_no_fin_pair`: `3`'s height-3 row for `C` carries no finality pair for `(2, A)`.
  `permits` fails on its earlier target for `A'` (and on its timeout naming `A`).
* `stuck_at_22`: a block at slot 22 carrying every honest height-3 row (targets of `0, 1, 3`,
  with fin pairs from `0, 1` only) stays at height 3. The target quorum is there, but
  `justifies` needs `hF = hj = 2`, and two fin bits are short of `q`. Timeout needs
  `ThSlot + δt = 5 + 20 ≤ slot`.
* `advance_at_25`: the same rows at slot 25 time out into height 4. -/

namespace Consensus.EpbsGoldilocks.Test.Adv2.FinalSeed

open Goldilocks Goldilocks.FG

abbrev gp : FGParams := ⟨4, by decide, 20, 0⟩

def a1 (i : Fin 4) : Att 4 := ⟨i, 1, 0, false, none⟩
def a2 (i : Fin 4) (T : Nat) (timeout : Bool) : Att 4 := ⟨i, 2, T, timeout, some (1, 0)⟩
def a3 (i : Fin 4) (fin : Option (Nat × Nat)) : Att 4 := ⟨i, 3, 13, false, fin⟩

def summary (σ : ChainState 4) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (σ.h, σ.Th, σ.ThSlot, σ.J, σ.hj, σ.hF)

def σA : Option (ChainState 4) :=
  gp.stateTransition (ChainState.init gp) ⟨11, 1, (1 : Fin 4), [a1 0, a1 1, a1 2, a1 3]⟩

theorem a_state : σA.map summary = some (2, 11, 1, 0, 1, 0) := by decide

def σC : Option (ChainState 4) :=
  σA.bind fun σ => gp.stateTransition σ
    ⟨13, 5, (0 : Fin 4), [a2 0 11 false, a2 1 11 false, a2 2 11 false, a2 3 11 true]⟩

theorem c_state : σC.map summary = some (3, 13, 5, 11, 2, 1) := by decide

/-- `3`'s record: a pre-GST target for `A'` at height 2, its timeout naming `A`, the height-1
target, and the finality lock it signed at height 2. -/
def rec3 : Record := ⟨fun h => if h = 1 then some 0 else if h = 2 then some 12 else none,
  fun h => if h = 2 then {11} else ∅, fun h => if h = 1 then some 0 else none⟩

theorem three_no_fin_pair :
    (σC.map fun σ => rec3.finalityPair σ) = some none := by decide

/-- The honest height-3 rows: targets naming `C`; only `0` and `1` carry the pair `(2, A)`. -/
def rows : List (Att 4) := [a3 0 (some (2, 11)), a3 1 (some (2, 11)), a3 3 none]

theorem stuck_at_22 :
    (σC.bind fun σ => gp.stateTransition σ ⟨14, 22, (1 : Fin 4), rows⟩).map summary =
      some (3, 13, 5, 11, 2, 1) := by decide

theorem advance_at_25 :
    (σC.bind fun σ => gp.stateTransition σ ⟨14, 25, (1 : Fin 4), rows⟩).map summary =
      some (4, 14, 25, 11, 2, 1) := by decide

end Consensus.EpbsGoldilocks.Test.Adv2.FinalSeed

end
