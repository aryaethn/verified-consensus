module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View

@[expose] public section

/-! # X4 (ii): FG chain states of the faulty-withholding trace

The FG half of the G1/G3 persistence trace, evaluated on the stock state transition. Four
validators, `q = 3`, timeout `6` slots, genesis root `0`; validator `3` is faulty. Slots stand for
`s = 10`: `X1` (root 11, slot 9 = `s−1`) and `Y1` (root 21, slot 3, before GST) both carry the
height-1 quorum on genesis and enter height 2. Honest `0, 1` signed the height-2 target `Y1` before
GST; honest `2` signs the target `X1`; the faulty `3` signs `Y1` and withholds it.

* `y1_state`, `x1_state`: both lines are at height 2 with height 1 justified (`hj = 1`).
* `honest_y_short`: the two honest `Y1` votes alone neither finalize height 1 nor justify height 2.
* `y'_justifies` (variant a, `Y′` at slot 14 = `s+4`): with the faulty vote, `Y′` finalizes height 1
  (so the guard `¬previousHeightJustified ∨ hF = hj` of `justifies` holds with `hF = hj = 1`),
  justifies `Y1` at height 2 and enters height 3.
* `honest_timeout`: the honest `Y1` signers may still sign a timeout naming `X1` (`heightPair`).
* `b_state`: `B` (root 13, slot 10) carries the three `X1` progress votes and stays at height 2;
  `c_line_slot14`: a C-line block at slot 14 still cannot time out (`9 + 6 > 14`).
* `d_times_out` (variant b, `D` at slot 15 = `s+5`): `D`, child of `B`, times out into height 3
  without moving `J`.
* `x_not_viable`, `x_viable_before`: at a store with `hmax = 3`, a height-2 block is viable when the
  store's justification has height 1 (after `D` alone) and is not when it is `Y1` at height 2
  (after `Y′`), unless it extends `Y1`. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.FGWithhold

open Goldilocks Goldilocks.FG

abbrev gp : FGParams := ⟨4, by decide, 6, 0⟩

theorem q_eq : gp.q = 3 := rfl

/-- A height-1 target on genesis (no finality pair at the initial state). -/
def a1 (i : Fin 4) : Att 4 := ⟨i, 1, 0, false, none⟩

/-- A height-2 vote naming `T`, with the finality pair `(1, genesis)`. -/
def a2 (i : Fin 4) (T : Nat) (timeout : Bool) : Att 4 := ⟨i, 2, T, timeout, some (1, 0)⟩

def summary (σ : ChainState 4) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (σ.h, σ.Th, σ.ThSlot, σ.J, σ.hj, σ.hF)

def σY1 : Option (ChainState 4) :=
  gp.stateTransition (ChainState.init gp) ⟨21, 3, (3 : Fin 4), [a1 0, a1 1, a1 2, a1 3]⟩

def σX1 : Option (ChainState 4) :=
  gp.stateTransition (ChainState.init gp) ⟨11, 9, (1 : Fin 4), [a1 0, a1 1, a1 2, a1 3]⟩

theorem y1_state : σY1.map summary = some (2, 21, 3, 0, 1, 0) := by decide
theorem x1_state : σX1.map summary = some (2, 11, 9, 0, 1, 0) := by decide

/-- Without the faulty share the `Y1` quorum is short: height stays 2, `J` stays genesis. -/
theorem honest_y_short :
    (σY1.bind fun σ => gp.stateTransition σ
      ⟨22, 14, (3 : Fin 4), [a2 0 21 false, a2 1 21 false]⟩).map summary =
      some (2, 21, 3, 0, 1, 0) := by decide

/-- **Variant (a).** `Y′` carries the withheld faulty vote: height 1 is finalized first, so the
`justifies` guard holds, `Y1` is justified at height 2 and `Y′` enters height 3. -/
theorem y'_justifies :
    (σY1.bind fun σ => gp.stateTransition σ
      ⟨22, 14, (3 : Fin 4), [a2 0 21 false, a2 1 21 false, a2 3 21 false]⟩).map summary =
      some (3, 22, 14, 21, 2, 1) := by decide

/-- An honest validator whose height-2 target is `Y1` may sign a timeout naming `X1`. -/
def recY : Record := ⟨fun h => if h = 1 then some 0 else if h = 2 then some 21 else none,
  fun _ => ∅, fun h => if h = 1 then some 0 else none⟩

theorem honest_timeout : recY.heightPair 2 11 = some (2, 11, true) := by decide

/-- `B` on `X1`: the `X1` target of `2` and timeouts of `0, 1` form a progress quorum, height 1 is
finalized, and `B` stays at height 2 (no target quorum; `9 + 6 > 10`). -/
def bAtts : List (Att 4) := [a2 2 11 false, a2 0 11 true, a2 1 11 true]

def σB : Option (ChainState 4) :=
  σX1.bind fun σ => gp.stateTransition σ ⟨13, 10, (1 : Fin 4), bAtts⟩

theorem b_state : σB.map summary = some (2, 11, 9, 0, 1, 1) := by decide

theorem b_prog : σB.map (fun σ => σ.prog.card) = some 3 := by decide

/-- A C-line block at slot 14 still cannot time out. -/
theorem c_line_slot14 :
    (σB.bind fun σ => gp.stateTransition σ ⟨16, 14, (1 : Fin 4), []⟩).map summary =
      some (2, 11, 9, 0, 1, 1) := by decide

/-- **Variant (b).** `D` (slot 15, child of `B`) times out into height 3; `J` stays genesis. -/
theorem d_times_out :
    (σB.bind fun σ => gp.stateTransition σ ⟨14, 15, (3 : Fin 4), []⟩).map summary =
      some (3, 14, 15, 0, 1, 1) := by decide

variable {P : Goldilocks.Params} {ACP : Type} (st : Store P ACP) (X : NodeBlock P ACP)

/-- After `Y′`: `hmax = 3`, the store's justification is `Y1` at height 2, and a height-2 block
not extending it is not viable. -/
theorem x_not_viable (hmax : st.hmax = 3) (hj : st.hj = 2) (h : (st.σ X.root).h = 2)
    (hJ : ¬st.Anc st.J X) : ¬st.IsViable X := by
  rintro (h1 | ⟨-, h3 | h3⟩) <;> first | omega | exact hJ h3

/-- After `D` alone: `hmax = 3` but the store's justification has height 1, so a height-2 block
is viable. -/
theorem x_viable_before (hmax : st.hmax = 3) (hj : st.hj = 1) (h : (st.σ X.root).h = 2) :
    st.IsViable X :=
  Or.inr ⟨by omega, Or.inl (by omega)⟩

end Consensus.EpbsGoldilocks.Test.G4aRejection.FGWithhold

end
