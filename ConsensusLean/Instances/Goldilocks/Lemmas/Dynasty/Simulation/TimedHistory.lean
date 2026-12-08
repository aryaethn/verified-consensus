module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReader
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Projection
import ConsensusLean.Lemmas.Model.Objects

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)

/-- Native engine-cut history. Each successor executes the actual dynasty
adapter, including its registry-dependent FG transition. There is deliberately
no stock node-run claim here. Cuts are engine cuts, not AC handler micro-cuts. -/
noncomputable def timedWorld : Nat → V →
    Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  | 0 => rho.stateBefore 0
  | i + 1 => match rho.events[i]? with
    | none => timedWorld i
    | some e => rho.step (timedWorld i) e

theorem timedWorld_zero : timedWorld S epochOf rho 0 = rho.stateBefore 0 := by rfl

theorem timedWorld_succ (i : Nat) : timedWorld S epochOf rho (i + 1) =
    match rho.events[i]? with
    | none => timedWorld S epochOf rho i
    | some e => rho.step (timedWorld S epochOf rho i) e := by rfl

/-- The native recursive history agrees with the execution at every engine cut,
including terminal and out-of-range cuts. -/
theorem timedWorld_eq (i : Nat) : timedWorld S epochOf rho i = rho.stateBefore i := by
  induction i with
  | zero => exact timedWorld_zero S epochOf rho
  | succ i ih =>
    rw [timedWorld_succ, ih]
    cases he : rho.events[i]? with
    | none =>
      simp only [Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil]
    | some e => exact (rho.stateBefore_succ he).symm

variable (hn : 1 ≤ Fintype.card V)

/-- The node envelope at an engine cut. The full registry-indexed state is
retained separately in `timedWorld`. -/
noncomputable def timedState (v : V) (i : Nat) :=
  ((timedWorld S epochOf rho i v).st.1 hn).envelope.node

/-- Main native-state correspondence. No collision, validity, honesty or
constant-registry hypothesis is necessary. -/
theorem timed_state_at (v : V) (i : Nat) :
    timedState S epochOf rho hn v i = (stateAt S epochOf rho hn v i).envelope.node := by
  unfold timedState
  rw [timedWorld_eq]

/-- The stored clock on the native history is the execution's last clock write. -/
theorem timed_clock_at (v : V) (i : Nat) :
    ((timedWorld S epochOf rho i v).st.1 hn).envelope.now = lastClock S epochOf rho v i := by
  rw [timedWorld_eq]
  exact now_eq_lastClock S epochOf rho hn v i

/-- A prefix ending at engine cut `j` agrees with the full native history at all
earlier cuts. This is an engine prefix, not a stock `GoldilocksRun.upTo`. -/
noncomputable def timedPrefix (j : Nat) (v : V) (i : Nat) :=
  timedState S epochOf rho hn v (min i j)

theorem timed_prefix_state_at (v : V) {i j : Nat} (hij : i ≤ j) :
    timedPrefix S epochOf rho hn j v i = (stateAt S epochOf rho hn v i).envelope.node := by
  unfold timedPrefix
  rw [min_eq_left hij, timed_state_at]

/-- Exact read transport at a native prefix's endpoint. The stock projection is
used only to interpret the output, not to replay the dynasty transition. -/
theorem timed_read_at (v : V) (i : Nat) (g : Out) :
    (chainTrace rho).read g v i =
      outOf ⟨((timedWorld S epochOf rho i v).st.1 hn).fg.toStore,
        (timedPrefix S epochOf rho hn i v i).ac,
        (timedPrefix S epochOf rho hn i v i).record⟩
        (lastClock S epochOf rho v i) g := by
  rw [timed_prefix_state_at S epochOf rho hn v le_rfl]
  rw [timedWorld_eq, read_eq_out, ← now_eq_lastClock S epochOf rho hn v i]

/-- Ready-reader transport on the native prefix, with the one-unit clock slack
paid explicitly. Prefix state and read transport are `timed_prefix_state_at`
and `timed_read_at`; no AC history or FG replay law is asserted. -/
theorem timed_prefix_reader_at (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) {c : Time} (hc : 0 ≤ c)
    (hr : rho.point.Ready (c + 1) v (rho.cutTime i)) :
    timedPrefix S epochOf rho hn i v i = (stateAt S epochOf rho hn v i).envelope.node ∧
      rho.point.Ready c v (lastClock S epochOf rho v i) := by
  refine ⟨timed_prefix_state_at S epochOf rho hn v le_rfl, ?_⟩
  rw [← now_eq_lastClock S epochOf rho hn v i]
  exact ready_at_stored_now S epochOf rho hn hv hi hc hr

end Consensus.Goldilocks.Dynasty.Simulation

end
