module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierRuntimeDecode
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape Goldilocks.Simulation

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Durable recursive wrappers keep their original signer on restart. The
engine must restore the same key and advance, rather than rewind, the clock. -/
theorem wrappersDecoded_restore (hash : Blocks.Header Info → Nat)
    (sign release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (t : Time)
    (h : WrappersDecoded (digestsOf hash) st.envelope)
    (hk : k = st.envelope.self) (ht : st.envelope.now ≤ t) :
    WrappersDecoded (digestsOf hash)
      (NodeAsChainShape.restore (AsChainShape.adapter sign release) k st t).envelope := by
  subst k
  exact h.mono rfl rfl rfl ht

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every retained native clock is nonnegative on a valid schedule, including
cuts past the end of the event list. -/
theorem now_nonneg (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    0 ≤ (stateAt S epochOf rho hn v i).envelope.now := by
  rw [now_eq_lastClock]
  induction i with
  | zero => rw [lastClock_zero]
  | succ i ih =>
    rw [lastClock_succ]
    cases he : rho.events[i]? with
    | none => exact ih
    | some e =>
      have ht := (hv.in_horizon e (List.mem_of_getElem? he)).1
      cases e <;> dsimp only at ht ⊢
      · split <;> assumption
      · exact ih
      · split <;> assumption

/-- Restart decoding transport at an actual engine cut obtains key identity
and monotone time from the native engine, not from a stock replay. -/
theorem stateAt_wrappersDecoded_restore (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (t : Time) (he : rho.events[i]? = some (.restart v t))
    (h : WrappersDecoded (digestsOf rho.hash) (stateAt S epochOf rho hn v i).envelope) :
    WrappersDecoded (digestsOf rho.hash)
      (NodeAsChainShape.restore (AsChainShape.adapter (S.sign (pubOf E))
        (S.release (pubOf E))) (rho.ownKey v) (stateAt S epochOf rho hn v i) t).envelope :=
  wrappersDecoded_restore rho.hash _ _ _ _ _ h
    (self_eq_ownKey S epochOf rho hn v i).symm (now_le_event S epochOf rho hn hv v he)

end Consensus.Goldilocks.Dynasty.Simulation
