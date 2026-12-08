module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEngine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.AttInventory

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Material that an actual FG micro-cut can add to the attestation pool.
Signing alone changes the durable record, not the pool. -/
def CutAttAvailable (available : Wire sp.n binding → Prop) : Cut (goldilocksNode sp) → Prop
  | .fg (.block b true) => ∀ a ∈ b.fgPayload, available (attObj a)
  | .fg (.attestation a) => available (attObj a)
  | _ => True

theorem cutAttAvailable_iff (available : Wire sp.n binding → Prop)
    (c : Cut (goldilocksNode sp)) : CutAttAvailable available c ↔
    match c with
    | .fg (.block b true) => ∀ a ∈ b.fgPayload, available (attObj a)
    | .fg (.attestation a) => available (attObj a)
    | _ => True := by cases c <;> rfl

/-- Pool inventory through a native micro-cut, without a stock FG replay. -/
theorem attInventory_cutPost {available : Wire sp.n binding → Prop}
    (self : Fin sp.n) (t : Time) (st : NodeState (goldilocksNode sp) R)
    (c : Cut (goldilocksNode sp)) (h : AttInventory available st.fg)
    (hc : CutAttAvailable available c) :
    AttInventory available (Node.cutPost AsChainShape.encodeAC self t st c).fg := by
  classical
  rw [cutAttAvailable_iff] at hc
  cases c with
  | ac l => simpa only [Node.cutPost_ac] using h
  | fg l =>
    rw [Node.cutPost_fg_store]
    cases l with
    | attestation a => exact attInventory_onAttestation h a hc
    | attest b a => cases a <;> exact h
    | block b accepted =>
      cases accepted with
      | false => exact h
      | true =>
        cases he : st.fg.onBlock AsChainShape.encodeAC b with
        | none => simpa only [he, Option.getD_none] using h
        | some next =>
          simpa only [he, Option.getD_some] using attInventory_onBlock h hc he

/-- Fold inventory along T's full timed history; no second event induction is needed. -/
theorem attInventory_timedFold {available : Wire sp.n binding → Prop}
    (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R)
    (cs : List (Time × Cut (goldilocksNode sp)))
    (h : AttInventory available st.fg)
    (hc : ∀ tc ∈ cs, CutAttAvailable available tc.2) :
    AttInventory available
      (cs.foldl (fun st tc => Node.cutPost AsChainShape.encodeAC self tc.1 st tc.2) st).fg := by
  induction cs generalizing st with
  | nil => exact h
  | cons tc cs ih =>
    exact ih _ (attInventory_cutPost self tc.1 st tc.2 h (hc tc List.mem_cons_self))
      (fun c hm => hc c (List.mem_cons_of_mem _ hm))

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Publication suppliers only need to cover admitted payloads in the actual native prefix. -/
theorem native_prefix_attInventory (v : V) (i : Nat)
    (available : Wire (Fintype.card V) S.vote → Prop)
    (hc : ∀ tc ∈ timedNativePrefix S epochOf rho hn v i, CutAttAvailable available tc.2) :
    AttInventory available (stateAt S epochOf rho hn v i).fg := by
  have h := attInventory_timedFold (rho.ownKey v) (stateAt S epochOf rho hn v 0).node
    (timedNativePrefix S epochOf rho hn v i) (attInventory_init available _) hc
  rwa [foldl_timedNativePrefix S epochOf rho hn v i] at h

/-- Inventory at an indexed micro-cut follows the same native prefix, not an engine replay. -/
theorem native_micro_attInventory (v : V) (i k : Nat)
    (available : Wire (Fintype.card V) S.vote → Prop)
    (hp : ∀ tc ∈ timedNativePrefix S epochOf rho hn v i, CutAttAvailable available tc.2)
    (hc : ∀ tc ∈ (timedCutsAt S epochOf rho hn v i).take k, CutAttAvailable available tc.2) :
    AttInventory available (timedMicroState S epochOf rho hn v i k).fg := by
  rw [timedMicroState_eq, timedNativeState_eq]
  exact attInventory_timedFold _ _ _ (native_prefix_attInventory S epochOf rho hn v i available hp)
      hc

omit [DecidableEq V] in
/-- A selected duty's actual admission fold supplies the inventory at its next boundary. -/
theorem duty_attInventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (available : Wire (Fintype.card V) S.vote → Prop)
    (h : AttInventory available (nd.st.1 hn).fg)
    (hc : ∀ c ∈ dutyCuts S epochOf rho hn v nd d, CutAttAvailable available c) :
    AttInventory available ((rho.dutyStep v nd d).1.st.1 hn).fg := by
  have hf := attInventory_timedFold (nd.st.1 hn).envelope.self (nd.st.1 hn).node
    ((dutyCuts S epochOf rho hn v nd d).map fun c => ((nd.st.1 hn).envelope.now, c)) h
    (by
      intro tc hmem
      obtain ⟨c, hsource, heq⟩ := List.mem_map.mp hmem
      subst tc
      exact hc c hsource)
  rw [List.foldl_map] at hf
  rwa [foldl_dutyCuts S epochOf rho hn v nd d] at hf

end Consensus.Goldilocks.Dynasty.Simulation

end
