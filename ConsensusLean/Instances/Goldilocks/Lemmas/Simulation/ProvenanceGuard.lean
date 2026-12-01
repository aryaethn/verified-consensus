module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Interface
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGSafety
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.Constant
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.AttGuard

public section

/-! # Engine signings: client safety

Consequences of the engine signing history (`Provenance`): the actual engine input of a selected
proposal duty (`EngineProposalAt`) and pairwise non-slashable engine signings by the paper's G0.5
(`engine_signings_nonFraming`). -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- A selected proposal duty actually scheduled at a tick, with its actual input node.
The index and duty-list lookup supply the slot/time relation through the schedule; no bare
time equality replaces the execution witness. `rho.dutyStep` must gate both `act` and its
state effects by this selection, as in the engine repair. The clock uses the actual
engine time; slot equalities follow from absolute slot lengths/phase offsets, not network Δ. -/
def EngineProposalAt (v : V) (i p : Nat) (t : Time) (s : Slot)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) : Prop :=
  rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
    ∃ hs : 0 < s,
      ((Model.protoOf (compiled (goldilocks S)) E).duties t)[p]? = some (.propose s hs) ∧
      rho.ownKey v ∈ rho.sel (.proposer s) ∧
      nd = (rho.runDuties v
        ⟨(Model.protoOf (compiled (goldilocks S)) E).clock (rho.stateBefore i v).st t
          (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
        (((Model.protoOf (compiled (goldilocks S)) E).duties t).take p)).1

/-- Characterization of a selected proposal's actual engine input. -/
theorem engineProposalAt_iff (v : V) (i p : Nat) (t : Time) (s : Slot)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) :
    EngineProposalAt S rho v i p t s nd ↔
      rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ∃ hs : 0 < s,
          ((Model.protoOf (compiled (goldilocks S)) E).duties t)[p]? = some (.propose s hs) ∧
          rho.ownKey v ∈ rho.sel (.proposer s) ∧
          nd = (rho.runDuties v
            ⟨(Model.protoOf (compiled (goldilocks S)) E).clock (rho.stateBefore i v).st t
              (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
            (((Model.protoOf (compiled (goldilocks S)) E).duties t).take p)).1 := by rfl

/-- **Paper G0.5 (`FG.client_safety`) after the implementation history lemma.** Put both
signings in the history before an event after both signings, then apply client safety to its
`EntryInputs`. No node-simulation or network-timing premise is needed. -/
theorem engine_signings_nonFraming (hv : rho.ExecutionValid) {v : V}
    (hv' : v ∉ rho.faultyAt 0) {i p j q : Nat} {a b : FG.Att (Fintype.card V)}
    (ha : EngineSignsAt S rho hn v i p a) (hb : EngineSignsAt S rho hn v j q b) :
    ¬ FG.slashable a b := by
  obtain ⟨inputs, hi, _, hs⟩ := engine_event_signing_history S rho hn hv hv' (max i j + 1)
  exact FG.client_safety _ _ inputs hi a (hs i p a (by omega) ha)
    b (hs j q b (by omega) hb)

end Consensus.Goldilocks.Simulation

end
