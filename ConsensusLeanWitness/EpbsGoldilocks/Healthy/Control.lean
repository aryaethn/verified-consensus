module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Run
public import ConsensusLeanTest.EpbsGoldilocks.ProjectionBridge

@[expose] public section

/-! # `FullVotesHeld` is not a run invariant (M3 plan §2.2)

The CMP comparison scope assumes `FullVotesHeld`: a FULL HEAD vote reaches a node only after
that node holds the binding envelope and its own sample of it. Honest handlers do not ensure this.
`State.headStamp` resolves a FULL target from the block and envelope stamps alone, and `ServiceR`
allows the receiver's sample up to `Δ` after the envelope arrives.

The control runs on the HK parameters. Slot 1's block `B` reached the node at `4`. Slot 2 has no
proposal, so an honest slot-2 voter votes `(B, FULL)`. At `9` the node first receives `B`'s
envelope and then that vote, both through the honest `AC.receive`. Its sample arrives at `10`,
within `Δ` of the envelope. Before that sample, the vote is held and resolved in the node's
slot-2 HEAD view (`control_counted`), and `FullVotesHeld` fails (`control_not_held`).

On HK itself every slot has a proposal, so every honest HEAD vote targets PENDING and
`FullVotesHeld` holds there only vacuously. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model
open Goldilocks.AC (ACParams ETime)

/-- Genesis. -/
def ctlG : Blk := ⟨0, none, 0, k0, 0, [], ⟨none, ⟨0, k0, 0, 0⟩, ⟨∅, ∅⟩, ⟨∅, ∅⟩, []⟩⟩

/-- Slot 1's block, built by `1` with payload digest `7`. -/
def ctlB : Blk := ⟨2, some 0, 1, k0, 0, [], ⟨none, ⟨1, k1, 7, 0⟩, ⟨∅, ∅⟩, ⟨∅, ∅⟩, []⟩⟩

/-- `B`'s envelope. -/
def ctlP : Envelope spH.n := ⟨k1, 1, 2, 7⟩

/-- An honest slot-2 vote for `(B, FULL)`: slot 2 has no proposal. -/
def ctlV : HeadVote spH.n := ⟨k1, 2, ⟨2, .full⟩⟩

/-- The node's chain. -/
def ctlC : List Blk := [ctlG, ctlB]

/-- The node before `9`: genesis and `B` held, nothing else received. -/
def ctlA0 : State spH.n :=
  { latestConfirmed := ⟨0, .pending⟩, proposerKey := k0, blocks := [(ctlB, 4), (ctlG, 0)] }

/-- The node after receiving `B`'s envelope and then the FULL vote, both at `9`. -/
noncomputable def ctlA : State spH.n :=
  AC.receive spH (AC.receive spH ctlA0 9 (.envelope ctlP)) 9 (.head ctlV)

theorem ctlA_eq : ctlA = receiveC spH (receiveC spH ctlA0 9 (.envelope ctlP)) 9 (.head ctlV) := by
  unfold ctlA; rw [receive_eq, receive_eq]

/-- The FULL vote is held and resolved in the node's slot-2 HEAD view at `10`. -/
theorem control_counted :
    ctlV ∈ (ctlA.headView (chainFrame ctlC ctlG [0, 2]) 2 (ETime.of 10)).support := by
  rw [ctlA_eq, headView_eq]
  decide

/-- The envelope binds `B`, so the payload is the one the vote names FULL. -/
theorem control_binds : ctlP.Binds ctlB id := by decide

/-- **`FullVotesHeld` fails at a state the honest handlers reach.** The node holds the FULL vote
before its own sample of `B`'s payload. -/
theorem control_not_held : ¬ Test.FullVotesHeld (chainFrame ctlC ctlG [0, 2]) ctlA := by
  intro h
  have hv : (ctlV, (9 : Time)) ∈ ctlA.heads := by rw [ctlA_eq]; decide
  obtain ⟨_, _, _, _, _, _, u, _, hu⟩ := h ctlV 9 hv rfl
  have hobs : ctlA.observations = [] := by rw [ctlA_eq]; decide
  rw [hobs] at hu
  exact List.not_mem_nil hu

end Consensus.EpbsGoldilocks.Healthy

end
