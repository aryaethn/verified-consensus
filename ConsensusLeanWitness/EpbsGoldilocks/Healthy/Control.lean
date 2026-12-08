module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Run
public import ConsensusLeanTest.EpbsGoldilocks.ProjectionBridge

@[expose] public section

/-! # `FullVotesHeld` is not a run invariant (M3 plan §2.2)

The CMP comparison scope assumes `FullVotesHeld`: a FULL HEAD vote reaches a node only after
that node holds the binding envelope and its payload stamp. Honest handlers do not ensure this:
`AC.receive` holds a HEAD vote whatever its target, and `State.headStamp` resolves a FULL target
once the block and envelope stamps are in.

The control runs on the HK parameters. Slot 1's block `B` reached the node at `4`. Slot 2 has no
proposal, so an honest slot-2 voter votes `(B, FULL)`. At `9` the node receives that vote, and at
`10` `B`'s envelope, which also stamps the payload, both through the honest `AC.receive`. The vote
is held and resolved in the node's slot-2 HEAD view at `11` (`control_counted`), but it arrived
before the envelope, so `FullVotesHeld` fails (`control_not_held`).

On HK itself every slot has a proposal, so every honest HEAD vote targets PENDING and
`FullVotesHeld` holds there only vacuously. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model
open Goldilocks.AC (ACParams ETime)

/-- Genesis. -/
def ctlG : Blk := ⟨0, none, 0, k0, 0, [], ⟨none, ⟨0, k0, 0, 0⟩, ⟨∅, ∅⟩, []⟩⟩

/-- Slot 1's block, built by `1` with payload digest `7`. -/
def ctlB : Blk := ⟨2, some 0, 1, k0, 0, [], ⟨none, ⟨1, k1, 7, 0⟩, ⟨∅, ∅⟩, []⟩⟩

/-- `B`'s envelope. -/
def ctlP : Envelope spH.n := ⟨k1, 1, 2, 7⟩

/-- An honest slot-2 vote for `(B, FULL)`: slot 2 has no proposal. -/
def ctlV : HeadVote spH.n := ⟨k1, 2, ⟨2, .full⟩⟩

/-- The node's chain. -/
def ctlC : List Blk := [ctlG, ctlB]

/-- The node before `9`: genesis and `B` held, nothing else received. -/
def ctlA0 : State spH.n :=
  { latestConfirmed := ⟨0, .pending⟩, proposerKey := k0, blocks := [(ctlB, 4), (ctlG, 0)] }

/-- The node after receiving the FULL vote at `9` and then `B`'s envelope at `10`. -/
noncomputable def ctlA : State spH.n :=
  AC.receive spH (AC.receive spH ctlA0 9 (.head ctlV)) 10 (.envelope ctlP)

theorem ctlA_eq : ctlA = receiveC spH (receiveC spH ctlA0 9 (.head ctlV)) 10 (.envelope ctlP) := by
  unfold ctlA; rw [receive_eq, receive_eq]

/-- The FULL vote is held and resolved in the node's slot-2 HEAD view at `11`. -/
theorem control_counted :
    ctlV ∈ (ctlA.headView (chainFrame ctlC ctlG [0, 2]) 2 (ETime.of 11)).support := by
  rw [ctlA_eq, headView_eq]
  decide

/-- The envelope binds `B`, so the payload is the one the vote names FULL. -/
theorem control_binds : ctlP.Binds ctlB id := by decide

/-- **`FullVotesHeld` fails at a state the honest handlers reach.** The node holds the FULL vote
before it holds `B`'s envelope. -/
theorem control_not_held : ¬ Test.FullVotesHeld (chainFrame ctlC ctlG [0, 2]) ctlA := by
  intro h
  have hv : (ctlV, (9 : Time)) ∈ ctlA.heads := by rw [ctlA_eq]; decide
  obtain ⟨_, _, _, _, ⟨u, hu, he⟩, _⟩ := h ctlV 9 hv rfl
  have henv : ctlA.envelopes = [(ctlP, 10)] := by rw [ctlA_eq]; decide
  rw [henv, List.mem_singleton] at he
  rw [(Prod.mk.inj he).2] at hu
  norm_num at hu

end Consensus.EpbsGoldilocks.Healthy

end
