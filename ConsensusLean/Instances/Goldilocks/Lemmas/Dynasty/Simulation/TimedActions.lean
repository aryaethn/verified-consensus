module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCuts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

open Classical in
/-- Public ticks contribute their actual AC tick cut before proposal selection. -/
noncomputable def tickCuts (st : AsChainShape.State sp R binding) :
    List (Cut (goldilocksNode sp)) :=
  if sp.toParams.IsPublic st.envelope.now then
    [(Node.acCall st.envelope.self st.node st.envelope.now .tick).2]
  else []

theorem foldl_tickCuts (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) :
    (tickCuts st).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).node := by
  classical
  unfold tickCuts NodeAsChainShape.nodeTick
  dsimp only [AsChainShape.adapter]
  by_cases hp : sp.toParams.IsPublic st.envelope.now
  · simp only [hp, ite_true, List.foldl_cons, List.foldl_nil]
    exact Node.cutPost_acCall AsChainShape.encodeAC st.envelope.self st.node st.envelope.now .tick
  · simp only [hp, ite_false, List.foldl_nil]

/-- Proposal polling has an AC cut even when no proposal is returned. -/
noncomputable def proposalCuts (st : AsChainShape.State sp R binding) :
    List (Cut (goldilocksNode sp)) :=
  [.ac ⟨.proposal, st.fg.toStore.toFrame, []⟩]

theorem foldl_proposalCuts (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) (slot : Blocks.Slot) :
    (proposalCuts st).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter sign release) st slot).1.node := by
  unfold proposalCuts NodeAsChainShape.propose
  simp only [List.foldl_cons, List.foldl_nil, Node.cutPost_ac]
  dsimp only [AsChainShape.adapter]
  split <;> rfl

/-- The source update's native cut list, with own admission recorded separately. -/
noncomputable def updateCuts (st : AsChainShape.State sp R binding) :
    List (Cut (goldilocksNode sp)) :=
  let node := st.node
  let r := (goldilocksNode sp).toFG node.ac node.fg.toStore.toFrame st.envelope.now
  let next := { node with ac := r.1 }
  [.ac ⟨.toFG, node.fg.toStore.toFrame, []⟩] ++
    match r.2 with
    | none => []
    | some b => (Node.attest st.envelope.self next b).2

/-- Immediate release adds one own-attestation admission after signing. -/
noncomputable def updateAdmissions (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : List (Cut (goldilocksNode sp)) :=
  let node := st.node
  let r := (goldilocksNode sp).toFG node.ac node.fg.toStore.toFrame st.envelope.now
  match r.2 with
  | none => []
  | some b =>
      match node.fg.toStore.attest node.record st.envelope.self b with
      | none => []
      | some (a, _) => if release st.envelope.self st.envelope.now then
          [.fg (.attestation a)] else []

end Consensus.Goldilocks.Dynasty.Simulation

end
