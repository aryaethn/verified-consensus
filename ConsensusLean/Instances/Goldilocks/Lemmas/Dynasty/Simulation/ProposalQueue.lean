module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PublicationInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import Mathlib.Tactic.LinearCombination

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A slot start cannot also be the AC voting phase. -/
theorem slotStart_not_vote_phase (s : Nat) :
    sp.ts s ≠ sp.ts (sp.slot (sp.ts s)) + sp.Δ := by
  intro h
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  set k : Int := (sp.slot (sp.ts s) : Int)
  have he : sp.Δ * (4 * (s : Int) - 4 * k - 1) = 0 := by
    change 4 * sp.Δ * (s : Int) = 4 * sp.Δ * k + sp.Δ at h
    linear_combination h
  clear_value k
  rcases mul_eq_zero.mp he with he | he
  · exact hΔ.ne' he
  · have h₃ : (4 * (s : Int) - 4 * k - 1 : Int) = 0 := he
    omega

/-- At a non-voting tick, the shared AC call cannot extend the dynasty queue. -/
theorem nodeTick_outbox_of_not_vote (st : AsChainShape.State sp R binding) sign release
    (ht : st.envelope.now ≠ sp.ts (sp.slot st.envelope.now) + sp.Δ) :
    (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope.outbox =
      st.envelope.outbox := by
  classical
  have he : (AC.acOnTick sp st.envelope.self st.node.ac st.node.fg.toStore.toFrame
      st.envelope.now).2 = [] := by
    by_contra h
    exact ht (AC.acOnTick_vote_phase h).2
  unfold NodeAsChainShape.nodeTick
  split
  · change st.envelope.outbox ++ emitted st.envelope.voteIO
      [(Node.acCall st.envelope.self st.node st.envelope.now .tick).2] = _
    simp only [Node.acCall, ACInterface.step, emitted, List.flatMap_cons, List.flatMap_nil,
      he, List.filterMap_nil, List.append_nil]
  · rfl

/-- At a non-voting tick the two leading polls drain the queue, and the
proposal-poll step does not put a vote back into it. -/
theorem proposal_prefix_outbox_empty (st : AsChainShape.State sp R binding) sign release t t'
    (hb : st.envelope.outbox.length ≤ 1)
    (ht : st.envelope.now ≠ sp.ts (sp.slot st.envelope.now) + sp.Δ) :
    (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release)
      (AsChainShape.pollBatch release (AsChainShape.pollBatch release st t).1 t').1
      ).envelope.outbox = [] := by
  rw [nodeTick_outbox_of_not_vote]
  · exact two_polls_empty release st t t' hb
  · have h₁ := congrArg Prod.snd (pollBatch_identity st release t)
    have h₂ := congrArg Prod.snd
      (pollBatch_identity (AsChainShape.pollBatch release st t).1 release t')
    dsimp only at h₁ h₂
    rwa [h₂, h₁]

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- The seen-or-pending invariant discharges both native proposal guards as
soon as its actual duty prefix has drained the pending queue. -/
theorem proposal_duty_released_of_inventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (s : Blocks.Slot) (hs : 0 < s) (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (par : Blocks.ParentRef) (info : Info) (cs : List (Wire (Fintype.card V) S.vote))
    (hp : (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
        (nd.st.1 hn).envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
      (nd.st.1 hn) s).2 = some (par, info, cs))
    (hi : AttInventory (AttAvailable nd.seen (nd.st.1 hn)) (nd.st.1 hn).fg)
    (hq : (nd.st.1 hn).envelope.outbox = []) :
    (rho.dutyStep v nd (.propose s hs)).2 =
      [Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
        (.item ⟨par, s, Blocks.encodeTxs nd.st.2, info⟩) cs] := by
  have hg := proposal_guards_of_attInventory (nd.st.1 hn) (S.sign (pubOf E))
    (S.release (pubOf E)) s nd.seen hi hq hp (rho.ownKey v) (Blocks.encodeTxs nd.st.2)
  exact proposal_duty_released S epochOf rho hn v nd s hs hsel par info cs hp hg.1 hg.2

end Consensus.Goldilocks.Dynasty.Simulation

end
