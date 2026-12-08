module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.Lemmas.Model.Canonical.Unforgeable

public section

/-! # Held block inputs are their proposer's mempool

A non-genesis block held in an honest node's native FG store, whose proposer is honest at the
read, carries in its input exactly the encoded mempool of that proposer at its release: the held
block's object was released by its signer (`nativeTrace_held_proposer_released`), and a released
signed item carries its releaser's mempool (`Shape.released_item_payload`). -/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- **A held block's input is its honest proposer's mempool at a release.** -/
theorem nativeTrace_held_input (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time)
    (ht : ∀ j < k, (nativeTrace S epochOf rho hn).time j ≤ t)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ ((nativeTrace S epochOf rho hn).state y k).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hh : rho.key B.proposer ∉ rho.faultyAt t) :
    ∃ τ, B.input = Blocks.encodeTxs (Model.mempool rho.inbox (rho.key B.proposer) τ) := by
  obtain ⟨i, u, hs, ho⟩ := nativeTrace_held_proposer_released S epochOf rho hn hv y k t ht hb hg hh
  rw [blockObj_eq] at ho
  exact ⟨u, released_item_payload hv ⟨i, hs, ho⟩⟩

/-- **A block held at an engine cut has its honest proposer's mempool as input.** -/
theorem held_input_at (hv : rho.ExecutionValid) (v : V) (i : Nat) (hi : i ≤ rho.events.length)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hh : rho.key B.proposer ∉ rho.faultyAt (rho.cutTime i)) :
    ∃ τ, B.input = Blocks.encodeTxs (Model.mempool rho.inbox (rho.key B.proposer) τ) := by
  have ho := held_in_view_at S epochOf rho hn v i hB hg
  have hs : rho.signerOf (blockObj (S.params (pubOf E) hn) B) = some (rho.key B.proposer) := by
    simp only [Model.Run.signerOf, blockObj_eq, Model.Obj.signer?, Model.Obj.auth,
      Option.map_some]
  obtain ⟨j, -, u, hj, ho⟩ := rho.signed_seen_released hv hi (rho.viewIdx_closure ho) hh hs
  rw [blockObj_eq] at ho
  exact ⟨u, released_item_payload hv ⟨j, hj, ho⟩⟩

/-- **On a causal run, a held block's proposer acted, and its input is its mempool.** A validator
that never acts has no held non-genesis block: the block's object was released by its signer at
a sending event (`causal_safe`), and only honest nodes have events. -/
theorem held_input_causal (hv : rho.ExecutionValid) (hc : rho.Causal) (v : V) (i : Nat)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    ∃ τ, rho.key B.proposer ∉ rho.faultyAt τ ∧
      B.input = Blocks.encodeTxs (Model.mempool rho.inbox (rho.key B.proposer) τ) := by
  have ho := rho.viewIdx_closure (held_in_view_at S epochOf rho hn v i hB hg)
  obtain ⟨r, hr, hcon⟩ := (Model.mem_closure_iff _ _).mp ho
  have hs : rho.signerOf (blockObj (S.params (pubOf E) hn) B) = some (rho.key B.proposer) := by
    simp only [Model.Run.signerOf, blockObj_eq, Model.Obj.signer?, Model.Obj.auth,
      Option.map_some]
  obtain ⟨j, τ, -, hj, hjo⟩ :=
    Model.Run.signedBefore_iff.mp
      (Model.Run.safeBefore_iff.mp ((rho.causal_safe hc i).1 v r hr) _ hcon) _ hs
  have hhon : rho.key B.proposer ∉ rho.faultyAt τ := by
    rcases hj with he | ⟨o, he⟩
    · exact hv.honest_only _ (List.mem_of_getElem? he)
    · exact hv.honest_only _ (List.mem_of_getElem? he)
  rw [blockObj_eq] at hjo
  exact ⟨τ, hhon, released_item_payload hv ⟨j, hj, hjo⟩⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
