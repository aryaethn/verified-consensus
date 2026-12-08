module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Publication
import ConsensusLean.Lemmas.Model.DutyFold

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)

section Local

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Proposal payloads carry only attestations drawn from the actual FG pool. -/
theorem proposal_carried (st : AsChainShape.State sp R binding) sign release s
    {par : ParentRef} {info : Info} {cs : List (Wire sp.n binding)}
    (hp : (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).2 = some (par, info, cs)) :
    ∃ atts p, info = encodeInfo atts p ∧ cs = payloadObjs atts p ∧
      ∀ a ∈ atts, a ∈ st.fg.atts := by
  classical
  unfold NodeAsChainShape.propose at hp
  dsimp only at hp
  split at hp
  · cases hp
  · cases hp
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro a ha
    exact (List.mem_filter.mp ha).1

/-- Once the FG pool is seen, both actual proposal release guards hold.
AC payload votes are encoded data, not carried objects. -/
theorem proposal_guards (st : AsChainShape.State sp R binding) sign release s
    (seen : List (Wire sp.n binding))
    (ha : ∀ a ∈ st.fg.atts, attObj a ∈ seen.flatMap Model.Obj.parts)
    {par : ParentRef} {info : Info} {cs : List (Wire sp.n binding)}
    (hp : (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).2 = some (par, info, cs))
    (k : Fin sp.n) (x : Nat) :
    cs.all (fun o => decide (o ∈ seen.flatMap Model.Obj.parts)) = true ∧
      (dependencies sp.n).ready (seen.flatMap Model.Obj.parts)
        (Model.Obj.mk (.signed k (.proposer s)) (.item ⟨par, s, x, info⟩) cs) = true := by
  obtain ⟨atts, p, rfl, rfl, hpool⟩ := proposal_carried st sign release s hp
  refine ⟨?_, Goldilocks.Simulation.dependencies_item _ _ _ _ _⟩
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro o ho
  obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ho
  exact ha a (hpool a ha')

end Local

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- The selected dynasty proposal duty has exactly its canonical signed candidate. -/
theorem proposal_candidates (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (s : Slot) (hs : 0 < s)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s)) :
    rho.signedCandidate v (.propose s hs)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            (.propose s hs)).2 =
      ((NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
          (nd.st.1 hn).envelope.voteIO)
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
        (nd.st.1 hn) s).2.map fun (par, info, cs) =>
          Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
            (.item ⟨par, s, encodeTxs nd.st.2, info⟩) cs).toList := by
  unfold Model.Run.signedCandidate
  dsimp only [protoOf, compiled, compile, withMempool,
    Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
    Goldilocks.NodeAsChainShape.familyOps]
  rw [dite_eq_left hn]
  dsimp only [AsChainShape.nodeOps, Skeleton.role]
  rw (config := { transparency := .default }) [ite_eq_left hsel]
  cases hp : (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
      (nd.st.1 hn).envelope.voteIO)
    (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
    (nd.st.1 hn) s).2 with
  | none => rfl
  | some q =>
    rcases q with ⟨par, info, cs⟩
    simp only [Option.map_some, Option.toList_some]
    rw (config := { transparency := .default }) [List.filterMap_cons,
      List.filterMap_nil, Goldilocks.Simulation.candidateRole_item]
    dsimp only [Option.getD_none]
    rw (config := { transparency := .default }) [ite_eq_left hsel]
    rfl

omit [DecidableEq V] in
/-- A successful selected proposal passes through the actual engine release guards. -/
theorem proposal_duty_released (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (s : Slot) (hs : 0 < s) (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (par : ParentRef) (info : Info) (cs : List (Wire (Fintype.card V) S.vote))
    (hp : (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
        (nd.st.1 hn).envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
      (nd.st.1 hn) s).2 = some (par, info, cs))
    (hr : Model.releasable nd.seen
      (Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
        (.item ⟨par, s, encodeTxs nd.st.2, info⟩) cs) = true)
    (hd :
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).dependencies.ready
      (Model.closure nd.seen)
      (Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
        (.item ⟨par, s, encodeTxs nd.st.2, info⟩) cs) = true) :
    (rho.dutyStep v nd (.propose s hs)).2 =
      [Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
        (.item ⟨par, s, encodeTxs nd.st.2, info⟩) cs] := by
  have hc := proposal_candidates S epochOf rho hn v nd s hs hsel
  rw [hp] at hc
  simp only [Option.map_some, Option.toList_some] at hc
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  have hk : rho.ownKey v ∈
      rho.sel ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.propose s hs)) := hsel
  rw (config := { transparency := .default }) [ite_eq_left hk, hc]
  simp only [Model.releaseAll, hr, hd, Bool.and_self, ite_true]
  rfl

/-- A proposal at its actual duty prefix is released with the prefix's encoded
transactions as its header input. -/
theorem proposal_released_of_guards_txs (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (s : Slot) (hs : 0 < s)
    (pre post : List
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (hschedule :
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      pre ++ .propose s hs :: post)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (par : ParentRef) (info : Info) (cs : List (Wire (Fintype.card V) S.vote))
    (hp : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
        (nd.st.1 hn).envelope.voteIO)
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
        (nd.st.1 hn) s).2 = some (par, info, cs))
    (hguards : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      let o := Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
        (.item ⟨par, s, encodeTxs nd.st.2, info⟩) cs
      Model.releasable nd.seen o = true ∧
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E).dependencies.ready
          (Model.closure nd.seen) o = true) :
    rho.releases v (Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
      (.item ⟨par, s, encodeTxs (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1.st.2, info⟩) cs) t := by
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  let nd := (rho.runDuties v clk pre).1
  have hduty := proposal_duty_released S epochOf rho hn v nd s hs hsel par info cs hp
    hguards.1 hguards.2
  refine ⟨i, Or.inl he, ?_⟩
  simp only [Model.Run.releasesAt, he]
  rw (config := { transparency := .default })
    [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
  change _ ∈ (rho.runDuties v clk _).2 ++ _
  apply List.mem_append_left
  rw [hschedule, rho.runDuties_append]
  apply List.mem_append_right
  rw (config := { transparency := .default }) [rho.runDuties_cons]
  apply List.mem_append_left
  rw (config := { transparency := .default }) [hduty]
  exact List.mem_singleton_self _

/-- A proposal at its actual duty prefix is a publication of this run, not merely
a canonical object in a local store. The two guard premises are inventory obligations. -/
theorem proposal_released_of_guards (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (s : Slot) (hs : 0 < s)
    (pre post : List
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (hschedule :
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      pre ++ .propose s hs :: post)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (par : ParentRef) (info : Info) (cs : List (Wire (Fintype.card V) S.vote))
    (hp : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
        (nd.st.1 hn).envelope.voteIO)
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
        (nd.st.1 hn) s).2 = some (par, info, cs))
    (hguards : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      let o := Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
        (.item ⟨par, s, encodeTxs nd.st.2, info⟩) cs
      Model.releasable nd.seen o = true ∧
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E).dependencies.ready
          (Model.closure nd.seen) o = true) :
    ∃ x, rho.releases v (Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
      (.item ⟨par, s, x, info⟩) cs) t := by
  exact ⟨_, proposal_released_of_guards_txs S epochOf rho hn hv he s hs pre post hschedule hsel
    par info cs hp hguards⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
