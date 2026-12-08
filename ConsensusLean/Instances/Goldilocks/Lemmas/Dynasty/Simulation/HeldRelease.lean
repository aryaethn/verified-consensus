module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.HeldQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.VoteQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
import ConsensusLean.Lemmas.Model.DutyFold

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- Own-publication recording cannot discard a delayed signature. -/
theorem releaseAll_held (k : Fin (Fintype.card V))
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) cs :
    (((Model.releaseAll _ rho.hash k nd cs).1.st.1 hn).envelope.held) =
      (nd.st.1 hn).envelope.held := by
  apply Model.releaseAll_invariant
    (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
      (st.1 hn).envelope.held = (nd.st.1 hn).envelope.held) rho.hash k
  · intro st o hs _ h
    exact (recordOwn_held (st.1 hn) o hs).trans h
  · rfl

omit [DecidableEq V] in
/-- A selected poll either retains a delayed own signature or actually
publishes its canonical object through the engine release fold. -/
theorem dutyStep_poll_held_or_released (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hsel : rho.ownKey v ∈ rho.sel .poll) {a : FG.Att (Fintype.card V)}
    (ha : a ∈ (nd.st.1 hn).envelope.held) (hkey : a.val = rho.ownKey v) :
    a ∈ (((rho.dutyStep v nd (.poll t)).1.st.1 hn).envelope.held) ∨
      attObj (binding := S.vote) a ∈ (rho.dutyStep v nd (.poll t)).2 := by
  rcases pollBatch_held_or_emitted (S.release (pubOf E)) (nd.st.1 hn)
      (t : Time) ha with hheld | hemit
  · left
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
          (.poll t)) from
          hsel)]
    rw [releaseAll_held S epochOf rho hn]
    dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact hheld
  · exact Or.inr (poll_att_released S epochOf rho hn v nd t hsel a hkey hemit)

omit [DecidableEq V] in
/-- Every duty either keeps a delayed own signature or publishes it.
Proposing, ticking and recording publications preserve held rows verbatim. -/
theorem dutyStep_held_or_released (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) d
    (hsel : rho.ownKey v ∈ rho.sel .poll) {a : FG.Att (Fintype.card V)}
    (ha : a ∈ (nd.st.1 hn).envelope.held) (hkey : a.val = rho.ownKey v) :
    a ∈ (((rho.dutyStep v nd d).1.st.1 hn).envelope.held) ∨
      attObj (binding := S.vote) a ∈ (rho.dutyStep v nd d).2 := by
  cases d with
  | poll t => exact dutyStep_poll_held_or_released S epochOf rho hn v nd t hsel ha hkey
  | pollPropose t =>
    left
    rw [dutyStep_pollPropose_state S epochOf rho hn v nd t hsel]
    dsimp only
    rw [nodeTick_held]
    exact ha
  | act s k =>
    left
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    split
    · rw [releaseAll_held S epochOf rho hn]
      exact ha
    · exact ha
  | propose s hs =>
    left
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    split
    · rw [releaseAll_held S epochOf rho hn]
      dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      dsimp only [AsChainShape.nodeOps]
      rw [propose_held]
      exact ha
    · exact ha

omit [DecidableEq V] in
/-- Folding the scheduled duties preserves the held-or-published alternative
without losing the actual publication witness in an earlier prefix. -/
theorem runDuties_held_or_released (v : V)
    (hsel : rho.ownKey v ∈ rho.sel .poll) {a : FG.Att (Fintype.card V)}
    (hkey : a.val = rho.ownKey v) :
    ∀ ds (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)),
      a ∈ (nd.st.1 hn).envelope.held →
      a ∈ (((rho.runDuties v nd ds).1.st.1 hn).envelope.held) ∨
        attObj (binding := S.vote) a ∈ (rho.runDuties v nd ds).2 := by
  intro ds
  induction ds with
  | nil => intro nd ha; exact Or.inl ha
  | cons d ds ih =>
    intro nd ha
    rw [rho.runDuties_cons]
    rcases dutyStep_held_or_released S epochOf rho hn v nd d hsel ha hkey with hh | hr
    · rcases ih _ hh with hh | hr
      · exact Or.inl hh
      · exact Or.inr (List.mem_append_right _ hr)
    · exact Or.inr (List.mem_append_left _ hr)

/-- Every actual event retains a held own signature or publishes it. This
also covers delivery polls and restarts, not only signing ticks. -/
theorem event_held_or_released (hv : rho.ExecutionValid) (v : V) {i : Nat}
    {a : FG.Att (Fintype.card V)}
    (ha : a ∈ (stateAt S epochOf rho hn v i).envelope.held)
    (hkey : a.val = rho.ownKey v) :
    a ∈ (stateAt S epochOf rho hn v (i + 1)).envelope.held ∨
      ∃ t, rho.SendsAt v i t ∧ attObj (binding := S.vote) a ∈ rho.releasesAt i := by
  cases he : rho.events[i]? with
  | none =>
    left
    simpa only [stateAt, Model.Run.stateBefore, List.take_add_one, he,
      Option.toList_none, List.append_nil] using ha
  | some ev =>
    rw [show stateAt S epochOf rho hn v (i + 1) = (rho.step (rho.stateBefore i) ev v).st.1 hn
      from congrArg (fun w => (w v).st.1 hn) (rho.stateBefore_succ he)]
    have hsel := engine_poll_selected S epochOf rho hv v
    cases ev with
    | tick u t =>
      by_cases huv : u = v
      · subst u
        simp only [Model.Run.step, Function.update_self]
        rw [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
        rcases runDuties_held_or_released S epochOf rho hn v hsel hkey
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t)
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
            (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
            (rho.stateBefore i v).seen⟩ ha with hh | hr
        · left
          rw [releaseAll_held S epochOf rho hn]
          exact hh
        · right
          refine ⟨t, Or.inl he, ?_⟩
          simp only [Model.Run.releasesAt, he]
          rw [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
          exact List.mem_append_left _ hr
      · left
        simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ha
    | deliver u o t =>
      by_cases huv : u = v
      · subst u
        simp only [Model.Run.step, Function.update_self]
        unfold Model.Run.deliver
        have hp : a ∈ (AsChainShape.process ((rho.stateBefore i v).st.1 hn) o
            (Model.digests rho.hash o)).envelope.held := by
          rw (config := { transparency := .default }) [process_held]
          exact ha
        rcases runDuties_held_or_released S epochOf rho hn v hsel hkey
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
              E).deliverDuties t)
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
            (rho.stateBefore i v).st o (Model.digests rho.hash o),
            (rho.stateBefore i v).seen ++ [o]⟩ hp with hh | hr
        · left
          rw [releaseAll_held S epochOf rho hn]
          exact hh
        · right
          refine ⟨t, Or.inr ⟨o, he⟩, ?_⟩
          simp only [Model.Run.releasesAt, he]
          exact List.mem_append_left _ hr
      · left
        simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ha
    | restart u t =>
      by_cases huv : u = v
      · subst u
        left
        simp only [Model.Run.step, Function.update_self]
        change a ∈ (NodeAsChainShape.restore (AsChainShape.adapter
          (S.sign (pubOf E)) (S.release (pubOf E))) (rho.ownKey v)
          (stateAt S epochOf rho hn v i) t).envelope.held
        rw [restore_held]
        exact ha
      · left
        simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ha

/-- A delayed own signature survives every intervening event unless an
actual sending event has published it in that interval. -/
theorem held_until_released (hv : rho.ExecutionValid) (v : V) {i : Nat}
    {a : FG.Att (Fintype.card V)}
    (ha : a ∈ (stateAt S epochOf rho hn v i).envelope.held)
    (hkey : a.val = rho.ownKey v) :
    ∀ j, i ≤ j → a ∈ (stateAt S epochOf rho hn v j).envelope.held ∨
      ∃ k t, i ≤ k ∧ k < j ∧ rho.SendsAt v k t ∧
        attObj (binding := S.vote) a ∈ rho.releasesAt k := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => exact Or.inl ha
  | succ j hij ih =>
    rcases ih with hh | ⟨k, t, hik, hkj, hs, hr⟩
    · rcases event_held_or_released S epochOf rho hn hv v hh hkey with hh | ⟨t, hs, hr⟩
      · exact Or.inl hh
      · exact Or.inr ⟨j, t, hij, Nat.lt_succ_self j, hs, hr⟩
    · exact Or.inr ⟨k, t, hik, Nat.lt_succ_of_lt hkj, hs, hr⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
