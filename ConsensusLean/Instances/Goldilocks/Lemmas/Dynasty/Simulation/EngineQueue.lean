module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.VoteQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The native polling role selects every engine key in an admitted run. -/
theorem engine_poll_selected (hv : rho.ExecutionValid) (v : V) :
    rho.ownKey v ∈ rho.sel .poll := by
  have he := hv.selValid .poll
  change rho.sel .poll = Finset.univ at he
  rw [he]
  exact Finset.mem_univ _

omit [DecidableEq V] in
/-- Final gossip candidates are unsigned, so they cannot queue an own-block vote. -/
theorem gossip_outbox_due (k : Fin (Fintype.card V))
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t :
    let post := (Model.releaseAll _ rho.hash k nd (Model.gossipCandidates _ nd.st t)).1.st.1 hn
    (post.envelope.outbox, post.envelope.fgDue) =
      ((nd.st.1 hn).envelope.outbox, (nd.st.1 hn).envelope.fgDue) := by
  apply Model.releaseAll_invariant
    (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
      ((st.1 hn).envelope.outbox, (st.1 hn).envelope.fgDue) =
        ((nd.st.1 hn).envelope.outbox, (nd.st.1 hn).envelope.fgDue)) rho.hash k
  · intro st o hs ho h
    obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp
      (Model.releaseAll_subset _ _ _ _ o ho)
    have he : (AsChainShape.recordOwn (st.1 hn) (Model.Obj.mk .none mc.1 mc.2) hs
        ).envelope.outbox = (st.1 hn).envelope.outbox := by
      unfold AsChainShape.recordOwn
      split
      · rfl
      · rename_i he
        cases congrArg Model.Obj.auth he
      · rfl
    exact (Prod.ext he (recordOwn_due _ _ _)).trans h
  · rfl

omit [DecidableEq V] in
/-- An awake native tick drains all ordinary publications and clears the FG duty. -/
theorem tick_outbox_due (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (ht : 0 ≤ t) (hw : E.awake v t = true)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hb : (nd.st.1 hn).envelope.outbox.length ≤ 1) :
    let post := (rho.tick nd v t).1.st.1 hn
    post.envelope.outbox = [] ∧ post.envelope.fgDue = false := by
  rw [rho.tick_of_awake nd v t hw]
  have hg := gossip_outbox_due S epochOf rho hn (rho.ownKey v)
    (rho.runDuties v
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock nd.st t
        (Model.mempool rho.inbox v t), nd.seen⟩
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t)).1 t
  constructor
  · have he := congrArg Prod.fst hg
    dsimp only at he
    rw (config := { transparency := .default }) [he]
    exact tickDuties_outbox_empty S epochOf rho hn v _ t ht rfl hsel hb
  · have he := congrArg Prod.snd hg
    dsimp only at he
    rw (config := { transparency := .default }) [he]
    exact tickDuties_due S epochOf rho hn v _ t ht hsel

omit [DecidableEq V] in
/-- From an empty queue, a delivery emits at most one vote, which its poll drains. -/
theorem deliver_outbox_due (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) o t
    (ht : 0 ≤ t) (hclock : 0 ≤ (nd.st.1 hn).envelope.now)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hq : (nd.st.1 hn).envelope.outbox = [])
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    let post := (rho.deliver nd v o t).1.st.1 hn
    post.envelope.outbox = [] ∧ post.envelope.fgDue = false := by
  have hi : Goldilocks.Simulation.OneVote (nd.st.1 hn).envelope.now
      (nd.st.1 hn).envelope := by
    rw [Goldilocks.Simulation.oneVote_iff]
    exact ⟨by simp only [hq, List.not_mem_nil, false_implies, implies_true], Or.inl hq⟩
  have hp := process_oneVote (nd.st.1 hn) o (Model.digests rho.hash o) hclock hi
  let processed : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process nd.st o
      (Model.digests rho.hash o), nd.seen ++ [o]⟩
  have hnil : ((rho.dutyStep v processed (.poll t.toNat)).1.st.1 hn).envelope.outbox = [] := by
    rw [dutyStep_poll_outbox S epochOf rho hn _ _ _ hsel]
    apply pollBatch_empty_of_oneVote
    · exact (process_due (nd.st.1 hn) o _).trans hd
    · have he := congrArg Prod.snd (process_identity (nd.st.1 hn) o (Model.digests rho.hash o))
      rw [Goldilocks.Simulation.oneVote_iff] at hp ⊢
      dsimp only at he
      rw (config := { transparency := .default }) [he]
      exact hp
  have hds : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E).deliverDuties t
      =
      [.poll t.toNat] := Goldilocks.Simulation.deliverDuties_eq S t ht
  unfold Model.Run.deliver
  rw [hds]
  have hg := gossip_outbox_due S epochOf rho hn (rho.ownKey v)
    (rho.dutyStep v processed (.poll t.toNat)).1 t
  constructor
  · have he := congrArg Prod.fst hg
    dsimp only at he
    exact he.trans hnil
  · have he := congrArg Prod.snd hg
    dsimp only at he
    exact he.trans (dutyStep_poll_due S epochOf rho hn _ _ _ hsel)

/-- Valid event times keep the native retained clock nonnegative, including
cuts immediately following restarts. -/
theorem engine_now_nonneg (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    0 ≤ (stateAt S epochOf rho hn v i).envelope.now := by
  rw [now_eq_lastClock]
  induction i with
  | zero => rw [lastClock_zero]
  | succ i ih =>
    rw [lastClock_succ]
    cases he : rho.events[i]? with
    | none => exact ih
    | some e =>
      have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
      cases e <;> simp only
      · split <;> assumption
      · exact ih
      · split <;> assumption

/-- Honest engine boundaries have no pending ordinary bodies and no pending
FG update. This is a direct native invariant, not a stock trace simulation. -/
theorem engine_outbox_due (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    (stateAt S epochOf rho hn v i).envelope.outbox = [] ∧
      (stateAt S epochOf rho hn v i).envelope.fgDue = false := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      simpa only [stateAt, Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil] using ih
    | some ev =>
      rw [show stateAt S epochOf rho hn v (i + 1) = (rho.step (rho.stateBefore i) ev v).st.1 hn
        from congrArg (fun w => (w v).st.1 hn) (rho.stateBefore_succ he)]
      have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
      cases ev with
      | tick u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          exact tick_outbox_due S epochOf rho hn v _ t ht
            (hv.tick_awake v t (List.mem_of_getElem? he)) (engine_poll_selected S epochOf rho hv v)
            (by change (stateAt S epochOf rho hn v i).envelope.outbox.length ≤ 1; rw [ih.1]; decide)
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | deliver u o t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          exact deliver_outbox_due S epochOf rho hn v _ o t ht
            (engine_now_nonneg S epochOf rho hn hv v i) (engine_poll_selected S epochOf rho hv
                v) ih.1 ih.2
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | restart u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          change ((NodeAsChainShape.restore (AsChainShape.adapter
              (S.sign (pubOf E)) (S.release (pubOf E))) (rho.ownKey v)
              (stateAt S epochOf rho hn v i) t).envelope.outbox = []) ∧ _
          constructor
          · change (stateAt S epochOf rho hn v i).envelope.outbox ++
              emitted _ [Cut.ac ⟨.restart, _, _⟩] = []
            simp only [ACInterface.step, AC.acRestart_emissions_eq, emitted,
              List.flatMap_cons, List.flatMap_nil, List.filterMap_nil,
              List.append_nil, ih.1]
          · rfl
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih

theorem engine_outbox_empty (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    (stateAt S epochOf rho hn v i).envelope.outbox = [] :=
  (engine_outbox_due S epochOf rho hn hv v i).1

end Consensus.Goldilocks.Dynasty.Simulation

end
