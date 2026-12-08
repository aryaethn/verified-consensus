module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCalendarEngine

public section

/-! # The FG store before a scheduled proposal

The clock disables held releases and the engine boundary has no pending FG
update. Thus the leading polls emit no cuts, and the public-tick duty emits
only an AC cut. The proposal prefix retains the boundary's entire FG store.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

theorem pollCuts_empty {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : AsChainShape.State sp R binding) (release : Fin sp.n → Time → Bool)
    (ht : st.envelope.ticked = false) (hd : st.envelope.fgDue = false) :
    pollCuts release st = [] := by
  rw [pollCuts_eq, ht]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rw [afterFlush_eq, ht]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hd]

private theorem pollBatch_quiet {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : AsChainShape.State sp R binding) (release : Fin sp.n → Time → Bool) t
    (ht : st.envelope.ticked = false) (hd : st.envelope.fgDue = false) :
    (AsChainShape.pollBatch release st t).1.node = st.node ∧
      (AsChainShape.pollBatch release st t).1.envelope.ticked = false := by
  unfold AsChainShape.pollBatch
  dsimp only
  rw [ht]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hd]
  exact ⟨rfl, ht⟩

private theorem recordOwn_ticked {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : AsChainShape.State sp R binding) o hs :
    (AsChainShape.recordOwn st o hs).envelope.ticked = st.envelope.ticked := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · unfold NodeAsChainShape.recordBlock
    split <;> rfl
  · rfl

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
theorem releaseCuts_data_empty (key : Fin (Fintype.card V))
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) cs
    (hd : ∀ o ∈ cs, ∃ a b children, o = Model.Obj.mk a (.data b) children) :
    releaseCuts S epochOf rho hn key nd cs = [] := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil]
  | cons c cs ih =>
    have tail := fun o ho => hd o (List.mem_cons_of_mem _ ho)
    rw [releaseCuts_cons]
    split
    · rw [ih _ tail]
      obtain ⟨a, b, children, rfl⟩ := hd c List.mem_cons_self
      change recordOwnCuts (nd.st.1 hn) (Model.Obj.mk a (.data b) children)
        (Model.digests rho.hash (Model.Obj.mk a (.data b) children)) ++ [] = []
      rw (config := { transparency := .default }) [recordOwnCuts_eq]
      split
      · rename_i he
        cases congrArg Model.Obj.msg he
      · rfl
    · exact ih _ tail

omit [DecidableEq V] in
theorem dutyCuts_poll_empty (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (ht : (nd.st.1 hn).envelope.ticked = false)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    dutyCuts S epochOf rho hn v nd (.poll t) = [] := by
  rw (config := { transparency := .default }) [dutyCuts_eq]
  split
  · rw (config := { transparency := .default })
      [actCuts_poll, pollCuts_empty _ _ ht hd, List.nil_append]
    apply releaseCuts_data_empty
    intro o ho
    obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp ho
    obtain ⟨⟨b, children⟩, _, he⟩ := List.mem_map.mp hm
    injection he with hm hcs
    subst m cs
    exact ⟨_, b, children, rfl⟩
  · rfl

omit [DecidableEq V] in
theorem dutyStep_poll_ticked (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (ht : (nd.st.1 hn).envelope.ticked = false)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    ((rho.dutyStep v nd (.poll t)).1.st.1 hn).envelope.ticked = false := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  apply Model.releaseAll_invariant
    (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
      (st.1 hn).envelope.ticked = false) rho.hash (rho.ownKey v)
  · intro st o hs _ h
    exact (recordOwn_ticked (st.1 hn) o hs).trans h
  · dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact (pollBatch_quiet _ _ (t : Time) ht hd).2

omit [DecidableEq V] in
theorem leading_dutiesCuts (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (ht : (nd.st.1 hn).envelope.ticked = false)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    dutiesCuts S epochOf rho hn v nd [.poll t, .poll t, .pollPropose t] =
      tickCuts ((rho.dutyStep v (rho.dutyStep v nd (.poll t)).1 (.poll t)).1.st.1 hn) := by
  have ht' := dutyStep_poll_ticked S epochOf rho hn v nd t hsel ht hd
  have hd' := dutyStep_poll_due S epochOf rho hn v nd t hsel
  rw (config := { transparency := .default }) [dutiesCuts_cons,
    dutyCuts_poll_empty S epochOf rho hn v nd t ht hd,
    List.nil_append, dutiesCuts_cons,
    dutyCuts_poll_empty S epochOf rho hn v _ t ht' hd', List.nil_append,
    dutiesCuts_cons, dutiesCuts_nil, List.append_nil]
  rw (config := { transparency := .default }) [dutyCuts_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.pollPropose t))
        from hsel),
    actCuts_pollPropose]
  have hc : ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
      (rho.dutyStep v (rho.dutyStep v nd (.poll t)).1 (.poll t)).1.st
      (.pollPropose t)).2 = [] := by
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    rfl
  simp only [hc, Model.Run.signedCandidate, List.filterMap_nil, ite_self,
    releaseCuts_nil, List.append_nil]

/-- No FG label occurs anywhere in the leading prefix, including its tick. -/
theorem leading_dutiesCuts_no_fg (hv : rho.ExecutionValid) (v : V) (i : Nat) (t : Time)
    (l : FGLabel (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))) :
    let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E) :=
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t
        (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
    Cut.fg l ∉ dutiesCuts S epochOf rho hn v clk
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] := by
  intro clk
  have ht : (clk.st.1 hn).envelope.ticked = false := rfl
  have hd : (clk.st.1 hn).envelope.fgDue = false :=
    (engine_outbox_due S epochOf rho hn hv v i).2
  rw (config := { transparency := .default })
    [leading_dutiesCuts S epochOf rho hn v clk t.toNat
      (engine_poll_selected S epochOf rho hv v) ht hd, tickCuts_eq]
  split
  · simp [Node.acCall]
  · exact List.not_mem_nil

/-- The leading duties preserve the whole dynasty store, not merely its frame. -/
theorem proposalPrefix_fg (hv : rho.ExecutionValid) (v : V) (i : Nat) (t : Time) :
    ((proposalPrefix S epochOf rho v i t).st.1 hn).fg = (stateAt S epochOf rho hn v i).fg := by
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
        (rho.stateBefore i v).st t
      (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
  have ht : (clk.st.1 hn).envelope.ticked = false := rfl
  have hd : (clk.st.1 hn).envelope.fgDue = false :=
    (engine_outbox_due S epochOf rho hn hv v i).2
  have hsel := engine_poll_selected S epochOf rho hv v
  have ht' := dutyStep_poll_ticked S epochOf rho hn v clk t.toNat hsel ht hd
  have hd' := dutyStep_poll_due S epochOf rho hn v clk t.toNat hsel
  have h₁ := foldl_dutyCuts S epochOf rho hn v clk (.poll t.toNat)
  rw [dutyCuts_poll_empty S epochOf rho hn v clk t.toNat ht hd, List.foldl_nil] at h₁
  have h₂ := foldl_dutyCuts S epochOf rho hn v (rho.dutyStep v clk (.poll t.toNat)).1
    (.poll t.toNat)
  rw [dutyCuts_poll_empty S epochOf rho hn v _ t.toNat ht' hd', List.foldl_nil] at h₂
  rw (config := { transparency := .default }) [proposalPrefix_eq,
    rho.runDuties_cons, rho.runDuties_cons,
    rho.runDuties_cons, rho.runDuties_nil]
  rw [dutyStep_pollPropose_state S epochOf rho hn v _ t.toNat hsel]
  have hf : ∀ st : AsChainShape.State (S.params (pubOf E) hn)
      (canonicalRegistry (Fintype.card V) epochOf) S.vote,
      (NodeAsChainShape.nodeTick
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) st).fg = st.fg := by
    intro st
    unfold NodeAsChainShape.nodeTick
    split <;> rfl
  dsimp only
  rw [hf]
  exact (congrArg (·.fg) h₂).symm.trans (congrArg (·.fg) h₁).symm

end Consensus.Goldilocks.Dynasty.Simulation

end
