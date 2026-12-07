module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ScheduledPublication
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem dutiesCuts_append (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (xs ys : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    dutiesCuts S P rho hn v nd (xs ++ ys) = dutiesCuts S P rho hn v nd xs ++
      dutiesCuts S P rho hn v (rho.runDuties v nd xs).1 ys := by
  induction xs generalizing nd with
  | nil => rw [List.nil_append, dutiesCuts_nil, rho.runDuties_nil, List.nil_append]
  | cons x xs ih =>
    rw [List.cons_append, dutiesCuts_cons, dutiesCuts_cons, ih,
      rho.runDuties_cons, List.append_assoc]

/-- Selection locates the full native node state of the proposal call, including
the FG store after the three leading duties, not merely its AC projection. -/
theorem scheduled_proposal_native_call (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s)) :
    ∃ k l, (nativeTrace S P rho hn).CallAt (rho.ownKey v) k (.ac l) ∧
      l.call = .proposal ∧
      (nativeTrace S P rho hn).time k = (S.params (pubOf E) hn).ts s ∧
      (nativeTrace S P rho hn).state (rho.ownKey v) k =
        ((proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node ∧
      l.frame = ((proposalPrefix S P rho v i
        ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame := by
  let t := (S.params (pubOf E) hn).ts s
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
        (rho.stateBefore i v).st t
      (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
  let pre := proposalPrefix S P rho v i t
  have hpre : pre = (rho.runDuties v clk
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]).1 :=
    proposalPrefix_eq S P rho v i t
  let l : ACLabel (goldilocksNode (S.params (pubOf E) hn)) :=
    ⟨.proposal, (pre.st.1 hn).fg.toStore.toFrame, []⟩
  have ht : 0 ≤ t := le_trans (Int.natCast_nonneg s)
    (Goldilocks.Simulation.le_slotTime (S.params (pubOf E) hn).toParams s)
  have hslot : (skeleton (pubOf E) S.vote).grid.slotAt? 0 t = some s :=
    (Goldilocks.Simulation.slotAt?_zero_iff _ _ _).mpr
      ((S.params (pubOf E) hn).slotTime_eq s |>.symm |>.trans
        (Goldilocks.Simulation.slotTime_eq S hn s))
  have hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t =
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        .propose s hs :: [.poll t.toNat, .poll t.toNat] := by
    have hd := Goldilocks.Simulation.duties_eq (E := E) S t ht
    change (skeleton (pubOf E) S.vote).duties t = _ at hd ⊢
    rw [hd]
    dsimp only [Goldilocks.Simulation.dutiesInit]
    simp only [Skeleton.proposeAt, hslot, hs, dite_true]
    rfl
  let xs := dutiesCuts S P rho hn v clk
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]
  have hsplit : ∃ ys, engineTickCuts S P rho hn v t (rho.stateBefore i v) =
      xs ++ Cut.ac l :: ys := by
    rw [engineTickCuts_eq, hv.tick_awake _ _ (List.mem_of_getElem? he),
      ite_eq_left rfl, dutiesGossipCuts_eq]
    rw [hd, dutiesCuts_append]
    rw [← hpre]
    rw [dutiesCuts_cons S P rho hn v pre (.propose s hs)]
    rw [dutyCuts_eq S P rho hn v pre (.propose s hs)]
    have hrole : rho.ownKey v ∈ rho.sel
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).role
            (.propose s hs)) := hsel
    rw [ite_eq_left hrole]
    rw [actCuts_propose, proposalCuts_eq]
    simp only [List.nil_append, List.append_assoc, List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨ys, hsplit⟩ := hsplit
  have hj : (timedCutsAt S P rho hn v i)[xs.length]? = some (t, Cut.ac l) := by
    rw [timedCutsAt_tick S P rho hn v i t he, hsplit, List.map_append]
    simp
  have h := nativeTrace_at S P rho hn he hj
  refine ⟨_, l, ⟨h.1, h.2.2.2.2.1⟩, rfl, h.2.1, ?_, rfl⟩
  have hstate := nativeTrace_state_at S P rho hn he (List.getElem?_eq_some_iff.mp hj).1.le
  dsimp only [Model.Event.node] at hstate
  rw [hstate, timedMicroState_eq, timedNativeState_eq,
    timedCutsAt_tick S P rho hn v i t he, hsplit,
    List.map_append, ← List.length_map (f := fun c => (t, c)) (as := xs),
    List.take_left, List.foldl_map]
  have hk : (clk.st.1 hn).envelope.self = rho.ownKey v := self_eq_ownKey S P rho hn v i
  have htclk : (clk.st.1 hn).envelope.now = t := rfl
  have hnode : (clk.st.1 hn).node = (stateAt S P rho hn v i).node := rfl
  have hf := foldl_dutiesCuts S P rho hn v clk
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]
  rw [hk, htclk, hnode, ← hpre] at hf
  exact hf

/-- Selection gives an actual native proposal call at the scheduled prefix state. -/
theorem scheduled_proposal_call (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s)) :
    ∃ k l, (nativeACTrace S P rho hn).CallAt (rho.ownKey v) k l ∧
      l.call = .proposal ∧
      (nativeACTrace S P rho hn).time k = (S.params (pubOf E) hn).ts s ∧
      (nativeACTrace S P rho hn).state (rho.ownKey v) k =
        ((proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac := by
  obtain ⟨k, l, hc, hl, ht, hstate, _⟩ :=
    scheduled_proposal_native_call S P rho hn hv hs he hsel
  refine ⟨k, l, (nativeACTrace_callAt S P rho hn _ _ _).mpr ⟨hc.1, ?_⟩,
    hl, (nativeACTrace_time_eq S P rho hn _).trans ht, ?_⟩
  · rw [hc.2]
  · rw [nativeACTrace_state, hstate]

omit [DecidableEq V] in
private theorem act_now
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act st d).1.1
        hn).envelope.now =
      (st.1 hn).envelope.now := by
  cases d with
  | act s k => rfl
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.snd (propose_identity _ _ _ s)
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.snd (nodeTick_identity _ _ _)
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.snd (pollBatch_identity _ _ (t : Time))

/-- The scheduled prefix retains the tick's actual clock through the leading duties. -/
theorem proposalPrefix_now (v : V) (i : Nat) (t : Time) :
    ((proposalPrefix S P rho v i t).st.1 hn).envelope.now = t := by
  rw [proposalPrefix_eq]
  apply rho.runDuties_invariant (fun st => (st.1 hn).envelope.now = t)
  · intro st d _ hi
    exact (act_now S P hn st d).trans hi
  · intro st o hs _ hi
    exact (congrArg Prod.snd (recordOwn_identity (st.1 hn) o hs)).trans hi
  · rfl

end Consensus.Goldilocks.Dynasty
end
