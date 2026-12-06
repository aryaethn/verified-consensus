module
public import ConsensusLean.Instances.Goldilocks.DynastyAsChainShape
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Forwarding

public section

/-! # Native available-chain forwarding queues

The registry-indexed handler uses the stock publication envelope. These facts
retain the native handler result; they do not replay a stock FG transition.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A native handler's authenticated fresh insertion queues the exact carried
object at its source clock. This is queue completeness, not engine release. -/
theorem apply_voteForward_of_admission (st : AsChainShape.State sp R binding) origin
    (r : NodeState (goldilocksNode sp) R × List (Cut (goldilocksNode sp)))
    (m : AC.Vote sp.n) (l : ACLabel (goldilocksNode sp)) (hl : .ac l ∈ r.2)
    (hsource : l.call = .message m ∨ ∃ e ∈ l.emits, e.msg = m)
    (hold : m ∉ st.node.ac.pool m.slot) (hnew : m ∈ r.1.ac.pool m.slot)
    {o : Wire sp.n binding}
    (hobj : (if m ∈ r.2.flatMap (fun
        | .fg _ => []
        | .ac l => l.emits.map (·.msg)) then
        (ownToken st.envelope.voteIO m).map (voteObj m) else origin) = some o) :
    (st.envelope.now, m, o) ∈ (AsChainShape.apply st origin r).envelope.voteForwards := by
  exact Goldilocks.Simulation.apply_voteForward_of_admission st.envelope origin
    (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2) m l hl hsource hold hnew hobj

/-- A newly queued native forwarding entry retains its handler clock and
genuine pre/post pool insertion, rather than only a message-shaped candidate. -/
theorem apply_voteForward_fresh (st : AsChainShape.State sp R binding) origin
    (r : NodeState (goldilocksNode sp) R × List (Cut (goldilocksNode sp)))
    (t : Time) (m : AC.Vote sp.n) (o : Wire sp.n binding)
    (h : (t, m, o) ∈ (AsChainShape.apply st origin r).envelope.voteForwards)
    (hold : (t, m, o) ∉ st.envelope.voteForwards) :
    t = st.envelope.now ∧ m ∉ st.node.ac.pool m.slot ∧ m ∈ r.1.ac.pool m.slot := by
  exact Goldilocks.Simulation.apply_voteForward_fresh st.envelope origin
    (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2) t m o h hold

/-- Every non-restart AC call's fresh pool insertion is queued by its native
handler, provided the actual wire/own-token lookup succeeds. -/
theorem acCall_pool_insertion_queued (st : AsChainShape.State sp R binding) origin
    (c : (goldilocksNode sp).Call) (hc : c ≠ .restart) (m : AC.Vote sp.n)
    (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (Node.acCall st.envelope.self st.node st.envelope.now c).1.ac.pool m.slot)
    {o : Wire sp.n binding}
    (hobj : (if m ∈ ((goldilocksNode sp).step st.envelope.self st.node.ac
        st.node.fg.toStore.toFrame st.envelope.now c).2.map (·.msg) then
        (ownToken st.envelope.voteIO m).map (voteObj m) else origin) = some o) :
    (st.envelope.now, m, o) ∈ (AsChainShape.apply st origin
      ((Node.acCall st.envelope.self st.node st.envelope.now c).1,
        [(Node.acCall st.envelope.self st.node st.envelope.now c).2])).envelope.voteForwards := by
  apply apply_voteForward_of_admission st origin _ m _ (List.mem_singleton_self _)
  · exact Compose.step_pool_insertion_source (FGP := List (FG.Att sp.n))
      st.envelope.self st.node.ac st.node.fg.toStore.toFrame st.envelope.now c hc m hold hnew
  · exact hold
  · exact hnew
  · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Node.acCall] using hobj

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)

/-- Native engine release drains a forwarding suffix once its canonical carried
votes are held after the actual earlier candidates. Failed prefix candidates
are permitted; no stock protocol state is substituted for the native state. -/
theorem releaseAll_voteForward_suffix (hash : Blocks.Header Info → Nat)
    (x : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (pre : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object)
    (vs : List (Time × AC.Vote (Fintype.card V) × Wire (Fintype.card V) S.vote))
    (hheld : ∀ tv ∈ vs, ∃ z, tv.2.2 = voteObj tv.2.1 z ∧ voteObj tv.2.1 z ∈ Model.closure
      (Model.releaseAll (protoOf (compiled (AsChainShape.goldilocks S P)) E)
        hash x nd pre).1.seen) :
    let cs : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object :=
      vs.map fun tv =>
        .mk (.signed x .poll) (.data (.voteForward tv.1 (encodeVote tv.2.1))) [tv.2.2]
    (Model.releaseAll (protoOf (compiled (AsChainShape.goldilocks S P)) E)
      hash x nd (pre ++ cs)).2 =
      (Model.releaseAll (protoOf (compiled (AsChainShape.goldilocks S P)) E)
        hash x nd pre).2 ++ cs := by
  dsimp only
  rw [Model.releaseAll_append (P := protoOf (compiled (AsChainShape.goldilocks S P)) E)
    hash x nd pre]
  dsimp only
  congr 1
  apply (Goldilocks.Simulation.releaseAll_of_prefix_guards
    (protoOf (compiled (AsChainShape.goldilocks S P)) E) hash x _ _ ?_).1
  intro i o hi
  obtain ⟨tv, htv, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
  obtain ⟨z, hz, hh⟩ := hheld tv htv
  rw [hz]
  constructor
  · simp only [Model.releasable, Model.Obj.carried, List.all_eq_true, decide_eq_true_eq]
    intro o ho
    obtain rfl := List.mem_singleton.mp ho
    exact Model.closure_mono (fun _ h => List.mem_append_left _ h) hh
  · exact Goldilocks.Simulation.dependencies_voteForward _ x tv.1 tv.2.1 z

variable (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every queued vote envelope survives the native poll's candidate-role filter.
Only the poll role signs the envelope; the carried vote keeps its own role. -/
theorem poll_voteForward_candidate (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll) (u : Time)
    (m : AC.Vote (Fintype.card V)) (o : Wire (Fintype.card V) S.vote)
    (hq : (u, m, o) ∈ (nd.st.1 hn).envelope.voteForwards) :
    Model.Obj.mk (.signed (rho.ownKey v) .poll) (.data (.voteForward u (encodeVote m))) [o] ∈
      rho.signedCandidate v (.poll t)
        ((protoOf (compiled (AsChainShape.goldilocks S P)) E).act nd.st (.poll t)).2 := by
  have hr : (protoOf (compiled (AsChainShape.goldilocks S P)) E).candidateRole
      (.poll t) (.data (.voteForward u (encodeVote m))) = .poll := by
    change (S.vote.candidateRole (Fintype.card V) (.poll t)
      (.data (.voteForward u (encodeVote m)))).getD .poll = _
    rw [Goldilocks.Simulation.candidateRole_of_not_vote S.vote _ _ _
      (fun _ _ h => by cases h)]
    rfl
  apply rho.mem_signedCandidate.mpr
  refine ⟨.data (.voteForward u (encodeVote m)), [o], ?_, hsel, ?_, ?_⟩
  · dsimp only [protoOf, compiled, compile, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    apply List.mem_map.mpr
    refine ⟨(.voteForward u (encodeVote m), [o]), ?_, rfl⟩
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨(u, m, o), hq, rfl⟩
  · rw [hr]; exact hsel
  · rw [hr]
    rfl

/-- A forwarding candidate whose canonical child is already held survives
any earlier poll candidates, whether those candidates pass or fail. -/
private theorem releaseAll_voteForward_held
    (hash : Blocks.Header Info → Nat) (x : Fin (Fintype.card V))
    (u : Time) (m : AC.Vote (Fintype.card V)) (z : Nat) :
    ∀ (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) cs,
      Model.Obj.mk (.signed x .poll) (.data (.voteForward u (encodeVote m))) [voteObj m z] ∈ cs →
      voteObj m z ∈ Model.closure nd.seen →
      Model.Obj.mk (.signed x .poll) (.data (.voteForward u (encodeVote m))) [voteObj m z] ∈
        (Model.releaseAll _ hash x nd cs).2
  | _, [], hc, _ => absurd hc List.not_mem_nil
  | nd, c :: cs, hc, hh => by
    classical
    rw (config := { transparency := .default }) [Model.releaseAll.eq_def]
    dsimp only
    split
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        apply releaseAll_voteForward_held hash x u m z _ cs hc
        exact Model.closure_mono (fun _ h => List.mem_append_left _ h) hh
    · rename_i hf
      rcases List.mem_cons.mp hc with rfl | hc
      · apply False.elim (hf ?_)
        apply Bool.and_eq_true_iff.mpr
        refine ⟨?_, Goldilocks.Simulation.dependencies_voteForward _ x u m z⟩
        simp only [Model.releasable, Model.Obj.carried]
        dsimp only [protoOf, compiled, compile, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps, skeleton]
        simp only [List.all_cons, List.all_nil, Bool.and_true]
        convert decide_eq_true hh using 1
        exact congrArg (fun d : Decidable (voteObj m z ∈ Model.closure nd.seen) =>
          @decide _ d) (Subsingleton.elim _ _)
      · exact releaseAll_voteForward_held hash x u m z nd cs hc hh

/-- A native poll actually releases every queued forwarding envelope whose
canonical carried vote is already held, not just a candidate for publication. -/
theorem poll_voteForward_released (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll) (u : Time)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hq : (u, m, voteObj m z) ∈ (nd.st.1 hn).envelope.voteForwards)
    (hh : voteObj m z ∈ Model.closure nd.seen) :
    Model.Obj.mk (.signed (rho.ownKey v) .poll) (.data (.voteForward u (encodeVote m)))
      [voteObj m z] ∈ (rho.dutyStep v nd (.poll t)).2 := by
  have hc := poll_voteForward_candidate S P rho hn v nd t hsel u m (voteObj m z) hq
  unfold Model.Run.dutyStep
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (AsChainShape.goldilocks S P)) E).role (.poll t)) from hsel)]
  exact releaseAll_voteForward_held S P rho.hash (rho.ownKey v) u m z _ _ hc hh

end Consensus.Goldilocks.Dynasty.Simulation
end
