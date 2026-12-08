module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.QueueRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDutyOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedMessageOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart
import ConsensusLean.Lemmas.Model.DutyFold

public section

/-! # Native available-chain emission publication

Actual tick duties queue and publish their emitted votes in the same engine
event, including emissions from recording an own proposal.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem act_voteIO
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st d).1.1
        hn).envelope.voteIO =
      (st.1 hn).envelope.voteIO := by
  cases d with
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_voteIO _ _ _ _
  | act s k => rfl
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact nodeTick_voteIO _ _ _
  | poll t =>
    dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_voteIO _ _ (t : Time)

omit [DecidableEq V] in
private theorem tick_voteIO
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (v : V) (t : Time) :
    ((rho.tick nd v t).1.st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO := by
  apply rho.tick_invariant
    (fun st => (st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO) nd v t
  · intro st d _ h
    exact (act_voteIO S epochOf hn st d).trans h
  · intro st o hs _ h
    exact (recordOwn_voteIO (st.1 hn) o hs).trans h
  · rfl

omit [DecidableEq V] in
private theorem deliver_voteIO
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (v : V) (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object)
        (t : Time) :
    ((rho.deliver nd v o t).1.st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO := by
  apply rho.deliver_invariant
    (fun st => (st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO) nd v o t
  · intro st d _ h
    exact (act_voteIO S epochOf hn st d).trans h
  · intro st o hs _ h
    exact (recordOwn_voteIO (st.1 hn) o hs).trans h
  · exact process_voteIO (nd.st.1 hn) o (Model.digests rho.hash o)

/-- Every native engine cut retains the authenticator installed for that key. -/
theorem stateAt_voteIO (v : V) (i : Nat) :
    (stateAt S epochOf rho hn v i).envelope.voteIO = rho.voteIO v := by
  have step : ∀ w, (∀ v, ((w v).st.1 hn).envelope.voteIO = rho.voteIO v) →
      ∀ e v, (((rho.step w e v).st).1 hn).envelope.voteIO = rho.voteIO v := by
    intro w hw e v
    cases e with
    | tick u t =>
      by_cases he : u = v
      · subst v
        simpa only [Model.Run.step, Function.update_self] using
          (tick_voteIO S epochOf rho hn (w u) u t).trans (hw u)
      · simp only [Model.Run.step, Function.update_of_ne (Ne.symm he)]
        exact hw v
    | deliver u o t =>
      by_cases he : u = v
      · subst v
        simpa only [Model.Run.step, Function.update_self] using
          (deliver_voteIO S epochOf rho hn (w u) u o t).trans (hw u)
      · simp only [Model.Run.step, Function.update_of_ne (Ne.symm he)]
        exact hw v
    | restart u t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        dsimp only
            [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        change (AsChainShape.apply _ none
          (Node.restart (rho.ownKey u) ((w u).st.1 hn).node t)).envelope.voteIO = _
        exact (apply_voteIO _ _ _).trans (hw u)
      · simp only [Model.Run.step, Function.update_of_ne (Ne.symm he)]
        exact hw v
  have init : ∀ v, (((rho.initWorld v).st).1 hn).envelope.voteIO = rho.voteIO v := by
    intro v
    rfl
  have fold : ∀ (es : List (Model.Event V
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object))
      (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E)),
      (∀ v, ((w v).st.1 hn).envelope.voteIO = rho.voteIO v) →
      ∀ v, (((es.foldl rho.step w) v).st.1 hn).envelope.voteIO = rho.voteIO v := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun w h => ih _ (step w h e)
  exact fold (rho.events.take i) rho.initWorld init v

/-- A canonical own vote at a scheduled poll head is published in that tick.
The role and dependency guards are discharged at the actual duty, not assumed
as an engine-level publication contract. -/
private theorem tick_own_vote_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (n : Nat)
    (pre post : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Duty)
    (hschedule : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).duties t =
      pre ++ .poll n :: post)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hm : m.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hout : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.head? =
        some (.vote (encodeVote m) z)) :
    voteObj m z ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  have hrel := poll_own_vote_released S epochOf rho hn v (rho.runDuties v clk pre).1 n
    (engine_poll_selected S epochOf rho hv v) m z hm hmem hout
  simp only [Model.Run.releasesAt, he]
  rw (config := { transparency := .default })
    [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
  change _ ∈ (rho.runDuties v clk _).2 ++ _
  apply List.mem_append_left
  rw [hschedule, rho.runDuties_append]
  apply List.mem_append_right
  rw (config := { transparency := .default }) [rho.runDuties_cons]
  exact List.mem_append_left _ hrel

/-- Two consecutive scheduled polls publish a queued canonical vote even when
an attestation occupies the first head. Selection is checked in the effective
vote role, independently of the poll role. -/
private theorem tick_own_vote_within_two_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (n n' : Nat)
    (pre post : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Duty)
    (hschedule : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).duties t =
      pre ++ .poll n :: .poll n' :: post)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hm : m.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hb : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.length ≤ 2)
    (hout : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      Body.vote (encodeVote m) z ∈
        (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox) :
    voteObj m z ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  let nd := (rho.runDuties v clk pre).1
  change (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.length ≤ 2 at hb
  change Body.vote (encodeVote m) z ∈
    (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox at hout
  have hpos : (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.head? =
        some (.vote (encodeVote m) z) ∨
      ((pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.drop 1).head? =
        some (.vote (encodeVote m) z) := by
    generalize (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox = bs
      at hb hout ⊢
    cases bs with
    | nil => cases hout
    | cons b bs =>
      rcases List.mem_cons.mp hout with rfl | hout
      · exact Or.inl rfl
      · cases bs with
        | nil => cases hout
        | cons c cs =>
          have hnil : cs = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons] at hb
            omega)
          subst cs
          exact Or.inr (congrArg some (List.mem_singleton.mp hout).symm)
  rcases hpos with hhead | hhead
  · exact tick_own_vote_released S epochOf rho hn hv he n pre (.poll n' :: post)
      hschedule m z hm hmem hhead
  · apply tick_own_vote_released S epochOf rho hn hv he n' (pre ++ [.poll n]) post
      (by rw [hschedule, List.append_assoc]; rfl) m z hm hmem
    rw (config := { transparency := .default }) [rho.runDuties_append_fst]
    dsimp only
    rw (config := { transparency := .default })
      [rho.runDuties_cons, rho.runDuties_nil]
    dsimp only
    rw [pollPrepared_outbox_of_not_due _ _
      (dutyStep_poll_due S epochOf rho hn v nd n (engine_poll_selected S epochOf rho hv v)),
      dutyStep_poll_outbox S epochOf rho hn v nd n (engine_poll_selected S epochOf rho hv v),
      pollBatch_outbox]
    exact hhead

/-- A queued vote survives the preparation of a poll: held admissions do not
change ordinary bodies, and an FG update can only append an attestation. -/
private theorem pollPrepared_vote_retained
    {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding)
    (m : AC.Vote sp.n) (z : Nat)
    (hm : Body.vote (encodeVote m) z ∈ st.envelope.outbox) :
    Body.vote (encodeVote m) z ∈ (pollPrepared release st).envelope.outbox := by
  rw [pollPrepared_eq]
  dsimp only
  split
  · rcases fgUpdate_outbox_cases (pollAdmitted release st) (fun _ _ => true) release with
      he | ⟨a, he⟩
    · rwa [he, pollAdmitted_outbox]
    · rw [he, pollAdmitted_outbox]
      exact List.mem_append_left _ hm
  · rwa [pollAdmitted_outbox]

/-- A one-body queue needs at most two polls even when the first poll runs a
due FG update. This bound is derived from the native preparation operation. -/
private theorem pollPrepared_length_le_two
    {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding)
    (hb : st.envelope.outbox.length ≤ 1) :
    (pollPrepared release st).envelope.outbox.length ≤ 2 := by
  rw [pollPrepared_eq]
  dsimp only
  split
  · rcases fgUpdate_outbox_cases (pollAdmitted release st) (fun _ _ => true) release with
      he | ⟨a, he⟩
    · rw [he, pollAdmitted_outbox]; omega
    · rw [he, List.length_append, pollAdmitted_outbox]
      simp only [List.length_cons, List.length_nil]
      omega
  · rw [pollAdmitted_outbox]; omega

/-- The native leading duties and optional proposal leave at most one body
before the two trailing polls. This is derived from the engine boundary,
not assumed as a publication-service premise. -/
private theorem tick_trailing_outbox_bound (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (t : Time) (ht : 0 ≤ t) :
    let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E) :=
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
        (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
        (rho.stateBefore i v).seen⟩
    let pre := [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
      (skeleton (pubOf E) S.vote).proposeAt t
    ((rho.runDuties v clk pre).1.st.1 hn).envelope.outbox.length ≤ 1 := by
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  have hnow : (clk.st.1 hn).envelope.now = t := rfl
  have hb : (clk.st.1 hn).envelope.outbox.length ≤ 1 := by
    change (stateAt S epochOf rho hn v i).envelope.outbox.length ≤ 1
    rw [engine_outbox_empty S epochOf rho hn hv]
    decide
  have hp := preDuties_oneVote S epochOf rho hn v clk t.toNat
    (engine_poll_selected S epochOf rho hv v) (by rwa [hnow]) hb
  have hq := proposeAt_oneVote S epochOf rho hn v
    (rho.runDuties v clk [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]).1 t
    (by rw [hp.1, hnow]; exact ht) (by rw [hp.1]; exact hp.2)
  change ((rho.runDuties v clk
    ([.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
      (skeleton (pubOf E) S.vote).proposeAt t)).1.st.1 hn).envelope.outbox.length ≤ 1
  rw (config := { transparency := .default }) [rho.runDuties_append_fst]
  exact (Goldilocks.Simulation.atMostOneVote_iff _).mp
    (Goldilocks.Simulation.OneVote.atMost hq.2) |>.2

/-- A canonical own vote present after the real leading duties and optional
proposal is published by the tick's two trailing polls. No queue-size or
schedule premise is left to the caller. -/
private theorem tick_trailing_vote_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hm : m.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hout : let clk : Model.Node
                  (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
      let pre := [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        (skeleton (pubOf E) S.vote).proposeAt t
      Body.vote (encodeVote m) z ∈ ((rho.runDuties v clk pre).1.st.1 hn).envelope.outbox) :
    voteObj m z ∈ rho.releasesAt i := by
  have ht : 0 ≤ t := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  let pre : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E).Duty :=
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
      (skeleton (pubOf E) S.vote).proposeAt t
  have hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      pre ++ .poll t.toNat :: .poll t.toNat :: [] := by
    change (skeleton (pubOf E) S.vote).duties t = _
    simp only [Skeleton.duties, Skeleton.stepAt, skeleton, ht, ite_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append]
    rfl
  apply tick_own_vote_within_two_released S epochOf rho hn hv he t.toNat t.toNat pre []
    hd m z hm hmem
  · exact pollPrepared_length_le_two _ _ (tick_trailing_outbox_bound S epochOf rho hn hv v i t ht)
  · apply pollPrepared_vote_retained
    exact hout

/-- A real AC emission in the native tick is appended to the ordinary queue
using exactly the token supplied by that state's authenticator. -/
private theorem nodeTick_emission_pending
    {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : AsChainShape.State sp R binding) sign release
    (l : ACLabel (goldilocksNode sp)) (hl : Cut.ac l ∈ tickCuts st)
    (em : AC.Em sp (List (FG.Att sp.n))) (hem : em ∈ l.emits) (z : Nat)
    (hz : ownToken st.envelope.voteIO em.msg = some z) :
    Body.vote (encodeVote em.msg) z ∈
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope.outbox := by
  classical
  rw [tickCuts_eq] at hl
  split at hl
  · rename_i hp
    have he := List.mem_singleton.mp hl
    unfold NodeAsChainShape.nodeTick
    dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [ite_eq_left hp]
    change Body.vote (encodeVote em.msg) z ∈ st.envelope.outbox ++
      emitted st.envelope.voteIO [(Node.acCall st.envelope.self st.node st.envelope.now .tick).2]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨.ac l, by rw [he]; exact List.mem_singleton_self _, ?_⟩
    exact List.mem_filterMap.mpr ⟨em, hem, by rw [hz]; rfl⟩
  · cases hl

private theorem recordOwnCuts_emission_pending
    {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : AsChainShape.State sp R binding) o hs
    {l : ACLabel (goldilocksNode sp)} (hl : Cut.ac l ∈ recordOwnCuts st o hs)
    {em : AC.Em sp (List (FG.Att sp.n))} (hem : em ∈ l.emits) {z : Nat}
    (hz : ownToken st.envelope.voteIO em.msg = some z) :
    Body.vote (encodeVote em.msg) z ∈ (AsChainShape.recordOwn st o hs).envelope.outbox := by
  have hout : (AsChainShape.recordOwn st o hs).envelope.outbox =
      st.envelope.outbox ++ emitted st.envelope.voteIO (recordOwnCuts st o hs) := by
    unfold AsChainShape.recordOwn
    split
    · rw [recordOwnCuts_eq]
      simp only [emitted, List.flatMap_nil, List.append_nil]
    · unfold NodeAsChainShape.recordBlock
      rw [recordOwnCuts_eq]
      dsimp only
      rw [recordBlockCuts_eq]
      split
      · simp_all only
        rfl
      · split
        · simp_all
        · simp only [emitted, List.flatMap_nil, List.append_nil]
    · rw [recordOwnCuts_eq]
      split
      · rename_i hnone hblock
        exact (hblock _ _ _ _ rfl).elim
      · simp only [emitted, List.flatMap_nil, List.append_nil]
  rw [hout]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨.ac l, hl,
    List.mem_filterMap.mpr ⟨em, hem, by rw [hz]; rfl⟩⟩)

omit [DecidableEq V] in
/-- Recording an own publication queues every emission in its actual cuts;
later recordings cannot discard the queued vote. -/
private theorem releaseCuts_emission_pending (k : Fin (Fintype.card V))
    (cs : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object) :
    ∀ (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
      (l : ACLabel (goldilocksNode (S.params (pubOf E) hn))),
      Cut.ac l ∈ releaseCuts S epochOf rho hn k nd cs →
      ∀ em ∈ l.emits, ∀ z, ownToken (nd.st.1 hn).envelope.voteIO em.msg = some z →
        Body.vote (encodeVote em.msg) z ∈
          ((Model.releaseAll _ rho.hash k nd cs).1.st.1 hn).envelope.outbox := by
  induction cs with
  | nil =>
    intro nd l hl
    rw (config := { transparency := .default }) [releaseCuts_nil] at hl
    cases hl
  | cons c cs ih =>
    intro nd l hl em hem z hz
    rw (config := { transparency := .default }) [releaseCuts_cons] at hl
    unfold Model.releaseAll
    split at hl
    · rename_i hready
      rw [ite_eq_left hready]
      rcases List.mem_append.mp hl with hl | hl
      · apply Model.releaseAll_invariant
          (fun st => Body.vote (encodeVote em.msg) z ∈ (st.1 hn).envelope.outbox)
          rho.hash k
        · intro st o hd _ hp
          exact recordOwn_mem_outbox (st.1 hn) o hd hp
        · exact recordOwnCuts_emission_pending (nd.st.1 hn) c
            (Model.digests rho.hash c) hl hem hz
      · apply ih _ l hl em hem z
        change ownToken (AsChainShape.recordOwn (nd.st.1 hn) c
          (Model.digests rho.hash c)).envelope.voteIO em.msg = some z
        rw (config := { transparency := .default }) [recordOwn_voteIO]
        exact hz
    · rename_i hready
      rw [ite_eq_right hready]
      exact ih nd l hl em hem z hz

omit [DecidableEq V] in
/-- A block-triggered emission in an actual duty is queued after its
own-proposal recording, ready for the scheduled trailing polls. -/
private theorem dutyCuts_block_emission_pending (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        d
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hl : Cut.ac l ∈ dutyCuts S epochOf rho hn v nd d)
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hb : l.call = .block b)
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hem : em ∈ l.emits) {z : Nat}
    (hz : ownToken (nd.st.1 hn).envelope.voteIO em.msg = some z) :
    Body.vote (encodeVote em.msg) z ∈
      ((rho.dutyStep v nd d).1.st.1 hn).envelope.outbox := by
  obtain ⟨s, hs, rfl, hsel, hr⟩ :=
    dutyCuts_block_proposal_origin S epochOf rho hn v nd d l hl b hb
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.propose s hs))
        from hsel)]
  apply releaseCuts_emission_pending S epochOf rho hn _ _ _ l hr em hem z
  dsimp only
  rw (config := { transparency := .default }) [act_voteIO]
  exact hz

omit [DecidableEq V] in
/-- Later native duties retain an own canonical vote unless they actually
publish it. Poll-role selection and vote-role selection remain separate. -/
private theorem dutyStep_vote_pending_or_released (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        d
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hm : m.val = rho.ownKey v) (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hb : Body.vote (encodeVote m) z ∈ (nd.st.1 hn).envelope.outbox) :
    Body.vote (encodeVote m) z ∈ ((rho.dutyStep v nd d).1.st.1 hn).envelope.outbox ∨
      voteObj m z ∈ (rho.dutyStep v nd d).2 := by
  cases d with
  | poll n =>
    have hp := pollPrepared_vote_retained (S.release (pubOf E)) (nd.st.1 hn) m z hb
    cases he : (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox with
    | nil => rw [he] at hp; cases hp
    | cons b bs =>
      rw [he] at hp
      rcases List.mem_cons.mp hp with heq | hp
      · exact Or.inr (poll_own_vote_released S epochOf rho hn v nd n hsel m z hm hmem
          (by rw [he, ← heq]; rfl))
      · left
        rw [dutyStep_poll_outbox S epochOf rho hn _ _ _ hsel, pollBatch_outbox, he]
        exact hp
  | act s k =>
    left
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    split
    · apply Model.releaseAll_invariant
        (fun st => Body.vote (encodeVote m) z ∈ (st.1 hn).envelope.outbox)
        rho.hash (rho.ownKey v)
      · intro st o hd _ hp
        exact recordOwn_mem_outbox (st.1 hn) o hd hp
      · exact hb
    · exact hb
  | pollPropose n =>
    left
    rw [dutyStep_pollPropose_state S epochOf rho hn _ _ _ hsel]
    unfold NodeAsChainShape.nodeTick
    split
    · exact apply_mem_outbox _ none _ hb
    · exact hb
  | propose s hs =>
    left
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    split
    · apply Model.releaseAll_invariant
        (fun st => Body.vote (encodeVote m) z ∈ (st.1 hn).envelope.outbox)
        rho.hash (rho.ownKey v)
      · intro st o hd _ hp
        exact recordOwn_mem_outbox (st.1 hn) o hd hp
      · dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        dsimp only [AsChainShape.nodeOps]
        unfold NodeAsChainShape.propose
        dsimp only
        split <;> exact hb
    · exact hb

omit [DecidableEq V] in
/-- The native duty fold cannot silently drop a pending own vote. -/
private theorem runDuties_vote_pending_or_released (v : V)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hm : m.val = rho.ownKey v) (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot)) :
    ∀ ds (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)),
      Body.vote (encodeVote m) z ∈ (nd.st.1 hn).envelope.outbox →
      Body.vote (encodeVote m) z ∈ ((rho.runDuties v nd ds).1.st.1 hn).envelope.outbox ∨
        voteObj m z ∈ (rho.runDuties v nd ds).2 := by
  intro ds
  induction ds with
  | nil => intro nd hb; exact Or.inl hb
  | cons d ds ih =>
    intro nd hb
    rw [rho.runDuties_cons]
    rcases dutyStep_vote_pending_or_released S epochOf rho hn v nd d hsel m z hm hmem hb
      with hp | hr
    · rcases ih _ hp with hp | hr
      · exact Or.inl hp
      · exact Or.inr (List.mem_append_right _ hr)
    · exact Or.inr (List.mem_append_left _ hr)

/-- A vote pending at any actual tick-duty prefix is published in that same
event: the remaining duties cannot drop it, and the full tick queue is empty. -/
private theorem tick_prefix_vote_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    (pre post : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Duty)
    (hschedule : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).duties t =
        pre ++ post)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hm : m.val = rho.ownKey v) (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hb : let clk : Model.Node
                (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
      Body.vote (encodeVote m) z ∈ ((rho.runDuties v clk pre).1.st.1 hn).envelope.outbox) :
    voteObj m z ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  have hsel := engine_poll_selected S epochOf rho hv v
  have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  have hbound : (clk.st.1 hn).envelope.outbox.length ≤ 1 := by
    change (stateAt S epochOf rho hn v i).envelope.outbox.length ≤ 1
    rw [engine_outbox_empty S epochOf rho hn hv]
    decide
  have hempty := tickDuties_outbox_empty S epochOf rho hn v clk t ht rfl hsel hbound
  rcases runDuties_vote_pending_or_released S epochOf rho hn v hsel m z hm hmem post
      (rho.runDuties v clk pre).1 hb with hp | hr
  · rw [hschedule, rho.runDuties_append_fst] at hempty
    rw [hempty] at hp
    cases hp
  · simp only [Model.Run.releasesAt, he]
    rw (config := { transparency := .default })
      [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
    change _ ∈ (rho.runDuties v clk _).2 ++ _
    apply List.mem_append_left
    rw [hschedule, rho.runDuties_append]
    exact List.mem_append_right _ hr

omit [DecidableEq V] in
/-- The native private tick's own emission is pending after its duty,
including after the duty records its publication candidates. -/
private theorem dutyStep_tick_emission_pending (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (n : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hl : Cut.ac l ∈ tickCuts (nd.st.1 hn))
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hem : em ∈ l.emits) {z : Nat}
    (hz : ownToken (nd.st.1 hn).envelope.voteIO em.msg = some z) :
    Body.vote (encodeVote em.msg) z ∈
      ((rho.dutyStep v nd (.pollPropose n)).1.st.1 hn).envelope.outbox := by
  rw [dutyStep_pollPropose_state S epochOf rho hn _ _ _ hsel]
  exact nodeTick_emission_pending (nd.st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E))
    l hl em hem z hz

/-- An actual private-tick emission is published in that engine event.
The remaining queue drain is derived, rather than supplied as a service law. -/
private theorem tick_duty_emission_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (n : Nat)
    (pre post : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Duty)
    (hschedule : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).duties t =
      pre ++ .pollPropose n :: post)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hl : let clk : Model.Node
                (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
      Cut.ac l ∈ tickCuts ((rho.runDuties v clk pre).1.st.1 hn))
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hem : em ∈ l.emits) {z : Nat}
    (hm : em.msg.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole em.msg.slot))
    (hz : let clk : Model.Node
                (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
      ownToken ((rho.runDuties v clk pre).1.st.1 hn).envelope.voteIO em.msg = some z) :
    voteObj em.msg z ∈ rho.releasesAt i := by
  apply tick_prefix_vote_released S epochOf rho hn hv he (pre ++ [.pollPropose n]) post
    (by rw [List.append_assoc]; exact hschedule)
    em.msg z hm hmem
  dsimp only
  rw (config := { transparency := .default }) [rho.runDuties_append_fst,
    rho.runDuties_cons, rho.runDuties_nil]
  exact dutyStep_tick_emission_pending S epochOf rho hn v _ n
    (engine_poll_selected S epochOf rho hv v) hl hem hz

omit [DecidableEq V] in
/-- A tick call in a native duty fold comes from the actual private-tick
duty, with its exact engine prefix. Other duty kinds cannot supply it. -/
private theorem dutiesCuts_tick_origin (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        ds
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hl : Cut.ac l ∈ dutiesCuts S epochOf rho hn v nd ds) (ht : l.call = .tick) :
    ∃ pre post n, ds = pre ++ .pollPropose n :: post ∧
      Cut.ac l ∈ tickCuts ((rho.runDuties v nd pre).1.st.1 hn) := by
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hl
  obtain ⟨p, d, r, hp, hr, _⟩ := dutiesCuts_origin S epochOf rho hn v nd ds hq
  have hc := List.mem_of_getElem? hr
  have hcal : false ∈ calendarCalls (dutyCuts S epochOf rho hn v
      (rho.runDuties v nd (ds.take p)).1 d) :=
    (calendarCalls_mem _ false).mpr ⟨l, hc, by simp only [ht, Bool.false_eq_true, ↓reduceIte]⟩
  have hds : ds = ds.take p ++ d :: ds.drop (p + 1) := by
    have h := List.take_append_drop p ds
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hp).1,
      (List.getElem?_eq_some_iff.mp hp).2] at h
    exact h.symm
  cases d with
  | propose s hs => rw [calendarCalls_dutyCuts_propose] at hcal; cases hcal
  | act s k => rw [calendarCalls_dutyCuts_act] at hcal; cases hcal
  | poll n =>
    rw [calendarCalls_dutyCuts_poll S epochOf rho hn _ _ _ hsel] at hcal
    split at hcal <;> simp at hcal
  | pollPropose n =>
    refine ⟨ds.take p, ds.drop (p + 1), n, hds, ?_⟩
    rw (config := { transparency := .default }) [dutyCuts_eq] at hc
    split at hc
    · rcases List.mem_append.mp hc with hc | hc
      · rwa [actCuts_pollPropose] at hc
      · exact (releaseCuts_nonproposal_no_ac S epochOf rho hn _ _ _
          (by intro s hs h; cases h) l hc).elim
    · cases hc

/-- Tick emissions are drained by their actual engine event, including
emissions after preceding duties. The prefix retains the installed signer. -/
private theorem engineTick_emission_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : Cut.ac l ∈ engineTickCuts S epochOf rho hn v t (rho.stateBefore i v))
    (ht : l.call = .tick)
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hem : em ∈ l.emits) {z : Nat}
    (hm : em.msg.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole em.msg.slot))
    (hz : ownToken (sp := S.params (pubOf E) hn) (binding := S.vote)
      (rho.voteIO v) em.msg = some z) :
    voteObj em.msg z ∈ rho.releasesAt i := by
  rw [engineTickCuts_eq] at hc
  split at hc
  · rw [dutiesGossipCuts_eq] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨pre, post, n, hd, hl⟩ := dutiesCuts_tick_origin S epochOf rho hn v _ _
        (engine_poll_selected S epochOf rho hv v) hc ht
      apply tick_duty_emission_released S epochOf rho hn hv he n pre post hd hl hem hm hmem
      have hio := rho.runDuties_invariant
        (fun st => (st.1 hn).envelope.voteIO = rho.voteIO v) v pre
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
        (fun st d _ h => (act_voteIO S epochOf hn st d).trans h)
        (fun st o hs _ h => (recordOwn_voteIO (st.1 hn) o hs).trans h)
        (show (stateAt S epochOf rho hn v i).envelope.voteIO = rho.voteIO v from
          stateAt_voteIO S epochOf rho hn v i)
      dsimp only
      rw [hio]
      exact hz
    · exact (releaseCuts_gossip_no_ac S epochOf rho hn _ _ _ _ l hc).elim
  · cases hc

/-- Own-proposal block emissions are published by the same native tick's
trailing polls, using the actual duty origin rather than a replay. -/
private theorem engineTick_block_emission_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : Cut.ac l ∈ engineTickCuts S epochOf rho hn v t (rho.stateBefore i v))
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hb : l.call = .block b)
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hem : em ∈ l.emits) {z : Nat}
    (hm : em.msg.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole em.msg.slot))
    (hz : ownToken (sp := S.params (pubOf E) hn) (binding := S.vote)
      (rho.voteIO v) em.msg = some z) :
    voteObj em.msg z ∈ rho.releasesAt i := by
  rw [engineTickCuts_eq] at hc
  split at hc
  · rw [dutiesGossipCuts_eq] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hc
      obtain ⟨p, d, r, hp, hr, _⟩ := dutiesCuts_origin S epochOf rho hn v _ _ hq
      let ds := (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties
          t
      have hd : ds = ds.take p ++ d :: ds.drop (p + 1) := by
        have h := List.take_append_drop p ds
        rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hp).1,
          (List.getElem?_eq_some_iff.mp hp).2] at h
        exact h.symm
      apply tick_prefix_vote_released S epochOf rho hn hv he (ds.take p ++ [d])
        (ds.drop (p + 1)) (by rw [List.append_assoc]; exact hd) em.msg z hm hmem
      dsimp only
      rw (config := { transparency := .default }) [rho.runDuties_append_fst,
        rho.runDuties_cons, rho.runDuties_nil]
      apply dutyCuts_block_emission_pending S epochOf rho hn v _ d
        (List.mem_of_getElem? hr) b hb hem
      have hio := rho.runDuties_invariant
        (fun st => (st.1 hn).envelope.voteIO = rho.voteIO v) v (ds.take p)
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
        (fun st d _ h => (act_voteIO S epochOf hn st d).trans h)
        (fun st o hs _ h => (recordOwn_voteIO (st.1 hn) o hs).trans h)
        (stateAt_voteIO S epochOf rho hn v i)
      rw [hio]
      exact hz
    · exact (releaseCuts_gossip_no_ac S epochOf rho hn _ _ _ _ l hc).elim
  · cases hc

private theorem acLaws_emission_call
    {sp : AC.ACParams} {R : Registry sp.n} (self : Fin sp.n) (t : Time)
    (st : NodeState (goldilocksNode sp) R) (cs : List (Cut (goldilocksNode sp)))
    (hlaw : Node.ACLaws AsChainShape.encodeAC self t st cs)
    {l : ACLabel (goldilocksNode sp)} (hl : Cut.ac l ∈ cs)
    {em : AC.Em sp (List (FG.Att sp.n))} (hem : em ∈ l.emits) :
    l.call = .tick ∨ (∃ m, l.call = .message m) ∨ ∃ b, l.call = .block b := by
  induction cs generalizing st with
  | nil => cases hl
  | cons c cs ih =>
    rw [Node.acLaws_cons] at hlaw
    rcases List.mem_cons.mp hl with he | hl
    · subst c
      have hemit := (Node.acLabelLaw_ac self t st l).mp hlaw.1 |>.2
      rw [← hemit] at hem
      cases hc : l.call with
      | tick => exact Or.inl rfl
      | message m => exact Or.inr (Or.inl ⟨m, rfl⟩)
      | block b => exact Or.inr (Or.inr ⟨b, rfl⟩)
      | proposal => simp [hc, ACInterface.step] at hem
      | toFG => simp [hc, ACInterface.step] at hem
      | restart => simp [hc, ACInterface.step, AC.acRestart_emissions_eq] at hem
    · exact ih _ hlaw.2 hl

/-- Every emission in an actual engine tick is published in that same
event, whether the tick call or own-proposal block receipt emitted it. -/
theorem engine_emission_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : Cut.ac l ∈ engineTickCuts S epochOf rho hn v t (rho.stateBefore i v))
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hem : em ∈ l.emits) {z : Nat}
    (hm : em.msg.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole em.msg.slot))
    (hz : ownToken (sp := S.params (pubOf E) hn) (binding := S.vote)
      (rho.voteIO v) em.msg = some z) :
    voteObj em.msg z ∈ rho.releasesAt i := by
  rcases acLaws_emission_call _ _ _ _
      (acLaws_engineTickCuts S epochOf rho hn v t (rho.stateBefore i v)) hc hem with
    ht | ⟨m, hmessage⟩ | ⟨b, hb⟩
  · exact engineTick_emission_released S epochOf rho hn hv he hc ht hem hm hmem hz
  · exact (engineTickCuts_no_message S epochOf rho hn v t _ l hc m hmessage).elim
  · exact engineTick_block_emission_released S epochOf rho hn hv he hc b hb hem hm hmem hz

end Consensus.Goldilocks.Dynasty.Simulation
end
