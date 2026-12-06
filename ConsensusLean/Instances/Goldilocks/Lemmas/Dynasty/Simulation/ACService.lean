module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierDeadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeAcceptanceCarrier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PostCarrierDeadline
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierStamp
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.QueueRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockValidity
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDutyOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.VoteProvenance
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.DeadlineWake
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection

public section

/-! # Native available-chain message service

Source processing and recursive receipt timing use the actual registry-indexed
execution, without replaying the stock finality gadget.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem act_voteIO
    (st : (protoOf (compiled (AsChainShape.goldilocks S P)) E).State)
    (d : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty) :
    (((protoOf (compiled (AsChainShape.goldilocks S P)) E).act st d).1.1 hn).envelope.voteIO =
      (st.1 hn).envelope.voteIO := by
  cases d with
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_voteIO _ _ _ _
  | act s k => rfl
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact nodeTick_voteIO _ _ _
  | poll t =>
    dsimp only [protoOf, compiled, compile, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_voteIO _ _ (t : Time)

omit [DecidableEq V] in
private theorem tick_voteIO
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (v : V) (t : Time) :
    ((rho.tick nd v t).1.st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO := by
  apply rho.tick_invariant
    (fun st => (st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO) nd v t
  · intro st d _ h
    exact (act_voteIO S P hn st d).trans h
  · intro st o hs _ h
    exact (recordOwn_voteIO (st.1 hn) o hs).trans h
  · rfl

omit [DecidableEq V] in
private theorem deliver_voteIO
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (v : V) (o : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object) (t : Time) :
    ((rho.deliver nd v o t).1.st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO := by
  apply rho.deliver_invariant
    (fun st => (st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO) nd v o t
  · intro st d _ h
    exact (act_voteIO S P hn st d).trans h
  · intro st o hs _ h
    exact (recordOwn_voteIO (st.1 hn) o hs).trans h
  · exact process_voteIO (nd.st.1 hn) o (Model.digests rho.hash o)

/-- Every native engine cut retains the authenticator installed for that key. -/
theorem stateAt_voteIO (v : V) (i : Nat) :
    (stateAt S P rho hn v i).envelope.voteIO = rho.voteIO v := by
  have step : ∀ w, (∀ v, ((w v).st.1 hn).envelope.voteIO = rho.voteIO v) →
      ∀ e v, (((rho.step w e v).st).1 hn).envelope.voteIO = rho.voteIO v := by
    intro w hw e v
    cases e with
    | tick u t =>
      by_cases he : u = v
      · subst v
        simpa only [Model.Run.step, Function.update_self] using
          (tick_voteIO S P rho hn (w u) u t).trans (hw u)
      · simp only [Model.Run.step, Function.update_of_ne (Ne.symm he)]
        exact hw v
    | deliver u o t =>
      by_cases he : u = v
      · subst v
        simpa only [Model.Run.step, Function.update_self] using
          (deliver_voteIO S P rho hn (w u) u o t).trans (hw u)
      · simp only [Model.Run.step, Function.update_of_ne (Ne.symm he)]
        exact hw v
    | restart u t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        dsimp only [protoOf, compiled, compile, withMempool, AsChainShape.goldilocks,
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
      (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object))
      (w : V → Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)),
      (∀ v, ((w v).st.1 hn).envelope.voteIO = rho.voteIO v) →
      ∀ v, (((es.foldl rho.step w) v).st.1 hn).envelope.voteIO = rho.voteIO v := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun w h => ih _ (step w h e)
  exact fold (rho.events.take i) rho.initWorld init v

/-- Every actual native engine boundary supplies own tokens for all slots
permitted by the installed AC gate, not only for an already observed emission. -/
private theorem stateAt_voteGate (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (m : AC.Vote (Fintype.card V))
    (hm : (stateAt S P rho hn v i).node.ac.mayVote m.slot = true) :
    ∃ z, ownToken (stateAt S P rho hn v i).envelope.voteIO m = some z := by
  have hstate := nativeACTrace_state S P rho hn (rho.ownKey v)
    (nativeCutMap S P rho hn i)
  rw [nativeTrace_state_boundary] at hstate
  simp only [Model.Run.ownKey, rho.key.apply_symm_apply] at hstate
  have hgate := (Dynasty.nativeACTrace_gate S P rho hn hv (rho.ownKey v)
    (nativeCutMap S P rho hn i) m.slot).mp (by
      change ((nativeACTrace S P rho hn).state (rho.key.symm v)
        (nativeCutMap S P rho hn i)).mayVote m.slot = true
      rwa [hstate])
  have hsel : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot) := by
    rwa [((Dynasty.voteK S P rho).bindsSel_iff rho S.vote.voteRole).mp
      (Dynasty.voteK_bindsSel S P rho) m.slot (rho.ownKey v)] at hgate
  rw [stateAt_voteIO]
  exact ⟨rho.issue (rho.ownKey v, S.vote.voteRole m.slot, encodeVote m),
    rho.voteIO_own_isSome hsel (encodeVote m)⟩

/-- Every fresh admission during an actual native receipt has a forwarding
entry; the execution's installed participation discharges the token gate. -/
private theorem stateAt_process_pool_insertion_queued (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (o : Wire (Fintype.card V) S.vote) hs (m : AC.Vote (Fintype.card V))
    (hold : m ∉ (stateAt S P rho hn v i).node.ac.pool m.slot)
    (hnew : m ∈ (AsChainShape.process (stateAt S P rho hn v i) o hs).node.ac.pool m.slot) :
    ∃ w, ((stateAt S P rho hn v i).envelope.now, m, w) ∈
      (AsChainShape.process (stateAt S P rho hn v i) o hs).envelope.voteForwards :=
  Consensus.Goldilocks.Dynasty.Simulation.process_pool_insertion_queued
    (stateAt S P rho hn v i) o hs (stateAt_voteGate S P rho hn hv v i) m hold hnew

/-- A fresh native receipt admission publishes its forwarding envelope in the
same delivery event. The installed issuer discharges the pending own-vote gate. -/
private theorem delivery_pool_insertion_released (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (o : Wire (Fintype.card V) S.vote) (t : Time)
    (he : rho.events[i]? = some (.deliver v o t)) (m : AC.Vote (Fintype.card V))
    (hold : m ∉ (stateAt S P rho hn v i).node.ac.pool m.slot)
    (hnew : m ∈ (AsChainShape.process (stateAt S P rho hn v i) o
      (Model.digests rho.hash o)).node.ac.pool m.slot) :
    ∃ z, Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward (stateAt S P rho hn v i).envelope.now (encodeVote m)))
      [voteObj m z] ∈ rho.releasesAt i := by
  obtain ⟨w, hw⟩ := stateAt_process_pool_insertion_queued S P rho hn hv v i o
    (Model.digests rho.hash o) m hold hnew
  obtain ⟨z, hz, hh | hh⟩ := delivery_voteForward_canonical_held S P rho hn hv v i o _ hw
  · change w = voteObj m z at hz
    rw [hz] at hw
    exact ⟨z, delivery_voteForward_released S P rho hn hv he m z hw (Or.inl hh)⟩
  · change w = voteObj m z at hz
    rw [hz] at hw
    refine ⟨z, delivery_voteForward_released S P rho hn hv he m z hw (Or.inr ?_)⟩
    have hb : Body.vote (encodeVote m) z ∈ (AsChainShape.process
        (stateAt S P rho hn v i) o (Model.digests rho.hash o)).envelope.outbox := by
      rw (config := { transparency := .default }) [pollPrepared_outbox_of_not_due _ _
        ((process_due _ o _).trans (engine_outbox_due S P rho hn hv v i).2)] at hh
      exact List.mem_of_mem_head? hh
    have hm := visit_ownVote (stateAt S P rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S P rho hn v i) o
      (fun m z h => by rw [engine_outbox_empty S P rho hn hv v i] at h; cases h) m z hb
    refine ⟨hm.1.trans (self_eq_ownKey S P rho hn v i), ?_, hh⟩
    rw [stateAt_voteIO] at hm
    exact ((rho.voteIO_own_eq_some_iff v (S.vote.voteRole m.slot) (encodeVote m) z).mp hm.2).1

/-- An internal native receipt insertion is published in the same event,
not only insertions visible when comparing the whole receipt's endpoints. -/
private theorem delivery_cut_insertion_released (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (o : Wire (Fintype.card V) S.vote) (t : Time)
    (he : rho.events[i]? = some (.deliver v o t)) (k : Nat) (m : AC.Vote (Fintype.card V))
    (hold : m ∉ (((visitCuts (stateAt S P rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S P rho hn v i) o).take k).foldl
      (Node.cutPost AsChainShape.encodeAC (stateAt S P rho hn v i).envelope.self
        (stateAt S P rho hn v i).envelope.now) (stateAt S P rho hn v i).node).ac.pool m.slot)
    (hnew : m ∈ (((visitCuts (stateAt S P rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S P rho hn v i) o).take (k + 1)).foldl
      (Node.cutPost AsChainShape.encodeAC (stateAt S P rho hn v i).envelope.self
        (stateAt S P rho hn v i).envelope.now) (stateAt S P rho hn v i).node).ac.pool m.slot) :
    ∃ z, Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward (stateAt S P rho hn v i).envelope.now (encodeVote m)))
      [voteObj m z] ∈ rho.releasesAt i := by
  have hi := visitCuts_pool_insertion (stateAt S P rho hn v i) o
    (Model.digests rho.hash o) k m hold hnew
  exact delivery_pool_insertion_released S P rho hn hv v i o t he m hi.1 hi.2

/-- A native flattened fresh insertion inside recursive receipt dispatch
publishes in that same delivery. The cut index is the real receipt prefix,
not an independently supplied endpoint state. -/
private theorem native_receipt_insertion_released (hv : rho.ExecutionValid)
    {v : V} {i j : Nat} {o : Wire (Fintype.card V) S.vote} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t))
    (hj : j < (visitCuts (stateAt S P rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S P rho hn v i) o).length)
    (m : AC.Vote (Fintype.card V))
    (hold : m ∉ ((nativeACTrace S P rho hn).state (rho.ownKey v)
      (nativeCutMap S P rho hn i + j)).pool m.slot)
    (hnew : m ∈ ((nativeACTrace S P rho hn).state (rho.ownKey v)
      (nativeCutMap S P rho hn i + (j + 1))).pool m.slot) :
    ∃ z, Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward (stateAt S P rho hn v i).envelope.now (encodeVote m)))
      [voteObj m z] ∈ rho.releasesAt i := by
  have hprefix (q : Nat) (hq : q ≤ j + 1) :
      (nativeACTrace S P rho hn).state (rho.ownKey v) (nativeCutMap S P rho hn i + q) =
        (((visitCuts (stateAt S P rho hn v i).envelope.voteIO
          (Model.digests rho.hash o) (stateAt S P rho hn v i) o).take q).foldl
          (Node.cutPost AsChainShape.encodeAC (stateAt S P rho hn v i).envelope.self
            (stateAt S P rho hn v i).envelope.now) (stateAt S P rho hn v i).node).ac := by
    rw (config := { transparency := .default }) [nativeACTrace_state_at S P rho hn he (by
      simp only [Model.Event.node]
      rw [timedCutsAt_deliver S P rho hn v i t o he, List.length_map, List.length_append]
      omega)]
    simp only [Model.Event.node]
    rw [timedMicroState_eq, timedNativeState_eq,
      timedCutsAt_deliver S P rho hn v i t o he, ← List.map_take,
      List.take_append_of_le_length (by omega), List.foldl_map,
      ← self_eq_ownKey S P rho hn v i]
  rw [hprefix j (by omega)] at hold
  rw [hprefix (j + 1) le_rfl] at hnew
  exact delivery_cut_insertion_released S P rho hn hv v i o t he j m hold hnew

/-- Every actual emission in a native receipt is released by that receipt's
trailing poll; it need not also qualify as a fresh final-pool insertion. -/
private theorem delivery_emission_released (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (o : Wire (Fintype.card V) S.vote) (t : Time)
    (he : rho.events[i]? = some (.deliver v o t))
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hl : Cut.ac l ∈ visitCuts (stateAt S P rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S P rho hn v i) o)
    (em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V))))
    (hem : em ∈ l.emits) (z : Nat)
    (hz : ownToken (stateAt S P rho hn v i).envelope.voteIO em.msg = some z) :
    voteObj em.msg z ∈ rho.releasesAt i := by
  let processed := AsChainShape.process (stateAt S P rho hn v i) o (Model.digests rho.hash o)
  have hb : Body.vote (encodeVote em.msg) z ∈ processed.envelope.outbox := by
    rw [show processed.envelope.outbox = (stateAt S P rho hn v i).envelope.outbox ++
      emitted (stateAt S P rho hn v i).envelope.voteIO
        (visitCuts (stateAt S P rho hn v i).envelope.voteIO
          (Model.digests rho.hash o) (stateAt S P rho hn v i) o) from visit_outbox _ _ _ _]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨.ac l, hl,
      List.mem_filterMap.mpr ⟨em, hem, by rw [hz]; rfl⟩⟩)
  have hnil := engine_outbox_empty S P rho hn hv v i
  have hpre : Goldilocks.Simulation.OneVote (stateAt S P rho hn v i).envelope.now
      (stateAt S P rho hn v i).envelope := by
    rw [Goldilocks.Simulation.oneVote_iff]
    exact ⟨by simp only [hnil, List.not_mem_nil, false_implies, implies_true], Or.inl hnil⟩
  have hlen := (Goldilocks.Simulation.atMostOneVote_iff _).mp
    (process_oneVote (stateAt S P rho hn v i) o (Model.digests rho.hash o)
      (engine_now_nonneg S P rho hn hv v i) hpre).atMost |>.2
  have hout : processed.envelope.outbox.head? = some (.vote (encodeVote em.msg) z) := by
    change processed.envelope.outbox.length ≤ 1 at hlen
    generalize processed.envelope.outbox = bs at hb hlen ⊢
    cases bs with
    | nil => cases hb
    | cons b bs =>
      cases bs with
      | nil => exact congrArg some (List.mem_singleton.mp hb).symm
      | cons c cs => simp at hlen
  have hm := visit_ownVote (stateAt S P rho hn v i).envelope.voteIO
    (Model.digests rho.hash o) (stateAt S P rho hn v i) o
    (fun m z h => by rw [hnil] at h; cases h) em.msg z hb
  have hkey := hm.1.trans (self_eq_ownKey S P rho hn v i)
  rw [stateAt_voteIO] at hm
  have hmem := ((rho.voteIO_own_eq_some_iff v (S.vote.voteRole em.msg.slot)
    (encodeVote em.msg) z).mp hm.2).1
  have hhead : (pollPrepared (S.release (pubOf E)) processed).envelope.outbox.head? =
      some (.vote (encodeVote em.msg) z) := by
    rw (config := { transparency := .default }) [pollPrepared_outbox_of_not_due _ _
      ((process_due _ o _).trans (engine_outbox_due S P rho hn hv v i).2)]
    exact hout
  have hrel := poll_own_vote_released S P rho hn v
    ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).process
      (rho.stateBefore i v).st o (Model.digests rho.hash o),
      List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]⟩
    t.toNat (engine_poll_selected S P rho hv v) em.msg z hkey hmem hhead
  simp only [Model.Run.releasesAt, he]
  unfold Model.Run.deliver
  rw (config := { transparency := .default })
    [show (protoOf (compiled (AsChainShape.goldilocks S P)) E).deliverDuties t =
      [.poll t.toNat] from Goldilocks.Simulation.deliverDuties_eq S t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1]
  apply List.mem_append_left
  rw (config := { transparency := .default })
    [rho.runDuties_cons, rho.runDuties_nil, List.append_nil]
  exact hrel

/-- A canonical own vote at a scheduled poll head is published in that tick.
The role and dependency guards are discharged at the actual duty, not assumed
as an engine-level publication contract. -/
private theorem tick_own_vote_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (n : Nat)
    (pre post : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (hschedule : (protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t =
      pre ++ .poll n :: post)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hm : m.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hout : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.head? =
        some (.vote (encodeVote m) z)) :
    voteObj m z ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
    ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  have hrel := poll_own_vote_released S P rho hn v (rho.runDuties v clk pre).1 n
    (engine_poll_selected S P rho hv v) m z hm hmem hout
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
    (pre post : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (hschedule : (protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t =
      pre ++ .poll n :: .poll n' :: post)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hm : m.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hb : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.length ≤ 2)
    (hout : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      Body.vote (encodeVote m) z ∈
        (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox) :
    voteObj m z ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
    ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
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
  · exact tick_own_vote_released S P rho hn hv he n pre (.poll n' :: post)
      hschedule m z hm hmem hhead
  · apply tick_own_vote_released S P rho hn hv he n' (pre ++ [.poll n]) post
      (by rw [hschedule, List.append_assoc]; rfl) m z hm hmem
    rw (config := { transparency := .default }) [rho.runDuties_append_fst]
    dsimp only
    rw (config := { transparency := .default })
      [rho.runDuties_cons, rho.runDuties_nil]
    dsimp only
    rw [pollPrepared_outbox_of_not_due _ _
      (dutyStep_poll_due S P rho hn v nd n (engine_poll_selected S P rho hv v)),
      dutyStep_poll_outbox S P rho hn v nd n (engine_poll_selected S P rho hv v),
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
    let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
      ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
        (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
        (rho.stateBefore i v).seen⟩
    let pre := [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
      (skeleton (pubOf E) S.vote).proposeAt t
    ((rho.runDuties v clk pre).1.st.1 hn).envelope.outbox.length ≤ 1 := by
  let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
    ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  have hnow : (clk.st.1 hn).envelope.now = t := rfl
  have hb : (clk.st.1 hn).envelope.outbox.length ≤ 1 := by
    change (stateAt S P rho hn v i).envelope.outbox.length ≤ 1
    rw [engine_outbox_empty S P rho hn hv]
    decide
  have hp := preDuties_oneVote S P rho hn v clk t.toNat
    (engine_poll_selected S P rho hv v) (by rwa [hnow]) hb
  have hq := proposeAt_oneVote S P rho hn v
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
    (hout : let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
      let pre := [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        (skeleton (pubOf E) S.vote).proposeAt t
      Body.vote (encodeVote m) z ∈ ((rho.runDuties v clk pre).1.st.1 hn).envelope.outbox) :
    voteObj m z ∈ rho.releasesAt i := by
  have ht : 0 ≤ t := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  let pre : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty :=
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
      (skeleton (pubOf E) S.vote).proposeAt t
  have hd : (protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t =
      pre ++ .poll t.toNat :: .poll t.toNat :: [] := by
    change (skeleton (pubOf E) S.vote).duties t = _
    simp only [Skeleton.duties, Skeleton.stepAt, skeleton, ht, ite_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append]
    rfl
  apply tick_own_vote_within_two_released S P rho hn hv he t.toNat t.toNat pre []
    hd m z hm hmem
  · exact pollPrepared_length_le_two _ _ (tick_trailing_outbox_bound S P rho hn hv v i t ht)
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

omit [DecidableEq V] in
/-- Later native duties retain an own canonical vote unless they actually
publish it. Poll-role selection and vote-role selection remain separate. -/
private theorem dutyStep_vote_pending_or_released (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) d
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
      · exact Or.inr (poll_own_vote_released S P rho hn v nd n hsel m z hm hmem
          (by rw [he, ← heq]; rfl))
      · left
        rw [dutyStep_poll_outbox S P rho hn _ _ _ hsel, pollBatch_outbox, he]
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
    rw [dutyStep_pollPropose_state S P rho hn _ _ _ hsel]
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
      · dsimp only [protoOf, compiled, compile, withMempool, AsChainShape.goldilocks,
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
    ∀ ds (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)),
      Body.vote (encodeVote m) z ∈ (nd.st.1 hn).envelope.outbox →
      Body.vote (encodeVote m) z ∈ ((rho.runDuties v nd ds).1.st.1 hn).envelope.outbox ∨
        voteObj m z ∈ (rho.runDuties v nd ds).2 := by
  intro ds
  induction ds with
  | nil => intro nd hb; exact Or.inl hb
  | cons d ds ih =>
    intro nd hb
    rw [rho.runDuties_cons]
    rcases dutyStep_vote_pending_or_released S P rho hn v nd d hsel m z hm hmem hb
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
    (pre post : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (hschedule : (protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t = pre ++ post)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hm : m.val = rho.ownKey v) (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hb : let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
      Body.vote (encodeVote m) z ∈ ((rho.runDuties v clk pre).1.st.1 hn).envelope.outbox) :
    voteObj m z ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
    ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  have hsel := engine_poll_selected S P rho hv v
  have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  have hbound : (clk.st.1 hn).envelope.outbox.length ≤ 1 := by
    change (stateAt S P rho hn v i).envelope.outbox.length ≤ 1
    rw [engine_outbox_empty S P rho hn hv]
    decide
  have hempty := tickDuties_outbox_empty S P rho hn v clk t ht rfl hsel hbound
  rcases runDuties_vote_pending_or_released S P rho hn v hsel m z hm hmem post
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
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) (n : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hl : Cut.ac l ∈ tickCuts (nd.st.1 hn))
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hem : em ∈ l.emits) {z : Nat}
    (hz : ownToken (nd.st.1 hn).envelope.voteIO em.msg = some z) :
    Body.vote (encodeVote em.msg) z ∈
      ((rho.dutyStep v nd (.pollPropose n)).1.st.1 hn).envelope.outbox := by
  rw [dutyStep_pollPropose_state S P rho hn _ _ _ hsel]
  exact nodeTick_emission_pending (nd.st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E))
    l hl em hem z hz

/-- An actual private-tick emission is published in that engine event.
The remaining queue drain is derived, rather than supplied as a service law. -/
private theorem tick_duty_emission_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (n : Nat)
    (pre post : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (hschedule : (protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t =
      pre ++ .pollPropose n :: post)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hl : let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
      Cut.ac l ∈ tickCuts ((rho.runDuties v clk pre).1.st.1 hn))
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hem : em ∈ l.emits) {z : Nat}
    (hm : em.msg.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole em.msg.slot))
    (hz : let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
      ownToken ((rho.runDuties v clk pre).1.st.1 hn).envelope.voteIO em.msg = some z) :
    voteObj em.msg z ∈ rho.releasesAt i := by
  apply tick_prefix_vote_released S P rho hn hv he (pre ++ [.pollPropose n]) post
    (by rw [List.append_assoc]; exact hschedule)
    em.msg z hm hmem
  dsimp only
  rw (config := { transparency := .default }) [rho.runDuties_append_fst,
    rho.runDuties_cons, rho.runDuties_nil]
  exact dutyStep_tick_emission_pending S P rho hn v _ n
    (engine_poll_selected S P rho hv v) hl hem hz

omit [DecidableEq V] in
/-- A tick call in a native duty fold comes from the actual private-tick
duty, with its exact engine prefix. Other duty kinds cannot supply it. -/
private theorem dutiesCuts_tick_origin (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) ds
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hl : Cut.ac l ∈ dutiesCuts S P rho hn v nd ds) (ht : l.call = .tick) :
    ∃ pre post n, ds = pre ++ .pollPropose n :: post ∧
      Cut.ac l ∈ tickCuts ((rho.runDuties v nd pre).1.st.1 hn) := by
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hl
  obtain ⟨p, d, r, hp, hr, _⟩ := dutiesCuts_origin S P rho hn v nd ds hq
  have hc := List.mem_of_getElem? hr
  have hcal : false ∈ calendarCalls (dutyCuts S P rho hn v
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
    rw [calendarCalls_dutyCuts_poll S P rho hn _ _ _ hsel] at hcal
    split at hcal <;> simp at hcal
  | pollPropose n =>
    refine ⟨ds.take p, ds.drop (p + 1), n, hds, ?_⟩
    rw (config := { transparency := .default }) [dutyCuts_eq] at hc
    split at hc
    · rcases List.mem_append.mp hc with hc | hc
      · rwa [actCuts_pollPropose] at hc
      · exact (releaseCuts_nonproposal_no_ac S P rho hn _ _ _
          (by intro s hs h; cases h) l hc).elim
    · cases hc

/-- Tick emissions are drained by their actual engine event, including
emissions after preceding duties. The prefix retains the installed signer. -/
private theorem engineTick_emission_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : Cut.ac l ∈ engineTickCuts S P rho hn v t (rho.stateBefore i v))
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
    · obtain ⟨pre, post, n, hd, hl⟩ := dutiesCuts_tick_origin S P rho hn v _ _
        (engine_poll_selected S P rho hv v) hc ht
      apply tick_duty_emission_released S P rho hn hv he n pre post hd hl hem hm hmem
      have hio := rho.runDuties_invariant
        (fun st => (st.1 hn).envelope.voteIO = rho.voteIO v) v pre
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
        (fun st d _ h => (act_voteIO S P hn st d).trans h)
        (fun st o hs _ h => (recordOwn_voteIO (st.1 hn) o hs).trans h)
        (show (stateAt S P rho hn v i).envelope.voteIO = rho.voteIO v from
          stateAt_voteIO S P rho hn v i)
      dsimp only
      rw [hio]
      exact hz
    · exact (releaseCuts_gossip_no_ac S P rho hn _ _ _ _ l hc).elim
  · cases hc

/-- Recursive receipt service covers forwarded votes as well as direct votes.
The actual receipt clock preserves the source lower bound and strict deadline. -/
theorem received_message_cut_before_reader (hv : rho.ExecutionValid)
    {v : V} {i j : Nat} {o : Wire (Fintype.card V) S.vote} {t τ : Time}
    (he : rho.events[i]? = some (.deliver v o t)) {m : AC.Vote (Fintype.card V)}
    (hm : ∃ l, .ac l ∈ visitCuts (stateAt S P rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S P rho hn v i) o ∧ l.call = .message m)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (nativeACTrace S P rho hn).CallAt (rho.ownKey v) j l)
    (htime : t < (nativeACTrace S P rho hn).time j)
    (hsource : τ ≤ t) (hbudget : t < τ + (S.params (pubOf E) hn).Δ) :
    ∃ k ≤ j, τ ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt (rho.ownKey v) k m ∧
      (nativeACTrace S P rho hn).time k <
        (nativeACTrace S P rho hn).deadline (rho.ownKey v) k τ := by
  have hr := (nativeACTrace_callAt S P rho hn _ _ _).mp hreader
  obtain ⟨r, q, e, her, hj, hjt, _, _⟩ := nativeTrace_time_event S P rho hn hv hr.2
  have hir : i < r := event_before_of_time_lt S P rho hv he her (by
    simpa only [nativeACTrace_time_eq, hjt, Model.Event.time] using htime)
  obtain ⟨k, _, hk, hp, ht⟩ := received_message_cut_processAt S P rho hn he hm
  rw [receipt_clock_eq S P rho hn hv he] at ht
  refine ⟨k, (hk.trans_le (nativeCutMap_mono S P rho hn hir)).le.trans
    (hj ▸ Nat.le_add_right _ _), ht.symm ▸ hsource, hp, ?_⟩
  apply (ht.symm ▸ hbudget).trans_le
  unfold ACTrace.deadline
  cases (nativeACTrace S P rho hn).lastWake (rho.ownKey v) k with
  | bot => exact le_rfl
  | coe w => exact add_le_add (le_max_left τ w) le_rfl

/-- A non-restart native admission has an actual message or emission source.
An accepted block cannot create an unrelated AC vote. -/
theorem nativeACTrace_sendOrAdmit_source {x : Fin (Fintype.card V)} {i : Nat}
    {m : AC.Vote (Fintype.card V)}
    (hs : (nativeACTrace S P rho hn).SendOrAdmit x i m) :
    ∃ l, (nativeACTrace S P rho hn).CallAt x i l ∧
      (l.call = .message m ∨ ∃ e ∈ l.emits, e.msg = m) := by
  obtain ⟨l, hc, hm⟩ := hs
  refine ⟨l, hc, ?_⟩
  rcases hm with he | ⟨hne, hold, hnew⟩
  · exact Or.inr he
  · have step := nativeACTrace_exec S P rho hn hc.2
    rw [hc.1] at step
    change m ∉ ((nativeACTrace S P rho hn).state x i).pool m.slot at hold
    change m ∈ ((nativeACTrace S P rho hn).post i).pool m.slot at hnew
    have source := Compose.step_pool_insertion_source
      (sp := S.params (pubOf E) hn) (FGP := List (FG.Att (Fintype.card V))) x
      ((nativeACTrace S P rho hn).state x i) l.frame
      ((nativeACTrace S P rho hn).time i) l.call hne m hold
      (show m ∈ ((goldilocksNode (S.params (pubOf E) hn)).step x
        ((nativeACTrace S P rho hn).state x i) l.frame
        ((nativeACTrace S P rho hn).time i) l.call).1.pool m.slot from by
          rw [step]
          exact hnew)
    rw [step] at source
    exact source

/-- A source already processes its own send or fresh admission at the source
cut. No network delivery or later release is needed for this recipient. -/
theorem nativeACTrace_sendOrAdmit_self {x : Fin (Fintype.card V)} {i j : Nat}
    {m : AC.Vote (Fintype.card V)}
    (hs : (nativeACTrace S P rho hn).SendOrAdmit x i m) (hij : i ≤ j) :
    ∃ k ≤ j, (nativeACTrace S P rho hn).time i ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt x k m ∧
      (nativeACTrace S P rho hn).time k <
        (nativeACTrace S P rho hn).deadline x k ((nativeACTrace S P rho hn).time i) := by
  refine ⟨i, hij, le_rfl, nativeACTrace_sendOrAdmit_source S P rho hn hs, ?_⟩
  have hb : (nativeACTrace S P rho hn).time i <
      (nativeACTrace S P rho hn).time i + (S.params (pubOf E) hn).Δ :=
    lt_add_of_pos_right _ (S.params (pubOf E) hn).toParams.hΔ
  apply hb.trans_le
  unfold ACTrace.deadline
  cases (nativeACTrace S P rho hn).lastWake x i with
  | bot => exact le_rfl
  | coe w => exact add_le_add (le_max_left _ _) le_rfl

/-- The native reader processes a forwarded vote at the actual receipt time,
under its own verifier; the forwarding node's signature does not replace it. -/
theorem received_voteForward_before_reader (hv : rho.ExecutionValid)
    {v : V} {i j : Nat} {x : Fin (Fintype.card V)} {u t τ : Time}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (he : rho.events[i]? = some (.deliver v
      (.mk (.signed x .poll) (.data (.voteForward u (encodeVote m))) [voteObj m z]) t))
    (hc : (stateAt S P rho hn v i).envelope.voteIO.check m.val
      (S.vote.voteRole m.slot) (encodeVote m) z = true)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (nativeACTrace S P rho hn).CallAt (rho.ownKey v) j l)
    (htime : t < (nativeACTrace S P rho hn).time j)
    (hsource : τ ≤ t) (hbudget : t < τ + (S.params (pubOf E) hn).Δ) :
    ∃ k ≤ j, τ ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt (rho.ownKey v) k m ∧
      (nativeACTrace S P rho hn).time k <
        (nativeACTrace S P rho hn).deadline (rho.ownKey v) k τ := by
  exact received_message_cut_before_reader S P rho hn hv he
    (visitCuts_voteForward_message (sp := S.params (pubOf E) hn)
      (R := policyRegistry (P (Fintype.card V)))
      (stateAt S P rho hn v i).envelope.voteIO _ (stateAt S P rho hn v i)
      x u m z hc) hreader htime hsource hbudget

/-- A first-release vote carrier cannot be received before its source stamp
while its wrapper signer is honest at that stamp. This uses actual publication
causality, not a premise that all receipts have valid clocks. -/
private theorem received_voteForward_stamp_le (hv : rho.ExecutionValid)
    {source i : Nat} {x : Fin (Fintype.card V)} {v : V} {τ u : Time}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (hx : rho.key x ∉ rho.faultyAt τ) (hs : rho.SendsAt (rho.key x) source τ)
    (hfirst : ∀ j < source,
      Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m))) [voteObj m z] ∉
        rho.releasesAt j)
    (he : rho.events[i]? = some (.deliver v
      (.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m))) [voteObj m z]) u)) :
    τ ≤ u := by
  by_contra hlt
  have hxu : rho.key x ∉ rho.faultyAt u :=
    fun h => hx (rho.faultyAt_mono (le_of_lt (lt_of_not_ge hlt)) h)
  obtain ⟨j, s, hji, hsend, hrel⟩ := hv.unforgeable i v _ u he _ (.refl _)
    (rho.key x) rfl hxu
  have hsj : source ≤ j := by
    by_contra h
    exact hfirst j (Nat.lt_of_not_ge h) hrel
  have hsi : source < i := hsj.trans_lt hji
  have hbefore : i < source := by
    rcases hs with hs | ⟨o, hs⟩ <;>
      exact event_before_of_time_lt S P rho hv he hs (lt_of_not_ge hlt)
  omega

/-- Holding a first-release vote carrier either identifies the source itself
or supplies a genuine native processing call between its stamp and holding
time, including after a receiver wakes and the network re-services the vote. -/
private theorem held_voteForward_source_or_process (hv : rho.ExecutionValid)
    {source : Nat} {x y : Fin (Fintype.card V)} {τ d : Time}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (hcheck : rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true)
    (hx : rho.key x ∉ rho.faultyAt τ) (hs : rho.SendsAt (rho.key x) source τ)
    (hfirst : ∀ j < source,
      Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m))) [voteObj m z] ∉
        rho.releasesAt j)
    (hh : rho.log.Held rho.point (rho.key y)
      (.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m))) [voteObj m z]) d) :
    y = x ∨ ∃ k, (nativeACTrace S P rho hn).ProcessAt y k m ∧
      τ ≤ (nativeACTrace S P rho hn).time k ∧ (nativeACTrace S P rho hn).time k ≤ d := by
  obtain ⟨u, hud, hsend | hrecv, _⟩ := hh
  · obtain ⟨i, hi, hrel⟩ := hsend
    have hxy : x = rho.ownKey (rho.key y) := by
      rcases hi with he | ⟨o, he⟩
      · simp only [Model.Run.releasesAt, he] at hrel
        rcases rho.tick_auth _ _ _ hrel with h | ⟨r, h, _⟩
        · cases h
        · exact (Model.Auth.signed.inj h).1
      · simp only [Model.Run.releasesAt, he] at hrel
        rcases rho.deliver_auth _ _ _ _ hrel with h | ⟨r, h, _⟩
        · cases h
        · exact (Model.Auth.signed.inj h).1
    exact Or.inl (hxy.trans (rho.key.symm_apply_apply y)).symm
  · obtain ⟨i, hi⟩ := hrecv
    have hlo := received_voteForward_stamp_le S P rho hv hx hs hfirst hi
    have hc : (stateAt S P rho hn (rho.key y) i).envelope.voteIO.check m.val
        (S.vote.voteRole m.slot) (encodeVote m) z = true := by
      rw [stateAt_voteIO]
      exact hcheck
    obtain ⟨k, _, _, hp, ht⟩ := received_voteForward_processAt S P rho hn hi hc
    rw [receipt_clock_eq S P rho hn hv hi] at ht
    refine Or.inr ⟨k, ?_, ht.symm ▸ hlo, ht.symm ▸ hud⟩
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hp

/-- Native message authentication transfers to every recipient's installed
verifier. The shared run verifier checks the canonical encoded vote, including
when its signer is faulty; no signer-honesty premise is needed. -/
private theorem nativeACTrace_message_verifies
    {x : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {m : AC.Vote (Fintype.card V)}
    (hc : (nativeACTrace S P rho hn).CallAt x k l) (hm : l.call = .message m) :
    ∃ z, ∀ v i, (stateAt S P rho hn v i).envelope.voteIO.check m.val
      (S.vote.voteRole m.slot) (encodeVote m) z = true := by
  obtain ⟨_, _, v, _, _, _, _, _, _, _, data, z, hd, hcheck, _⟩ :=
    Dynasty.nativeACTrace_message_verified S P rho hn x k l m hc hm
  rw [← Goldilocks.Simulation.encodeVote_of_decodeVote hd, stateAt_voteIO] at hcheck
  refine ⟨z, fun w i => ?_⟩
  rw [stateAt_voteIO]
  exact hcheck

/-- Native AC acceptance publishes the same block at the same engine event,
directly or through its actual forwarding wrapper. -/
theorem nativeACTrace_acceptance_released (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeACTrace S P rho hn).AcceptAt y k B) :
    ∃ i t, rho.SendsAt (rho.key y) i t ∧
      (nativeACTrace S P rho hn).time k = t ∧
      (blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i ∨
        ∃ p : Option (Wire (Fintype.card V) S.vote),
          forwardObj (S.params (pubOf E) hn) y t p B ∈ rho.releasesAt i) := by
  obtain ⟨l, hc, hl⟩ := hc
  have hcn := (nativeACTrace_callAt S P rho hn y k l).mp hc
  obtain ⟨a, hk, ha⟩ := nativeTrace_block_prev S P rho hn hcn hl
  obtain ⟨i, j, e, he, hg, hka, _⟩ := nativeTrace_origin S P rho hn ha.2
  obtain ⟨_, htime, _⟩ := accepted_nativeACTrace_at S P rho hn he hg
  have heq : (nativeTrace S P rho hn).time a =
      (nativeACTrace S P rho hn).time k := by
    rw [hk, hka, Nat.add_assoc]
    exact (nativeTrace_at S P rho hn he hg).2.1.trans htime.symm
  simpa only [heq] using nativeTrace_acceptance_released S P rho hn hv ha

/-- Every actual native emission selects its own signer in the effective
vote role, so the engine issuer supplies its canonical vote token. -/
theorem nativeACTrace_emission_token (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : (nativeACTrace S P rho hn).CallAt x k l) (he : e ∈ l.emits) :
    e.msg.val = x ∧ x ∈ rho.sel (S.vote.voteRole e.msg.slot) ∧
      ∃ z, ownToken (sp := S.params (pubOf E) hn) (binding := S.vote)
        (rho.voteIO (rho.key x)) e.msg = some z := by
  have hstep := nativeACTrace_exec S P rho hn hc.2
  rw [hc.1] at hstep
  have hval : e.msg.val = x := Goldilocks.Simulation.emits_val x
    ((nativeACTrace S P rho hn).state x k) l.frame
    ((nativeACTrace S P rho hn).time k) l.call e (by rw [hstep]; exact he)
  have hmem := Dynasty.nativeACTrace_vote_member S P rho hn hv hc he
  have hsel : x ∈ rho.sel (S.vote.voteRole e.msg.slot) := by
    rwa [((Dynasty.voteK S P rho).bindsSel_iff rho S.vote.voteRole).mp
      (Dynasty.voteK_bindsSel S P rho) e.msg.slot x] at hmem
  refine ⟨hval, hsel, rho.issue (x, S.vote.voteRole e.msg.slot, encodeVote e.msg), ?_⟩
  have ht := rho.voteIO_own_isSome (v := rho.key x) (r := S.vote.voteRole e.msg.slot)
    (by simpa only [Model.Run.ownKey, Equiv.symm_apply_apply] using hsel)
    (encodeVote e.msg)
  change (rho.voteIO (rho.key x)).own (S.vote.voteRole e.msg.slot) (encodeVote e.msg) =
    some (rho.issue (x, S.vote.voteRole e.msg.slot, encodeVote e.msg))
  simpa only [Model.Run.ownKey, Equiv.symm_apply_apply] using ht

/-- A native tick emission has an actual same-event publication, not just
an installed signing token. -/
private theorem nativeACTrace_tick_emission_released (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : (nativeACTrace S P rho hn).CallAt x k l)
    (htick : l.call = .tick) (hem : em ∈ l.emits) :
    ∃ i t z, rho.events[i]? = some (.tick (rho.key x) t) ∧
      (nativeACTrace S P rho hn).time k = t ∧
      ownToken (sp := S.params (pubOf E) hn) (binding := S.vote)
        (rho.voteIO (rho.key x)) em.msg = some z ∧
      voteObj em.msg z ∈ rho.releasesAt i := by
  obtain ⟨hm, hmem, z, hz⟩ := nativeACTrace_emission_token S P rho hn hv hc hem
  have hcn := (nativeACTrace_callAt S P rho hn x k l).mp hc
  obtain ⟨i, j, e, he, hg, _, hnode⟩ := nativeTrace_origin S P rho hn hcn.2
  have hcal : false ∈ calendarCalls ((timedCutsAt S P rho hn e.node i).map Prod.snd) :=
    (calendarCalls_mem _ false).mpr
      ⟨l, List.mem_map.mpr ⟨_, List.mem_of_getElem? hg, rfl⟩,
        by simp only [htick, Bool.false_eq_true, ↓reduceIte]⟩
  rw [calendarCalls_timedCutsAt S P rho hn hv he] at hcal
  have hkey : e.node = rho.key x := by
    rw [← hcn.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  cases e with
  | deliver v o t => simp at hcal
  | restart v t => simp at hcal
  | tick v t =>
    have hvx : v = rho.key x := hkey
    subst v
    have htime := timedCutsAt_clock S P rho hn hv he rfl (List.mem_of_getElem? hg)
    refine ⟨i, t, z, he, ?_, hz, ?_⟩
    · rw [nativeACTrace_time_eq]
      exact htime
    · have hlabel := List.mem_of_getElem? hg
      dsimp only [Model.Event.node] at hlabel
      rw [timedCutsAt_tick S P rho hn _ _ _ he] at hlabel
      obtain ⟨c, hcm, hce⟩ := List.mem_map.mp hlabel
      have hce' := (Prod.mk.inj hce).2
      rw [hce'] at hcm
      exact engineTick_emission_released S P rho hn hv he hcm htick hem
        (by simpa only [Model.Run.ownKey, Equiv.symm_apply_apply] using hm)
        (by simpa only [Model.Run.ownKey, Equiv.symm_apply_apply] using hmem) hz

/-- Own native emissions carry evidence accepted by every recipient's actual
verifier. The credential binding, not signer honesty, supplies this transfer. -/
private theorem nativeACTrace_emission_verifies (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : (nativeACTrace S P rho hn).CallAt x k l) (he : e ∈ l.emits) :
    ∃ z, ownToken (sp := S.params (pubOf E) hn) (binding := S.vote)
      (rho.voteIO (rho.key x)) e.msg = some z ∧
      ∀ v i, (stateAt S P rho hn v i).envelope.voteIO.check e.msg.val
        (S.vote.voteRole e.msg.slot) (encodeVote e.msg) z = true := by
  obtain ⟨hval, _, z, hz⟩ := nativeACTrace_emission_token S P rho hn hv hc he
  refine ⟨z, hz, fun v i => ?_⟩
  rw [stateAt_voteIO, hval]
  have hclaim : (protoOf (compiled (AsChainShape.goldilocks S P)) E).claim
      (encodeVote e.msg) = some (rho.ownKey (rho.key x), S.vote.voteRole e.msg.slot) := by
    change voteClaim (binding := S.vote) (Fintype.card V) (encodeVote e.msg) = _
    simp only [voteClaim, Goldilocks.Simulation.decodeVote_encodeVote, Option.map_some]
    rw [hval]
    exact congrArg (fun y => some (y, S.vote.voteRole e.msg.slot))
      (rho.key.symm_apply_apply x).symm
  simpa only [Model.Run.ownKey, Equiv.symm_apply_apply] using
    rho.voteIO_own_check hv.credentials.1 hz hclaim v

/-- Every native send or fresh admission has canonical evidence accepted at
every recipient. Received votes use their checked evidence; own emissions use
the installed issuer and the execution's credential binding. -/
private theorem nativeACTrace_sendOrAdmit_verifies (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {k : Nat} {m : AC.Vote (Fintype.card V)}
    (hs : (nativeACTrace S P rho hn).SendOrAdmit x k m) :
    ∃ z, ∀ v i, (stateAt S P rho hn v i).envelope.voteIO.check m.val
      (S.vote.voteRole m.slot) (encodeVote m) z = true := by
  obtain ⟨l, hc, hm | ⟨e, he, rfl⟩⟩ := nativeACTrace_sendOrAdmit_source S P rho hn hs
  · exact nativeACTrace_message_verifies S P rho hn hc hm
  · obtain ⟨z, _, hz⟩ := nativeACTrace_emission_verifies S P rho hn hv hc he
    exact ⟨z, hz⟩

/-- Move native service back to its processing cut when a later restart has
enlarged the reader's deadline. This uses only native cut-time monotonicity
and growing honesty, not a stock local-run replay. -/
private theorem native_service_at_processing_cut (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))} (hH : Antitone H)
    {y : Fin (Fintype.card V)} {τ : Time} {inScope processed : Nat → Prop}
    (earlier : ∀ {k j}, k ≤ j → y ∈ H ((nativeACTrace S P rho hn).time j) →
      inScope j → inScope k)
    (step : ∀ j, y ∈ H ((nativeACTrace S P rho hn).time j) →
      (∃ l, (nativeACTrace S P rho hn).CallAt y j l) → inScope j →
      (nativeACTrace S P rho hn).deadline y j τ ≤ (nativeACTrace S P rho hn).time j →
      ∃ k ≤ j, (∃ l, (nativeACTrace S P rho hn).CallAt y k l) ∧ processed k ∧
        (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y j τ)
    {j : Nat} (hy : y ∈ H ((nativeACTrace S P rho hn).time j))
    (hj : ∃ l, (nativeACTrace S P rho hn).CallAt y j l) (hs : inScope j)
    (hd : (nativeACTrace S P rho hn).deadline y j τ ≤ (nativeACTrace S P rho hn).time j) :
    ∃ k ≤ j, processed k ∧
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y k τ := by
  have hmono : Monotone (nativeACTrace S P rho hn).time :=
    fun _ _ h => by
      simp only [nativeACTrace_time_eq]
      exact nativeTrace_time_mono S P rho hn hv h
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨k, hkj, hc, hp, ht⟩ := step j hy hj hs hd
    by_cases hk : (nativeACTrace S P rho hn).time k <
        (nativeACTrace S P rho hn).deadline y k τ
    · exact ⟨k, hkj, hp, hk⟩
    · have hkj' : k < j := lt_of_le_of_ne hkj (by rintro rfl; exact hk ht)
      obtain ⟨l, hl, hl', hlt⟩ := ih k hkj' (hH (hmono hkj) hy) hc
        (earlier hkj hy hs) (le_of_not_gt hk)
      exact ⟨l, hl.trans hkj, hl', hlt⟩

/-- A native reader is continuously awake from its effective source/restart
start. The interval follows from actual restart cuts, not an outage field. -/
private theorem projected_deadline_awake_interval (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j : Nat} {τ Δ : Time}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j))
    (hj : (projectedTrace S P rho hn).IsCall y j) (hτ : 0 ≤ τ) :
    ∃ a, τ ≤ a ∧ (projectedTrace S P rho hn).deadline y j τ Δ = a + Δ ∧
      rho.point.AwakeOnClosed (rho.key y) a ((projectedTrace S P rho hn).time j) := by
  obtain ⟨a, ha, hd, hw⟩ := (projectedTrace S P rho hn).deadline_awake_of_call
    (projectedTrace_time_mono S P rho hn hv) hj
    (projectedTrace_awake_of_call S P rho hn hv hj)
    (fun u hu huj hs hw => projectedTrace_restart_at_wake S P rho hn hv hy hu huj hs hw)
    (fun k hk _ => projectedTrace_sleep_of_restart S P rho hn hv hk) hτ Δ
  refine ⟨a, ha, hd, fun u hau huj => ?_⟩
  exact ((nativeTrace_awake_iff S P rho hn y u).mp
    ((projectedTrace_awake S P rho hn y u).mp (hw u hau huj))).1

/-- Raw network re-service uses the reader's actual wake start. The sender
need only have been honest at publication, not at the later deadline. -/
private theorem publication_held_before_reader (hv : rho.ExecutionValid)
    {g τ : Time} (hnet : rho.log.PSync rho.point g)
    {v : V} {y : Fin (Fintype.card V)} {j : Nat}
    {o : Wire (Fintype.card V) S.vote}
    (hrel : rho.releases v o τ) (hs : rho.point.HonestAt v τ)
    (hrow : ¬ rho.log.fgAtt o) (hg : g ≤ τ) (hτ : 0 ≤ τ)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time j))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S P rho hn).CallAt y j l)
    (hd : (nativeACTrace S P rho hn).deadline y j τ ≤
      (nativeACTrace S P rho hn).time j) :
    rho.log.Held rho.point (rho.key y) o
      ((nativeACTrace S P rho hn).deadline y j τ - 1) := by
  have hcall := (Dynasty.projectedTrace_projAC_callAt S P rho hn y j l).mpr hc
  have htime : (projectedTrace S P rho hn).time j =
      (nativeACTrace S P rho hn).time j := by
    rw [projectedTrace_time, nativeACTrace_time_eq]
  have hdeadline : (projectedTrace S P rho hn).deadline y j τ E.ΔAC =
      (nativeACTrace S P rho hn).deadline y j τ := by
    rw [← Dynasty.projectedTrace_projAC S P rho hn, Compose.projAC_deadline]
  obtain ⟨a, hτa, ha, haw⟩ := projected_deadline_awake_interval S P rho hn hv
    (htime ▸ hy) ⟨.ac l, Compose.projAC_callAt.mp hcall⟩ hτ (Δ := E.ΔAC)
  rw [hdeadline] at ha
  have hga : max a g = a := max_eq_left (hg.trans hτa)
  have he : max a g + E.ΔAC - 1 =
      (nativeACTrace S P rho hn).deadline y j τ - 1 := by rw [hga, ha]
  have hbound : (nativeACTrace S P rho hn).deadline y j τ - 1 ≤
      (nativeACTrace S P rho hn).time j := (sub_le_self _ zero_le_one).trans hd
  have hhw : rho.point.HonestAt (rho.key y)
      ((nativeACTrace S P rho hn).deadline y j τ - 1) :=
    fun hf => hy (rho.faultyAt_mono hbound hf)
  have hhor : (nativeACTrace S P rho hn).time j ≤ rho.horizon := by
    rw [nativeACTrace_time_eq]
    exact ((nativeTrace_awake_iff S P rho hn y _).mp
      (nativeTrace_awake_of_call S P rho hn hv
        ((nativeACTrace_callAt S P rho hn y j l).mp hc))).2.2
  have h := hnet.msgs v o τ hrel hs hrow (rho.key y) a hτa
    (he.symm ▸ hbound.trans hhor) (he.symm ▸ hbound.trans hhor)
    (he.symm ▸ hhw) (he.symm ▸ fun u hau hub => haw u hau (htime ▸ hub.trans hbound))
  change rho.log.Held rho.point (rho.key y) o (max a g + E.ΔAC - 1) at h
  rwa [he] at h

/-- A first-release vote carrier reaches the native reader before its
restart-aware deadline. Self-publication uses the source processing call;
network receipt uses the actual recursive message call. -/
private theorem voteForward_service_before_reader (hv : rho.ExecutionValid)
    {g τ : Time} (hnet : rho.log.PSync rho.point g)
    {source i : Nat} {x y : Fin (Fintype.card V)} {j : Nat}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (hx : rho.key x ∉ rho.faultyAt τ) (hs : rho.SendsAt (rho.key x) source τ)
    (hrel : Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
      [voteObj m z] ∈ rho.releasesAt source)
    (hfirst : ∀ q < source,
      Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
        [voteObj m z] ∉ rho.releasesAt q)
    (hcheck : rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true)
    (hsource : (nativeACTrace S P rho hn).ProcessAt x i m)
    (ht : (nativeACTrace S P rho hn).time i = τ) (hg : g ≤ τ) (hτ : 0 ≤ τ)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time j))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S P rho hn).CallAt y j l)
    (hd : (nativeACTrace S P rho hn).deadline y j τ ≤
      (nativeACTrace S P rho hn).time j) :
    ∃ k ≤ j, (∃ l', (nativeACTrace S P rho hn).CallAt y k l') ∧
      (nativeACTrace S P rho hn).ProcessAt y k m ∧
      τ ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y j τ := by
  have hrow : ¬ rho.log.fgAtt
      (Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
        [voteObj m z]) := by
    change ¬ isFGAtt (binding := S.vote) (Model.Obj.mk (.signed x .poll)
      (.data (.voteForward τ (encodeVote m))) [voteObj m z])
    simp only [isFGAtt, IsAttObj, not_false_eq_true]
  have hh := publication_held_before_reader S P rho hn hv hnet
    (show rho.releases (rho.key x) _ τ from ⟨source, hs, hrel⟩)
    hx hrow hg hτ hy hc hd
  have hmono : Monotone (nativeACTrace S P rho hn).time := by
    intro a b hab
    simp only [nativeACTrace_time_eq]
    exact nativeTrace_time_mono S P rho hn hv hab
  have finish : ∀ k, (nativeACTrace S P rho hn).ProcessAt y k m →
      τ ≤ (nativeACTrace S P rho hn).time k →
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y j τ →
      ∃ k ≤ j, (∃ l', (nativeACTrace S P rho hn).CallAt y k l') ∧
        (nativeACTrace S P rho hn).ProcessAt y k m ∧
        τ ≤ (nativeACTrace S P rho hn).time k ∧
        (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y j τ := by
    intro k hp hlo hhi
    have hkj : k ≤ j := by
      by_contra h
      exact (not_lt_of_ge ((hd.trans (hmono (Nat.le_of_lt (Nat.lt_of_not_ge h)))))) hhi
    exact ⟨k, hkj, ⟨hp.choose, hp.choose_spec.1⟩, hp, hlo, hhi⟩
  rcases held_voteForward_source_or_process S P rho hn hv hcheck hx hs hfirst hh with
      hself | ⟨k, hp, hlo, hhi⟩
  · subst y
    apply finish i hsource ht.symm.le
    have hpos : τ < τ + (S.params (pubOf E) hn).Δ :=
      lt_add_of_pos_right _ (S.params (pubOf E) hn).toParams.hΔ
    rw [ht]
    apply hpos.trans_le
    unfold ACTrace.deadline
    cases (nativeACTrace S P rho hn).lastWake x j with
    | bot => exact le_rfl
    | coe w => exact add_le_add (le_max_left _ _) le_rfl
  · exact finish k hp hlo (hhi.trans_lt (sub_one_lt _))

/-- Re-service of a first-release carrier meets the processing cut's own
deadline, even if a later reader restart enlarges its deadline. -/
private theorem voteForward_service_at_processing_cut (hv : rho.ExecutionValid)
    {g τ : Time} (hnet : rho.log.PSync rho.point g)
    {source i : Nat} {x y : Fin (Fintype.card V)} {j : Nat}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (hx : rho.key x ∉ rho.faultyAt τ) (hs : rho.SendsAt (rho.key x) source τ)
    (hrel : Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
      [voteObj m z] ∈ rho.releasesAt source)
    (hfirst : ∀ q < source,
      Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
        [voteObj m z] ∉ rho.releasesAt q)
    (hcheck : rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true)
    (hsource : (nativeACTrace S P rho hn).ProcessAt x i m)
    (ht : (nativeACTrace S P rho hn).time i = τ) (hg : g ≤ τ) (hτ : 0 ≤ τ)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time j))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S P rho hn).CallAt y j l)
    (hd : (nativeACTrace S P rho hn).deadline y j τ ≤
      (nativeACTrace S P rho hn).time j) :
    ∃ k ≤ j, τ ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt y k m ∧
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y k τ := by
  have hH : Antitone (fun t => {v : Fin (Fintype.card V) | rho.key v ∉ rho.faultyAt t}) :=
    fun _ _ hab _ hh hf => hh (rho.faultyAt_mono hab hf)
  obtain ⟨k, hkj, ⟨hlo, hp⟩, hhi⟩ := native_service_at_processing_cut S P rho hn hv hH
    (inScope := fun _ => True)
    (processed := fun k => τ ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt y k m)
    (fun _ _ _ => trivial)
    (fun r hr hcall _ hdeadline => by
      obtain ⟨l', hl'⟩ := hcall
      obtain ⟨k, hkr, hkc, hp, hlo, hhi⟩ :=
        voteForward_service_before_reader S P rho hn hv hnet hx hs hrel hfirst
          hcheck hsource ht hg hτ hr hl' hdeadline
      exact ⟨k, hkr, hkc, ⟨hlo, hp⟩, hhi⟩)
    hy ⟨l, hc⟩ trivial hd
  exact ⟨k, hkj, hlo, hp, hhi⟩

/-- An actual native acceptance publishes its own carrier and PSync services
that carrier at the reader's restart-aware deadline. The source universe is
post-event, so same-event block recording is included. -/
private theorem acceptance_service_before_reader (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {i j : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S P rho hn).time i))
    (hi : (nativeACTrace S P rho hn).AcceptAt x i B)
    (hg : g ≤ (nativeACTrace S P rho hn).time i)
    (hτ : 0 ≤ (nativeACTrace S P rho hn).time i)
    (hs : 0 < B.slot)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time j))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S P rho hn).CallAt y j l)
    (hd : (nativeACTrace S P rho hn).deadline y j
      ((nativeACTrace S P rho hn).time i) ≤ (nativeACTrace S P rho hn).time j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : ∀ a e, rho.events[a]? = some e → e.node = rho.key x →
      e.time = (nativeACTrace S P rho hn).time i →
      (stateAt S P rho hn (rho.key x) (a + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S P rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S P rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S P rho hn).AcceptAt y k B ∧
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y j
        ((nativeACTrace S P rho hn).time i) := by
  obtain ⟨a, e, he, hnode, ht, p, hrel, hcarrier, hdecode⟩ :=
    nativeACTrace_acceptance_carrier S P rho hn hv hi
  have hrow : ¬ rho.log.fgAtt
      (forwardObj (S.params (pubOf E) hn) x e.time p B) := by
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) x e.time p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  have hh := publication_held_before_reader S P rho hn hv hnet hrel (ht.symm ▸ hx)
    hrow (ht.symm ▸ hg) (ht.symm ▸ hτ) hy hc (ht.symm ▸ hd)
  have hsourceTime : e.time < (nativeACTrace S P rho hn).deadline y j e.time := by
    apply (lt_add_of_pos_right e.time (S.params (pubOf E) hn).toParams.hΔ).trans_le
    unfold ACTrace.deadline
    cases (nativeACTrace S P rho hn).lastWake y j with
    | bot => exact le_rfl
    | coe w => exact add_le_add (le_max_left _ _) le_rfl
  have hown : rho.ownKey (rho.key x) = x := rho.key.symm_apply_apply x
  conv_rhs at hdecode => rw [← hown]
  have hresult := post_carrier_service_before_call S P rho hn hv (rho.key x) a
    he hsourceTime hcarrier hdecode hs hh (sub_lt_self _ zero_lt_one) hc
    (ht.symm ▸ hd) (fun r u hr => received_forward_stamp_le_of_stamp_at S P rho hn hv
      hr (.refl _) (by simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using
        (ht.symm ▸ hx)) hdecode) hU (hsrc a e he hnode ht) hreader hFB
  simpa only [ht] using hresult

/-- Honesty at the carrier's claimed stamp discharges receipt-clock validation.
No per-receipt clock assumption is added to the service interface. -/
theorem honest_carrier_service_reader_accepts_before (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {d t D : Time}
    {e ea : Model.Event V (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object}
    (he : rho.events[r]? = some e) (hea : rho.events[a]? = some ea)
    (hsourceTime : ea.time < D)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S P rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : Goldilocks.Simulation.decodeForward (S.params (pubOf E) hn)
      (Model.digests rho.hash o) o = some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot) (hhonest : v ∉ rho.faultyAt t)
    (hh : rho.log.Held rho.point (rho.key y) o d)
    (hdD : d < D) (hDe : D ≤ e.time)
    (har : a ≤ r) (hrj : nativeCutMap S P rho hn r ≤ j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S P rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S P rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S P rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S P rho hn).AcceptAt y k B ∧
      (nativeACTrace S P rho hn).time k < D := by
  refine carrier_service_reader_accepts_before S P rho hn hv v a he hea hsourceTime
    ho hd hs hh hdD hDe ?_ har hrj hU hsrc hreader hFB
  intro i u hi
  exact received_forward_stamp_le_of_stamp_at S P rho hn hv hi (.refl _)
    (by simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using hhonest) hd

end Consensus.Goldilocks.Dynasty.Simulation
end
