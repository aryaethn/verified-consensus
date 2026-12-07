module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACEmissionRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MessageService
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
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedMessageOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRestartOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.VoteQueueStamp
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.VoteProvenance
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.DeadlineWake
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.ProcessingCut

-- The cut-bounded message chain shares this file's private service helpers.
set_option linter.style.longFile 1600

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
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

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
      [voteObj m z] ∈ rho.releasesAt i ∧
      rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true := by
  obtain ⟨w, hw⟩ := stateAt_process_pool_insertion_queued S P rho hn hv v i o
    (Model.digests rho.hash o) m hold hnew
  obtain ⟨z', hz', hcheck⟩ := delivery_voteForward_checked S P rho hn hv v i o _ hw
  obtain ⟨z, hz, hh | hh⟩ := delivery_voteForward_canonical_held S P rho hn hv v i o _ hw
  · change w = voteObj m z at hz
    have hzz : z' = z := by
      have h := hz'.symm.trans hz
      exact (Body.vote.inj (Model.Msg.data.inj (Model.Obj.mk.inj h).2.1)).2
    subst z'
    rw [hz] at hw
    exact ⟨z, delivery_voteForward_released S P rho hn hv he m z hw (Or.inl hh), hcheck⟩
  · change w = voteObj m z at hz
    have hzz : z' = z := by
      have h := hz'.symm.trans hz
      exact (Body.vote.inj (Model.Msg.data.inj (Model.Obj.mk.inj h).2.1)).2
    subst z'
    rw [hz] at hw
    refine ⟨z, delivery_voteForward_released S P rho hn hv he m z hw (Or.inr ?_), hcheck⟩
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
      [voteObj m z] ∈ rho.releasesAt i ∧
      rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true := by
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
      [voteObj m z] ∈ rho.releasesAt i ∧
      rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true := by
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
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process
      (rho.stateBefore i v).st o (Model.digests rho.hash o),
      List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]⟩
    t.toNat (engine_poll_selected S P rho hv v) em.msg z hkey hmem hhead
  simp only [Model.Run.releasesAt, he]
  unfold Model.Run.deliver
  rw (config := { transparency := .default })
    [show (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties t =
      [.poll t.toNat] from Goldilocks.Simulation.deliverDuties_eq S t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1]
  apply List.mem_append_left
  rw (config := { transparency := .default })
    [rho.runDuties_cons, rho.runDuties_nil, List.append_nil]
  exact hrel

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

private theorem nativeACTrace_sendOrAdmit_cases
    {x : Fin (Fintype.card V)} {i : Nat} {m : AC.Vote (Fintype.card V)}
    (hs : (nativeACTrace S P rho hn).SendOrAdmit x i m) :
    (∃ l, (nativeACTrace S P rho hn).CallAt x i l ∧ ∃ e ∈ l.emits, e.msg = m) ∨
    (∃ l, (nativeACTrace S P rho hn).CallAt x i l ∧ l.call = .message m ∧
      m ∉ ((nativeACTrace S P rho hn).state x i).pool m.slot ∧
      m ∈ ((nativeACTrace S P rho hn).post i).pool m.slot) := by
  obtain ⟨l, hc, he | ⟨hne, hold, hnew⟩⟩ := hs
  · exact Or.inl ⟨l, hc, he⟩
  · have hs : (nativeACTrace S P rho hn).SendOrAdmit x i m :=
      ⟨l, hc, Or.inr ⟨hne, hold, hnew⟩⟩
    obtain ⟨l', hc', hm | he⟩ := nativeACTrace_sendOrAdmit_source S P rho hn hs
    · have heq : l' = l := Option.some.inj (hc'.2.symm.trans hc.2)
      subst l'
      exact Or.inr ⟨l, hc, hm, hold, hnew⟩
    · exact Or.inl ⟨l', hc', he⟩

private theorem native_pool_mono {y : Fin (Fintype.card V)} {a b : Nat}
    (hab : a ≤ b)
    (hnr : ∀ k, a ≤ k → k < b → ¬ (nativeACTrace S P rho hn).RestartAt y k)
    (s : Nat) :
    ((nativeACTrace S P rho hn).state y a).pool s ⊆
      ((nativeACTrace S P rho hn).state y b).pool s := by
  induction b, hab using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ b hab ih =>
    intro m hm
    have hp := ih (fun k hk hkb => hnr k hk (hkb.trans (Nat.lt_succ_self b))) hm
    by_cases hc : ∃ l, (nativeACTrace S P rho hn).CallAt y b l
    · obtain ⟨l, hc⟩ := hc
      rw [Trace.state_succ_of_call _ hc]
      have he := nativeACTrace_exec S P rho hn hc.2
      rw [hc.1] at he
      have hg := AC.step_pool_subset (sp := S.params (pubOf E) hn) y
        ((nativeACTrace S P rho hn).state y b) l.frame
        ((nativeACTrace S P rho hn).time b) l.call
        (fun hr => hnr b hab (Nat.lt_succ_self b) ⟨l, hc, hr⟩) s hp
      rw [he] at hg
      exact hg
    · rw [Trace.state_succ_of_not _ (fun l h => hc ⟨l, h⟩)]
      exact hp

private theorem native_pool_same_time (hv : rho.ExecutionValid)
    {v : V} {a b k l : Nat} {t : Time}
    (ha : rho.SendsAt v a t) (hb : rho.SendsAt v b t)
    (hak : nativeCutMap S P rho hn a ≤ k) (hkl : k ≤ l)
    (hlb : l ≤ nativeCutMap S P rho hn (b + 1)) (s : Nat) :
    ((nativeACTrace S P rho hn).state (rho.ownKey v) k).pool s ⊆
      ((nativeACTrace S P rho hn).state (rho.ownKey v) l).pool s := by
  apply native_pool_mono S P rho hn hkl
  intro q hkq hql hr
  obtain ⟨i, u, he, hq, _⟩ := nativeACTrace_restart_origin S P rho hn hr
  have hai : a ≤ i := by
    by_contra h
    have hbound := nativeCutMap_mono S P rho hn (show i + 1 ≤ a by omega)
    have hlen : nativeCutMap S P rho hn i < nativeCutMap S P rho hn (i + 1) := by
      rw [nativeCutMap_succ]
      have hpos := nativeEventAddresses_length S P rho hn he
      rw [hpos]
      dsimp only [Model.Event.node]
      rw [timedCutsAt_restart S P rho hn _ _ _ he, restartCuts_eq]
      simp [Node.restart, Node.acCall]
    omega
  have hib : i ≤ b := by
    by_contra h
    have hbound := nativeCutMap_mono S P rho hn (show b + 1 ≤ i by omega)
    omega
  have he' : rho.events[i]? = some (.restart v u) := by
    simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using he
  rcases hib.lt_or_eq with hib | rfl
  · exact Goldilocks.NodeAsChainShape.CanonicalTrace.noRestart_between_same_time_sends
      rho hv ha hb hai hib v u he'
  · rcases hb with hb | ⟨o, hb⟩ <;> rw [he'] at hb <;> cases hb

/-- Pool absence at a source cut rules out every earlier identical wrapper,
including earlier sends at the same clock time. -/
private theorem native_admission_first (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i k : Nat} {t : Time} {m : AC.Vote (Fintype.card V)}
    (hs : rho.SendsAt (rho.key y) i t)
    (hlo : nativeCutMap S P rho hn i ≤ k)
    (hhi : k < nativeCutMap S P rho hn (i + 1))
    (hf : m ∉ ((nativeACTrace S P rho hn).state y k).pool m.slot) :
    ∀ z, ∀ j < i, Model.Obj.mk (.signed y .poll)
      (.data (.voteForward t (encodeVote m))) [voteObj m z] ∉ rho.releasesAt j := by
  intro z j hji hj
  obtain ⟨u, hsend⟩ := rho.signed_release_sender hj rfl
  have hkey : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply y
  have ht := released_voteForward_stamp S P rho hn hv hsend m
    (by simpa only [hkey] using hj)
  subst u
  have hm := released_voteForward_pool S P rho hn hv hsend m
    (by simpa only [hkey] using hj)
  have hb : (stateAt S P rho hn (rho.key y) (j + 1)).node.ac =
      (nativeACTrace S P rho hn).state y (nativeCutMap S P rho hn (j + 1)) := by
    rw [nativeACTrace_state, nativeTrace_state_boundary]
  rw [hb] at hm
  have hp := native_pool_same_time S P rho hn hv hsend hs
    (nativeCutMap_mono S P rho hn (Nat.le_succ j))
    ((nativeCutMap_mono S P rho hn (Nat.succ_le_of_lt hji)).trans hlo) hhi.le m.slot
  rw [hkey] at hp
  exact hf (hp hm)

private theorem nativeACTrace_message_insertion_released (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {k : Nat} {m : AC.Vote (Fintype.card V)}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S P rho hn).CallAt x k l) (hm : l.call = .message m)
    (hold : m ∉ ((nativeACTrace S P rho hn).state x k).pool m.slot)
    (hnew : m ∈ ((nativeACTrace S P rho hn).post k).pool m.slot) :
    ∃ i t z, rho.SendsAt (rho.key x) i t ∧
      (nativeACTrace S P rho hn).time k = t ∧
      Model.Obj.mk (.signed x .poll) (.data (.voteForward t (encodeVote m)))
        [voteObj m z] ∈ rho.releasesAt i ∧
      rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true ∧
      ∀ j < i, Model.Obj.mk (.signed x .poll) (.data (.voteForward t (encodeVote m)))
        [voteObj m z] ∉ rho.releasesAt j := by
  have hcn := (nativeACTrace_callAt S P rho hn x k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hcn.2
  obtain ⟨o, t, hd, _⟩ :=
    Dynasty.timedCutsAt_message_verified S P rho hn i j e he _ l m hg hm
  have hkey : e.node = rho.key x := by
    rw [← hcn.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  rw [hkey] at hd
  subst e
  have hfirst := native_admission_first S P rho hn hv (Or.inr ⟨o, he⟩)
    (show nativeCutMap S P rho hn i ≤ k by omega)
    (show k < nativeCutMap S P rho hn (i + 1) by
      rw [nativeCutMap_succ, nativeEventAddresses_length S P rho hn he]
      have hlen := (List.getElem?_eq_some_iff.mp hg).1
      dsimp only [Model.Event.node] at hlen ⊢
      omega) hold
  have ht := timedCutsAt_clock S P rho hn hv he rfl (List.mem_of_getElem? hg)
  have hj : j < (visitCuts (stateAt S P rho hn (rho.key x) i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S P rho hn (rho.key x) i) o).length := by
    by_contra h
    have hlabel := hg
    dsimp only [Model.Event.node] at hlabel
    rw [timedCutsAt_deliver S P rho hn _ _ _ _ he, List.getElem?_map,
      List.getElem?_append_right (Nat.le_of_not_gt h)] at hlabel
    obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hlabel
    have hce := (Prod.mk.inj heq).2
    have hmem := List.mem_of_getElem? hc
    rw [hce] at hmem
    exact Dynasty.dutiesGossipCuts_not_message S P rho hn _ _ _ _ l m hmem hm
  have hnew' : m ∈ ((nativeACTrace S P rho hn).state x (k + 1)).pool m.slot := by
    rw [Trace.state_succ_of_call _ hc]
    exact hnew
  rw [hk] at hold hnew'
  have hown : rho.ownKey (rho.key x) = x := rho.key.symm_apply_apply x
  obtain ⟨z, hz, hcheck⟩ := native_receipt_insertion_released S P rho hn hv he hj m
    (by simpa only [hown] using hold)
    (by simpa only [hown, Nat.add_assoc] using hnew')
  rw [receipt_clock_eq S P rho hn hv he, hown] at hz
  exact ⟨i, t, z, Or.inr ⟨o, he⟩, by rwa [nativeACTrace_time_eq], hz, hcheck, hfirst z⟩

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

private theorem pollCuts_emits_nil
    {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding)
    {l : ACLabel (goldilocksNode sp)} (hl : Cut.ac l ∈ pollCuts release st) :
    l.emits = [] := by
  have admission (as : List (FG.Att sp.n)) :
      Cut.ac l ∉ admissionCuts as := by
    induction as with
    | nil => rw [admissionCuts_nil]; simp
    | cons a as ih =>
      rw [admissionCuts_cons]
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact ih
  have attest (self : Fin sp.n) (node : NodeState (goldilocksNode sp) R) b :
      Cut.ac l ∉ (Node.attest self node b).2 := by
    unfold Node.attest
    split <;> simp
  rw [pollCuts_eq] at hl
  rcases List.mem_append.mp hl with hl | hl
  · split at hl
    · exact (admission _ hl).elim
    · cases hl
  · dsimp only at hl
    split at hl
    · rcases List.mem_append.mp hl with hl | hl
      · rw [updateCuts_eq] at hl
        rcases List.mem_append.mp hl with hl | hl
        · cases List.mem_singleton.mp hl
          rfl
        · split at hl
          · cases hl
          · exact (attest _ _ _ hl).elim
      · rw [updateAdmissions_eq] at hl
        dsimp only at hl
        split at hl
        · cases hl
        · split at hl
          · cases hl
          · split at hl <;> simp_all
    · cases hl

private theorem delivery_emitting_cut_origin (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hl : Cut.ac l ∈ engineDeliveryCuts S P rho hn v t (rho.stateBefore i v) o)
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hem : em ∈ l.emits) :
    Cut.ac l ∈ visitCuts (stateAt S P rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S P rho hn v i) o := by
  rw (config := { transparency := .default }) [engineDeliveryCuts_eq] at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact hl
  · rw [dutiesGossipCuts_eq] at hl
    rcases List.mem_append.mp hl with hl | hl
    · rw (config := { transparency := .default })
        [show (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
            t =
        [.poll t.toNat] from Goldilocks.Simulation.deliverDuties_eq S t
          (hv.in_horizon _ (List.mem_of_getElem? he)).1,
        dutiesCuts_cons, dutiesCuts_nil, List.append_nil] at hl
      rw (config := { transparency := .default }) [dutyCuts_eq] at hl
      split at hl
      · rcases List.mem_append.mp hl with hl | hl
        · rw [actCuts_poll] at hl
          rw [pollCuts_emits_nil _ _ hl] at hem
          cases hem
        · exact (releaseCuts_nonproposal_no_ac S P rho hn _ _ _
            (by intro s hs h; cases h) l hl).elim
      · cases hl
    · exact (releaseCuts_gossip_no_ac S P rho hn _ _ _ _ l hl).elim

/-- Every emitting cut of an actual engine tick publishes its vote there,
including a block call from recording the tick's own proposal. -/
private theorem nativeACTrace_engine_tick_emission_released (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {k i : Nat} {t : Time}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : (nativeACTrace S P rho hn).CallAt x k l)
    (he : rho.events[i]? = some (.tick (rho.key x) t))
    (hi : (Nat.unpair ((nativeTrace S P rho hn).event k)).1 = i) (hem : em ∈ l.emits) :
    ∃ z, (nativeACTrace S P rho hn).time k = t ∧
      ownToken (sp := S.params (pubOf E) hn) (binding := S.vote)
        (rho.voteIO (rho.key x)) em.msg = some z ∧
      voteObj em.msg z ∈ rho.releasesAt i := by
  obtain ⟨hm, hmem, z, hz⟩ := nativeACTrace_emission_token S P rho hn hv hc hem
  have hcn := (nativeACTrace_callAt S P rho hn x k l).mp hc
  obtain ⟨a, j, e, ha, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hcn.2
  have haddr := nativeTrace_at S P rho hn ha hg
  have hai : a = i := by
    simpa only [hk, haddr.2.2.1, Nat.unpair_pair] using hi
  subst a
  have heq : e = .tick (rho.key x) t := Option.some.inj (ha.symm.trans he)
  subst e
  have hlabel := List.mem_of_getElem? hg
  have htime := timedCutsAt_clock S P rho hn hv he rfl hlabel
  refine ⟨z, ?_, hz, ?_⟩
  · rw [nativeACTrace_time_eq]
    exact htime
  · dsimp only [Model.Event.node] at hlabel
    rw [timedCutsAt_tick S P rho hn _ _ _ he] at hlabel
    obtain ⟨c, hcm, hce⟩ := List.mem_map.mp hlabel
    have hce' := (Prod.mk.inj hce).2
    rw [hce'] at hcm
    exact engine_emission_released S P rho hn hv he hcm hem
      (by simpa only [Model.Run.ownKey, Equiv.symm_apply_apply] using hm)
      (by simpa only [Model.Run.ownKey, Equiv.symm_apply_apply] using hmem) hz

/-- Every native emission is published by its actual tick or delivery event.
Receipt trailing polls do not emit, and restart cuts cannot supply an emission. -/
private theorem nativeACTrace_emission_released (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : (nativeACTrace S P rho hn).CallAt x k l) (hem : em ∈ l.emits) :
    ∃ i t z, rho.SendsAt (rho.key x) i t ∧
      (nativeACTrace S P rho hn).time k = t ∧
      ownToken (sp := S.params (pubOf E) hn) (binding := S.vote)
        (rho.voteIO (rho.key x)) em.msg = some z ∧
      voteObj em.msg z ∈ rho.releasesAt i ∧
      (Nat.unpair ((nativeTrace S P rho hn).event k)).1 = i := by
  obtain ⟨hm, _, z, hz⟩ := nativeACTrace_emission_token S P rho hn hv hc hem
  have hcn := (nativeACTrace_callAt S P rho hn x k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hcn.2
  have hkey : e.node = rho.key x := by
    rw [← hcn.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  have htime := timedCutsAt_clock S P rho hn hv he rfl (List.mem_of_getElem? hg)
  have hevent : (Nat.unpair ((nativeTrace S P rho hn).event k)).1 = i := by
    simp only [hk, (nativeTrace_at S P rho hn he hg).2.2.1, Nat.unpair_pair]
  cases e with
  | tick v t =>
    change v = rho.key x at hkey
    subst v
    obtain ⟨z, ht, hz, hr⟩ :=
      nativeACTrace_engine_tick_emission_released S P rho hn hv hc he hevent hem
    exact ⟨i, t, z, Or.inl he, ht, hz, hr, hevent⟩
  | deliver v o t =>
    change v = rho.key x at hkey
    subst v
    have hlabel := List.mem_of_getElem? hg
    dsimp only [Model.Event.node] at hlabel
    rw [timedCutsAt_deliver S P rho hn _ _ _ _ he] at hlabel
    obtain ⟨c, hcm, hce⟩ := List.mem_map.mp hlabel
    have hce' := (Prod.mk.inj hce).2
    rw [hce'] at hcm
    have hengine : Cut.ac l ∈ engineDeliveryCuts S P rho hn (rho.key x) t
        (rho.stateBefore i (rho.key x)) o := by
      rw [engineDeliveryCuts_eq]
      exact hcm
    have horigin := delivery_emitting_cut_origin S P rho hn hv he hengine hem
    refine ⟨i, t, z, Or.inr ⟨o, he⟩, ?_, hz, ?_, hevent⟩
    · rw [nativeACTrace_time_eq]
      exact htime
    · apply delivery_emission_released S P rho hn hv _ i o t he l horigin em hem z
      rw [stateAt_voteIO]
      exact hz
  | restart v t =>
    dsimp only [Model.Event.node] at hg
    rw [timedCutsAt_restart S P rho hn v i t he, restartCuts_eq] at hg
    have hl := List.mem_of_getElem? hg
    simp only [Node.restart, Node.acCall, List.mem_map, List.mem_singleton] at hl
    obtain ⟨c, rfl, heq⟩ := hl
    have hcall := congrArg (fun z => match z.2 with | .ac l => l.call | _ => .restart) heq
    change ACInterface.Call.restart = l.call at hcall
    have hstep := nativeACTrace_exec S P rho hn hc.2
    rw [hc.1] at hstep
    have hemit : em ∈ ((goldilocksNode (S.params (pubOf E) hn)).step x
        ((nativeACTrace S P rho hn).state x k) l.frame
        ((nativeACTrace S P rho hn).time k) l.call).2 := by
      rw [hstep]
      exact hem
    rw [← hcall] at hemit
    simp [ACInterface.step, AC.acRestart_emissions_eq] at hemit

/-- Every native source cut publishes either the emitted vote itself or the
canonical forwarding envelope for its fresh receipt admission. -/
private theorem nativeACTrace_sendOrAdmit_released (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {k : Nat} {m : AC.Vote (Fintype.card V)}
    (hs : (nativeACTrace S P rho hn).SendOrAdmit x k m) :
    ∃ i t z, rho.SendsAt (rho.key x) i t ∧
      (nativeACTrace S P rho hn).time k = t ∧
      (voteObj m z ∈ rho.releasesAt i ∨
        Model.Obj.mk (.signed x .poll) (.data (.voteForward t (encodeVote m)))
          [voteObj m z] ∈ rho.releasesAt i) := by
  rcases nativeACTrace_sendOrAdmit_cases S P rho hn hs with
      ⟨l, hc, em, hem, rfl⟩ | ⟨l, hc, hm, hold, hnew⟩
  · obtain ⟨i, t, z, hi, ht, _, hz, _⟩ :=
      nativeACTrace_emission_released S P rho hn hv hc hem
    exact ⟨i, t, z, hi, ht, Or.inl hz⟩
  · obtain ⟨i, t, z, hi, ht, hz, _⟩ :=
      nativeACTrace_message_insertion_released S P rho hn hv hc hm hold hnew
    exact ⟨i, t, z, hi, ht, Or.inr hz⟩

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
      exact engine_emission_released S P rho hn hv he hcm hem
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
  have hclaim : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).claim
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
      (projectedTrace S P rho hn).IsCall y j → inScope j →
      (nativeACTrace S P rho hn).deadline y j τ ≤ (nativeACTrace S P rho hn).time j →
      ∃ k ≤ j, (∃ l, (nativeACTrace S P rho hn).CallAt y k l) ∧ processed k ∧
        (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y j τ)
    {j : Nat} (hy : y ∈ H ((nativeACTrace S P rho hn).time j))
    (hj : (projectedTrace S P rho hn).IsCall y j) (hs : inScope j)
    (hd : (nativeACTrace S P rho hn).deadline y j τ ≤ (nativeACTrace S P rho hn).time j) :
    ∃ k ≤ j, processed k ∧
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y k τ := by
  have hmono : Monotone (nativeACTrace S P rho hn).time :=
    fun _ _ h => by
      simp only [nativeACTrace_time_eq]
      exact nativeTrace_time_mono S P rho hn hv h
  exact RunTrace.service_at_processing_cut_of_antitone
    (fun _ _ h hh => hH (hmono h) hh) earlier
    (fun j hy hj hs hd => by
      obtain ⟨k, hkj, ⟨l, hc⟩, hp, ht⟩ := step j hy hj hs hd
      exact ⟨k, hkj, ⟨.ac l, Compose.projAC_callAt.mp
        ((projectedTrace_projAC_callAt S P rho hn y k l).mpr hc)⟩, hp, ht⟩)
    hy hj hs hd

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

/-- An actual projected call is at or before the horizon. -/
theorem projectedTrace_call_le_horizon (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j : Nat} (hc : (projectedTrace S P rho hn).IsCall y j) :
    (projectedTrace S P rho hn).time j ≤ rho.horizon :=
  ((nativeTrace_awake_iff S P rho hn y _).mp
    ((projectedTrace_awake S P rho hn y _).mp
      (projectedTrace_awake_of_call S P rho hn hv hc))).2.2

/-- Native reader deadlines can only grow at later cuts. -/
private theorem native_deadline_mono (hv : rho.ExecutionValid) (y : Fin (Fintype.card V))
    (σ : Time) : Monotone fun k => (nativeACTrace S P rho hn).deadline y k σ := by
  intro a b hab
  have h := RunTrace.deadline_mono_cut_of_time_mono (projectedTrace S P rho hn)
    (projectedTrace_time_mono S P rho hn hv) y σ (S.params (pubOf E) hn).Δ hab
  dsimp only at h ⊢
  rw [← Dynasty.projectedTrace_projAC S P rho hn, Compose.projAC_deadline,
    Compose.projAC_deadline]
  exact h

/-- Raw network re-service uses the reader's actual wake start. The sender
need only have been honest at publication, not at the later deadline. Delivery
is needed only for deadlines up to `cut`. -/
private theorem publication_held_before_reader (hv : rho.ExecutionValid)
    {g τ σ cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {v : V} {y : Fin (Fintype.card V)} {j : Nat}
    {o : Wire (Fintype.card V) S.vote}
    (hrel : rho.releases v o τ) (hs : rho.point.HonestAt v τ)
    (hrow : ¬ rho.log.fgAtt o) (hg : g ≤ σ) (hτ : 0 ≤ σ) (hτσ : τ ≤ σ)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time j))
    (hc : (projectedTrace S P rho hn).IsCall y j)
    (hd : (nativeACTrace S P rho hn).deadline y j σ ≤
      (nativeACTrace S P rho hn).time j)
    (hb : (nativeACTrace S P rho hn).deadline y j σ ≤ cut) :
    rho.log.Held rho.point (rho.key y) o
      ((nativeACTrace S P rho hn).deadline y j σ - 1) := by
  have htime : (projectedTrace S P rho hn).time j =
      (nativeACTrace S P rho hn).time j := by
    rw [projectedTrace_time, nativeACTrace_time_eq]
  have hdeadline : (projectedTrace S P rho hn).deadline y j σ E.ΔAC =
      (nativeACTrace S P rho hn).deadline y j σ := by
    rw [← Dynasty.projectedTrace_projAC S P rho hn, Compose.projAC_deadline]
  obtain ⟨a, hτa, ha, haw⟩ := projected_deadline_awake_interval S P rho hn hv
    (htime ▸ hy) hc hτ (Δ := E.ΔAC)
  rw [hdeadline] at ha
  have hga : max a g = a := max_eq_left (hg.trans hτa)
  have he : max a g + E.ΔAC - 1 =
      (nativeACTrace S P rho hn).deadline y j σ - 1 := by rw [hga, ha]
  have hbound : (nativeACTrace S P rho hn).deadline y j σ - 1 ≤
      (nativeACTrace S P rho hn).time j := (sub_le_self _ zero_le_one).trans hd
  have hhw : rho.point.HonestAt (rho.key y)
      ((nativeACTrace S P rho hn).deadline y j σ - 1) :=
    fun hf => hy (rho.faultyAt_mono hbound hf)
  have hhor : (nativeACTrace S P rho hn).time j ≤ rho.horizon := by
    rw [← htime]
    exact ((nativeTrace_awake_iff S P rho hn y _).mp
      ((projectedTrace_awake S P rho hn y _).mp
        (projectedTrace_awake_of_call S P rho hn hv hc))).2.2
  have h := hnet.msgs v o τ hrel hs hrow (rho.key y) a (hτσ.trans hτa)
    (he.symm ▸ (sub_le_self _ zero_le_one).trans hb) (he.symm ▸ hbound.trans hhor)
    (he.symm ▸ hhw) (he.symm ▸ fun u hau hub => haw u hau (htime ▸ hub.trans hbound))
  change rho.log.Held rho.point (rho.key y) o (max a g + E.ΔAC - 1) at h
  rwa [he] at h

/-- A first-release vote carrier reaches the native reader before its
restart-aware deadline. Self-publication uses the source processing call;
network receipt uses the actual recursive message call. -/
private theorem voteForward_service_before_reader (hv : rho.ExecutionValid)
    {g τ σ cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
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
    (ht : (nativeACTrace S P rho hn).time i = τ)
    (hg : g ≤ σ) (hσ : 0 ≤ σ) (hτσ : τ ≤ σ)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time j))
    (hc : (projectedTrace S P rho hn).IsCall y j)
    (hd : (nativeACTrace S P rho hn).deadline y j σ ≤
      (nativeACTrace S P rho hn).time j)
    (hb : (nativeACTrace S P rho hn).deadline y j σ ≤ cut) :
    ∃ k ≤ j, (∃ l', (nativeACTrace S P rho hn).CallAt y k l') ∧
      (nativeACTrace S P rho hn).ProcessAt y k m ∧
      τ ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y j σ := by
  have hrow : ¬ rho.log.fgAtt
      (Model.Obj.mk (.signed x .poll) (.data (.voteForward τ (encodeVote m)))
        [voteObj m z]) := by
    change ¬ isFGAtt (binding := S.vote) (Model.Obj.mk (.signed x .poll)
      (.data (.voteForward τ (encodeVote m))) [voteObj m z])
    simp only [isFGAtt, IsAttObj, not_false_eq_true]
  have hh := publication_held_before_reader S P rho hn hv hnet
    (show rho.releases (rho.key x) _ τ from ⟨source, hs, hrel⟩)
    hx hrow hg hσ hτσ hy hc hd hb
  have hmono : Monotone (nativeACTrace S P rho hn).time := by
    intro a b hab
    simp only [nativeACTrace_time_eq]
    exact nativeTrace_time_mono S P rho hn hv hab
  have finish : ∀ k, (nativeACTrace S P rho hn).ProcessAt y k m →
      τ ≤ (nativeACTrace S P rho hn).time k →
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y j σ →
      ∃ k ≤ j, (∃ l', (nativeACTrace S P rho hn).CallAt y k l') ∧
        (nativeACTrace S P rho hn).ProcessAt y k m ∧
        τ ≤ (nativeACTrace S P rho hn).time k ∧
        (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y j σ := by
    intro k hp hlo hhi
    have hkj : k ≤ j := by
      by_contra h
      exact (not_lt_of_ge ((hd.trans (hmono (Nat.le_of_lt (Nat.lt_of_not_ge h)))))) hhi
    exact ⟨k, hkj, ⟨hp.choose, hp.choose_spec.1⟩, hp, hlo, hhi⟩
  rcases held_voteForward_source_or_process S P rho hn hv hcheck hx hs hfirst hh with
      hself | ⟨k, hp, hlo, hhi⟩
  · subst y
    apply finish i hsource ht.symm.le
    have hpos : τ < σ + (S.params (pubOf E) hn).Δ :=
      hτσ.trans_lt (lt_add_of_pos_right _ (S.params (pubOf E) hn).toParams.hΔ)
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
    {g τ σ cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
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
    (ht : (nativeACTrace S P rho hn).time i = τ)
    (hg : g ≤ σ) (hσ : 0 ≤ σ) (hτσ : τ ≤ σ)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time j))
    (hc : (projectedTrace S P rho hn).IsCall y j)
    (hd : (nativeACTrace S P rho hn).deadline y j σ ≤
      (nativeACTrace S P rho hn).time j)
    (hb : (nativeACTrace S P rho hn).deadline y j σ ≤ cut) :
    ∃ k ≤ j, τ ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt y k m ∧
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y k σ := by
  have hH : Antitone (fun t => {v : Fin (Fintype.card V) | rho.key v ∉ rho.faultyAt t}) :=
    fun _ _ hab _ hh hf => hh (rho.faultyAt_mono hab hf)
  obtain ⟨k, hkj, ⟨hlo, hp⟩, hhi⟩ := native_service_at_processing_cut S P rho hn hv hH
    (inScope := fun k => (nativeACTrace S P rho hn).deadline y k σ ≤ cut)
    (processed := fun k => τ ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt y k m)
    (fun hkj _ h => (native_deadline_mono S P rho hn hv y σ hkj).trans h)
    (fun r hr hcall hrb hdeadline => by
      obtain ⟨k, hkr, hkc, hp, hlo, hhi⟩ :=
        voteForward_service_before_reader S P rho hn hv hnet hx hs hrel hfirst
          hcheck hsource ht hg hσ hτσ hr hcall hdeadline hrb
      exact ⟨k, hkr, hkc, ⟨hlo, hp⟩, hhi⟩)
    hy hc hb hd
  exact ⟨k, hkj, hlo, hp, hhi⟩

/-- Fresh native admissions are processed by an honest reader within the
effective post-GST budget, with the original admission as the lower bound. -/
private theorem native_admission_service (hv : rho.ExecutionValid)
    {g cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {x y : Fin (Fintype.card V)} {i j : Nat} {m : AC.Vote (Fintype.card V)}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S P rho hn).CallAt x i l) (hm : l.call = .message m)
    (hold : m ∉ ((nativeACTrace S P rho hn).state x i).pool m.slot)
    (hnew : m ∈ ((nativeACTrace S P rho hn).post i).pool m.slot)
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S P rho hn).time i))
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time j))
    (hr : (projectedTrace S P rho hn).IsCall y j)
    (hd : (nativeACTrace S P rho hn).deadline y j
      (max ((nativeACTrace S P rho hn).time i) g) ≤ (nativeACTrace S P rho hn).time j)
    (hb : (nativeACTrace S P rho hn).deadline y j
      (max ((nativeACTrace S P rho hn).time i) g) ≤ cut) :
    ∃ k ≤ j, (nativeACTrace S P rho hn).time i ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt y k m ∧
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y k
        (max ((nativeACTrace S P rho hn).time i) g) := by
  obtain ⟨source, t, z, hs, ht, hrel, hcheck, hfirst⟩ :=
    nativeACTrace_message_insertion_released S P rho hn hv hc hm hold hnew
  have hnonneg : 0 ≤ (nativeACTrace S P rho hn).time i := by
    rw [nativeACTrace_time_eq]
    exact nativeTrace_time_nonneg S P rho hn hv i
  rw [← ht] at hs hrel hfirst
  exact voteForward_service_at_processing_cut S P rho hn hv hnet hx hs hrel hfirst
    hcheck ⟨l, hc, Or.inl hm⟩ rfl (le_max_right _ _)
    (hnonneg.trans (le_max_left _ _)) (le_max_left _ _) hy hr hd hb

/-- An actual native acceptance publishes its own carrier and PSync services
that carrier at the reader's restart-aware deadline. The source universe is
post-event, so same-event block recording is included. -/
theorem acceptance_service_before_reader (hv : rho.ExecutionValid)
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
  have hj : (projectedTrace S P rho hn).IsCall y j := ⟨.ac l, Compose.projAC_callAt.mp
    ((projectedTrace_projAC_callAt S P rho hn y j l).mpr hc)⟩
  have hjh : (nativeACTrace S P rho hn).time j ≤ rho.horizon := by
    rw [nativeACTrace_time_eq, ← projectedTrace_time]
    exact projectedTrace_call_le_horizon S P rho hn hv hj
  have hh := publication_held_before_reader S P rho hn hv hnet hrel (ht.symm ▸ hx)
    hrow (ht.symm ▸ hg) (ht.symm ▸ hτ) le_rfl hy hj (ht.symm ▸ hd)
    (ht.symm ▸ hd.trans hjh)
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
    {e ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object}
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

private theorem native_emission_slots_ne (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i j : Nat} (hij : i < j)
    {e e' : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (he : AC.VoteAt (nativeACTrace S P rho hn) y i e)
    (he' : AC.VoteAt (nativeACTrace S P rho hn) y j e') :
    e.msg.slot ≠ e'.msg.slot := by
  apply AC.vote_slot_ne_of_exec (H := Set.univ)
    (fun k => by rw [nativeACTrace_time_eq]; exact nativeTrace_time_nonneg S P rho hn hv k)
    (fun a b hab => by
      simp only [nativeACTrace_time_eq]
      exact nativeTrace_time_mono S P rho hn hv hab) ?_ ?_ (Set.mem_univ y) hij he he'
  · intro x _ k l hc
    have h := nativeACTrace_exec S P rho hn hc.2
    rw [hc.1] at h
    exact h
  · intro x _ k l hc
    exact nativeACTrace_frame_ok S P rho hn hc

private theorem native_source_event_interval
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S P rho hn).CallAt y k l) :
    ∃ i, nativeCutMap S P rho hn i ≤ k ∧
      k < nativeCutMap S P rho hn (i + 1) ∧
      (Nat.unpair ((nativeTrace S P rho hn).event k)).1 = i := by
  have hcn := (nativeACTrace_callAt S P rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, _⟩ := nativeTrace_origin S P rho hn hcn.2
  refine ⟨i, by omega, ?_, ?_⟩
  · rw [nativeCutMap_succ, nativeEventAddresses_length S P rho hn he]
    have hlen := (List.getElem?_eq_some_iff.mp hg).1
    omega
  · simp only [hk, (nativeTrace_at S P rho hn he hg).2.2.1, Nat.unpair_pair]

/-- Earlier canonical releases would require an earlier native emission of
the same slot, contradicting the shared AC one-vote-per-slot law. -/
private theorem native_emission_first (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i k : Nat}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (he : AC.VoteAt (nativeACTrace S P rho hn) y k e)
    (hlo : nativeCutMap S P rho hn i ≤ k) (z : Nat) :
    ∀ j < i, voteObj e.msg z ∉ rho.releasesAt j := by
  intro j hji hj
  obtain ⟨l, hc, hem⟩ := he
  have hval := (nativeACTrace_emission_token S P rho hn hv hc hem).1
  obtain ⟨u, hs⟩ := rho.signed_release_sender hj rfl
  obtain ⟨a, ha, em, he', hm⟩ := Dynasty.released_vote_before S P rho hn hs e.msg z hj
  have hkey : rho.ownKey (rho.key e.msg.val) = e.msg.val := rho.key.symm_apply_apply _
  rw [hkey, hval] at he'
  have hcut := nativeCutMap_mono S P rho hn (Nat.succ_le_of_lt hji)
  exact native_emission_slots_ne S P rho hn hv (ha.trans_le (hcut.trans hlo))
    he' ⟨l, hc, hem⟩ (congrArg AC.Vote.slot hm)

/-- Source honesty excludes prior received copies as well as prior own
emissions, so an emitted vote is absent from the source's pre-pool. -/
private theorem native_emission_fresh (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i : Nat}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (he : AC.VoteAt (nativeACTrace S P rho hn) y i e)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time i)) :
    e.msg ∉ ((nativeACTrace S P rho hn).state y i).pool e.msg.slot := by
  intro hp
  obtain ⟨l, hc, hem⟩ := he
  have hval := (nativeACTrace_emission_token S P rho hn hv hc hem).1
  obtain ⟨k, hk, l', hc', hmessage | ⟨em, hem, hm⟩⟩ :=
    Dynasty.nativeACTrace_pool_source S P rho hn y i e.msg.slot e.msg hp
  · have hh : rho.key e.msg.val ∉ rho.faultyAt ((nativeACTrace S P rho hn).time k) := by
      rw [hval]
      exact fun hf => hy (rho.faultyAt_mono (by
        simp only [nativeACTrace_time_eq]
        exact nativeTrace_time_mono S P rho hn hv hk.le) hf)
    obtain ⟨j, hj, em, he', hm⟩ :=
      Dynasty.nativeACTrace_message_vote S P rho hn hv y k l' e.msg hc' hmessage hh
    rw [hval] at he'
    exact native_emission_slots_ne S P rho hn hv (hj.trans hk) he' ⟨l, hc, hem⟩
      (congrArg AC.Vote.slot hm)
  · exact native_emission_slots_ne S P rho hn hv hk ⟨l', hc', hem⟩ ⟨l, hc, ‹e ∈ l.emits›⟩
      (congrArg AC.Vote.slot hm)

/-- A first canonical own publication cannot have been received before its
source event while its vote signer was honest at publication. -/
private theorem received_own_vote_time_le (hv : rho.ExecutionValid)
    {source i : Nat} {x : Fin (Fintype.card V)} {v : V} {τ u : Time}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (hval : m.val = x) (hx : rho.key x ∉ rho.faultyAt τ)
    (hs : rho.SendsAt (rho.key x) source τ)
    (hfirst : ∀ j < source, voteObj m z ∉ rho.releasesAt j)
    (he : rho.events[i]? = some (.deliver v (voteObj m z) u)) : τ ≤ u := by
  by_contra hlt
  have hxu : rho.key x ∉ rho.faultyAt u :=
    fun h => hx (rho.faultyAt_mono (le_of_lt (lt_of_not_ge hlt)) h)
  obtain ⟨j, s, hji, _, hrel⟩ := hv.unforgeable i v _ u he _ (.refl _)
    (rho.key x) (by change some (rho.key m.val) = some (rho.key x); rw [hval]) hxu
  have hsj : source ≤ j := by
    by_contra h
    exact hfirst j (Nat.lt_of_not_ge h) hrel
  have hbefore : i < source := by
    rcases hs with hs | ⟨o, hs⟩ <;>
      exact event_before_of_time_lt S P rho hv he hs (lt_of_not_ge hlt)
  omega

/-- Holding the first canonical own publication supplies either the source
itself or an actual native receipt processing call at its receipt clock. -/
private theorem held_own_vote_source_or_process (hv : rho.ExecutionValid)
    {source : Nat} {x y : Fin (Fintype.card V)} {τ d : Time}
    {m : AC.Vote (Fintype.card V)} {z : Nat}
    (hval : m.val = x) (hx : rho.key x ∉ rho.faultyAt τ)
    (hs : rho.SendsAt (rho.key x) source τ)
    (hfirst : ∀ j < source, voteObj m z ∉ rho.releasesAt j)
    (hcheck : rho.verify (m.val, S.vote.voteRole m.slot, encodeVote m) z = true)
    (hh : rho.log.Held rho.point (rho.key y) (voteObj m z) d) :
    y = x ∨ ∃ k, (nativeACTrace S P rho hn).ProcessAt y k m ∧
      τ ≤ (nativeACTrace S P rho hn).time k ∧ (nativeACTrace S P rho hn).time k ≤ d := by
  obtain ⟨u, hud, hsend | hrecv, _⟩ := hh
  · obtain ⟨i, hi, hrel⟩ := hsend
    have hxy : x = rho.ownKey (rho.key y) := by
      rcases hi with he | ⟨o, he⟩
      · simp only [Model.Run.releasesAt, he] at hrel
        rcases rho.tick_auth _ _ _ hrel with h | ⟨r, h, _⟩
        · cases h
        · exact hval.symm.trans (Model.Auth.signed.inj h).1
      · simp only [Model.Run.releasesAt, he] at hrel
        rcases rho.deliver_auth _ _ _ _ hrel with h | ⟨r, h, _⟩
        · cases h
        · exact hval.symm.trans (Model.Auth.signed.inj h).1
    exact Or.inl (hxy.trans (rho.key.symm_apply_apply y)).symm
  · obtain ⟨i, hi⟩ := hrecv
    have hlo := received_own_vote_time_le S P rho hv hval hx hs hfirst hi
    have hc : Goldilocks.NodeAsChainShape.canonEvent
        (wireCodec (S.params (pubOf E) hn) S.vote
          (stateAt S P rho hn (rho.key y) i).envelope.voteIO)
        (Model.digests rho.hash (voteObj m z)) (voteObj m z) = some (.message m) := by
      change canonEvent _ _ _ _ = _
      rw (config := { transparency := .default })
        [Goldilocks.Simulation.canonEvent_voteObj, stateAt_voteIO]
      exact ite_eq_left hcheck
    obtain ⟨k, _, _, hp, ht⟩ := received_message_processAt S P rho hn hi hc
    rw [receipt_clock_eq S P rho hn hv hi] at ht
    refine Or.inr ⟨k, ?_, ht.symm ▸ hlo, ht.symm ▸ hud⟩
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hp

/-- Own emissions reach actual native message processing, using their first
canonical release and the effective post-GST reader deadline. -/
private theorem native_emission_service (hv : rho.ExecutionValid)
    {g cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {x y : Fin (Fintype.card V)} {i j : Nat}
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (he : AC.VoteAt (nativeACTrace S P rho hn) x i em)
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S P rho hn).time i))
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time j))
    (hr : (projectedTrace S P rho hn).IsCall y j)
    (hd : (nativeACTrace S P rho hn).deadline y j
      (max ((nativeACTrace S P rho hn).time i) g) ≤ (nativeACTrace S P rho hn).time j)
    (hb : (nativeACTrace S P rho hn).deadline y j
      (max ((nativeACTrace S P rho hn).time i) g) ≤ cut) :
    ∃ k ≤ j, (nativeACTrace S P rho hn).time i ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt y k em.msg ∧
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y k
        (max ((nativeACTrace S P rho hn).time i) g) := by
  obtain ⟨l, hc, hem⟩ := he
  obtain ⟨source, t, z, hs, ht, hz, hrel, hsource⟩ :=
    nativeACTrace_emission_released S P rho hn hv hc hem
  obtain ⟨z', hz', hchecks⟩ := nativeACTrace_emission_verifies S P rho hn hv hc hem
  have hzz : z' = z := Option.some.inj (hz'.symm.trans hz)
  subst z'
  have hcheck := hchecks (rho.key y) 0
  rw [stateAt_voteIO] at hcheck
  have hval := (nativeACTrace_emission_token S P rho hn hv hc hem).1
  obtain ⟨a, hlo, _, ha⟩ := native_source_event_interval S P rho hn hc
  rw [← ha, hsource] at hlo
  have hfirst := native_emission_first S P rho hn hv ⟨l, hc, hem⟩ hlo z
  rw [← ht] at hs
  have hmono : Monotone (nativeACTrace S P rho hn).time := by
    intro a b hab
    simp only [nativeACTrace_time_eq]
    exact nativeTrace_time_mono S P rho hn hv hab
  have hnonneg : 0 ≤ (nativeACTrace S P rho hn).time i := by
    rw [nativeACTrace_time_eq]
    exact nativeTrace_time_nonneg S P rho hn hv i
  have hH : Antitone (fun t => {v : Fin (Fintype.card V) | rho.key v ∉ rho.faultyAt t}) :=
    fun _ _ hab _ hh hf => hh (rho.faultyAt_mono hab hf)
  obtain ⟨k, hkj, ⟨hlo, hp⟩, hhi⟩ := native_service_at_processing_cut S P rho hn hv hH
    (inScope := fun k => (nativeACTrace S P rho hn).deadline y k
      (max ((nativeACTrace S P rho hn).time i) g) ≤ cut)
    (processed := fun k => (nativeACTrace S P rho hn).time i ≤
      (nativeACTrace S P rho hn).time k ∧ (nativeACTrace S P rho hn).ProcessAt y k em.msg)
    (fun hkj _ h => (native_deadline_mono S P rho hn hv y _ hkj).trans h)
    (fun r hyr hcall hrb hdr => by
      have hrow : ¬ rho.log.fgAtt (voteObj em.msg z) := by
        change ¬ isFGAtt (voteObj em.msg z)
        cases S.vote.participationKind <;> simp [voteObj, isFGAtt, IsAttObj]
      have hh := publication_held_before_reader S P rho hn hv hnet
        ⟨source, hs, hrel⟩ hx hrow (le_max_right _ _)
        (hnonneg.trans (le_max_left _ _)) (le_max_left _ _) hyr hcall hdr hrb
      rcases held_own_vote_source_or_process S P rho hn hv hval hx hs hfirst hcheck hh with
        hself | ⟨k, hp, hklo, hkhi⟩
      · subst y
        have hlt : (nativeACTrace S P rho hn).time i <
            (nativeACTrace S P rho hn).deadline x r
              (max ((nativeACTrace S P rho hn).time i) g) := by
          apply (lt_of_le_of_lt (le_max_left _ _)
            (lt_add_of_pos_right _ (S.params (pubOf E) hn).toParams.hΔ)).trans_le
          · unfold ACTrace.deadline
            cases (nativeACTrace S P rho hn).lastWake x r with
            | bot => exact le_rfl
            | coe w => exact add_le_add (le_max_left _ _) le_rfl
        have hir : i ≤ r := le_of_not_gt fun h =>
          (not_lt_of_ge (hmono h.le)) (hlt.trans_le hdr)
        exact ⟨i, hir, ⟨l, hc⟩, ⟨le_rfl, l, hc, Or.inr ⟨em, hem, rfl⟩⟩, hlt⟩
      · have hlt := hkhi.trans_lt (sub_one_lt _)
        have hkr : k ≤ r := le_of_not_gt fun h =>
          (not_lt_of_ge (hmono h.le)) (hlt.trans_le hdr)
        exact ⟨k, hkr, ⟨hp.choose, hp.choose_spec.1⟩, ⟨hklo, hp⟩, hlt⟩)
    hy hr hb hd
  exact ⟨k, hkj, hlo, hp, hhi⟩

/-- Native message service covers both emission and fresh admission at their
actual source cut, including publications before GST. -/
private theorem native_sendOrAdmit_service (hv : rho.ExecutionValid)
    {g cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {x y : Fin (Fintype.card V)} {i j : Nat} {m : AC.Vote (Fintype.card V)}
    (hs : (nativeACTrace S P rho hn).SendOrAdmit x i m)
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S P rho hn).time i))
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S P rho hn).time j))
    (hr : (projectedTrace S P rho hn).IsCall y j)
    (hd : (nativeACTrace S P rho hn).deadline y j
      (max ((nativeACTrace S P rho hn).time i) g) ≤ (nativeACTrace S P rho hn).time j)
    (hb : (nativeACTrace S P rho hn).deadline y j
      (max ((nativeACTrace S P rho hn).time i) g) ≤ cut) :
    ∃ k ≤ j, (nativeACTrace S P rho hn).time i ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt y k m ∧
      (nativeACTrace S P rho hn).time k < (nativeACTrace S P rho hn).deadline y k
        (max ((nativeACTrace S P rho hn).time i) g) := by
  rcases nativeACTrace_sendOrAdmit_cases S P rho hn hs with
      ⟨l, hc, em, hem, rfl⟩ | ⟨l, hc, hm, hold, hnew⟩
  · exact native_emission_service S P rho hn hv hnet ⟨l, hc, hem⟩ hx hy hr hd hb
  · exact native_admission_service S P rho hn hv hnet hc hm hold hnew hx hy hr hd hb

/-- The native projected run supplies the message field of generic service:
all source cuts and all honest reader calls, at the effective GST deadline, for
reader deadlines up to the delivery cut. -/
theorem projectedTrace_message_service_upTo (hv : rho.ExecutionValid)
    {g cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut) :
    ∀ x i m,
      x ∈ NodeAsChainShape.CanonicalTrace.honestKeysAt rho
        ((projectedTrace S P rho hn).time i) →
      (projectedTrace S P rho hn).SendOrAdmitAt x i m →
      ∀ y j, y ∈ NodeAsChainShape.CanonicalTrace.honestKeysAt rho
        ((projectedTrace S P rho hn).time j) →
        (projectedTrace S P rho hn).IsCall y j →
        (projectedTrace S P rho hn).deadline y j
          (max ((projectedTrace S P rho hn).time i) g) (S.params (pubOf E) hn).Δ ≤
          (projectedTrace S P rho hn).time j →
        (projectedTrace S P rho hn).deadline y j
          (max ((projectedTrace S P rho hn).time i) g) (S.params (pubOf E) hn).Δ ≤ cut →
        (projectedTrace S P rho hn).MsgDeliveredBy y j ((projectedTrace S P rho hn).time i)
          (max ((projectedTrace S P rho hn).time i) g) m := by
  intro x i m hx hs y j hy hr hd hb
  rw [NodeAsChainShape.CanonicalTrace.mem_honestKeysAt_iff] at hx hy
  rw [min_eq_left (projectedTrace_call_le_horizon S P rho hn hv ⟨_, hs.choose_spec.1⟩)] at hx
  rw [min_eq_left (projectedTrace_call_le_horizon S P rho hn hv hr)] at hy
  have htime (k : Nat) : (projectedTrace S P rho hn).time k =
      (nativeACTrace S P rho hn).time k := by
    rw [projectedTrace_time, nativeACTrace_time_eq]
  have hdeadline (k : Nat) (t : Time) :
      (projectedTrace S P rho hn).deadline y k t (S.params (pubOf E) hn).Δ =
        (nativeACTrace S P rho hn).deadline y k t := by
    rw [← projectedTrace_projAC S P rho hn, Compose.projAC_deadline]
  have hsource : (nativeACTrace S P rho hn).SendOrAdmit x i m := by
    obtain ⟨l, hc, hm⟩ := hs
    refine ⟨l, (projectedTrace_projAC_callAt S P rho hn x i l).mp
      (Compose.projAC_callAt.mpr hc), ?_⟩
    rcases hm with he | ⟨hnr, hold, hnew⟩
    · exact Or.inl he
    · refine Or.inr ⟨hnr, ?_, ?_⟩
      · rw [projectedTrace_state, project_eq] at hold
        rwa [nativeACTrace_state]
      · rw [projectedTrace_post, project_eq] at hnew
        rwa [nativeACTrace_post_eq]
  rw [htime] at hx hy hd hb ⊢
  rw [hdeadline, htime] at hd
  rw [hdeadline] at hb
  obtain ⟨k, hkj, hlo, hp, hhi⟩ :=
    native_sendOrAdmit_service S P rho hn hv hnet hsource hx hy hr hd hb
  refine ⟨k, hkj, ?_, ?_, ?_⟩
  · rwa [htime]
  · obtain ⟨l, hc, hm | he⟩ := hp
    · exact Or.inl ⟨l, Compose.projAC_callAt.mp
        ((projectedTrace_projAC_callAt S P rho hn y k l).mpr hc), hm⟩
    · exact Or.inr ⟨l, Compose.projAC_callAt.mp
        ((projectedTrace_projAC_callAt S P rho hn y k l).mpr hc), he⟩
  · rwa [htime, hdeadline]

/-- `projectedTrace_message_service_upTo` at the horizon cut. -/
theorem projectedTrace_message_service (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g) :
    ∀ x i m,
      x ∈ NodeAsChainShape.CanonicalTrace.honestKeysAt rho
        ((projectedTrace S P rho hn).time i) →
      (projectedTrace S P rho hn).SendOrAdmitAt x i m →
      ∀ y j, y ∈ NodeAsChainShape.CanonicalTrace.honestKeysAt rho
        ((projectedTrace S P rho hn).time j) →
        (projectedTrace S P rho hn).IsCall y j →
        (projectedTrace S P rho hn).deadline y j
          (max ((projectedTrace S P rho hn).time i) g) (S.params (pubOf E) hn).Δ ≤
          (projectedTrace S P rho hn).time j →
        (projectedTrace S P rho hn).MsgDeliveredBy y j ((projectedTrace S P rho hn).time i)
          (max ((projectedTrace S P rho hn).time i) g) m :=
  fun x i m hx hs y j hy hr hd => projectedTrace_message_service_upTo S P rho hn hv hnet
    x i m hx hs y j hy hr hd (hd.trans (projectedTrace_call_le_horizon S P rho hn hv hr))

end Consensus.Goldilocks.Dynasty.Simulation
end
