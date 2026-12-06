module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects

/-! # AC state fields along an event's call log

The chronological call log links each AC entry's pre-state to the previous entry's post-state on
the locks, tallies, blocks, HEAD pool, envelopes, restart time and voted guard. Unlogged node
changes do not touch these fields. Invariants of these fields fold forward through the log. This
is the trace of `Sleepy/TallyIndex` with more fields. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private def logLists {n : Nat} (a : State n) :=
  (a.locks, a.tallies, a.blocks, a.heads, a.envelopes, a.restartTime, a.voted)

/-- A chronological log fragment tracks the selected durable fields: unlogged changes to other
AC fields do not break a link. -/
private inductive ACTrace (sp : Goldilocks.AC.ACParams) :
    (List Lock × List (Tally sp.n) × List (Beacon sp.n × Time) × Pool sp.n Node ×
      List (Envelope sp.n × Time) × WithBot Time × Int) → List (LogEntry sp) →
    (List Lock × List (Tally sp.n) × List (Beacon sp.n × Time) × Pool sp.n Node ×
      List (Envelope sp.n × Time) × WithBot Time × Int) → Prop
  | nil (ls) : ACTrace sp ls [] ls
  | cons {a e es ls} : a = logLists e.acPre →
      (∀ f, e.cut = .fg f → logLists e.acPost = logLists e.acPre) →
      ACTrace sp (logLists e.acPost) es ls →
      ACTrace sp a (e :: es) ls

private theorem ACTrace.append {sp : Goldilocks.AC.ACParams}
    {a b c} {es fs : List (LogEntry sp)}
    (left : ACTrace sp a es b) (right : ACTrace sp b fs c) :
    ACTrace sp a (es ++ fs) c := by
  induction left with
  | nil => exact right
  | cons he hfg _ ih => exact .cons he hfg (ih right)

section ACTrace

open Family CallLog

variable {pub : Model.Public}

private theorem ACTrace.call (L : Local ep pub) (o : Origin pub.n)
    (nd : Goldilocks.NodeState (epbsAC (params L)))
    (t : Time) (c : (epbsAC (params L)).Call) :
    let a := Goldilocks.Node.acCall L.key nd t c
    ACTrace (params L) (logLists L.node.ac) (entries L o (a.1, [a.2])) (logLists a.1.ac) := by
  dsimp only [Goldilocks.Node.acCall, entries, List.map]
  exact .cons rfl (fun _ h => nomatch h) (.nil _)

private theorem ACTrace.release (L : Local ep pub) :
    ACTrace (params L) (logLists L.node.ac) [] (logLists (Family.release L).node.ac) := by
  unfold Family.release
  dsimp only
  split <;> exact .nil _

private theorem ACTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, ACTrace (params (state start)) (logLists (state b).node.ac) (f b a).2
      (logLists (state (f b a).1).node.ac)) :
    ACTrace (params (state start)) (logLists (state start).node.ac) (foldLog f start xs).2
      (logLists (state (foldLog f start xs).1).node.ac) := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      ACTrace (params (state start)) (logLists (state start).node.ac) u.2
        (logLists (state u.1).node.ac) →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      ACTrace (params (state start)) (logLists (state start).node.ac) out.2
        (logLists (state out.1).node.ac)
    from this _ (.nil _)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.append (hf u.1 a))

private theorem ACTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    ACTrace (params L) (logLists L.node.ac) (ingestLog L o ds origin).2
      (logLists (ingestLog L o ds origin).1.node.ac) := by
  classical
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    ACTrace (params L) (logLists L.node.ac) u.2 (logLists u.1.node.ac)
  change trace (ingestLog L o ds origin)
  unfold ingestLog
  dsimp only
  split
  · exact .nil _
  split
  · exact .nil _
  split
  · exact .nil _
  split
  · exact .nil _
  split
  · split
    · dsimp [trace, Goldilocks.Node.onMessage, entries]
      exact .cons rfl (fun _ h => nomatch h) (.nil _)
    · exact .nil _
  · split
    · dsimp [trace, Goldilocks.Node.onAttestation, entries]
      exact .cons rfl (fun _ _ => rfl) (.nil _)
    · exact .nil _
  · exact .nil _
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl : Declaration pub.n Node := ⟨held, i.header.heads.support ∩ held⟩
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations B.root decl}
        let S : Local ep pub := {L with seen := o :: L.seen, node := {L.node with ac := A}}
        let a := Goldilocks.Node.onBlock S.key S.node S.time B
        have h : ACTrace (params S) (logLists S.node.ac) (entries S origin a)
            (logLists a.1.ac) := by
          dsimp only [a]
          unfold Goldilocks.Node.onBlock
          split
          · exact .nil _
          · split
            · exact .cons rfl (fun _ _ => rfl) (.nil _)
            · dsimp only [entries, Goldilocks.Node.acCall, List.map]
              apply ACTrace.cons
              · rfl
              · intro; exact fun _ => rfl
              · exact .cons rfl (fun _ h => nomatch h) (.nil _)
        split <;> exact h
      · exact .nil _
    · exact .nil _

private theorem ACTrace.retry (n : Nat) (L : Local ep pub) :
    ACTrace (params L) (logLists L.node.ac) (retryLog n L).2
      (logLists (retryLog n L).1.node.ac) := by
  classical
  induction n generalizing L with
  | zero => exact .nil _
  | succ n ih =>
    rw [retryLog]
    split
    · exact .nil _
    · rename_i x _
      let S := {L with pending := L.pending.erase x}
      let A := ingestLog S x.1 x.2 (.retry x.1)
      exact (ACTrace.ingest S x.1 x.2 _).append
        ((ACTrace.release A.1).append (ih (Family.release A.1)))

private theorem ACTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    ACTrace (params L) (logLists L.node.ac) (processLog L o ds origin).2
      (logLists (processLog L o ds origin).1.node.ac) := by
  unfold processLog
  exact ACTrace.fold id (noteProposals L o.parts ds) _ o.parts.reverse fun U x =>
    let A := ingestLog U x ds origin
    let R := Family.release A.1
    (ACTrace.ingest U x ds origin).append
      ((ACTrace.release A.1).append (ACTrace.retry R.pending.length R))

private theorem ACTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    ACTrace (params L) (logLists L.node.ac) (recordOwnLog L o ds d).2
      (logLists (recordOwnLog L o ds d).1.node.ac) := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : ACTrace (params L) (logLists L.node.ac) (A.2 ++ B.2) (logLists B.1.node.ac) :=
    (ACTrace.ingest (noteProposals L [o] ds) o ds _).append
      ((ACTrace.release A.1).append (ACTrace.retry _ R))
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    ACTrace (params L) (logLists L.node.ac) u.2 (logLists u.1.node.ac)
  change trace (recordOwnLog L o ds d)
  unfold recordOwnLog
  dsimp only
  split
  · rename_i P _
    by_cases hcond : P.signer = L.key ∧ Wire.authentic o (.envelope P) ∧
      (∃ Y u, (Y, u) ∈ B.1.node.ac.blocks ∧ P.Binds Y id)
    · let c : (epbsAC (params L)).Call :=
        .message (.observation ⟨P.slot, P.root, P.payload⟩)
      let a := Goldilocks.Node.acCall B.1.key B.1.node B.1.time c
      let U := publish B.1 none (a.1, [a.2])
      dsimp only [B, R, A] at hcond
      simp only [hcond]
      exact (h.append (ACTrace.call B.1 (.own d o false) _ _ c)).append
        (ACTrace.retry (if L.atTick then 0 else U.pending.length) U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem ACTrace.act (L : Local ep pub) (d : Duty) :
    ACTrace (params L) (logLists L.node.ac) (actLog L d).2
      (logLists (actLog L d).1.1.node.ac) := by
  classical
  cases d with
  | retry => exact ACTrace.retry _ L
  | receive t =>
    exact ACTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => ACTrace.process U x.1 x.2 (.duty (.receive t)))
  | tick t => exact ACTrace.call L (.duty (.tick t)) _ t .tick
  | release => exact ACTrace.release L
  | offer s =>
    let trace (u : Local ep pub × List (Family.Candidate pub.n)) :=
      ACTrace (params L) (logLists L.node.ac) [] (logLists u.1.node.ac)
    change trace (Family.act L (.offer s))
    unfold Family.act
    dsimp only
    split <;> exact .nil _
  | propose s =>
    simp only [actLog]
    split <;> dsimp [entries, Goldilocks.Node.acProposal, List.map] <;>
      exact .cons rfl (fun _ h => nomatch h) (.nil _)
  | attest =>
    let trace (u : (Local ep pub × List (Family.Candidate pub.n)) × List (LogEntry (params L))) :=
      ACTrace (params L) (logLists L.node.ac) u.2 (logLists u.1.1.node.ac)
    change trace (actLog L .attest)
    unfold actLog
    dsimp only
    split
    · exact .nil _
    · split
      · dsimp [trace, entries, Goldilocks.Node.acToFG, List.map]
        exact .cons rfl (fun _ h => nomatch h) (.nil _)
      · split <;> dsimp [trace, entries, Goldilocks.Node.acToFG, List.map] <;>
          exact .cons rfl (fun _ h => nomatch h) (.cons rfl (fun _ _ => rfl) (.nil _))

set_option linter.unusedSectionVars false in
private theorem ACTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Model.protoOf (epbsFamily ep) r.1).Object) :
    ACTrace (params nd.st) (logLists nd.st.node.ac) (releaseAllLog r.2 y d nd cs).2
      (logLists (releaseAllLog r.2 y d nd cs).1.1.st.node.ac) := by
  induction cs generalizing nd with
  | nil => exact .nil _
  | cons c cs ih =>
    let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (params nd.st))) :=
      ACTrace (params nd.st) (logLists nd.st.node.ac) u.2 (logLists u.1.1.st.node.ac)
    change trace (releaseAllLog r.2 y d nd (c :: cs))
    rw [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (ACTrace.own nd.st c _ d).append
        (ih ⟨(recordOwnLog nd.st c (Model.digests r.2.hash c) d).1, nd.seen ++ [c]⟩)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih nd

private theorem ACTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    ACTrace (params nd.st) (logLists nd.st.node.ac) (dutyStepLog r.2 y nd d).2
      (logLists (dutyStepLog r.2 y nd d).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    ACTrace (params nd.st) (logLists nd.st.node.ac) u.2 (logLists u.1.1.st.node.ac)
  change trace (dutyStepLog r.2 y nd d)
  unfold dutyStepLog
  dsimp only
  split
  · exact (ACTrace.act nd.st d).append (ACTrace.releaseAll (r := r) y (some d)
      ⟨(actLog nd.st d).1.1, nd.seen⟩ _)
  · exact .nil _

private theorem ACTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    ACTrace (params nd.st) (logLists nd.st.node.ac) (runDutiesLog r.2 y nd ds).2
      (logLists (runDutiesLog r.2 y nd ds).1.1.st.node.ac) :=
  ACTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => ACTrace.duty y b.1 d)

private theorem ACTrace.tick (y : V) (nd : EngineNode ep r.1) (t : Time) :
    ACTrace (params nd.st) (logLists nd.st.node.ac) (tickLog r.2 nd y t).2
      (logLists (tickLog r.2 nd y t).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    ACTrace (params nd.st) (logLists nd.st.node.ac) u.2 (logLists u.1.1.st.node.ac)
  change trace (tickLog r.2 nd y t)
  unfold tickLog
  dsimp only
  split
  · let P := Model.protoOf (epbsFamily ep) r.1
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
    let out := (runDutiesLog r.2 y start (P.duties t)).1.1
    exact (ACTrace.duties (r := r) y start (P.duties t)).append
      (ACTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))
  · exact .nil _

private theorem ACTrace.deliver (y : V) (nd : EngineNode ep r.1)
    (o : (Model.protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    ACTrace (params nd.st) (logLists nd.st.node.ac) (deliverLog r.2 nd y o t).2
      (logLists (deliverLog r.2 nd y o t).1.1.st.node.ac) := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
  let out := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
  exact (ACTrace.duties (r := r) y start (P.deliverDuties t)).append
    (ACTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))

private theorem acTrace_atCut (y : V) (j : Nat) :
    ACTrace (params (Reads.atCut r y j)) (logLists (Reads.atCut r y j).node.ac)
      (eventLog r y j) (logLists (Reads.atCut r y (j + 1)).node.ac) := by
  unfold Reads.atCut eventLog
  cases hev : r.2.events[j]? with
  | none =>
    have hlen := List.getElem?_eq_none_iff.mp hev
    have hst : r.2.stateBefore (j + 1) = r.2.stateBefore j := by
      unfold Model.Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    rw [hst]
    exact .nil _
  | some ev =>
    rw [r.2.stateBefore_succ hev]
    cases ev with
    | tick v t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← tickLog_state]
        exact ACTrace.tick (r := r) y _ t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | deliver v o t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← deliverLog_state]
        exact ACTrace.deliver (r := r) y _ o t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | restart v t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← restartLog_state]
        dsimp [restartLog, entries, Goldilocks.Node.restart, List.map]
        exact .cons rfl (fun _ h => nomatch h) (.nil _)
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _

end ACTrace

private theorem ACTrace.forward {sp : Goldilocks.AC.ACParams} {P : Nat → State sp.n → Prop}
    (hP : ∀ q A B, logLists A = logLists B → P q A → P q B)
    {a b} {es : List (LogEntry sp)} (h : ACTrace sp a es b) (q : Nat) {A₀ : State sp.n}
    (hA₀ : logLists A₀ = a) (h0 : P q A₀)
    (step : ∀ p e, es[p]? = some e → P (q + p) e.acPre → P (q + p + 1) e.acPost) :
    (∀ B, logLists B = b → P (q + es.length) B) ∧
      ∀ p e, es[p]? = some e → P (q + p) e.acPre := by
  induction h generalizing q A₀ with
  | nil => exact ⟨fun B hB => hP q A₀ B (hA₀.trans hB.symm) h0, fun _ _ he => nomatch he⟩
  | @cons a e es ls hae _ _ ih =>
    have hpre : P q e.acPre := hP q A₀ e.acPre (hA₀.trans hae) h0
    have hq : ∀ p, q + 1 + p = q + (p + 1) := fun p => by omega
    have h1 : P (q + 1) e.acPost := by simpa using step 0 e rfl (by simpa using hpre)
    obtain ⟨hend, hall⟩ := ih (q + 1) rfl h1 fun p e' he' hp => by
      rw [hq p] at hp ⊢
      exact step (p + 1) e' he' hp
    refine ⟨fun B hB => by rw [List.length_cons, ← hq]; exact hend B hB, fun p e' he' => ?_⟩
    cases p with
    | zero => cases he'; simpa using hpre
    | succ p => rw [← hq]; exact hall p e' he'


private theorem ACTrace.fg_lists {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : ACTrace sp a es b)
    {e : LogEntry sp} (he : e ∈ es) {f} (hf : e.cut = .fg f) :
    logLists e.acPost = logLists e.acPre := by
  induction h with
  | nil => cases he
  | cons _ hfg _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact hfg _ hf
    · exact ih he

/-- **An FG entry keeps the tracked AC fields.** -/
theorem eventLog_fg_fields {y : V} {j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : e ∈ eventLog r y j) {f} (hf : e.cut = .fg f) :
    e.acPost.locks = e.acPre.locks ∧ e.acPost.heads = e.acPre.heads ∧
      e.acPost.blocks = e.acPre.blocks ∧ e.acPost.envelopes = e.acPre.envelopes ∧
      e.acPost.restartTime = e.acPre.restartTime := by
  have h := (acTrace_atCut (r := r) y j).fg_lists he hf
  simp only [logLists, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Fold an invariant of the tracked AC fields forward through an event's call log**: it holds
before every entry when it holds at the start of the event and each entry carries it from its
pre-state to its post-state. -/
theorem eventLog_ac_forward {y : V} {j : Nat}
    {P : Nat → State (Family.params (Reads.atCut r y j)).n → Prop}
    (hP : ∀ q (A B : State (Family.params (Reads.atCut r y j)).n), A.locks = B.locks →
      A.tallies = B.tallies → A.blocks = B.blocks → A.heads = B.heads →
      A.envelopes = B.envelopes → A.restartTime = B.restartTime → P q A → P q B)
    (h0 : P 0 (Reads.atCut r y j).node.ac)
    (step : ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre → P (p + 1) e.acPost) :
    P (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac ∧
      ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre := by
  have hP' : ∀ q (A B : State (Family.params (Reads.atCut r y j)).n),
      logLists A = logLists B → P q A → P q B := by
    intro q A B h
    simp only [logLists, Prod.mk.injEq] at h
    exact hP q A B h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
  obtain ⟨hend, hall⟩ := (acTrace_atCut (r := r) y j).forward hP' 0 rfl h0
    fun p e he hp => by rw [Nat.zero_add] at hp ⊢; exact step p e he hp
  exact ⟨by rw [Nat.zero_add] at hend; exact hend _ rfl,
    fun p e he => by have := hall p e he; rwa [Nat.zero_add] at this⟩

/-- An FG entry does not change the HEAD vote guard. -/
theorem eventLog_fg_voted {y : V} {j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : e ∈ eventLog r y j) {f} (hf : e.cut = .fg f) : e.acPost.voted = e.acPre.voted :=
  congrArg (fun z => z.2.2.2.2.2.2) ((acTrace_atCut (r := r) y j).fg_lists he hf)

/-- Fold an indexed invariant of the HEAD vote guard through an event's chronological log. -/
theorem eventLog_voted_forward {y : V} {j : Nat} {P : Nat → Int → Prop}
    (h0 : P 0 (Reads.atCut r y j).node.ac.voted)
    (step : ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.voted → P (p + 1) e.acPost.voted) :
    P (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac.voted ∧
      ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.voted := by
  obtain ⟨hend, hall⟩ := (acTrace_atCut (r := r) y j).forward
    (P := fun q A => P q A.voted)
    (fun _ A B h hp => by
      have hv : A.voted = B.voted := congrArg (fun z => z.2.2.2.2.2.2) h
      exact hv ▸ hp) 0 rfl h0
    (fun p e he hp => by simp only [Nat.zero_add] at hp ⊢; exact step p e he hp)
  exact ⟨by rw [Nat.zero_add] at hend; exact hend _ rfl,
    fun p e he => by have := hall p e he; rwa [Nat.zero_add] at this⟩

end Consensus.EpbsGoldilocks

end
