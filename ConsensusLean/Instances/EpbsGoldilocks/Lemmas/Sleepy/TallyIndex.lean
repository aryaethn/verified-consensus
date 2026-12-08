module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects

/-! # Indexed AC tallies

Reconcile the chronological call log with the tallies stored at event cuts. The same
log replay tracks locks, so consumers can trace a lock to its writer without replaying
the engine a second time. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private def logLists {n : Nat} (a : State n) := (a.locks, a.tallies, a.blocks)

/-- A chronological log fragment tracks locks, tallies, and erased blocks: unlogged changes to other
AC fields, such as installing a block's declaration, do not break a link. -/
private inductive LockTrace (sp : Goldilocks.AC.ACParams) :
    (List Lock × List (Tally sp.n) × List (Beacon sp.n × Time)) → List (LogEntry sp) →
    (List Lock × List (Tally sp.n) × List (Beacon sp.n × Time)) → Prop
  | nil (ls) : LockTrace sp ls [] ls
  | cons {a e es ls} : a = logLists e.acPre →
      (∀ f, e.cut = .fg f → logLists e.acPost = logLists e.acPre) →
      LockTrace sp (logLists e.acPost) es ls →
      LockTrace sp a (e :: es) ls

private theorem LockTrace.append {sp : Goldilocks.AC.ACParams}
    {a b c} {es fs : List (LogEntry sp)}
    (left : LockTrace sp a es b) (right : LockTrace sp b fs c) :
    LockTrace sp a (es ++ fs) c := by
  induction left with
  | nil => exact right
  | cons he hfg _ ih => exact .cons he hfg (ih right)

section LockTrace

open Family CallLog

variable {pub : Model.Public}

private theorem LockTrace.call (L : Local ep pub) (o : Origin pub.n)
    (nd : Goldilocks.NodeState (epbsAC (params L)))
    (t : Time) (c : (epbsAC (params L)).Call) :
    let a := Goldilocks.Node.acCall L.key nd t c
    LockTrace (params L) (logLists L.node.ac) (entries L o (a.1, [a.2])) (logLists a.1.ac) := by
  dsimp only [Goldilocks.Node.acCall, entries, List.map]
  exact .cons rfl (fun _ h => nomatch h) (.nil _)

private theorem LockTrace.release (L : Local ep pub) :
    LockTrace (params L) (logLists L.node.ac) [] (logLists (Family.release L).node.ac) := by
  unfold Family.release
  dsimp only
  split <;> exact .nil _

private theorem LockTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, LockTrace (params (state start)) (logLists (state b).node.ac) (f b a).2
      (logLists (state (f b a).1).node.ac)) :
    LockTrace (params (state start)) (logLists (state start).node.ac) (foldLog f start xs).2
      (logLists (state (foldLog f start xs).1).node.ac) := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      LockTrace (params (state start)) (logLists (state start).node.ac) u.2
        (logLists (state u.1).node.ac) →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      LockTrace (params (state start)) (logLists (state start).node.ac) out.2
        (logLists (state out.1).node.ac)
    from this _ (.nil _)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.append (hf u.1 a))

private theorem LockTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    LockTrace (params L) (logLists L.node.ac) (ingestLog L o ds origin).2
      (logLists (ingestLog L o ds origin).1.node.ac) := by
  classical
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    LockTrace (params L) (logLists L.node.ac) u.2 (logLists u.1.node.ac)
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
        have h : LockTrace (params S) (logLists S.node.ac) (entries S origin a)
            (logLists a.1.ac) := by
          dsimp only [a]
          unfold Goldilocks.Node.onBlock
          split
          · exact .nil _
          · split
            · exact .cons rfl (fun _ _ => rfl) (.nil _)
            · dsimp only [entries, Goldilocks.Node.acCall, List.map]
              apply LockTrace.cons
              · rfl
              · intro; exact fun _ => rfl
              · exact .cons rfl (fun _ h => nomatch h) (.nil _)
        split <;> exact h
      · exact .nil _
    · exact .nil _

private theorem LockTrace.retry (n : Nat) (L : Local ep pub) :
    LockTrace (params L) (logLists L.node.ac) (retryLog n L).2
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
      exact (LockTrace.ingest S x.1 x.2 _).append
        ((LockTrace.release A.1).append (ih (Family.release A.1)))

private theorem LockTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    LockTrace (params L) (logLists L.node.ac) (processLog L o ds origin).2
      (logLists (processLog L o ds origin).1.node.ac) := by
  unfold processLog
  exact LockTrace.fold id (noteProposals L o.parts ds) _ o.parts.reverse fun U x =>
    let A := ingestLog U x ds origin
    let R := Family.release A.1
    (LockTrace.ingest U x ds origin).append
      ((LockTrace.release A.1).append (LockTrace.retry R.pending.length R))

private theorem LockTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    LockTrace (params L) (logLists L.node.ac) (recordOwnLog L o ds d).2
      (logLists (recordOwnLog L o ds d).1.node.ac) := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : LockTrace (params L) (logLists L.node.ac) (A.2 ++ B.2) (logLists B.1.node.ac) :=
    (LockTrace.ingest (noteProposals L [o] ds) o ds _).append
      ((LockTrace.release A.1).append (LockTrace.retry _ R))
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    LockTrace (params L) (logLists L.node.ac) u.2 (logLists u.1.node.ac)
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
      exact (h.append (LockTrace.call B.1 (.own d o false) _ _ c)).append
        (LockTrace.retry (if L.atTick then 0 else U.pending.length) U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem LockTrace.act (L : Local ep pub) (d : Duty) :
    LockTrace (params L) (logLists L.node.ac) (actLog L d).2
      (logLists (actLog L d).1.1.node.ac) := by
  classical
  cases d with
  | retry => exact LockTrace.retry _ L
  | receive t =>
    exact LockTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => LockTrace.process U x.1 x.2 (.duty (.receive t)))
  | tick t => exact LockTrace.call L (.duty (.tick t)) _ t .tick
  | release => exact LockTrace.release L
  | offer s =>
    let trace (u : Local ep pub × List (Family.Candidate pub.n)) :=
      LockTrace (params L) (logLists L.node.ac) [] (logLists u.1.node.ac)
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
      LockTrace (params L) (logLists L.node.ac) u.2 (logLists u.1.1.node.ac)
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
private theorem LockTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Model.protoOf (epbsFamily ep) r.1).Object) :
    LockTrace (params nd.st) (logLists nd.st.node.ac) (releaseAllLog r.2 y d nd cs).2
      (logLists (releaseAllLog r.2 y d nd cs).1.1.st.node.ac) := by
  induction cs generalizing nd with
  | nil => exact .nil _
  | cons c cs ih =>
    let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (params nd.st))) :=
      LockTrace (params nd.st) (logLists nd.st.node.ac) u.2 (logLists u.1.1.st.node.ac)
    change trace (releaseAllLog r.2 y d nd (c :: cs))
    rw [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (LockTrace.own nd.st c _ d).append
        (ih ⟨(recordOwnLog nd.st c (Model.digests r.2.hash c) d).1, nd.seen ++ [c]⟩)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih nd

private theorem LockTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    LockTrace (params nd.st) (logLists nd.st.node.ac) (dutyStepLog r.2 y nd d).2
      (logLists (dutyStepLog r.2 y nd d).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    LockTrace (params nd.st) (logLists nd.st.node.ac) u.2 (logLists u.1.1.st.node.ac)
  change trace (dutyStepLog r.2 y nd d)
  unfold dutyStepLog
  dsimp only
  split
  · exact (LockTrace.act nd.st d).append (LockTrace.releaseAll (r := r) y (some d)
      ⟨(actLog nd.st d).1.1, nd.seen⟩ _)
  · exact .nil _

private theorem LockTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    LockTrace (params nd.st) (logLists nd.st.node.ac) (runDutiesLog r.2 y nd ds).2
      (logLists (runDutiesLog r.2 y nd ds).1.1.st.node.ac) :=
  LockTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => LockTrace.duty y b.1 d)

private theorem LockTrace.tick (y : V) (nd : EngineNode ep r.1) (t : Time) :
    LockTrace (params nd.st) (logLists nd.st.node.ac) (tickLog r.2 nd y t).2
      (logLists (tickLog r.2 nd y t).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    LockTrace (params nd.st) (logLists nd.st.node.ac) u.2 (logLists u.1.1.st.node.ac)
  change trace (tickLog r.2 nd y t)
  unfold tickLog
  dsimp only
  split
  · let P := Model.protoOf (epbsFamily ep) r.1
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
    let out := (runDutiesLog r.2 y start (P.duties t)).1.1
    exact (LockTrace.duties (r := r) y start (P.duties t)).append
      (LockTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))
  · exact .nil _

private theorem LockTrace.deliver (y : V) (nd : EngineNode ep r.1)
    (o : (Model.protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    LockTrace (params nd.st) (logLists nd.st.node.ac) (deliverLog r.2 nd y o t).2
      (logLists (deliverLog r.2 nd y o t).1.1.st.node.ac) := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
  let out := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
  exact (LockTrace.duties (r := r) y start (P.deliverDuties t)).append
    (LockTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))

private theorem lockTrace_atCut (y : V) (j : Nat) :
    LockTrace (params (Reads.atCut r y j)) (logLists (Reads.atCut r y j).node.ac)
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
        exact LockTrace.tick (r := r) y _ t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | deliver v o t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← deliverLog_state]
        exact LockTrace.deliver (r := r) y _ o t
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

end LockTrace

private theorem LockTrace.fg_lists {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b)
    {e : LogEntry sp} (he : e ∈ es) {f} (hf : e.cut = .fg f) :
    logLists e.acPost = logLists e.acPre := by
  induction h with
  | nil => cases he
  | cons _ hfg _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact hfg _ hf
    · exact ih he

private theorem LockTrace.blocks_before {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b)
    (step : ∀ e ∈ es, (∀ x ∈ e.acPre.blocks, eraseBlock x.1 = x.1) →
      e.acPre.blocks ⊆ e.acPost.blocks ∧ ∀ x ∈ e.acPost.blocks, eraseBlock x.1 = x.1)
    (ha : ∀ x ∈ a.2.2, eraseBlock x.1 = x.1) {e : LogEntry sp} (he : e ∈ es) :
    a.2.2 ⊆ e.acPre.blocks ∧ ∀ x ∈ e.acPre.blocks, eraseBlock x.1 = x.1 := by
  induction h with
  | nil => cases he
  | @cons a f es ls hf _ _ ih =>
    have hb : a.2.2 = f.acPre.blocks := congrArg (fun z => z.2.2) hf
    rw [hb] at ha ⊢
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨List.Subset.refl _, ha⟩
    · obtain ⟨hkeep, hpost⟩ := step f (List.mem_cons_self ..) ha
      obtain ⟨hsub, hpre⟩ := ih (fun g hg => step g (List.mem_cons_of_mem _ hg)) hpost he
      exact ⟨fun _ hx => hsub (hkeep hx), hpre⟩

/-- The event-start AC block receipts survive into each logged call with their original stamps. -/
theorem blocks_before_entry (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : e ∈ eventLog r y j) :
    (Reads.atCut r y j).node.ac.blocks ⊆ (eraseState e.acPre).blocks := by
  let tr := lockTrace_atCut (r := r) y j
  obtain ⟨hsub, herased⟩ := tr.blocks_before (fun f hf hpre => by
    cases hc : f.cut with
    | fg g =>
      have hb : f.acPost.blocks = f.acPre.blocks :=
        congrArg (fun z => z.2.2) (tr.fg_lists hf hc)
      rw [hb]
      exact ⟨List.Subset.refl _, hpre⟩
    | ac ℓ =>
      obtain ⟨self, hr⟩ := eventLog_ac_step r hv hf hc
      by_cases hnr : ℓ.call ≠ .restart
      · obtain ⟨_, hkeep, hpost⟩ := AC.ob_step f.acPre ℓ.frame (evtTime r j) self ℓ.call hnr hpre
        rw [hr] at hkeep hpost
        exact ⟨fun _ hx => hkeep _ hx, fun x hx => (hpost x hx).1⟩
      · rw [not_ne_iff.mp hnr] at hr
        have hb : f.acPost.blocks = (eraseState f.acPre).blocks :=
          (congrArg (fun z => z.1.blocks) hr).symm
        rw [hb, AC.eraseState_blocks hpre]
        exact ⟨List.Subset.refl _, hpre⟩) (Family.blocks_erased hv y j) he
  rw [AC.eraseState_blocks herased]
  exact hsub

/-- Tallies prepended by a log entry, in the AC state's reverse chronological order. -/
def tallyDelta {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) : List (Tally sp.n) :=
  e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length)

theorem tallyDelta_eq {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) :
    tallyDelta e = e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
  rfl

private theorem LockTrace.tallies {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b)
    (step : ∀ e ∈ es, e.acPost.tallies = tallyDelta e ++ e.acPre.tallies) :
    b.2.1 = (es.reverse.flatMap tallyDelta) ++ a.2.1 := by
  induction h with
  | nil => rfl
  | @cons a e es ls he _ _ ih =>
    rw [ih (fun f hf => step f (List.mem_cons_of_mem _ hf)), List.reverse_cons,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    change es.reverse.flatMap tallyDelta ++ e.acPost.tallies = _
    rw [step e (List.mem_cons_self ..), congrArg (fun z => z.2.1) he]
    rfl

/-- Read every entry's newly prepended tallies in chronological order, both within and
across calls. The equality retains multiplicity, including repeated identical tallies. -/
theorem talliesAt_eq_eventLog (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    Reads.talliesAt r y j = (eventLog r y j).flatMap (fun e => (tallyDelta e).reverse) := by
  have tr := lockTrace_atCut (r := r) y j
  have step (e) (he : e ∈ eventLog r y j) :
      e.acPost.tallies = tallyDelta e ++ e.acPre.tallies := by
    suffices ∃ qs, e.acPost.tallies = qs ++ e.acPre.tallies by
      obtain ⟨qs, h⟩ := this
      unfold tallyDelta
      rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]
    cases hc : e.cut with
    | fg f => exact ⟨[], congrArg (fun z => z.2.1) (tr.fg_lists he hc)⟩
    | ac ℓ =>
      obtain ⟨self, hr⟩ := eventLog_ac_step r hv he hc
      by_cases hn : ℓ.call = .restart
      · rw [hn] at hr
        exact ⟨[], (congrArg (fun z => z.1.tallies) hr).symm⟩
      · obtain ⟨_, qs, hq, -⟩ := AC.tallies_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hn
        exact ⟨qs, (congrArg (fun z => z.1.tallies) hr).symm.trans hq⟩
  have h := tr.tallies step
  change (Reads.atCut r y (j + 1)).node.ac.tallies =
    (eventLog r y j).reverse.flatMap tallyDelta ++ (Reads.atCut r y j).node.ac.tallies at h
  unfold Reads.talliesAt
  dsimp only
  rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]
  generalize eventLog r y j = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, ih]

/-- A tally at an event cut has an exact indexed writer, and every entry-new tally
appears at that cut. -/
theorem mem_talliesAt_iff (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} : q ∈ Reads.talliesAt r y j ↔
    ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
      (eventLog r y j)[p]? = some e ∧ q ∈ tallyDelta e := by
  rw [talliesAt_eq_eventLog hv]
  constructor
  · intro h
    obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
    exact ⟨p, e, hp, List.mem_reverse.mp hq⟩
  · rintro ⟨p, e, he, hq⟩
    exact List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? he, List.mem_reverse.mpr hq⟩

theorem tallyDelta_ac {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta e) : ∃ ℓ, e.cut = .ac ℓ := by
  cases hc : e.cut with
  | ac ℓ => exact ⟨ℓ, rfl⟩
  | fg f =>
    have h : e.acPost.tallies = e.acPre.tallies :=
      congrArg (fun z => z.2.1) ((lockTrace_atCut y j).fg_lists (List.mem_of_getElem? he) hc)
    rw [tallyDelta_eq, h, Nat.sub_self, List.take_zero] at hq
    cases hq

/-- Walk backwards to the writing call, composing the consumer's lock-target relation. -/
private theorem LockTrace.writer {sp : Goldilocks.AC.ACParams} {R : Node → Node → Prop}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b)
    {wrote : LogEntry sp → Node → Prop}
    (step : ∀ e ∈ es, ∀ l ∈ e.acPost.locks,
      (∃ k ∈ e.acPre.locks, R l.target k.target) ∨ ∃ x, wrote e x ∧ R l.target x)
    (refl : ∀ x, R x x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    {l : Lock} (hl : l ∈ b.1) :
    (∃ k ∈ a.1, R l.target k.target) ∨ ∃ e ∈ es, ∃ x, wrote e x ∧ R l.target x := by
  induction h with
  | nil => exact Or.inl ⟨l, hl, refl _⟩
  | @cons a e es ls hae _ _ ih =>
    rcases ih (fun f hf => step f (List.mem_cons_of_mem _ hf)) hl with hw | hw
    · obtain ⟨k, hk, hpath⟩ := hw
      rcases step e (List.mem_cons_self ..) k hk with ⟨old, ho, hp⟩ | ⟨x, hx, hp⟩
      · exact Or.inl ⟨old, (congrArg Prod.fst hae).symm ▸ ho, trans hpath hp⟩
      · exact Or.inr ⟨e, List.mem_cons_self .., x, hx, trans hpath hp⟩
    · obtain ⟨f, hf, x, hx, hp⟩ := hw
      exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, x, hx, hp⟩

/-- Fold an indexed lock invariant forward along a trace, starting at index `q`. -/
private theorem LockTrace.forward {sp : Goldilocks.AC.ACParams} {P : Nat → List Lock → Prop}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b) (q : Nat) (h0 : P q a.1)
    (step : ∀ p e, es[p]? = some e → P (q + p) e.acPre.locks → P (q + p + 1) e.acPost.locks) :
    P (q + es.length) b.1 ∧ ∀ p e, es[p]? = some e → P (q + p) e.acPre.locks := by
  induction h generalizing q with
  | nil => exact ⟨h0, fun _ _ he => nomatch he⟩
  | @cons a e es ls hae _ _ ih =>
    have hpre : P q e.acPre.locks := by subst hae; exact h0
    have hq : ∀ p, q + 1 + p = q + (p + 1) := fun p => by omega
    obtain ⟨hend, hall⟩ := ih (q + 1) (step 0 e rfl hpre) fun p e' he' hp => by
      rw [hq p] at hp ⊢
      exact step (p + 1) e' he' hp
    refine ⟨by rw [List.length_cons, ← hq]; exact hend, fun p e' he' => ?_⟩
    cases p with
    | zero => cases he'; exact hpre
    | succ p => rw [← hq]; exact hall p e' he'

/-- Fold an indexed block-log invariant forward along a trace, starting at index `q`. -/
private theorem LockTrace.forwardBlocks {sp : Goldilocks.AC.ACParams}
    {P : Nat → List (Beacon sp.n × Time) → Prop}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b) (q : Nat) (h0 : P q a.2.2)
    (step : ∀ p e, es[p]? = some e → P (q + p) e.acPre.blocks → P (q + p + 1) e.acPost.blocks) :
    P (q + es.length) b.2.2 ∧ ∀ p e, es[p]? = some e → P (q + p) e.acPre.blocks := by
  induction h generalizing q with
  | nil => exact ⟨h0, fun _ _ he => nomatch he⟩
  | @cons a e es ls hae _ _ ih =>
    have hpre : P q e.acPre.blocks := by subst hae; exact h0
    have hq : ∀ p, q + 1 + p = q + (p + 1) := fun p => by omega
    obtain ⟨hend, hall⟩ := ih (q + 1) (step 0 e rfl hpre) fun p e' he' hp => by
      rw [hq p] at hp ⊢
      exact step (p + 1) e' he' hp
    refine ⟨by rw [List.length_cons, ← hq]; exact hend, fun p e' he' => ?_⟩
    cases p with
    | zero => cases he'; exact hpre
    | succ p => rw [← hq]; exact hall p e' he'

/-- Fold an indexed AC block-log invariant forward through an event's call log: it holds at
the start of the event, before every entry, and at the end of the event. -/
theorem eventLog_blocks_forward {y : V} {j : Nat}
    {P : Nat → List (Beacon (Fintype.card V) × Time) → Prop}
    (h0 : P 0 (Reads.atCut r y j).node.ac.blocks)
    (step : ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.blocks →
      P (p + 1) e.acPost.blocks) :
    P (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac.blocks ∧
      ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.blocks := by
  obtain ⟨hend, hall⟩ := (lockTrace_atCut y j).forwardBlocks (P := P) 0 h0
    fun p e he hp => by rw [Nat.zero_add] at hp ⊢; exact step p e he hp
  exact ⟨by rw [Nat.zero_add] at hend; exact hend,
    fun p e he => by have := hall p e he; rwa [Nat.zero_add] at this⟩

/-- **An entry's pre-state block receipts are the event start's, or stamped at the event.** -/
theorem entry_blocks_old (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e) :
    ∀ x ∈ e.acPre.blocks, x ∈ (Reads.atCut r y j).node.ac.blocks ∨ x.2 = evtTime r j := by
  refine ((eventLog_blocks_forward (r := r) (y := y) (j := j)
    (P := fun _ bs => (∀ x ∈ bs, eraseBlock x.1 = x.1) ∧
      ∀ x ∈ bs, x ∈ (Reads.atCut r y j).node.ac.blocks ∨ x.2 = evtTime r j)
    ⟨Family.blocks_erased hv y j, fun x hx => Or.inl hx⟩ fun p f hf ⟨hE, hO⟩ => ?_).2 p e he).2
  have hfm := List.mem_of_getElem? hf
  cases hc : f.cut with
  | fg g =>
    have hb : f.acPost.blocks = f.acPre.blocks :=
      congrArg (fun z => z.2.2) ((lockTrace_atCut y j).fg_lists hfm hc)
    rw [hb]
    exact ⟨hE, hO⟩
  | ac ℓ =>
    obtain ⟨self, hr⟩ := eventLog_ac_step r hv hfm hc
    by_cases hnr : ℓ.call ≠ .restart
    · obtain ⟨_, -, hpost⟩ := AC.ob_step f.acPre ℓ.frame (evtTime r j) self ℓ.call hnr hE
      rw [hr] at hpost
      refine ⟨fun x hx => (hpost x hx).1, fun x hx => ?_⟩
      rcases (hpost x hx).2 with h | h
      · exact hO x h
      · exact Or.inr h
    · rw [not_ne_iff.mp hnr] at hr
      have hb : f.acPost.blocks = (eraseState f.acPre).blocks :=
        (congrArg (fun z => z.1.blocks) hr).symm
      rw [hb, AC.eraseState_blocks hE]
      exact ⟨hE, hO⟩

/-- FG entries preserve the AC lock list. -/
theorem eventLog_fg_locks {y : V} {j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : e ∈ eventLog r y j) {f} (hf : e.cut = .fg f) : e.acPost.locks = e.acPre.locks :=
  congrArg Prod.fst ((lockTrace_atCut y j).fg_lists he hf)

/-- An end-of-event lock traces to the start of the event or an indexed writing call. -/
theorem eventLog_lock_writer {y : V} {j : Nat} {R : Node → Node → Prop}
    {wrote : LogEntry (Family.params (Reads.atCut r y j)) → Node → Prop}
    (step : ∀ e ∈ eventLog r y j, ∀ l ∈ e.acPost.locks,
      (∃ k ∈ e.acPre.locks, R l.target k.target) ∨ ∃ x, wrote e x ∧ R l.target x)
    (refl : ∀ x, R x x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    {l : Lock} (hl : l ∈ (Reads.atCut r y (j + 1)).node.ac.locks) :
    (∃ k ∈ (Reads.atCut r y j).node.ac.locks, R l.target k.target) ∨
      ∃ e ∈ eventLog r y j, ∃ x, wrote e x ∧ R l.target x :=
  (lockTrace_atCut y j).writer step refl trans hl

/-- Fold an indexed lock invariant forward through an event's call log: it holds at the
start of the event, before every entry, and at the end of the event. -/
theorem eventLog_locks_forward {y : V} {j : Nat} {P : Nat → List Lock → Prop}
    (h0 : P 0 (Reads.atCut r y j).node.ac.locks)
    (step : ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.locks →
      P (p + 1) e.acPost.locks) :
    P (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac.locks ∧
      ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.locks := by
  obtain ⟨hend, hall⟩ := (lockTrace_atCut y j).forward (P := P) 0 h0
    fun p e he hp => by rw [Nat.zero_add] at hp ⊢; exact step p e he hp
  exact ⟨by rw [Nat.zero_add] at hend; exact hend,
    fun p e he => by have := hall p e he; rwa [Nat.zero_add] at this⟩

/-- The lock invariant also holds after a prefix of an awake tick's duties. The prefix
log can be empty, and its endpoint need not itself emit a log entry. -/
theorem tickPre_locks_forward {y : V} {j : Nat} {t : Time} {pre post : List Duty}
    (he : r.2.events[j]? = some (.tick y t)) (hw : r.1.awake y t = true)
    (hd : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    {P : Nat → List Lock → Prop} (h0 : P 0 (Reads.atCut r y j).node.ac.locks)
    (step : ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.locks →
      P (p + 1) e.acPost.locks) :
    ∃ p, P p (Family.tickPre r y j t pre).1.st.node.ac.locks := by
  let start : CallLog.EngineNode ep r.1 :=
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
      (Model.mempool r.2.inbox y t), (r.2.stateBefore j y).seen⟩
  let front := CallLog.runDutiesLog r.2 y start pre
  have hprefix : ∃ tail, eventLog r y j = front.2 ++ tail := by
    simp only [eventLog, he, ↓reduceIte, CallLog.tickLog, hw, hd]
    change ∃ tail, (CallLog.runDutiesLog r.2 y start (pre ++ post)).2 ++ _ = front.2 ++ tail
    dsimp only [front]
    unfold CallLog.runDutiesLog CallLog.foldLog
    rw [List.foldl_append]
    generalize (pre.foldl _ _) = acc
    have accum {α β γ : Type} (f : β → α → β × List γ) (xs : List α) (nd : β)
        (es : List γ) : ∃ res, (xs.foldl (fun (b : β × List γ) a =>
          let u := f b.1 a; (u.1, b.2 ++ u.2)) (nd, es)).2 = es ++ res := by
      induction xs generalizing nd es with
      | nil => exact ⟨[], (List.append_nil _).symm⟩
      | cons d ds ih =>
        obtain ⟨res, hres⟩ := ih (f nd d).1 (es ++ (f nd d).2)
        exact ⟨_, hres.trans (List.append_assoc ..)⟩
    obtain ⟨res, hres⟩ := accum (fun b d =>
      let u := CallLog.dutyStepLog r.2 y b.1 d
      ((u.1.1, b.2 ++ u.1.2), u.2)) post acc.1 acc.2
    suffices ∀ tail, ∃ rest, _ ++ tail = acc.2 ++ rest from this _
    intro tail
    exact ⟨res ++ tail, (congrArg (· ++ tail) hres).trans (List.append_assoc ..)⟩
  have hend := ((LockTrace.duties (r := r) y start pre).forward (P := P) 0 h0
    fun p e hp hpre => by
      simp only [Nat.zero_add] at hpre ⊢
      apply step p e _ hpre
      obtain ⟨tail, htail⟩ := hprefix
      rw [htail, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).choose, hp]).1
  rw [Nat.zero_add, CallLog.runDutiesLog_state, ← Family.tickPre_eq] at hend
  exact ⟨_, hend⟩

end Consensus.EpbsGoldilocks

end
