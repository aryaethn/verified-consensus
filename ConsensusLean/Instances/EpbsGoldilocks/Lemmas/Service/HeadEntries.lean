module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes

/-! # The HEAD pool along a node's call log

The chronological call log of an event links the HEAD pools of consecutive entries, from the
cut before the event to the cut after it (`HeadTrace`, the log replay of `Sleepy/TallyIndex`
for the pool). Every entry other than a restart only grows the pool (`AC.headStep_step`), and a
restart is its event's only entry, so the pool after any logged entry is contained in the pool
after its event (`entry_heads_cut`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private def headList {n : Nat} (a : State n) := a.heads

/-- A chronological log fragment tracks the HEAD pool: unlogged changes to other AC fields,
such as installing a block's declaration, do not break a link. -/
private inductive HeadTrace (sp : Goldilocks.AC.ACParams) :
    Pool sp.n Node → List (LogEntry sp) → Pool sp.n Node → Prop
  | nil (ls) : HeadTrace sp ls [] ls
  | cons {a e es ls} : a = headList e.acPre →
      (∀ f, e.cut = .fg f → headList e.acPost = headList e.acPre) →
      HeadTrace sp (headList e.acPost) es ls →
      HeadTrace sp a (e :: es) ls

private theorem HeadTrace.append {sp : Goldilocks.AC.ACParams}
    {a b c} {es fs : List (LogEntry sp)}
    (left : HeadTrace sp a es b) (right : HeadTrace sp b fs c) :
    HeadTrace sp a (es ++ fs) c := by
  induction left with
  | nil => exact right
  | cons he hfg _ ih => exact .cons he hfg (ih right)

section HeadTrace

open Family CallLog

variable {pub : Model.Public}

private theorem HeadTrace.call (L : Local ep pub) (o : Origin pub.n)
    (nd : Goldilocks.NodeState (epbsAC (params L)))
    (t : Time) (c : (epbsAC (params L)).Call) :
    let a := Goldilocks.Node.acCall L.key nd t c
    HeadTrace (params L) (headList L.node.ac) (entries L o (a.1, [a.2])) (headList a.1.ac) := by
  dsimp only [Goldilocks.Node.acCall, entries, List.map]
  exact .cons rfl (fun _ h => nomatch h) (.nil _)

private theorem HeadTrace.release (L : Local ep pub) :
    HeadTrace (params L) (headList L.node.ac) [] (headList (Family.release L).node.ac) := by
  unfold Family.release
  dsimp only
  split <;> exact .nil _

private theorem HeadTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, HeadTrace (params (state start)) (headList (state b).node.ac) (f b a).2
      (headList (state (f b a).1).node.ac)) :
    HeadTrace (params (state start)) (headList (state start).node.ac) (foldLog f start xs).2
      (headList (state (foldLog f start xs).1).node.ac) := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      HeadTrace (params (state start)) (headList (state start).node.ac) u.2
        (headList (state u.1).node.ac) →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      HeadTrace (params (state start)) (headList (state start).node.ac) out.2
        (headList (state out.1).node.ac)
    from this _ (.nil _)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.append (hf u.1 a))

private theorem HeadTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    HeadTrace (params L) (headList L.node.ac) (ingestLog L o ds origin).2
      (headList (ingestLog L o ds origin).1.node.ac) := by
  classical
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    HeadTrace (params L) (headList L.node.ac) u.2 (headList u.1.node.ac)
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
        have h : HeadTrace (params S) (headList S.node.ac) (entries S origin a)
            (headList a.1.ac) := by
          dsimp only [a]
          unfold Goldilocks.Node.onBlock
          split
          · exact .nil _
          · split
            · exact .cons rfl (fun _ _ => rfl) (.nil _)
            · dsimp only [entries, Goldilocks.Node.acCall, List.map]
              apply HeadTrace.cons
              · rfl
              · intro; exact fun _ => rfl
              · exact .cons rfl (fun _ h => nomatch h) (.nil _)
        split <;> exact h
      · exact .nil _
    · exact .nil _

private theorem HeadTrace.retry (n : Nat) (L : Local ep pub) :
    HeadTrace (params L) (headList L.node.ac) (retryLog n L).2
      (headList (retryLog n L).1.node.ac) := by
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
      exact (HeadTrace.ingest S x.1 x.2 _).append
        ((HeadTrace.release A.1).append (ih (Family.release A.1)))

private theorem HeadTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    HeadTrace (params L) (headList L.node.ac) (processLog L o ds origin).2
      (headList (processLog L o ds origin).1.node.ac) := by
  unfold processLog
  exact HeadTrace.fold id (noteProposals L o.parts ds) _ o.parts.reverse fun U x =>
    let A := ingestLog U x ds origin
    let R := Family.release A.1
    (HeadTrace.ingest U x ds origin).append
      ((HeadTrace.release A.1).append (HeadTrace.retry R.pending.length R))

private theorem HeadTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    HeadTrace (params L) (headList L.node.ac) (recordOwnLog L o ds d).2
      (headList (recordOwnLog L o ds d).1.node.ac) := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : HeadTrace (params L) (headList L.node.ac) (A.2 ++ B.2) (headList B.1.node.ac) :=
    (HeadTrace.ingest (noteProposals L [o] ds) o ds _).append
      ((HeadTrace.release A.1).append (HeadTrace.retry _ R))
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    HeadTrace (params L) (headList L.node.ac) u.2 (headList u.1.node.ac)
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
      exact (h.append (HeadTrace.call B.1 (.own d o false) _ _ c)).append
        (HeadTrace.retry (if L.atTick then 0 else U.pending.length) U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem HeadTrace.act (L : Local ep pub) (d : Duty) :
    HeadTrace (params L) (headList L.node.ac) (actLog L d).2
      (headList (actLog L d).1.1.node.ac) := by
  classical
  cases d with
  | retry => exact HeadTrace.retry _ L
  | receive t =>
    exact HeadTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => HeadTrace.process U x.1 x.2 (.duty (.receive t)))
  | tick t => exact HeadTrace.call L (.duty (.tick t)) _ t .tick
  | release => exact HeadTrace.release L
  | offer s =>
    let trace (u : Local ep pub × List (Family.Candidate pub.n)) :=
      HeadTrace (params L) (headList L.node.ac) [] (headList u.1.node.ac)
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
      HeadTrace (params L) (headList L.node.ac) u.2 (headList u.1.1.node.ac)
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
private theorem HeadTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Model.protoOf (epbsFamily ep) r.1).Object) :
    HeadTrace (params nd.st) (headList nd.st.node.ac) (releaseAllLog r.2 y d nd cs).2
      (headList (releaseAllLog r.2 y d nd cs).1.1.st.node.ac) := by
  induction cs generalizing nd with
  | nil => exact .nil _
  | cons c cs ih =>
    let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (params nd.st))) :=
      HeadTrace (params nd.st) (headList nd.st.node.ac) u.2 (headList u.1.1.st.node.ac)
    change trace (releaseAllLog r.2 y d nd (c :: cs))
    rw [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (HeadTrace.own nd.st c _ d).append
        (ih ⟨(recordOwnLog nd.st c (Model.digests r.2.hash c) d).1, nd.seen ++ [c]⟩)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih nd

private theorem HeadTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    HeadTrace (params nd.st) (headList nd.st.node.ac) (dutyStepLog r.2 y nd d).2
      (headList (dutyStepLog r.2 y nd d).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    HeadTrace (params nd.st) (headList nd.st.node.ac) u.2 (headList u.1.1.st.node.ac)
  change trace (dutyStepLog r.2 y nd d)
  unfold dutyStepLog
  dsimp only
  split
  · exact (HeadTrace.act nd.st d).append (HeadTrace.releaseAll (r := r) y (some d)
      ⟨(actLog nd.st d).1.1, nd.seen⟩ _)
  · exact .nil _

private theorem HeadTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    HeadTrace (params nd.st) (headList nd.st.node.ac) (runDutiesLog r.2 y nd ds).2
      (headList (runDutiesLog r.2 y nd ds).1.1.st.node.ac) :=
  HeadTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => HeadTrace.duty y b.1 d)

private theorem HeadTrace.tick (y : V) (nd : EngineNode ep r.1) (t : Time) :
    HeadTrace (params nd.st) (headList nd.st.node.ac) (tickLog r.2 nd y t).2
      (headList (tickLog r.2 nd y t).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    HeadTrace (params nd.st) (headList nd.st.node.ac) u.2 (headList u.1.1.st.node.ac)
  change trace (tickLog r.2 nd y t)
  unfold tickLog
  dsimp only
  split
  · let P := Model.protoOf (epbsFamily ep) r.1
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
    let out := (runDutiesLog r.2 y start (P.duties t)).1.1
    exact (HeadTrace.duties (r := r) y start (P.duties t)).append
      (HeadTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))
  · exact .nil _

private theorem HeadTrace.deliver (y : V) (nd : EngineNode ep r.1)
    (o : (Model.protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    HeadTrace (params nd.st) (headList nd.st.node.ac) (deliverLog r.2 nd y o t).2
      (headList (deliverLog r.2 nd y o t).1.1.st.node.ac) := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
  let out := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
  exact (HeadTrace.duties (r := r) y start (P.deliverDuties t)).append
    (HeadTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))

private theorem headTrace_atCut (y : V) (j : Nat) :
    HeadTrace (params (Reads.atCut r y j)) (headList (Reads.atCut r y j).node.ac)
      (eventLog r y j) (headList (Reads.atCut r y (j + 1)).node.ac) := by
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
        exact HeadTrace.tick (r := r) y _ t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | deliver v o t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← deliverLog_state]
        exact HeadTrace.deliver (r := r) y _ o t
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

end HeadTrace
private theorem HeadTrace.fg_eq {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : HeadTrace sp a es b)
    {e : LogEntry sp} (he : e ∈ es) {f} (hf : e.cut = .fg f) :
    e.acPre.heads = e.acPost.heads := by
  induction h with
  | nil => cases he
  | cons _ hfg _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact (hfg _ hf).symm
    · exact ih he

private theorem HeadTrace.sub {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : HeadTrace sp a es b) (hmono : ∀ e ∈ es, ∀ x ∈ e.acPre.heads, x ∈ e.acPost.heads) :
    (∀ e ∈ es, ∀ x ∈ e.acPost.heads, x ∈ b) ∧ ∀ x ∈ a, x ∈ b := by
  induction h with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ h => h⟩
  | @cons a e es ls ha _ _ ih =>
    obtain ⟨ih1, ih2⟩ := ih fun e' he' => hmono e' (List.mem_cons_of_mem _ he')
    refine ⟨fun e' he' x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ih2 x hx
      · exact ih1 e' he' x hx
    · rw [ha] at hx
      exact ih2 x (hmono e List.mem_cons_self x hx)

private theorem HeadTrace.single {sp : Goldilocks.AC.ACParams} {a b} {e : LogEntry sp}
    (h : HeadTrace sp a [e] b) : e.acPost.heads = b := by
  cases h with
  | cons _ _ t => cases t; rfl

open Family in
/-- **The pool after a logged entry is in the pool after its event.** -/
theorem entry_heads_cut (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    ∀ x ∈ e.acPost.heads, x ∈ (Reads.atCut r y (k + 1)).node.ac.heads := by
  have tr := headTrace_atCut (r := r) y k
  have other : (∀ ev, r.2.events[k]? = some ev → ev.node ≠ y) → False := fun h => by
    obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := k) h
    rw [h2] at he
    cases he
  have mono (hres : ∀ e ∈ eventLog r y k, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart) :
      ∀ e ∈ eventLog r y k, ∀ x ∈ e.acPre.heads, x ∈ e.acPost.heads := by
    intro e' he' x hx
    cases hc : e'.cut with
    | fg f => exact (tr.fg_eq he' hc) ▸ hx
    | ac ℓ =>
      obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he' hc
      have hs := (AC.headStep_step e'.acPre ℓ.frame (evtTime r k) self ℓ.call
        (hres e' he' ℓ hc)).1
      rw [hstep] at hs
      exact (AC.headStep_iff.mp hs).1 x hx
  cases hev : r.2.events[k]? with
  | none => exact (other fun ev h => by simp [hev] at h).elim
  | some ev =>
    have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := by
      have := (hv.in_horizon _ (List.getElem_mem hkl)).1
      rwa [(List.getElem?_eq_some_iff.mp hev).2] at this
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        subst hn'
        have hF := HeadFrame.event w ht0 (Or.inl hev)
        exact (tr.sub (mono hF.nores)).1 e he
      | deliver w o t =>
        have hn' : w = y := hn
        subst hn'
        have hF := HeadFrame.event w ht0 (Or.inr ⟨o, hev⟩)
        exact (tr.sub (mono hF.nores)).1 e he
      | restart w t =>
        have hn' : w = y := hn
        subst hn'
        have hlog : eventLog r w k =
            (CallLog.restartLog r.2 (r.2.stateBefore k w) w t).2 := by
          simp [eventLog, hev]
        rw [hlog] at tr he
        simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
          List.map_nil] at tr he
        rw [List.mem_singleton] at he
        subst he
        intro x hx
        rw [tr.single] at hx
        exact hx
    · exact (other fun ev' h => by rw [hev] at h; cases h; exact hn).elim

/-! ### Envelope receipts along the call log -/

private def envList {n : Nat} (a : State n) := (a.envelopes, a.observations)

/-- A chronological log fragment tracks the envelope receipts: unlogged changes to other AC
fields, such as installing a block's declaration, do not break a link. -/
private inductive EnvTrace (sp : Goldilocks.AC.ACParams) :
    List (Envelope sp.n × Time) × List (SampleObs × Time) → List (LogEntry sp) →
      List (Envelope sp.n × Time) × List (SampleObs × Time) → Prop
  | nil (ls) : EnvTrace sp ls [] ls
  | cons {a e es ls} : a = envList e.acPre →
      (∀ f, e.cut = .fg f → envList e.acPost = envList e.acPre) →
      EnvTrace sp (envList e.acPost) es ls →
      EnvTrace sp a (e :: es) ls

private theorem EnvTrace.append {sp : Goldilocks.AC.ACParams}
    {a b c} {es fs : List (LogEntry sp)}
    (left : EnvTrace sp a es b) (right : EnvTrace sp b fs c) :
    EnvTrace sp a (es ++ fs) c := by
  induction left with
  | nil => exact right
  | cons he hfg _ ih => exact .cons he hfg (ih right)

section EnvTrace

open Family CallLog

variable {pub : Model.Public}

private theorem EnvTrace.call (L : Local ep pub) (o : Origin pub.n)
    (nd : Goldilocks.NodeState (epbsAC (params L)))
    (t : Time) (c : (epbsAC (params L)).Call) :
    let a := Goldilocks.Node.acCall L.key nd t c
    EnvTrace (params L) (envList L.node.ac) (entries L o (a.1, [a.2])) (envList a.1.ac) := by
  dsimp only [Goldilocks.Node.acCall, entries, List.map]
  exact .cons rfl (fun _ h => nomatch h) (.nil _)

private theorem EnvTrace.release (L : Local ep pub) :
    EnvTrace (params L) (envList L.node.ac) [] (envList (Family.release L).node.ac) := by
  unfold Family.release
  dsimp only
  split <;> exact .nil _

private theorem EnvTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, EnvTrace (params (state start)) (envList (state b).node.ac) (f b a).2
      (envList (state (f b a).1).node.ac)) :
    EnvTrace (params (state start)) (envList (state start).node.ac) (foldLog f start xs).2
      (envList (state (foldLog f start xs).1).node.ac) := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      EnvTrace (params (state start)) (envList (state start).node.ac) u.2
        (envList (state u.1).node.ac) →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      EnvTrace (params (state start)) (envList (state start).node.ac) out.2
        (envList (state out.1).node.ac)
    from this _ (.nil _)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.append (hf u.1 a))

private theorem EnvTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    EnvTrace (params L) (envList L.node.ac) (ingestLog L o ds origin).2
      (envList (ingestLog L o ds origin).1.node.ac) := by
  classical
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    EnvTrace (params L) (envList L.node.ac) u.2 (envList u.1.node.ac)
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
        have h : EnvTrace (params S) (envList S.node.ac) (entries S origin a)
            (envList a.1.ac) := by
          dsimp only [a]
          unfold Goldilocks.Node.onBlock
          split
          · exact .nil _
          · split
            · exact .cons rfl (fun _ _ => rfl) (.nil _)
            · dsimp only [entries, Goldilocks.Node.acCall, List.map]
              apply EnvTrace.cons
              · rfl
              · intro; exact fun _ => rfl
              · exact .cons rfl (fun _ h => nomatch h) (.nil _)
        split <;> exact h
      · exact .nil _
    · exact .nil _

private theorem EnvTrace.retry (n : Nat) (L : Local ep pub) :
    EnvTrace (params L) (envList L.node.ac) (retryLog n L).2
      (envList (retryLog n L).1.node.ac) := by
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
      exact (EnvTrace.ingest S x.1 x.2 _).append
        ((EnvTrace.release A.1).append (ih (Family.release A.1)))

private theorem EnvTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    EnvTrace (params L) (envList L.node.ac) (processLog L o ds origin).2
      (envList (processLog L o ds origin).1.node.ac) := by
  unfold processLog
  exact EnvTrace.fold id (noteProposals L o.parts ds) _ o.parts.reverse fun U x =>
    let A := ingestLog U x ds origin
    let R := Family.release A.1
    (EnvTrace.ingest U x ds origin).append
      ((EnvTrace.release A.1).append (EnvTrace.retry R.pending.length R))

private theorem EnvTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    EnvTrace (params L) (envList L.node.ac) (recordOwnLog L o ds d).2
      (envList (recordOwnLog L o ds d).1.node.ac) := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : EnvTrace (params L) (envList L.node.ac) (A.2 ++ B.2) (envList B.1.node.ac) :=
    (EnvTrace.ingest (noteProposals L [o] ds) o ds _).append
      ((EnvTrace.release A.1).append (EnvTrace.retry _ R))
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    EnvTrace (params L) (envList L.node.ac) u.2 (envList u.1.node.ac)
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
      exact (h.append (EnvTrace.call B.1 (.own d o false) _ _ c)).append
        (EnvTrace.retry (if L.atTick then 0 else U.pending.length) U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem EnvTrace.act (L : Local ep pub) (d : Duty) :
    EnvTrace (params L) (envList L.node.ac) (actLog L d).2
      (envList (actLog L d).1.1.node.ac) := by
  classical
  cases d with
  | retry => exact EnvTrace.retry _ L
  | receive t =>
    exact EnvTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => EnvTrace.process U x.1 x.2 (.duty (.receive t)))
  | tick t => exact EnvTrace.call L (.duty (.tick t)) _ t .tick
  | release => exact EnvTrace.release L
  | offer s =>
    let trace (u : Local ep pub × List (Family.Candidate pub.n)) :=
      EnvTrace (params L) (envList L.node.ac) [] (envList u.1.node.ac)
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
      EnvTrace (params L) (envList L.node.ac) u.2 (envList u.1.1.node.ac)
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
private theorem EnvTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Model.protoOf (epbsFamily ep) r.1).Object) :
    EnvTrace (params nd.st) (envList nd.st.node.ac) (releaseAllLog r.2 y d nd cs).2
      (envList (releaseAllLog r.2 y d nd cs).1.1.st.node.ac) := by
  induction cs generalizing nd with
  | nil => exact .nil _
  | cons c cs ih =>
    let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (params nd.st))) :=
      EnvTrace (params nd.st) (envList nd.st.node.ac) u.2 (envList u.1.1.st.node.ac)
    change trace (releaseAllLog r.2 y d nd (c :: cs))
    rw [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (EnvTrace.own nd.st c _ d).append
        (ih ⟨(recordOwnLog nd.st c (Model.digests r.2.hash c) d).1, nd.seen ++ [c]⟩)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih nd

private theorem EnvTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    EnvTrace (params nd.st) (envList nd.st.node.ac) (dutyStepLog r.2 y nd d).2
      (envList (dutyStepLog r.2 y nd d).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    EnvTrace (params nd.st) (envList nd.st.node.ac) u.2 (envList u.1.1.st.node.ac)
  change trace (dutyStepLog r.2 y nd d)
  unfold dutyStepLog
  dsimp only
  split
  · exact (EnvTrace.act nd.st d).append (EnvTrace.releaseAll (r := r) y (some d)
      ⟨(actLog nd.st d).1.1, nd.seen⟩ _)
  · exact .nil _

private theorem EnvTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    EnvTrace (params nd.st) (envList nd.st.node.ac) (runDutiesLog r.2 y nd ds).2
      (envList (runDutiesLog r.2 y nd ds).1.1.st.node.ac) :=
  EnvTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => EnvTrace.duty y b.1 d)

private theorem EnvTrace.tick (y : V) (nd : EngineNode ep r.1) (t : Time) :
    EnvTrace (params nd.st) (envList nd.st.node.ac) (tickLog r.2 nd y t).2
      (envList (tickLog r.2 nd y t).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    EnvTrace (params nd.st) (envList nd.st.node.ac) u.2 (envList u.1.1.st.node.ac)
  change trace (tickLog r.2 nd y t)
  unfold tickLog
  dsimp only
  split
  · let P := Model.protoOf (epbsFamily ep) r.1
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
    let out := (runDutiesLog r.2 y start (P.duties t)).1.1
    exact (EnvTrace.duties (r := r) y start (P.duties t)).append
      (EnvTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))
  · exact .nil _

private theorem EnvTrace.deliver (y : V) (nd : EngineNode ep r.1)
    (o : (Model.protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    EnvTrace (params nd.st) (envList nd.st.node.ac) (deliverLog r.2 nd y o t).2
      (envList (deliverLog r.2 nd y o t).1.1.st.node.ac) := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
  let out := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
  exact (EnvTrace.duties (r := r) y start (P.deliverDuties t)).append
    (EnvTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))

private theorem envTrace_atCut (y : V) (j : Nat) :
    EnvTrace (params (Reads.atCut r y j)) (envList (Reads.atCut r y j).node.ac)
      (eventLog r y j) (envList (Reads.atCut r y (j + 1)).node.ac) := by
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
        exact EnvTrace.tick (r := r) y _ t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | deliver v o t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← deliverLog_state]
        exact EnvTrace.deliver (r := r) y _ o t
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

end EnvTrace

private theorem EnvTrace.sub {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : EnvTrace sp a es b)
    (hmono : ∀ e ∈ es, ∀ x ∈ e.acPre.envelopes, x ∈ e.acPost.envelopes) :
    ∀ e ∈ es, ∀ x ∈ e.acPost.envelopes, x ∈ b.1 := by
  have key : ∀ {a b} {es : List (LogEntry sp)}, EnvTrace sp a es b →
      (∀ e ∈ es, ∀ x ∈ e.acPre.envelopes, x ∈ e.acPost.envelopes) →
      (∀ e ∈ es, ∀ x ∈ e.acPost.envelopes, x ∈ b.1) ∧ ∀ x ∈ a.1, x ∈ b.1 := by
    intro a b es h hmono
    induction h with
    | nil => exact ⟨fun _ h => (nomatch h), fun _ h => h⟩
    | @cons a e es ls ha hfg _ ih =>
      obtain ⟨ih1, ih2⟩ := ih fun e' he' => hmono e' (List.mem_cons_of_mem _ he')
      refine ⟨fun e' he' x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact ih2 x hx
        · exact ih1 e' he' x hx
      · rw [ha] at hx
        exact ih2 x (hmono e List.mem_cons_self x hx)
  exact (key h hmono).1

/-- Fold an indexed payload invariant forward along a traced log fragment. -/
private theorem EnvTrace.forward {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : EnvTrace sp a es b)
    {P : Nat → List (Envelope sp.n × Time) × List (SampleObs × Time) → Prop} :
    ∀ k, P k a → (∀ p e, es[p]? = some e → P (k + p) (envList e.acPre) →
      P (k + p + 1) (envList e.acPost)) →
    P (k + es.length) b ∧ ∀ p e, es[p]? = some e → P (k + p) (envList e.acPre) := by
  induction h with
  | nil => exact fun k h0 _ => ⟨by simpa using h0, fun p e he => by simp at he⟩
  | @cons a e es ls ha _ _ ih =>
    intro k h0 step
    have h1 : P (k + 1) (envList e.acPost) := step 0 e rfl (by rw [← ha]; simpa using h0)
    obtain ⟨hend, hall⟩ := ih (k + 1) h1 fun p e' he' hp => by
      have e1 : k + 1 + p = k + (p + 1) := by omega
      have e2 : k + 1 + p + 1 = k + (p + 1) + 1 := by omega
      rw [e2]; rw [e1] at hp
      exact step (p + 1) e' (by simpa using he') hp
    have hend' : P (k + (e :: es).length) ls := by
      rw [List.length_cons, show k + (es.length + 1) = k + 1 + es.length by omega]
      exact hend
    refine ⟨hend', fun p e' he' => ?_⟩
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he'
      subst he'
      rw [← ha]; simpa using h0
    | succ p =>
      have := hall p e' (by simpa using he')
      rwa [show k + 1 + p = k + (p + 1) by omega] at this

private theorem EnvTrace.fg_eq {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : EnvTrace sp a es b)
    {e : LogEntry sp} (he : e ∈ es) {f} (hf : e.cut = .fg f) :
    e.acPre.envelopes = e.acPost.envelopes := by
  induction h with
  | nil => cases he
  | cons _ hfg _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact (congrArg Prod.fst (hfg _ hf)).symm
    · exact ih he

private theorem EnvTrace.fg_obs {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : EnvTrace sp a es b)
    {e : LogEntry sp} (he : e ∈ es) {f} (hf : e.cut = .fg f) :
    e.acPre.observations = e.acPost.observations := by
  induction h with
  | nil => cases he
  | cons _ hfg _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact (congrArg Prod.snd (hfg _ hf)).symm
    · exact ih he

private theorem receive_envelopes_sub {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time)
    (m : Message sp.n) : ∀ x ∈ A.envelopes, x ∈ (AC.receive sp A t m).envelopes := by
  intro x hx
  cases m <;> simp only [AC.receive] <;> (try split) <;>
    first | exact hx | exact List.mem_cons_of_mem _ hx

/-- **Every AC call keeps the envelope receipts.** -/
theorem acStep_envelopes_sub {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    ∀ x ∈ A.envelopes, x ∈ ((epbsAC sp).step self A Φ t c).1.envelopes := by
  classical
  intro x hx
  cases c with
  | tick =>
    change x ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t self).1.envelopes
    rw [tick_envelopes]; exact hx
  | proposal =>
    change x ∈ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.envelopes
    unfold AC.proposal
    dsimp only
    split
    · exact hx
    · exact hx
  | toFG => exact hx
  | message m =>
    change x ∈ (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.envelopes
    rw [tryHead_envelopes, optimistic_envelopes]
    exact receive_envelopes_sub _ t m x hx
  | block B =>
    change x ∈ (AC.tryHead sp (AC.optimistic sp
      (if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.envelopes
    rw [tryHead_envelopes, optimistic_envelopes]
    split <;> exact hx
  | restart => exact hx

open Family in
/-- **The envelope receipts after a logged entry are in those after its event.** -/
theorem entry_envelopes_cut (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    ∀ x ∈ e.acPost.envelopes, x ∈ (Reads.atCut r y (k + 1)).node.ac.envelopes := by
  have tr := envTrace_atCut (r := r) y k
  refine tr.sub (fun e' he' x hx => ?_) e he
  cases hc : e'.cut with
  | fg f => exact (tr.fg_eq he' hc) ▸ hx
  | ac ℓ =>
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he' hc
    have := acStep_envelopes_sub self e'.acPre ℓ.frame (evtTime r k) ℓ.call x hx
    rw [hstep] at this
    exact this

/-- **Fold an indexed payload invariant forward through an event's call log**: an invariant of
the envelope receipts and sampling observations that holds at the start of the event and is kept
by every logged entry holds before every entry and at the end of the event. Unlogged changes
between entries touch neither pool. -/
theorem eventLog_payload_forward (y : V) (j : Nat)
    {P : Nat → List (Envelope (Fintype.card V) × Time) → List (SampleObs × Time) → Prop}
    (h0 : P 0 (Reads.atCut r y j).node.ac.envelopes (Reads.atCut r y j).node.ac.observations)
    (step : ∀ p e, (eventLog r y j)[p]? = some e →
      P p e.acPre.envelopes e.acPre.observations →
      P (p + 1) e.acPost.envelopes e.acPost.observations) :
    P (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac.envelopes
        (Reads.atCut r y (j + 1)).node.ac.observations ∧
      ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.envelopes e.acPre.observations := by
  have h := (envTrace_atCut (r := r) y j).forward (P := fun k pr => P k pr.1 pr.2) 0 h0
    (fun p e he hp => by
      simp only [envList, Nat.zero_add] at hp ⊢
      exact step p e he hp)
  simp only [envList, Nat.zero_add] at h
  exact h

/-- **FG entries leave the envelope receipts and sampling observations unchanged.** -/
theorem entry_fg_payload (y : V) {k : Nat} {e : LogEntry (Family.params (Reads.atCut r y k))}
    (he : e ∈ eventLog r y k) {f} (hf : e.cut = .fg f) :
    e.acPost.envelopes = e.acPre.envelopes ∧ e.acPost.observations = e.acPre.observations :=
  ⟨((envTrace_atCut (r := r) y k).fg_eq he hf).symm,
    ((envTrace_atCut (r := r) y k).fg_obs he hf).symm⟩

open Family in
/-- **Every logged entry keeps the envelope receipts and sampling observations.** -/
theorem entry_payload_step (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    (∀ x ∈ e.acPre.envelopes, x ∈ e.acPost.envelopes) ∧
      ∀ x ∈ e.acPre.observations, x ∈ e.acPost.observations := by
  have tr := envTrace_atCut (r := r) y k
  cases hc : e.cut with
  | fg f => exact ⟨fun x hx => (tr.fg_eq he hc) ▸ hx, fun x hx => (tr.fg_obs he hc) ▸ hx⟩
  | ac ℓ =>
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := acStep_envelopes_sub self e.acPre ℓ.frame (evtTime r k) ℓ.call x hx
      rw [hstep] at this
      exact this
    · by_cases hres : ℓ.call = .restart
      · have h := congrArg (fun z => z.1.observations) hstep
        rw [hres] at h
        exact h ▸ hx
      · have := AC.obs_step e.acPre ℓ.frame (evtTime r k) self ℓ.call hres x hx
        rw [hstep] at this
        exact this

open Family in
/-- **The cut's payload pools are kept up to every entry of the event**, and from an earlier
entry's pre-state to a later one's. -/
theorem payload_before_entry (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
      (eventLog r y j)[p]? = some e →
      (∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ e.acPre.envelopes) ∧
        ∀ x ∈ (Reads.atCut r y j).node.ac.observations, x ∈ e.acPre.observations :=
  (eventLog_payload_forward (r := r) y j
    (P := fun _ es os => (∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ es) ∧
      ∀ x ∈ (Reads.atCut r y j).node.ac.observations, x ∈ os)
    ⟨fun _ h => h, fun _ h => h⟩ fun _ _ he hp =>
      let hs := entry_payload_step hv y (List.mem_of_getElem? he)
      ⟨fun x hx => hs.1 x (hp.1 x hx), fun x hx => hs.2 x (hp.2 x hx)⟩).2

open Family in
/-- An earlier entry's pre-state payload pools are kept to every later entry's pre-state. -/
theorem payload_entry_mono (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) {p' : Nat}
    {e' : LogEntry (Family.params (Reads.atCut r y j))} (he' : (eventLog r y j)[p']? = some e') :
    ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
      (eventLog r y j)[p]? = some e → p' ≤ p →
      (∀ x ∈ e'.acPre.envelopes, x ∈ e.acPre.envelopes) ∧
        ∀ x ∈ e'.acPre.observations, x ∈ e.acPre.observations := by
  have hs' := entry_payload_step hv y (List.mem_of_getElem? he')
  have h := (eventLog_payload_forward (r := r) y j
    (P := fun k es os => p' < k → (∀ x ∈ e'.acPre.envelopes, x ∈ es) ∧
      ∀ x ∈ e'.acPre.observations, x ∈ os)
    (fun h => absurd h (Nat.not_lt_zero _)) fun k e he hp hk => by
      have hs := entry_payload_step hv y (List.mem_of_getElem? he)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact ⟨fun x hx => hs.1 x ((hp hlt).1 x hx), fun x hx => hs.2 x ((hp hlt).2 x hx)⟩
      · rw [he'] at he
        cases he
        exact hs).2
  intro p e he hle
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · exact h p e he hlt
  · rw [he'] at he
    cases he
    exact ⟨fun _ h => h, fun _ h => h⟩

end Consensus.EpbsGoldilocks

end
