module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Lemmas.Model.Objects

/-! # The HEAD, PTC and offer pools along a node's call log

The chronological call log of an event links the pools of consecutive entries, from the cut
before the event to the cut after it (`PoolTrace`, as `HeadTrace` in `Service/HeadEntries` for the
HEAD pool alone). Every AC call keeps the offers, and every call other than a restart keeps the
ballot pools, so the pools before an entry contain the pools at the event's cut
(`pools_before_entry`), the pools after an entry are in the pools after the event
(`entry_pools_cut`), and the pools grow from cut to cut while no restart intervenes
(`pools_cut_mono`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- The AC pools a later call reads (HEAD and PTC ballots and builder offers) and the restart
time. -/
private def poolList {n : Nat} (a : State n) := (a.heads, a.ptc, a.offers, a.restartTime)

/-- A chronological log fragment tracks the pools: unlogged changes to other AC fields,
such as installing a block's declaration, do not break a link. -/
private inductive PoolTrace (sp : Goldilocks.AC.ACParams) :
    Pool sp.n Node × PtcPool sp.n × List (Bid sp.n) × WithBot Time → List (LogEntry sp) →
      Pool sp.n Node × PtcPool sp.n × List (Bid sp.n) × WithBot Time → Prop
  | nil (ls) : PoolTrace sp ls [] ls
  | cons {a e es ls} : a = poolList e.acPre →
      (∀ f, e.cut = .fg f → poolList e.acPost = poolList e.acPre) →
      PoolTrace sp (poolList e.acPost) es ls →
      PoolTrace sp a (e :: es) ls

private theorem PoolTrace.append {sp : Goldilocks.AC.ACParams}
    {a b c} {es fs : List (LogEntry sp)}
    (left : PoolTrace sp a es b) (right : PoolTrace sp b fs c) :
    PoolTrace sp a (es ++ fs) c := by
  induction left with
  | nil => exact right
  | cons he hfg _ ih => exact .cons he hfg (ih right)

section PoolTrace

open Family CallLog

variable {pub : Model.Public}

private theorem PoolTrace.call (L : Local ep pub) (o : Origin pub.n)
    (nd : Goldilocks.NodeState (epbsAC (params L)))
    (t : Time) (c : (epbsAC (params L)).Call) :
    let a := Goldilocks.Node.acCall L.key nd t c
    PoolTrace (params L) (poolList L.node.ac) (entries L o (a.1, [a.2])) (poolList a.1.ac) := by
  dsimp only [Goldilocks.Node.acCall, entries, List.map]
  exact .cons rfl (fun _ h => nomatch h) (.nil _)

private theorem PoolTrace.release (L : Local ep pub) :
    PoolTrace (params L) (poolList L.node.ac) [] (poolList (Family.release L).node.ac) := by
  unfold Family.release
  dsimp only
  split <;> exact .nil _

private theorem PoolTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, PoolTrace (params (state start)) (poolList (state b).node.ac) (f b a).2
      (poolList (state (f b a).1).node.ac)) :
    PoolTrace (params (state start)) (poolList (state start).node.ac) (foldLog f start xs).2
      (poolList (state (foldLog f start xs).1).node.ac) := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      PoolTrace (params (state start)) (poolList (state start).node.ac) u.2
        (poolList (state u.1).node.ac) →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      PoolTrace (params (state start)) (poolList (state start).node.ac) out.2
        (poolList (state out.1).node.ac)
    from this _ (.nil _)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.append (hf u.1 a))

private theorem PoolTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    PoolTrace (params L) (poolList L.node.ac) (ingestLog L o ds origin).2
      (poolList (ingestLog L o ds origin).1.node.ac) := by
  classical
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    PoolTrace (params L) (poolList L.node.ac) u.2 (poolList u.1.node.ac)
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
        have h : PoolTrace (params S) (poolList S.node.ac) (entries S origin a)
            (poolList a.1.ac) := by
          dsimp only [a]
          unfold Goldilocks.Node.onBlock
          split
          · exact .nil _
          · split
            · exact .cons rfl (fun _ _ => rfl) (.nil _)
            · dsimp only [entries, Goldilocks.Node.acCall, List.map]
              apply PoolTrace.cons
              · rfl
              · intro; exact fun _ => rfl
              · exact .cons rfl (fun _ h => nomatch h) (.nil _)
        split <;> exact h
      · exact .nil _
    · exact .nil _

private theorem PoolTrace.retry (n : Nat) (L : Local ep pub) :
    PoolTrace (params L) (poolList L.node.ac) (retryLog n L).2
      (poolList (retryLog n L).1.node.ac) := by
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
      exact (PoolTrace.ingest S x.1 x.2 _).append
        ((PoolTrace.release A.1).append (ih (Family.release A.1)))

private theorem PoolTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    PoolTrace (params L) (poolList L.node.ac) (processLog L o ds origin).2
      (poolList (processLog L o ds origin).1.node.ac) := by
  unfold processLog
  exact PoolTrace.fold id (noteProposals L o.parts ds) _ o.parts.reverse fun U x =>
    let A := ingestLog U x ds origin
    let R := Family.release A.1
    (PoolTrace.ingest U x ds origin).append
      ((PoolTrace.release A.1).append (PoolTrace.retry R.pending.length R))

private theorem PoolTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    PoolTrace (params L) (poolList L.node.ac) (recordOwnLog L o ds d).2
      (poolList (recordOwnLog L o ds d).1.node.ac) := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : PoolTrace (params L) (poolList L.node.ac) (A.2 ++ B.2) (poolList B.1.node.ac) :=
    (PoolTrace.ingest (noteProposals L [o] ds) o ds _).append
      ((PoolTrace.release A.1).append (PoolTrace.retry _ R))
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    PoolTrace (params L) (poolList L.node.ac) u.2 (poolList u.1.node.ac)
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
      exact (h.append (PoolTrace.call B.1 (.own d o false) _ _ c)).append
        (PoolTrace.retry (if L.atTick then 0 else U.pending.length) U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem PoolTrace.act (L : Local ep pub) (d : Duty) :
    PoolTrace (params L) (poolList L.node.ac) (actLog L d).2
      (poolList (actLog L d).1.1.node.ac) := by
  classical
  cases d with
  | retry => exact PoolTrace.retry _ L
  | receive t =>
    exact PoolTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => PoolTrace.process U x.1 x.2 (.duty (.receive t)))
  | tick t => exact PoolTrace.call L (.duty (.tick t)) _ t .tick
  | release => exact PoolTrace.release L
  | offer s =>
    let trace (u : Local ep pub × List (Family.Candidate pub.n)) :=
      PoolTrace (params L) (poolList L.node.ac) [] (poolList u.1.node.ac)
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
      PoolTrace (params L) (poolList L.node.ac) u.2 (poolList u.1.1.node.ac)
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
private theorem PoolTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Model.protoOf (epbsFamily ep) r.1).Object) :
    PoolTrace (params nd.st) (poolList nd.st.node.ac) (releaseAllLog r.2 y d nd cs).2
      (poolList (releaseAllLog r.2 y d nd cs).1.1.st.node.ac) := by
  induction cs generalizing nd with
  | nil => exact .nil _
  | cons c cs ih =>
    let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (params nd.st))) :=
      PoolTrace (params nd.st) (poolList nd.st.node.ac) u.2 (poolList u.1.1.st.node.ac)
    change trace (releaseAllLog r.2 y d nd (c :: cs))
    rw [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (PoolTrace.own nd.st c _ d).append
        (ih ⟨(recordOwnLog nd.st c (Model.digests r.2.hash c) d).1, nd.seen ++ [c]⟩)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih nd

private theorem PoolTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    PoolTrace (params nd.st) (poolList nd.st.node.ac) (dutyStepLog r.2 y nd d).2
      (poolList (dutyStepLog r.2 y nd d).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    PoolTrace (params nd.st) (poolList nd.st.node.ac) u.2 (poolList u.1.1.st.node.ac)
  change trace (dutyStepLog r.2 y nd d)
  unfold dutyStepLog
  dsimp only
  split
  · exact (PoolTrace.act nd.st d).append (PoolTrace.releaseAll (r := r) y (some d)
      ⟨(actLog nd.st d).1.1, nd.seen⟩ _)
  · exact .nil _

private theorem PoolTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    PoolTrace (params nd.st) (poolList nd.st.node.ac) (runDutiesLog r.2 y nd ds).2
      (poolList (runDutiesLog r.2 y nd ds).1.1.st.node.ac) :=
  PoolTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => PoolTrace.duty y b.1 d)

private theorem PoolTrace.tick (y : V) (nd : EngineNode ep r.1) (t : Time) :
    PoolTrace (params nd.st) (poolList nd.st.node.ac) (tickLog r.2 nd y t).2
      (poolList (tickLog r.2 nd y t).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    PoolTrace (params nd.st) (poolList nd.st.node.ac) u.2 (poolList u.1.1.st.node.ac)
  change trace (tickLog r.2 nd y t)
  unfold tickLog
  dsimp only
  split
  · let P := Model.protoOf (epbsFamily ep) r.1
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
    let out := (runDutiesLog r.2 y start (P.duties t)).1.1
    exact (PoolTrace.duties (r := r) y start (P.duties t)).append
      (PoolTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))
  · exact .nil _

private theorem PoolTrace.deliver (y : V) (nd : EngineNode ep r.1)
    (o : (Model.protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    PoolTrace (params nd.st) (poolList nd.st.node.ac) (deliverLog r.2 nd y o t).2
      (poolList (deliverLog r.2 nd y o t).1.1.st.node.ac) := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
  let out := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
  exact (PoolTrace.duties (r := r) y start (P.deliverDuties t)).append
    (PoolTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))

private theorem poolTrace_atCut (y : V) (j : Nat) :
    PoolTrace (params (Reads.atCut r y j)) (poolList (Reads.atCut r y j).node.ac)
      (eventLog r y j) (poolList (Reads.atCut r y (j + 1)).node.ac) := by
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
        exact PoolTrace.tick (r := r) y _ t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | deliver v o t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← deliverLog_state]
        exact PoolTrace.deliver (r := r) y _ o t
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


end PoolTrace

/-- Pools of `P` contained in those of `Q`: all three, or the offers alone. -/
private def AllSub {n : Nat} (P Q : Pool n Node × PtcPool n × List (Bid n) × WithBot Time) : Prop :=
  (∀ x ∈ P.1, x ∈ Q.1) ∧ (∀ x ∈ P.2.1, x ∈ Q.2.1) ∧ ∀ x ∈ P.2.2.1, x ∈ Q.2.2.1

private theorem AllSub.refl {n : Nat} (P : Pool n Node × PtcPool n × List (Bid n) × WithBot Time) :
    AllSub P P := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem AllSub.trans {n : Nat}
    {P Q R : Pool n Node × PtcPool n × List (Bid n) × WithBot Time}
    (h : AllSub P Q) (h' : AllSub Q R) : AllSub P R :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx => h'.2.1 x (h.2.1 x hx),
    fun x hx => h'.2.2 x (h.2.2 x hx)⟩

private theorem PoolTrace.sub {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : PoolTrace sp a es b) (hmono : ∀ e ∈ es, AllSub (poolList e.acPre) (poolList e.acPost)) :
    (∀ e ∈ es, AllSub (poolList e.acPost) b) ∧ AllSub a b := by
  induction h with
  | nil => exact ⟨fun _ h => (nomatch h), AllSub.refl _⟩
  | @cons a e es ls ha _ _ ih =>
    obtain ⟨ih1, ih2⟩ := ih fun e' he' => hmono e' (List.mem_cons_of_mem _ he')
    refine ⟨fun e' he' => ?_, ?_⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ih2
      · exact ih1 e' he'
    · rw [ha]; exact (hmono e List.mem_cons_self).trans ih2

private theorem PoolTrace.before {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : PoolTrace sp a es b) (hmono : ∀ e ∈ es, AllSub (poolList e.acPre) (poolList e.acPost)) :
    ∀ e ∈ es, AllSub a (poolList e.acPre) := by
  induction h with
  | nil => exact fun _ h => (nomatch h)
  | @cons a e es ls ha _ _ ih =>
    have ih := ih fun e' he' => hmono e' (List.mem_cons_of_mem _ he')
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · rw [ha]; exact AllSub.refl _
    · rw [ha]; exact (hmono e List.mem_cons_self).trans (ih e' he')

private theorem PoolTrace.offers {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : PoolTrace sp a es b)
    (hmono : ∀ e ∈ es, ∀ x ∈ e.acPre.offers, x ∈ e.acPost.offers) :
    ∀ x ∈ a.2.2.1, x ∈ b.2.2.1 := by
  induction h with
  | nil => exact fun _ h => h
  | @cons a e es ls ha _ _ ih =>
    intro x hx
    rw [ha] at hx
    exact ih (fun e' he' => hmono e' (List.mem_cons_of_mem _ he')) x
      (hmono e List.mem_cons_self x hx)

private theorem PoolTrace.single {sp : Goldilocks.AC.ACParams} {a b} {e : LogEntry sp}
    (h : PoolTrace sp a [e] b) : a = poolList e.acPre ∧ poolList e.acPost = b := by
  cases h with
  | cons ha _ t => cases t; exact ⟨ha, rfl⟩

private theorem PoolTrace.fg_eq {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : PoolTrace sp a es b)
    {e : LogEntry sp} (he : e ∈ es) {f} (hf : e.cut = .fg f) :
    poolList e.acPost = poolList e.acPre := by
  induction h with
  | nil => cases he
  | cons _ hfg _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact hfg _ hf
    · exact ih he

/-- **Every AC call keeps the offers**, a restart included. -/
theorem acStep_offers_sub {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (A : State sp.n) (Φ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) :
    ∀ x ∈ A.offers, x ∈ ((epbsAC sp).step self A Φ t c).1.offers := by
  classical
  intro x hx
  cases c with
  | tick =>
    change x ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t self).1.offers
    rw [(offers_tick ..).1]; exact hx
  | proposal =>
    change x ∈ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.offers
    unfold AC.proposal
    dsimp only
    split <;> exact hx
  | toFG => exact hx
  | message m =>
    change x ∈ (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.offers
    rw [(offers_tryHead ..).1, (offers_optimistic ..).1]
    change x ∈ (eraseState A).offers at hx
    cases m <;> simp only [AC.receive] <;> (try split) <;>
      first | exact hx | exact List.mem_append_left _ hx
  | block B =>
    change x ∈ (AC.tryHead sp (AC.optimistic sp
      (if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.offers
    rw [(offers_tryHead ..).1, (offers_optimistic ..).1]
    split <;> exact hx
  | restart => exact hx

open Family in
private theorem entry_offers_step (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    ∀ x ∈ e.acPre.offers, x ∈ e.acPost.offers := by
  intro x hx
  cases hc : e.cut with
  | fg f =>
    have h2 : e.acPost.offers = e.acPre.offers :=
      congrArg (fun z => z.2.2.1) ((poolTrace_atCut (r := r) y k).fg_eq he hc)
    exact h2 ▸ hx
  | ac ℓ =>
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
    have := acStep_offers_sub self e.acPre ℓ.frame (evtTime r k) ℓ.call x hx
    rw [hstep] at this
    exact this

open Family in
private theorem entry_pools_step (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k)
    (hres : ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart) :
    AllSub (poolList e.acPre) (poolList e.acPost) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, entry_offers_step hv y he⟩
  · change x ∈ e.acPost.heads
    cases hc : e.cut with
    | fg f =>
      have h2 : e.acPost.heads = e.acPre.heads :=
        congrArg (fun z => z.1) ((poolTrace_atCut (r := r) y k).fg_eq he hc)
      exact h2 ▸ hx
    | ac ℓ =>
      obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
      have hs := (AC.headStep_step e.acPre ℓ.frame (evtTime r k) self ℓ.call (hres ℓ hc)).1
      rw [hstep] at hs
      exact (AC.headStep_iff.mp hs).1 x hx
  · change x ∈ e.acPost.ptc
    cases hc : e.cut with
    | fg f =>
      have h2 : e.acPost.ptc = e.acPre.ptc :=
        congrArg (fun z => z.2.1) ((poolTrace_atCut (r := r) y k).fg_eq he hc)
      exact h2 ▸ hx
    | ac ℓ =>
      obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
      have hs := (AC.ptc_step e.acPre ℓ.frame (evtTime r k) self ℓ.call (hres ℓ hc)).1
      rw [hstep] at hs
      exact hs x hx

open Family in
/-- The shape of an event's call log for a node: none, or a tick or delivery whose entries are
not restarts, or a restart whose only entry is the restart. -/
private theorem eventLog_cases (hv : (epbsSystem ep V).Valid r) (y : V) (k : Nat) :
    eventLog r y k = [] ∨
      (∀ e ∈ eventLog r y k, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart) ∨
      ∃ e, eventLog r y k = [e] := by
  cases hev : r.2.events[k]? with
  | none => exact Or.inl (atCut_succ_other (r := r) y (fun ev h => by simp [hev] at h)).2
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
        exact Or.inr (Or.inl (HeadFrame.event w ht0 (Or.inl hev)).nores)
      | deliver w o t =>
        have hn' : w = y := hn
        subst hn'
        exact Or.inr (Or.inl (HeadFrame.event w ht0 (Or.inr ⟨o, hev⟩)).nores)
      | restart w t =>
        have hn' : w = y := hn
        subst hn'
        refine Or.inr (Or.inr ?_)
        simp only [eventLog, hev, ite_true, CallLog.restartLog, CallLog.entries,
          Goldilocks.Node.restart, List.map_cons, List.map_nil]
        exact ⟨_, rfl⟩
    · exact Or.inl (atCut_succ_other (r := r) y
        (fun ev' h => by rw [hev] at h; cases h; exact hn)).2

/-- **The pools after a logged entry are in the pools after its event.** -/
theorem entry_pools_cut (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    (∀ x ∈ e.acPost.heads, x ∈ (Reads.atCut r y (k + 1)).node.ac.heads) ∧
      (∀ x ∈ e.acPost.ptc, x ∈ (Reads.atCut r y (k + 1)).node.ac.ptc) ∧
      ∀ x ∈ e.acPost.offers, x ∈ (Reads.atCut r y (k + 1)).node.ac.offers := by
  have tr := poolTrace_atCut (r := r) y k
  rcases eventLog_cases hv y k with h | h | ⟨e₀, h⟩
  · rw [h] at he; cases he
  · exact (tr.sub fun e' he' => entry_pools_step hv y he' (h e' he')).1 e he
  · rw [h] at tr he
    rw [List.mem_singleton] at he
    subst he
    obtain ⟨-, h2⟩ := tr.single
    simp only [poolList, Prod.mk.injEq] at h2
    obtain ⟨ha, hb, hc, -⟩ := h2
    rw [← ha, ← hb, ← hc]
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- **The pools at an event's cut are in the pools before each of its entries.** -/
theorem pools_before_entry (hv : (epbsSystem ep V).Valid r) (y : V) {j : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : e ∈ eventLog r y j) :
    (∀ x ∈ (Reads.atCut r y j).node.ac.heads, x ∈ e.acPre.heads) ∧
      (∀ x ∈ (Reads.atCut r y j).node.ac.ptc, x ∈ e.acPre.ptc) ∧
      ∀ x ∈ (Reads.atCut r y j).node.ac.offers, x ∈ e.acPre.offers := by
  have tr := poolTrace_atCut (r := r) y j
  rcases eventLog_cases hv y j with h | h | ⟨e₀, h⟩
  · rw [h] at he; cases he
  · exact tr.before (fun e' he' => entry_pools_step hv y he' (h e' he')) e he
  · rw [h] at tr he
    rw [List.mem_singleton] at he
    subst he
    obtain ⟨h2, -⟩ := tr.single
    simp only [poolList, Prod.mk.injEq] at h2
    obtain ⟨ha, hb, hc, -⟩ := h2
    rw [← ha, ← hb, ← hc]
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

open Family in
/-- **The pools grow from cut to cut**: the offers always, the ballot pools while no restart of
the node intervenes. -/
theorem pools_cut_mono (hv : (epbsSystem ep V).Valid r) (y : V) {k k' : Nat} (hk : k ≤ k') :
    (∀ x ∈ (Reads.atCut r y k).node.ac.offers, x ∈ (Reads.atCut r y k').node.ac.offers) ∧
      ((∀ n, k ≤ n → n < k' → ∀ t, r.2.events[n]? ≠ some (.restart y t)) →
        (∀ x ∈ (Reads.atCut r y k).node.ac.heads, x ∈ (Reads.atCut r y k').node.ac.heads) ∧
        ∀ x ∈ (Reads.atCut r y k).node.ac.ptc, x ∈ (Reads.atCut r y k').node.ac.ptc) := by
  induction k', hk using Nat.le_induction with
  | base => exact ⟨fun _ h => h, fun _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  | succ n hkn ih =>
    have tr := poolTrace_atCut (r := r) y n
    have hoff : ∀ x ∈ (Reads.atCut r y n).node.ac.offers,
        x ∈ (Reads.atCut r y (n + 1)).node.ac.offers :=
      tr.offers fun e he => entry_offers_step hv y he
    refine ⟨fun x hx => hoff x (ih.1 x hx), fun hnr => ?_⟩
    obtain ⟨ih1, ih2⟩ := ih.2 fun m h1 h2 => hnr m h1 (by omega)
    have hstep : (∀ x ∈ (Reads.atCut r y n).node.ac.heads,
          x ∈ (Reads.atCut r y (n + 1)).node.ac.heads) ∧
        ∀ x ∈ (Reads.atCut r y n).node.ac.ptc, x ∈ (Reads.atCut r y (n + 1)).node.ac.ptc := by
      cases hev : r.2.events[n]? with
      | none =>
        rw [(atCut_succ_other (r := r) y (fun ev h => by simp [hev] at h)).1]
        exact ⟨fun _ h => h, fun _ h => h⟩
      | some ev =>
        have hnl : n < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
        have ht0 : 0 ≤ ev.time := by
          have := (hv.in_horizon _ (List.getElem_mem hnl)).1
          rwa [(List.getElem?_eq_some_iff.mp hev).2] at this
        by_cases hn : ev.node = y
        · cases ev with
          | tick w t =>
            have hn' : w = y := hn
            subst hn'
            exact ⟨(HeadFrame.event w ht0 (Or.inl hev)).grow,
              (PtcFrame.event w ht0 (Or.inl hev)).pgrow⟩
          | deliver w o t =>
            have hn' : w = y := hn
            subst hn'
            exact ⟨(HeadFrame.event w ht0 (Or.inr ⟨o, hev⟩)).grow,
              (PtcFrame.event w ht0 (Or.inr ⟨o, hev⟩)).pgrow⟩
          | restart w t =>
            have hn' : w = y := hn
            subst hn'
            exact absurd hev (hnr n hkn (Nat.lt_succ_self n) t)
        · rw [(atCut_succ_other (r := r) y
            (fun ev' h => by rw [hev] at h; cases h; exact hn)).1]
          exact ⟨fun _ h => h, fun _ h => h⟩
    exact ⟨fun x hx => hstep.1 x (ih1 x hx), fun x hx => hstep.2 x (ih2 x hx)⟩

private theorem PoolTrace.fwd {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : PoolTrace sp a es b)
    {Q : Pool sp.n Node × PtcPool sp.n × List (Bid sp.n) × WithBot Time → Prop} (h0 : Q a)
    (step : ∀ e ∈ es, Q (poolList e.acPre) → Q (poolList e.acPost)) :
    ∀ e ∈ es, Q (poolList e.acPre) := by
  induction h with
  | nil => exact fun _ h => (nomatch h)
  | @cons a e es ls ha _ _ ih =>
    intro e' he'
    have hq : Q (poolList e.acPre) := ha ▸ h0
    rcases List.mem_cons.mp he' with rfl | he'
    · exact hq
    · exact ih (step e List.mem_cons_self hq)
        (fun e'' he'' => step e'' (List.mem_cons_of_mem _ he'')) e' he'

/-- **Fold an invariant of the ballot pools and the restart time forward through an event's call
log**: one that holds at the event's cut and is kept by every logged entry holds before every
entry. -/
theorem pools_forward (y : V) (j : Nat)
    {Q : Pool (Family.params (Reads.atCut r y j)).n Node →
      PtcPool (Family.params (Reads.atCut r y j)).n → WithBot Time → Prop}
    (h0 : Q (Reads.atCut r y j).node.ac.heads (Reads.atCut r y j).node.ac.ptc
      (Reads.atCut r y j).node.ac.restartTime)
    (step : ∀ e ∈ eventLog r y j, Q e.acPre.heads e.acPre.ptc e.acPre.restartTime →
      Q e.acPost.heads e.acPost.ptc e.acPost.restartTime) :
    ∀ e ∈ eventLog r y j, Q e.acPre.heads e.acPre.ptc e.acPre.restartTime :=
  (poolTrace_atCut (r := r) y j).fwd (Q := fun P => Q P.1 P.2.1 P.2.2.2) h0 step

/-- **FG entries keep the ballot pools and the restart time.** -/
theorem entry_fg_pools (y : V) {k : Nat} {e : LogEntry (Family.params (Reads.atCut r y k))}
    (he : e ∈ eventLog r y k) {f} (hf : e.cut = .fg f) :
    e.acPost.heads = e.acPre.heads ∧ e.acPost.ptc = e.acPre.ptc ∧
      e.acPost.restartTime = e.acPre.restartTime := by
  have h := (poolTrace_atCut (r := r) y k).fg_eq he hf
  exact ⟨congrArg (fun z => z.1) h, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2.2) h⟩

end Consensus.EpbsGoldilocks

end
