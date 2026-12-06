module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.QuietRelease
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint

/-! # The HEAD deadline clip is unreachable

`DeadlineClip` asks for the domain at an AC entry of an event at the HEAD deadline `ts(s) + Δ`
whose pre-state is joined and has not voted in slot `s`. No such entry follows the write: the
node's tick at the deadline is its first call at that time (ticks precede deliveries at one time,
and the tick duty is the tick's first logged call), and that tick moves the guard to `s` unless the
node is not joined; every later AC call at the same time keeps "not joined or voted `s`". The
only entry at which the guard can still be below `s` is the tick call itself, where a write needs
the node's own emission, so the node may HEAD. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private def vLists {n : Nat} (a : State n) : Int × WithBot Time := (a.voted, a.restartTime)

/-- A chronological log fragment tracks the HEAD guard and the restart time: unlogged changes to
other AC fields do not touch them (`TallyIndex`'s lock trace, for these two fields). -/
private inductive VTrace (sp : Goldilocks.AC.ACParams) :
    (Int × WithBot Time) → List (LogEntry sp) → (Int × WithBot Time) → Prop
  | nil (ls) : VTrace sp ls [] ls
  | cons {a e es ls} : a = vLists e.acPre →
      (∀ f, e.cut = .fg f → vLists e.acPost = vLists e.acPre) →
      VTrace sp (vLists e.acPost) es ls →
      VTrace sp a (e :: es) ls

private theorem VTrace.append {sp : Goldilocks.AC.ACParams}
    {a b c} {es fs : List (LogEntry sp)}
    (left : VTrace sp a es b) (right : VTrace sp b fs c) :
    VTrace sp a (es ++ fs) c := by
  induction left with
  | nil => exact right
  | cons he hfg _ ih => exact .cons he hfg (ih right)

section VTrace

open Family CallLog

variable {pub : Model.Public}

private theorem VTrace.call (L : Local ep pub) (o : Origin pub.n)
    (nd : Goldilocks.NodeState (epbsAC (params L)))
    (t : Time) (c : (epbsAC (params L)).Call) :
    let a := Goldilocks.Node.acCall L.key nd t c
    VTrace (params L) (vLists L.node.ac) (entries L o (a.1, [a.2])) (vLists a.1.ac) := by
  dsimp only [Goldilocks.Node.acCall, entries, List.map]
  exact .cons rfl (fun _ h => nomatch h) (.nil _)

private theorem VTrace.release (L : Local ep pub) :
    VTrace (params L) (vLists L.node.ac) [] (vLists (Family.release L).node.ac) := by
  unfold Family.release
  dsimp only
  split <;> exact .nil _

private theorem VTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, VTrace (params (state start)) (vLists (state b).node.ac) (f b a).2
      (vLists (state (f b a).1).node.ac)) :
    VTrace (params (state start)) (vLists (state start).node.ac) (foldLog f start xs).2
      (vLists (state (foldLog f start xs).1).node.ac) := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      VTrace (params (state start)) (vLists (state start).node.ac) u.2
        (vLists (state u.1).node.ac) →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      VTrace (params (state start)) (vLists (state start).node.ac) out.2
        (vLists (state out.1).node.ac)
    from this _ (.nil _)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.append (hf u.1 a))

private theorem VTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    VTrace (params L) (vLists L.node.ac) (ingestLog L o ds origin).2
      (vLists (ingestLog L o ds origin).1.node.ac) := by
  classical
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    VTrace (params L) (vLists L.node.ac) u.2 (vLists u.1.node.ac)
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
        have h : VTrace (params S) (vLists S.node.ac) (entries S origin a)
            (vLists a.1.ac) := by
          dsimp only [a]
          unfold Goldilocks.Node.onBlock
          split
          · exact .nil _
          · split
            · exact .cons rfl (fun _ _ => rfl) (.nil _)
            · dsimp only [entries, Goldilocks.Node.acCall, List.map]
              apply VTrace.cons
              · rfl
              · intro; exact fun _ => rfl
              · exact .cons rfl (fun _ h => nomatch h) (.nil _)
        split <;> exact h
      · exact .nil _
    · exact .nil _

private theorem VTrace.retry (n : Nat) (L : Local ep pub) :
    VTrace (params L) (vLists L.node.ac) (retryLog n L).2
      (vLists (retryLog n L).1.node.ac) := by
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
      exact (VTrace.ingest S x.1 x.2 _).append
        ((VTrace.release A.1).append (ih (Family.release A.1)))

private theorem VTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    VTrace (params L) (vLists L.node.ac) (processLog L o ds origin).2
      (vLists (processLog L o ds origin).1.node.ac) := by
  unfold processLog
  exact VTrace.fold id (noteProposals L o.parts ds) _ o.parts.reverse fun U x =>
    let A := ingestLog U x ds origin
    let R := Family.release A.1
    (VTrace.ingest U x ds origin).append
      ((VTrace.release A.1).append (VTrace.retry R.pending.length R))

private theorem VTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    VTrace (params L) (vLists L.node.ac) (recordOwnLog L o ds d).2
      (vLists (recordOwnLog L o ds d).1.node.ac) := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : VTrace (params L) (vLists L.node.ac) (A.2 ++ B.2) (vLists B.1.node.ac) :=
    (VTrace.ingest (noteProposals L [o] ds) o ds _).append
      ((VTrace.release A.1).append (VTrace.retry _ R))
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    VTrace (params L) (vLists L.node.ac) u.2 (vLists u.1.node.ac)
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
      exact (h.append (VTrace.call B.1 (.own d o false) _ _ c)).append
        (VTrace.retry (if L.atTick then 0 else U.pending.length) U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem VTrace.act (L : Local ep pub) (d : Duty) :
    VTrace (params L) (vLists L.node.ac) (actLog L d).2
      (vLists (actLog L d).1.1.node.ac) := by
  classical
  cases d with
  | retry => exact VTrace.retry _ L
  | receive t =>
    exact VTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => VTrace.process U x.1 x.2 (.duty (.receive t)))
  | tick t => exact VTrace.call L (.duty (.tick t)) _ t .tick
  | release => exact VTrace.release L
  | offer s =>
    let trace (u : Local ep pub × List (Family.Candidate pub.n)) :=
      VTrace (params L) (vLists L.node.ac) [] (vLists u.1.node.ac)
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
      VTrace (params L) (vLists L.node.ac) u.2 (vLists u.1.1.node.ac)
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
private theorem VTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Model.protoOf (epbsFamily ep) r.1).Object) :
    VTrace (params nd.st) (vLists nd.st.node.ac) (releaseAllLog r.2 y d nd cs).2
      (vLists (releaseAllLog r.2 y d nd cs).1.1.st.node.ac) := by
  induction cs generalizing nd with
  | nil => exact .nil _
  | cons c cs ih =>
    let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (params nd.st))) :=
      VTrace (params nd.st) (vLists nd.st.node.ac) u.2 (vLists u.1.1.st.node.ac)
    change trace (releaseAllLog r.2 y d nd (c :: cs))
    rw [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (VTrace.own nd.st c _ d).append
        (ih ⟨(recordOwnLog nd.st c (Model.digests r.2.hash c) d).1, nd.seen ++ [c]⟩)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih nd

private theorem VTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    VTrace (params nd.st) (vLists nd.st.node.ac) (dutyStepLog r.2 y nd d).2
      (vLists (dutyStepLog r.2 y nd d).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    VTrace (params nd.st) (vLists nd.st.node.ac) u.2 (vLists u.1.1.st.node.ac)
  change trace (dutyStepLog r.2 y nd d)
  unfold dutyStepLog
  dsimp only
  split
  · exact (VTrace.act nd.st d).append (VTrace.releaseAll (r := r) y (some d)
      ⟨(actLog nd.st d).1.1, nd.seen⟩ _)
  · exact .nil _

private theorem VTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    VTrace (params nd.st) (vLists nd.st.node.ac) (runDutiesLog r.2 y nd ds).2
      (vLists (runDutiesLog r.2 y nd ds).1.1.st.node.ac) :=
  VTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => VTrace.duty y b.1 d)

private theorem VTrace.tick (y : V) (nd : EngineNode ep r.1) (t : Time) :
    VTrace (params nd.st) (vLists nd.st.node.ac) (tickLog r.2 nd y t).2
      (vLists (tickLog r.2 nd y t).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    VTrace (params nd.st) (vLists nd.st.node.ac) u.2 (vLists u.1.1.st.node.ac)
  change trace (tickLog r.2 nd y t)
  unfold tickLog
  dsimp only
  split
  · let P := Model.protoOf (epbsFamily ep) r.1
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
    let out := (runDutiesLog r.2 y start (P.duties t)).1.1
    exact (VTrace.duties (r := r) y start (P.duties t)).append
      (VTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))
  · exact .nil _

private theorem VTrace.deliver (y : V) (nd : EngineNode ep r.1)
    (o : (Model.protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    VTrace (params nd.st) (vLists nd.st.node.ac) (deliverLog r.2 nd y o t).2
      (vLists (deliverLog r.2 nd y o t).1.1.st.node.ac) := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
  let out := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
  exact (VTrace.duties (r := r) y start (P.deliverDuties t)).append
    (VTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))

private theorem vTrace_atCut (y : V) (j : Nat) :
    VTrace (params (Reads.atCut r y j)) (vLists (Reads.atCut r y j).node.ac)
      (eventLog r y j) (vLists (Reads.atCut r y (j + 1)).node.ac) := by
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
        exact VTrace.tick (r := r) y _ t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | deliver v o t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← deliverLog_state]
        exact VTrace.deliver (r := r) y _ o t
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

end VTrace

private theorem VTrace.fg_lists {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : VTrace sp a es b)
    {e : LogEntry sp} (he : e ∈ es) {f} (hf : e.cut = .fg f) :
    vLists e.acPost = vLists e.acPre := by
  induction h with
  | nil => cases he
  | cons _ hfg _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact hfg _ hf
    · exact ih he

private theorem VTrace.forward {sp : Goldilocks.AC.ACParams} {P : Nat → Int × WithBot Time → Prop}
    {a b} {es : List (LogEntry sp)} (h : VTrace sp a es b) (q : Nat) (h0 : P q a)
    (step : ∀ p e, es[p]? = some e → P (q + p) (vLists e.acPre) → P (q + p + 1) (vLists e.acPost)) :
    P (q + es.length) b ∧ ∀ p e, es[p]? = some e → P (q + p) (vLists e.acPre) := by
  induction h generalizing q with
  | nil => exact ⟨h0, fun _ _ he => nomatch he⟩
  | @cons a e es ls hae _ _ ih =>
    have hpre : P q (vLists e.acPre) := by subst hae; exact h0
    have hq : ∀ p, q + 1 + p = q + (p + 1) := fun p => by omega
    obtain ⟨hend, hall⟩ := ih (q + 1) (step 0 e rfl hpre) fun p e' he' hp => by
      rw [hq p] at hp ⊢
      exact step (p + 1) e' he' hp
    refine ⟨by rw [List.length_cons, ← hq]; exact hend, fun p e' he' => ?_⟩
    cases p with
    | zero => cases he'; exact hpre
    | succ p => rw [← hq]; exact hall p e' he'

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The guard and restart time move at most to the clock's slot, and only a restart moves the
restart time. -/
private def GuardStep (sp : ACParams) (t : Time) (A B : State sp.n) : Prop :=
  (B.voted = A.voted ∨ B.voted = (sp.slot t : Int)) ∧ B.restartTime = A.restartTime

private theorem GuardStep.refl (t : Time) (A : State sp.n) : GuardStep sp t A A :=
  ⟨Or.inl rfl, rfl⟩

private theorem GuardStep.trans {t : Time} {A B C : State sp.n} (h : GuardStep sp t A B)
    (k : GuardStep sp t B C) : GuardStep sp t A C := by
  refine ⟨?_, k.2.trans h.2⟩
  rcases k.1 with k1 | k1
  · rw [k1]; exact h.1
  · exact Or.inr k1

private theorem optimistic_vr (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).voted = A.voted ∧
      (optimistic sp A Φ t).restartTime = A.restartTime := by
  classical
  constructor <;> (unfold optimistic record; dsimp only; split <;> split_ifs <;> rfl)

private theorem optimistic_guard (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    GuardStep sp t A (optimistic sp A Φ t) :=
  ⟨Or.inl (optimistic_vr A Φ t).1, (optimistic_vr A Φ t).2⟩

private theorem receive_vr (A : State sp.n) (t : Time) (m : Message sp.n) :
    (receive sp A t m).voted = A.voted ∧ (receive sp A t m).restartTime = A.restartTime := by
  constructor <;> (cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl)

private theorem receive_guard (A : State sp.n) (t : Time) (m : Message sp.n) :
    GuardStep sp t A (receive sp A t m) :=
  ⟨Or.inl (receive_vr A t m).1, (receive_vr A t m).2⟩

private theorem tryHead_guard (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    GuardStep sp t A (tryHead sp A Φ t self).1 := by
  rcases tryHead_cases A Φ t self with h | ⟨h1, h2⟩
  · rw [h]; exact GuardStep.refl t A
  · exact ⟨Or.inr h1, h2⟩

private theorem tick_guard (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    GuardStep sp t A (tick sp A Φ t self).1 := by
  classical
  unfold tick
  dsimp only
  split
  · exact GuardStep.refl t A
  split
  · exact tryHead_guard A Φ t self
  split
  · have hU : GuardStep sp t A
        (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact GuardStep.refl t A
      · refine ⟨Or.inl ?_, ?_⟩ <;>
          (unfold regular record; dsimp only; split <;> (try split_ifs) <;> rfl)
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · exact hU.trans ⟨Or.inl (receive_vr _ _ _).1, (receive_vr _ _ _).2⟩
    · exact hU
  · exact GuardStep.refl t A

/-- **Not joined, or voted in the slot**, read off the guard and the restart time. -/
def DeadlineGuard (sp : ACParams) (t : Time) (q : Int × WithBot Time) : Prop :=
  ¬ q.2 ≤ ((sp.ts ((sp.slot t : Int) - 1) : Time) : WithBot Time) ∨ q.1 = (sp.slot t : Int)

/-- Every AC call at time `t`, after the slot's start, keeps `DeadlineGuard`: a restart moves the
restart time to `t`, past the previous slot's start; other calls keep it and move the guard at
most to the slot. -/
theorem step_deadlineGuard (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n)
    {t : Time} (ht : sp.ts (sp.slot t) ≤ t) (call : (epbsAC sp).Call)
    (h : DeadlineGuard sp t (A.voted, A.restartTime)) :
    DeadlineGuard sp t (((epbsAC sp).step self A Φ t call).1.voted,
      ((epbsAC sp).step self A Φ t call).1.restartTime) := by
  classical
  have keep {B : State sp.n} (hB : GuardStep sp t A B) :
      DeadlineGuard sp t (B.voted, B.restartTime) := by
    rcases h with h | h
    · left; dsimp only at h ⊢; rw [hB.2]; exact h
    · right; dsimp only at h ⊢
      rcases hB.1 with h1 | h1
      · rw [h1]; exact h
      · exact h1
  have hE : GuardStep sp t A (eraseState A) := GuardStep.refl t A
  have msg (U : State sp.n) (hU : GuardStep sp t A U) :
      GuardStep sp t A (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t self).1 :=
    (hU.trans (optimistic_guard _ _ _)).trans (tryHead_guard _ _ _ _)
  cases call with
  | tick => exact keep (hE.trans (tick_guard _ _ _ _))
  | proposal =>
    apply keep
    change GuardStep sp t A (proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold proposal
    dsimp only
    split
    · exact hE
    · exact hE
  | toFG => exact keep hE
  | message m => exact keep (msg _ (hE.trans (receive_guard _ _ _)))
  | block B =>
    apply keep
    refine msg _ ?_
    split
    · exact hE
    · exact hE
  | restart =>
    left
    change ¬ ((t : WithBot Time) ≤ ((sp.ts ((sp.slot t : Int) - 1) : Time) : WithBot Time))
    rw [WithBot.coe_le_coe, not_le]
    exact lt_of_lt_of_le ((ProtocolBlocks.ts_lt_iff sp).mpr (by omega)) ht

/-- **The tick at the HEAD deadline sets the guard**, unless the node is not joined. -/
theorem tick_deadlineGuard (A : State sp.n) (Φ : Frame sp.n) {t : Time} (self : Fin sp.n)
    (hdl : t = sp.ts (sp.slot t) + sp.Δ) :
    DeadlineGuard sp t ((tick sp A Φ t self).1.voted, (tick sp A Φ t self).1.restartTime) := by
  classical
  unfold tick
  dsimp only
  split
  · rename_i hj
    exact Or.inl hj
  unfold tryHead
  dsimp only
  split
  · rename_i hg
    rcases hg with hg | hg | hg
    · exact Or.inl hg
    · exact Or.inr hg
    · exact absurd hdl (ne_of_gt hg)
  generalize walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  dsimp only
  split
  · rename_i hlt
    exact absurd hdl (ne_of_lt hlt.1)
  split
  · exact Or.inr rfl
  · right
    dsimp only
    rw [(optimistic_vr _ _ _).1, (receive_vr _ _ _).1]

/-- **An emission of the tick at the deadline needs the node's HEAD seat.** -/
theorem tick_emit_mayHead (A : State sp.n) (Φ : Frame sp.n) {t : Time} (self : Fin sp.n)
    (hdl : t = sp.ts (sp.slot t) + sp.Δ) {h : Em sp} (hh : h ∈ (tick sp A Φ t self).2) :
    A.mayHead (sp.slot t) := by
  classical
  unfold tick at hh
  dsimp only at hh
  split at hh
  · cases hh
  unfold tryHead at hh
  dsimp only at hh
  split at hh
  · cases hh
  generalize walk sp A Φ t false = w at hh
  obtain ⟨U, H, d⟩ := w
  dsimp only at hh
  split at hh
  · cases hh
  split at hh
  · cases hh
  · rename_i hm
    exact not_not.mp hm

/-- `tick_emit_mayHead` for the node-level tick call. -/
theorem onTick_emit_mayHead (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) {t : Time}
    (hdl : t = sp.ts (sp.slot t) + sp.Δ) {h : Em sp}
    (hh : h ∈ ((epbsAC sp).onTick self A Φ t).2) : A.mayHead (sp.slot t) :=
  tick_emit_mayHead (eraseState A) (eraseFrame Φ) self hdl hh

end AC

open AC in
/-- **`DeadlineGuard` across one logged call** of `y`'s event `j`, at the event's time after its
slot's start: FG calls keep the guard and the restart time, AC calls keep the guard
(`AC.step_deadlineGuard`). -/
private theorem entry_guard (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    (ht : (Family.params (Reads.atCut r y j)).ts
      ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ≤ evtTime r j)
    (h : DeadlineGuard (Family.params (Reads.atCut r y j)) (evtTime r j) (vLists e.acPre)) :
    DeadlineGuard (Family.params (Reads.atCut r y j)) (evtTime r j) (vLists e.acPost) := by
  have hmem := List.mem_of_getElem? he
  cases hc : e.cut with
  | fg f => rw [(vTrace_atCut y j).fg_lists hmem hc]; exact h
  | ac ℓ =>
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hc
    have := step_deadlineGuard self e.acPre ℓ.frame ht ℓ.call h
    rw [hstep] at this
    exact this

/-- **The log forward**, for a property of the guard and the restart time. -/
private theorem eventLog_vForward (y : V) (j : Nat) {P : Nat → Int × WithBot Time → Prop}
    (h0 : P 0 (vLists (Reads.atCut r y j).node.ac))
    (step : ∀ p e, (eventLog r y j)[p]? = some e → P p (vLists e.acPre) →
      P (p + 1) (vLists e.acPost)) :
    P (eventLog r y j).length (vLists (Reads.atCut r y (j + 1)).node.ac) ∧
      ∀ p e, (eventLog r y j)[p]? = some e → P p (vLists e.acPre) := by
  obtain ⟨hend, hall⟩ := (vTrace_atCut y j).forward (P := P) 0 h0
    fun p e he hp => by rw [Nat.zero_add] at hp ⊢; exact step p e he hp
  exact ⟨by rw [Nat.zero_add] at hend; exact hend,
    fun p e he => by have := hall p e he; rwa [Nat.zero_add] at this⟩

/-- **A logged call is in its node's tick, delivery or restart**; a restart's call is the AC
restart, which emits nothing. -/
private theorem entry_event {y : V} {i : Nat} {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : e ∈ eventLog r y i) :
    (∃ t, r.2.events[i]? = some (.tick y t)) ∨ (∃ o t, r.2.events[i]? = some (.deliver y o t)) ∨
      ((∃ t, r.2.events[i]? = some (.restart y t)) ∧
        ∀ ℓ, e.cut = .ac ℓ → ℓ.call = .restart ∧ ℓ.emits = []) := by
  unfold eventLog at he
  cases hev : r.2.events[i]? with
  | none => rw [hev] at he; cases he
  | some ev =>
    rw [hev] at he
    cases ev with
    | tick w t =>
      dsimp only at he
      split at he
      · rename_i hw; subst hw; exact Or.inl ⟨t, rfl⟩
      · cases he
    | deliver w o t =>
      dsimp only at he
      split at he
      · rename_i hw; subst hw; exact Or.inr (Or.inl ⟨o, t, rfl⟩)
      · cases he
    | restart w t =>
      dsimp only at he
      split at he
      · rename_i hw
        subst hw
        refine Or.inr (Or.inr ⟨⟨t, rfl⟩, fun ℓ hc => ?_⟩)
        simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart,
          Goldilocks.Node.acCall, List.map, List.mem_singleton] at he
        subst he
        cases hc
        exact ⟨rfl, rfl⟩
      · cases he

open AC in
/-- **After the tick at the HEAD deadline**, `DeadlineGuard` holds before every later logged call
of the tick event and at the next cut. -/
private theorem tick_event_guard (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {t : Time}
    (hk : r.2.events[k]? = some (.tick y t)) (haw : r.1.awake y t)
    (ht : (Family.params (Reads.atCut r y k)).ts
      ((Family.params (Reads.atCut r y k)).slot (evtTime r k)) ≤ evtTime r k)
    (hdl : evtTime r k = (Family.params (Reads.atCut r y k)).ts
      ((Family.params (Reads.atCut r y k)).slot (evtTime r k)) +
      (Family.params (Reads.atCut r y k)).Δ) :
    DeadlineGuard (Family.params (Reads.atCut r y k)) (evtTime r k)
        (vLists (Reads.atCut r y (k + 1)).node.ac) ∧
      ∀ p e, (eventLog r y k)[p]? = some e → 0 < p →
        DeadlineGuard (Family.params (Reads.atCut r y k)) (evtTime r k) (vLists e.acPre) := by
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hfirst := eventLog_tick_first r y k t hk haw hsel
  have htk : evtTime r k = t := by simp [evtTime, Model.Run.cutTime, hk]; rfl
  let P : Nat → Int × WithBot Time → Prop := fun q x =>
    0 < q → DeadlineGuard (Family.params (Reads.atCut r y k)) (evtTime r k) x
  have hstep : ∀ p e, (eventLog r y k)[p]? = some e → P p (vLists e.acPre) →
      P (p + 1) (vLists e.acPost) := by
    intro p e he hp _
    cases p with
    | zero =>
      rw [List.head?_eq_getElem?, he] at hfirst
      cases Option.some.inj hfirst
      rw [htk] at hdl ⊢
      exact tick_deadlineGuard _ _ _ hdl
    | succ p => exact entry_guard hv he ht (hp (Nat.succ_pos p))
  obtain ⟨hend, hall⟩ := eventLog_vForward (r := r) y k (P := P) (fun h => absurd h (by omega))
    hstep
  refine ⟨hend ?_, fun p e he hp => hall p e he hp⟩
  cases hl : eventLog r y k with
  | nil => rw [hl] at hfirst; cases hfirst
  | cons _ _ => simp

open AC in
/-- **`DeadlineGuard` across events at one time**, after the slot's start. -/
private theorem guard_between (hv : (epbsSystem ep V).Valid r) (y : V) {k a : Nat} {t : Time}
    (hka : k ≤ a) (htimes : ∀ j, k ≤ j → j < a → evtTime r j = t)
    (hts : (Family.params (Reads.atCut r y k)).ts
      ((Family.params (Reads.atCut r y k)).slot t) ≤ t)
    (h : DeadlineGuard (Family.params (Reads.atCut r y k)) t (vLists (Reads.atCut r y k).node.ac)) :
    DeadlineGuard (Family.params (Reads.atCut r y k)) t (vLists (Reads.atCut r y a).node.ac) := by
  induction a, hka using Nat.le_induction with
  | base => exact h
  | succ j hkj ih =>
    have hjt := htimes j hkj (Nat.lt_succ_self j)
    have ih' := ih fun i hi hij => htimes i hi (Nat.lt_succ_of_lt hij)
    have hts' : (Family.params (Reads.atCut r y j)).ts
        ((Family.params (Reads.atCut r y j)).slot (evtTime r j)) ≤ evtTime r j := by
      rw [hjt]; exact hts
    have := (eventLog_vForward (r := r) y j
      (P := fun _ x => DeadlineGuard (Family.params (Reads.atCut r y j)) (evtTime r j) x)
      (by rw [hjt]; exact ih') fun p e he hp => entry_guard hv he hts' hp).1
    rw [hjt] at this
    exact this

open AC in
/-- **The HEAD deadline clip is unreachable after a write.** For an AC entry `p` of `v`'s event
`a` that writes on an optimistic input (`OptimisticInput`: the node's own emission, or an inbound
message or block), by a node honest then, no later entry `p' ≥ p` of the event is at the HEAD
deadline with a joined pre-state that has not voted in the slot and may not HEAD: the node's tick
at the deadline came first and set the guard, or is this very entry, whose write needs the node's
own emission and so its HEAD seat. -/
theorem deadlineClip_of_write (hv : (epbsSystem ep V).Valid r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))}
    {U : State (Fintype.card V)} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hon : r.2.point.HonestAt v (evtTime r a)) (hU : OptimisticInput en ℓ (evtTime r a) U)
    (x : Node) : DeadlineClip r v a p x := by
  rw [deadlineClip_iff]
  intro p' e' ℓ' hpp he' hc' hm hj hdl hvot _ _
  exfalso
  have contra : ¬ DeadlineGuard (Family.params (Reads.atCut r v a)) (evtTime r a)
      (vLists e'.acPre) := by
    rintro (h | h)
    · exact h hj
    · exact hvot h
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hal : a < r.2.events.length := by
    by_contra h
    have hn : r.2.events[a]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [eventLog, hn] at he
  have h0 : 0 ≤ evtTime r a := hl.cutTime_zero ▸ hl.cutTime_mono 0 (a + 1) (Nat.zero_le _) hal
  have hts : (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ≤ evtTime r a :=
    (ProtocolBlocks.ts_le_iff_le_slot _ h0 _).mpr le_rfl
  -- a write is not in a restart
  have norestart : ∀ ℓ0 : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a))),
      ℓ = ℓ0 → ℓ0.call = .restart → ℓ0.emits = [] → False := by
    rintro _ rfl hcall hem
    rcases hU with ⟨h, hh, -⟩ | ⟨m, hm, -⟩ | ⟨B, hB, -⟩
    · rw [hem] at hh; cases hh
    · rw [hcall] at hm; cases hm
    · rw [hcall] at hB; cases hB
  rcases entry_event (List.mem_of_getElem? he') with ⟨t0, hev⟩ | ⟨o, t0, hev⟩ | ⟨⟨t0, hev⟩, -⟩
  · -- the write's own event is the tick at the deadline
    have htk : evtTime r a = t0 := by simp [evtTime, Model.Run.cutTime, hev]; rfl
    have haw : r.1.awake v t0 := hv.tick_awake v t0 (List.mem_of_getElem? hev)
    rcases Nat.eq_zero_or_pos p' with rfl | hp'
    · obtain rfl : p = 0 := by omega
      obtain rfl : en = e' := Option.some.inj (he.symm.trans he')
      have hsel : r.2.ownKey v ∈ r.2.sel .localDuty := by
        rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
        exact Finset.mem_univ _
      have hfirst := eventLog_tick_first r v a t0 hev haw hsel
      rw [List.head?_eq_getElem?, he] at hfirst
      have hen := Option.some.inj hfirst
      have hcut := congrArg LogEntry.cut hen
      have hpre := congrArg LogEntry.acPre hen
      rw [hc] at hcut
      have hℓ := Goldilocks.Cut.ac.inj hcut
      rcases hU with ⟨h, hh, -⟩ | ⟨m, hm', -⟩ | ⟨B, hB, -⟩
      · rw [hℓ] at hh
        dsimp only at hh
        rw [hpre] at hm
        dsimp only at hm
        rw [htk] at hm hdl
        exact hm (onTick_emit_mayHead _ _ _ hdl hh)
      · rw [hℓ] at hm'; cases hm'
      · rw [hℓ] at hB; cases hB
    · exact contra ((tick_event_guard hv hev haw hts hdl).2 p' e' he' hp')
  · -- a delivery at the deadline comes after the node's tick at the deadline
    have htd : evtTime r a = t0 := by simp [evtTime, Model.Run.cutTime, hev]; rfl
    have haw : r.1.awake v t0 := hv.deliver_awake v o t0 (List.mem_of_getElem? hev)
    have hin := hv.in_horizon _ (List.mem_of_getElem? hev)
    obtain ⟨k, hk⟩ := List.getElem?_of_mem (hv.tick_total v t0 hin.1 hin.2
      (htd ▸ hon) haw)
    have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
    have hka : k < a := by
      by_contra hak
      rcases Nat.lt_or_ge a k with hak' | hak'
      · have hs := List.pairwise_iff_getElem.mp hv.sorted a k hal hkl hak'
        rw [(List.getElem?_eq_some_iff.mp hev).2, (List.getElem?_eq_some_iff.mp hk).2] at hs
        rcases hs with hs | ⟨-, hs⟩
        · exact lt_irrefl _ hs
        · exact absurd hs (by simp [Model.Event.phase])
      · obtain rfl : a = k := by omega
        rw [hev] at hk; cases hk
    have htk : evtTime r k = t0 := by simp [evtTime, Model.Run.cutTime, hk]; rfl
    have hguard := (tick_event_guard hv hk haw (by rw [htk, ← htd]; exact hts)
      (by rw [htk, ← htd]; exact hdl)).1
    rw [htk, ← htd] at hguard
    have hmid := guard_between hv v (Nat.succ_le_of_lt hka) (t := evtTime r a)
      (fun j hj hja => le_antisymm (cutTime_le hv (by omega) (by omega)) (by
        have h1 : evtTime r k ≤ evtTime r j := cutTime_le hv (by omega) (by omega)
        rw [htk, ← htd] at h1
        exact h1))
      hts hguard
    have := (eventLog_vForward (r := r) v a
      (P := fun _ x => DeadlineGuard (Family.params (Reads.atCut r v a)) (evtTime r a) x)
      hmid fun p e he hp => entry_guard hv he hts hp).2 p' e' he'
    exact contra this
  · -- a write is not in a restart
    obtain ⟨-, hrs⟩ := ((entry_event (List.mem_of_getElem? he)).resolve_left
      (by rintro ⟨t1, h1⟩; rw [hev] at h1; cases h1)).resolve_left
      (by rintro ⟨o1, t1, h1⟩; rw [hev] at h1; cases h1)
    exact norestart ℓ rfl (hrs ℓ hc).1 (hrs ℓ hc).2

open AC in
/-- A later call at the optimistic writer's HEAD deadline cannot clip a lock: the
reader's deadline tick already set the guard, which persists across calls at that time. -/
theorem deadlineGuard_of_later_eq_write (hv : (epbsSystem ep V).Valid r)
    {v : V} {a p j p' : Nat} (haj : a < j) (hjl : j < r.2.events.length)
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))}
    {U : State (Fintype.card V)}
    (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hon : r.2.point.HonestAt v (evtTime r a)) (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hdl : let sp := Family.params (Reads.atCut r v a)
      evtTime r a = sp.ts (sp.slot (evtTime r a)) + sp.Δ)
    (htj : evtTime r j = evtTime r a)
    {en' : LogEntry (Family.params (Reads.atCut r v j))}
    (he' : (eventLog r v j)[p']? = some en') :
    ¬ joined (Family.params (Reads.atCut r v j)) (eraseState en'.acPre) (evtTime r j) ∨
      en'.acPre.voted = (Family.params (Reads.atCut r v j)).slot (evtTime r j) := by
  have hal := haj.trans hjl
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hts : (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ≤ evtTime r a :=
    (ProtocolBlocks.ts_le_iff_le_slot _
      (hl.cutTime_zero ▸ hl.cutTime_mono 0 (a + 1) (Nat.zero_le _) hal) _).mpr le_rfl
  obtain ⟨b, hba, hb⟩ : ∃ b ≤ a, r.2.events[b]? = some (.tick v (evtTime r a)) := by
    rcases entry_event (List.mem_of_getElem? he) with ⟨t, hev⟩ | ⟨o, t, hev⟩ | ⟨⟨t, hev⟩, hrs⟩
    · have ht : evtTime r a = t := by simp [evtTime, Model.Run.cutTime, hev]; rfl
      exact ⟨a, le_rfl, ht.symm ▸ hev⟩
    · have ht : evtTime r a = t := by simp [evtTime, Model.Run.cutTime, hev]; rfl
      have hin := hv.in_horizon _ (List.mem_of_getElem? hev)
      have haw := hv.deliver_awake v o t (List.mem_of_getElem? hev)
      obtain ⟨b, hb⟩ := List.getElem?_of_mem (hv.tick_total v t hin.1 hin.2 (ht ▸ hon) haw)
      refine ⟨b, le_of_not_gt fun hab => ?_, ht.symm ▸ hb⟩
      have hbl := (List.getElem?_eq_some_iff.mp hb).1
      have h := List.pairwise_iff_getElem.mp hv.sorted a b hal hbl hab
      rw [(List.getElem?_eq_some_iff.mp hev).2, (List.getElem?_eq_some_iff.mp hb).2] at h
      rcases h with h | ⟨-, h⟩
      · exact lt_irrefl _ h
      · exact absurd h (by simp [Model.Event.phase])
    · obtain ⟨hcall, hem⟩ := hrs ℓ hc
      rcases hU with ⟨h, hh, -⟩ | ⟨m, hm, -⟩ | ⟨B, hB, -⟩
      · rw [hem] at hh; cases hh
      · rw [hcall] at hm; cases hm
      · rw [hcall] at hB; cases hB
  have hbt : evtTime r b = evtTime r a := by
    unfold evtTime at *
    simp only [Model.Run.cutTime, hb]
    rfl
  have hg := (tick_event_guard hv hb (hv.tick_awake _ _ (List.mem_of_getElem? hb))
    (by rw [hbt]; exact hts) (by rw [hbt]; exact hdl)).1
  rw [hbt] at hg
  have hmid := guard_between hv v (show b + 1 ≤ j by omega) (t := evtTime r a)
    (fun f hbf hfj => le_antisymm
      ((hl.cutTime_mono (f + 1) (j + 1) (by omega) hjl).trans_eq htj)
      (hbt ▸ hl.cutTime_mono (b + 1) (f + 1) (by omega) (hfj.trans hjl))) hts hg
  have hjts : (Family.params (Reads.atCut r v j)).ts
      ((Family.params (Reads.atCut r v j)).slot (evtTime r j)) ≤ evtTime r j := htj.symm ▸ hts
  have hjg := (eventLog_vForward (r := r) v j
    (P := fun _ q => DeadlineGuard (Family.params (Reads.atCut r v j)) (evtTime r j) q)
    (htj.symm ▸ hmid) fun _ _ he hg => entry_guard hv he hjts hg).2 p' en' he'
  exact hjg

end Consensus.EpbsGoldilocks

end
