module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

@[expose] public section

namespace Consensus.EpbsGoldilocks

/-- Source of a component call. In particular a retry is not the direct admission of
the proposal that happened to unblock it. -/
inductive Origin (n : Nat) where
  | duty (d : Duty)
  | own (d : Option Duty) (o : Wire.Object n) (direct : Bool)
  | retry (o : Wire.Object n)
  | restart

structure LogEntry (sp : Goldilocks.AC.ACParams) where
  origin : Origin sp.n
  cut : Goldilocks.Cut (epbsAC sp)
  acPre : State sp.n
  acPost : State sp.n

namespace CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- All the handlers below return at most one AC cut, last. In particular an
accepted block first produces an FG cut with unchanged AC, then the AC write. -/
def entries (L : Local ep p) (o : Origin p.n)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :=
  r.2.map fun c => (⟨o, c, L.node.ac, match c with
    | .fg _ => L.node.ac | .ac _ => r.1.ac⟩ : LogEntry (params L))

open Classical in
noncomputable def ingestLog (L : Local ep p) (o : Object p.n)
    (digests : List (Item p.n × Nat)) (origin : Origin p.n) :
    Local ep p × List (LogEntry (params L)) :=
  if Forwarding o then (L, []) else
  if o ∈ L.seen then (L, []) else
  if futureSlot L o then (L, []) else
  if missingDependency L o then
    ({L with pending := if (o,digests) ∈ L.pending then L.pending else
      L.pending ++ [(o,digests)]}, [])
  else
  let L := {L with seen := o :: L.seen}
  match o.msg with
  | .data (.ac m) => if authentic o m then
      let L := {L with relay := if ∀ x, m ≠ .observation x then o :: L.relay else L.relay}
      let r := Goldilocks.Node.onMessage L.key L.node L.time m
      (publish L (some o) r, entries L origin r) else (L, [])
  | .data (.fg a) => if o.auth = .signed a.val .fg ∧ a.WellFormed then
      let r := Goldilocks.Node.onAttestation L.node a
      (transition {L with relay := o :: L.relay} r, entries L origin r) else (L, [])
  | .data _ => (L, [])
  | .item i => match o.auth, digests.lookup i with
    | .signed k (.proposer s), some digest =>
      let B := i.beacon ep.genesisRoot digest k
      let root := B.root
      if (L.node.fg.blocks root).isNone ∧ i.slot = s ∧ i.header.bid.slot = s ∧
          (∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
            (i.header.parentPayload = none ∨
              i.header.parentPayload = some P.acPayload.bid.digest)) ∧
          (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
            x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
          (i.header.bid.builder = k ∨ Family.backed o.parts (.bid i.header.bid)) then
        let held := i.header.heads.held.filter fun v => v.slot+1 = s
        let decl : Declaration p.n Node := ⟨held,i.header.heads.support ∩ held⟩
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations root decl}
        let L := {L with node := {L.node with ac := A}}
        let r := Goldilocks.Node.onBlock L.key L.node L.time B
        let U := publish L (some o) r
        let log := entries L origin r
        if U.node.fg.blocks root = some B then
          let certs := i.header.paymentEvidence.filterMap fun e => some (root,
            {e with votes := e.votes.filter fun w => Family.backed o.parts (.head w)})
          ({U with relay := o :: U.relay, certificates := certs ++ U.certificates, reservations :=
            if ep.eager L.key.val ∧ i.header.bid.builder = L.key ∧
                (U.reservations.lookup i.header.bid).isNone then
              U.reservations ++ [(i.header.bid,root)] else U.reservations}, log)
        else (U, log)
      else (L, [])
    | _,_ => (L, [])

theorem ingestLog_state (L : Local ep p) (o : Object p.n) (ds) (origin) :
    (ingestLog L o ds origin).1 = ingest L o ds := by
  classical
  unfold ingestLog ingest
  by_cases fwd : Forwarding o <;> simp only [fwd, ite_true, ite_false]
  by_cases seen : o ∈ L.seen <;> simp only [seen, ite_true, ite_false]
  by_cases fut : futureSlot L o <;> simp only [fut, ite_true, ite_false]
  by_cases dep : missingDependency L o <;> simp only [dep, ite_true, ite_false]
  cases hm : o.msg with
  | data b => cases b <;> simp only [apply_ite Prod.fst]
  | item i =>
    dsimp only
    cases ha : o.auth with
    | none => rfl
    | signed k role =>
      cases role <;> cases hd : ds.lookup i <;> try rfl
      simp only [apply_ite Prod.fst]

open Classical in
noncomputable def retryLog : (k : Nat) → (L : Local ep p) → Local ep p × List (LogEntry (params L))
  | 0, L => (L, [])
  | k+1, L => match L.pending.find? (fun (o,_) => decide (¬ missingDependency L o)) with
    | none => (L, [])
    | some e =>
      let r := ingestLog {L with pending := L.pending.erase e} e.1 e.2 (.retry e.1)
      let u := retryLog k (release r.1)
      (u.1, r.2 ++ u.2)

theorem retryLog_state (k : Nat) (L : Local ep p) : (retryLog k L).1 = retry k L := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    unfold retryLog retry
    split <;> rename_i h <;> simp only [h, ih, ingestLog_state]

/-- Accumulate entries in the same order as the original left fold. -/
def foldLog {α β γ : Type} (f : β → α → β × List γ) (start : β) (xs : List α) :=
  xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) (start, [])

theorem foldLog_state {α β γ : Type} (f : β → α → β × List γ) (g : β → α → β)
    (h : ∀ b a, (f b a).1 = g b a) (start : β) (xs : List α) :
    (foldLog f start xs).1 = xs.foldl g start := by
  suffices ∀ (r : β × List γ), (xs.foldl (fun (p : β × List γ) a =>
    let u := f p.1 a; (u.1, p.2 ++ u.2)) r).1 = xs.foldl g r.1 from this (start, [])
  induction xs with
  | nil => intro; rfl
  | cons a xs ih => intro r; rw [List.foldl_cons, ih, List.foldl_cons]; simp only [h]

noncomputable def processLog (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (origin : Origin p.n) : Local ep p × List (LogEntry (params L)) :=
  foldLog (fun u x =>
    let a := ingestLog u x ds origin
    let v := release a.1
    let b := retryLog v.pending.length v
    (b.1, a.2 ++ b.2)) (noteProposals L o.parts ds) o.parts.reverse

theorem processLog_state (L : Local ep p) (o : Object p.n) (ds origin) :
    (processLog L o ds origin).1 = process L o ds := by
  unfold processLog process
  apply foldLog_state
  intro u x
  simp only [retryLog_state, ingestLog_state]

open Classical in
noncomputable def recordOwnLog (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (d : Option Duty) : Local ep p × List (LogEntry (params L)) :=
  let a := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let v := release a.1
  let b := retryLog (if L.atTick then 0 else v.pending.length) v
  let U := b.1
  let log := a.2 ++ b.2
  match o.msg with
  | .data (.ac (.envelope e)) =>
    if e.signer = L.key ∧ authentic o (.envelope e) ∧
        (∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id) then
      let r := Goldilocks.Node.onMessage U.key U.node U.time
        (.observation ⟨e.slot,e.root,e.payload⟩)
      let V := publish U none r
      let c := retryLog (if L.atTick then 0 else V.pending.length) V
      (c.1, log ++ entries U (.own d o false) r ++ c.2) else (U, log)
  | _ => (U, log)

theorem recordOwnLog_state (L : Local ep p) (o : Object p.n) (ds d) :
    (recordOwnLog L o ds d).1 = recordOwn L o ds := by
  classical
  unfold recordOwnLog recordOwn
  dsimp only
  generalize he : ingestLog (noteProposals L [o] ds) o ds (.own d o true) = e
  have h₁ := ingestLog_state (noteProposals L [o] ds) o ds (.own d o true)
  rw [he] at h₁
  rw [← h₁]
  generalize hb : retryLog (if L.atTick then 0 else (release e.1).pending.length) (release e.1) = b
  have h₂ := retryLog_state (if L.atTick then 0 else (release e.1).pending.length) (release e.1)
  rw [hb] at h₂
  rw [← h₂]
  cases hm : o.msg with
  | item => rfl
  | data b =>
    cases b with
    | ac m => cases m <;> simp only [apply_ite Prod.fst, retryLog_state]
    | fg | forwarded | forward | messageForward => rfl

open Classical in
noncomputable def actLog (L : Local ep p) (d : Duty) :
    (Local ep p × List (Candidate p.n)) × List (LogEntry (params L)) :=
  match d with
  | .retry =>
    let r := retryLog L.pending.length L
    (({r.1 with outbox := [], forwards := []},
      r.1.outbox ++ r.1.forwards.map forwardCandidate), r.2)
  | .receive t =>
    let r := foldLog (fun (u : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
      processLog u x.1 x.2 (.duty d)) {L with time := t, inbox := []} L.inbox
    (({r.1 with outbox := [], forwards := []},
      r.1.outbox ++ r.1.forwards.map forwardCandidate), r.2)
  | .tick t =>
    let r := Goldilocks.Node.acCall L.key L.node t .tick
    let U := publish L none (r.1,[r.2])
    (({U with outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate),
      entries L (.duty d) (r.1,[r.2]))
  | .propose s =>
    let r := Goldilocks.Node.acProposal L.node L.time
    let log := entries L (.duty d) (r.1,[r.2.1])
    match r.2.2 with
    | none => (({L with node := r.1}, []), log)
    | some (choice,h) =>
      let evidence := AC.proposalEvidence (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time
      let i : Item p.n := ⟨parentRef ep.genesisRoot choice.head.root,s,L.node.ac.input,
        L.node.fg.proposalAttestations choice.head,{h with paymentEvidence := evidence}⟩
      (({L with node := r.1},[(.item i,L.seen.filter fun o => o.auth ≠ .none)]), log)
  | .offer _ | .release => (act L d, [])
  | .attest =>
    if ¬ (params L).toParams.IsPublic L.time then ((L, []), []) else
    let r := Goldilocks.Node.acToFG L.node L.time
    let log := entries L (.duty d) (r.1,[r.2.1])
    match r.2.2 with
    | none => (({L with node := r.1}, []), log)
    | some B =>
      let a := r.1.fg.attest r.1.record L.key B
      let e : LogEntry (params L) := ⟨.duty d, .fg (.attest B (a.map Prod.fst)), r.1.ac, r.1.ac⟩
      match a with
      | none => (({L with node := r.1}, []), log ++ [e])
      | some (att,record) =>
        (({L with node := {r.1 with record}},[(.data (.fg att),[])]), log ++ [e])

theorem actLog_state (L : Local ep p) (d : Duty) : (actLog L d).1 = act L d := by
  classical
  cases d with
  | tick | release | offer => rfl
  | retry =>
    exact congrArg (fun U : Local ep p =>
      ({U with outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate))
      (retryLog_state _ _)
  | receive t =>
    simp only [actLog, act]
    rw [foldLog_state _ (fun u (x : Object p.n × List (Item p.n × Nat)) => process u x.1 x.2)
      (fun u x => processLog_state u x.1 x.2 (.duty (.receive t)))]
  | propose s =>
    simp only [actLog, act]
    cases (Goldilocks.Node.acProposal L.node L.time).2.2 <;> rfl
  | attest =>
    simp only [actLog, act]
    by_cases h : (params L).toParams.IsPublic L.time <;> simp only [h, not_true_eq_false,
      not_false_eq_true, ite_true, ite_false]
    generalize Goldilocks.Node.acToFG L.node L.time = r
    rcases r with ⟨st,c,_|B⟩ <;> try rfl
    dsimp only
    cases st.fg.attest st.record L.key B <;> rfl

variable {V : Type} [Fintype V] {E : Env V}

abbrev EngineNode (ep : EpbsParams) (E : Env V) :=
  Model.Node (Model.protoOf (epbsFamily ep) E)

variable (ρ : Model.Run (epbsFamily ep) E)

noncomputable def releaseAllLog (y : V) (d : Option Duty) : (nd : EngineNode ep E) →
    List (Model.protoOf (epbsFamily ep) E).Object →
    (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
      List (LogEntry (params nd.st))
  | nd, [] => ((nd, []), [])
  | nd, c :: cs =>
    let P := Model.protoOf (epbsFamily ep) E
    if Model.releasable (P := P) nd.seen c && P.dependencies.ready (Model.closure nd.seen) c then
      let a := recordOwnLog nd.st c (Model.digests (P := P) ρ.hash c) d
      let r := releaseAllLog y d
        ⟨a.1, nd.seen ++ ([c] : List (Model.protoOf (epbsFamily ep) E).Object)⟩ cs
      ((r.1.1, c :: r.1.2), a.2 ++ r.2)
    else releaseAllLog y d nd cs

theorem releaseAllLog_state (y : V) (d) (nd : EngineNode ep E) (cs) :
    (releaseAllLog ρ y d nd cs).1 = Model.releaseAll _ ρ.hash (ρ.ownKey y) nd cs := by
  induction cs generalizing nd with
  | nil => rfl
  | cons c cs ih =>
    unfold releaseAllLog Model.releaseAll
    split <;> rename_i h <;> simp only [h, ite_true, ih]
    · erw [recordOwnLog_state]; rfl
    · exact ih nd

noncomputable def dutyStepLog (y : V) (nd : EngineNode ep E) (d : Duty) :=
  let P := Model.protoOf (epbsFamily ep) E
  if ρ.ownKey y ∈ ρ.sel (P.role d) then
    let a := actLog nd.st d
    let b := releaseAllLog ρ y (some d) ⟨a.1.1, nd.seen⟩ (ρ.signedCandidate y d a.1.2)
    (b.1, a.2 ++ b.2)
  else ((nd, []), [])

theorem dutyStepLog_state (y : V) (nd : EngineNode ep E) (d : Duty) :
    (dutyStepLog ρ y nd d).1 = ρ.dutyStep y nd d := by
  simp only [dutyStepLog, Model.Run.dutyStep, apply_ite Prod.fst, releaseAllLog_state]
  erw [actLog_state]
  rfl

noncomputable def runDutiesLog (y : V) (nd : EngineNode ep E) (ds : List Duty) :=
  foldLog (γ := LogEntry (params nd.st)) (fun
      (r : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) d =>
    let u := dutyStepLog ρ y r.1 d
    ((u.1.1, r.2 ++ u.1.2), u.2)) (nd, []) ds

theorem runDutiesLog_state (y : V) (nd : EngineNode ep E) (ds : List Duty) :
    (runDutiesLog ρ y nd ds).1 = ρ.runDuties y nd ds := by
  unfold runDutiesLog Model.Run.runDuties
  apply foldLog_state
  intro r d
  simp only [dutyStepLog_state]

noncomputable def tickLog (nd : EngineNode ep E) (y : V) (t : Time) :=
  let P := Model.protoOf (epbsFamily ep) E
  let start : EngineNode ep E := ⟨P.clock nd.st t (Model.mempool ρ.inbox y t), nd.seen⟩
  if E.awake y t then
    let r := runDutiesLog ρ y start (P.duties t)
    let g := releaseAllLog ρ y none r.1.1 (Model.gossipCandidates P r.1.1.st t)
    ((g.1.1, r.1.2 ++ g.1.2), r.2 ++ g.2)
  else ((start, []), [])

theorem tickLog_state (nd : EngineNode ep E) (y : V) (t : Time) :
    (tickLog ρ nd y t).1 = ρ.tick nd y t := by
  simp only [tickLog, Model.Run.tick, apply_ite Prod.fst, releaseAllLog_state]
  erw [runDutiesLog_state]

noncomputable def deliverLog (nd : EngineNode ep E) (y : V)
    (o : (Model.protoOf (epbsFamily ep) E).Object) (t : Time) :=
  let P := Model.protoOf (epbsFamily ep) E
  let start : EngineNode ep E := ⟨P.process nd.st o (Model.digests (P := P) ρ.hash o),
    nd.seen ++ ([o] : List P.Object)⟩
  let r := runDutiesLog ρ y start (P.deliverDuties t)
  let g := releaseAllLog ρ y none r.1.1 (Model.gossipCandidates P r.1.1.st t)
  ((g.1.1, r.1.2 ++ g.1.2), r.2 ++ g.2)

theorem deliverLog_state (nd : EngineNode ep E) (y : V) (o) (t) :
    (deliverLog ρ nd y o t).1 = ρ.deliver nd y o t := by
  simp only [deliverLog, Model.Run.deliver, releaseAllLog_state]
  erw [runDutiesLog_state]

noncomputable def restartLog (nd : EngineNode ep E) (y : V) (t : Time) :=
  let L := nd.st
  let r := Goldilocks.Node.restart (ρ.ownKey y) L.node t
  let next : Local ep (Model.pubOf E) := {L with
    time := t, pending := [], inbox := [], outbox := [], atTick := false, node := r.1}
  ((⟨next, nd.seen⟩ : EngineNode ep E), entries L .restart r)

theorem restartLog_state (nd : EngineNode ep E) (y : V) (t : Time) :
    (restartLog ρ nd y t).1 = ⟨(Model.protoOf (epbsFamily ep) E).restore (ρ.ownKey y)
      ((Model.protoOf (epbsFamily ep) E).durable nd.st) t, nd.seen⟩ := rfl

end CallLog

/-- Ordered component calls of this validator in this engine event. Clock-only ticks,
unrelated events, future-slot ignores and absent events do not manufacture a call. -/
noncomputable def eventLog {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    List (LogEntry (Family.params (r.2.stateBefore k y).st)) :=
  let nd := r.2.stateBefore k y
  match r.2.events[k]? with
  | some (.tick v t) => if y = v then (CallLog.tickLog r.2 nd y t).2 else []
  | some (.deliver v o t) => if y = v then (CallLog.deliverLog r.2 nd y o t).2 else []
  | some (.restart v t) => if y = v then (CallLog.restartLog r.2 nd y t).2 else []
  | none => []

end Consensus.EpbsGoldilocks

end
