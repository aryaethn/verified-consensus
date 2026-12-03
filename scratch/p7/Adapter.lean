import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model

/-! # P7 spike: the ePBS call-log adapter for `RunCore` (scratch sketch, not for landing)

Elaborated on `work/epbs-m4-as4` (`fb727c25a`, for `Spec/CallLog`) with `scratch/p7/RunCore.lean`
prepended (`scratch/p7/check-adapter.sh`). The definitions are complete; every proof obligation is
a `sorry` with its estimated size, calibrated against F2's FG-only adapter
(`work/epbs-m2-f2`, `Proofs/FGProjection/*`, 2,046 lines for 6 of the 11 `FGLocalRun` fields).

* **Cuts.** Cut `i` is the `j`-th entry of event `k`'s call log (`eventLog`), flattened as in F2's
  `RunCuts.cuts`; node and time are the event's.
* **States.** `Trace.state` changes only at labelled cuts, but ePBS writes `ac.input`,
  `ac.proposalReceipts` and `ac.declarations` between cuts. The trace therefore puts each side write
  into the `post` of the node's previous cut: `post i` has the FG state and record that the cut's
  FG semantics leave and the AC state before the node's **next** cut (`acPre` of that entry), so
  `tr.state y i` is the engine's node state before every cut (`state_eq`). The price is the cut law:
  the AC post-state of a cut is not `A.step`'s (`RunCore.cutLawFG` drops it).
* **Event ids.** One id per engine event, except that the AC tick cut of a non-proposing tick gets
  an id of its own so that it is a `Node.exec (.tick x false)` group (`TickAt`); the own block keeps
  a nonzero position (after `acProposal`), so `OwnBlockAt` holds for it. -/

namespace Consensus.EpbsGoldilocks.P7

open Goldilocks Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  (r : (epbsSystem ep V).Run) (hn : 0 < (pubOf r.1).n)

/-- The AC parameters of the run's nodes. -/
noncomputable abbrev sp : AC.ACParams := clock ep (pubOf r.1) hn

/-- The call log of event `k`. -/
noncomputable def evLog (k : Nat) : List (LogEntry (sp r hn)) :=
  match r.2.events[k]? with
  | some ev => eventLog r ev.node k
  | none => []

/-- The cuts of the first `e` events: event index, position, log entry. -/
noncomputable def cutsUpTo (e : Nat) : List (Nat × Nat × LogEntry (sp r hn)) :=
  (List.range e).flatMap fun k => (evLog r hn k).zipIdx.map fun c => (k, c.2, c.1)

/-- All cuts of the run. -/
noncomputable def cuts : List (Nat × Nat × LogEntry (sp r hn)) :=
  cutsUpTo r hn r.2.events.length

/-- The validator of event `k`, as a node index. -/
noncomputable def evNode (k : Nat) : Fin (sp r hn).n :=
  match r.2.events[k]? with
  | some ev => r.2.ownKey ev.node
  | none => ⟨0, hn⟩

/-- The time of event `k`; past the last event, the horizon. -/
noncomputable def evTime (k : Nat) : Time :=
  match r.2.events[k]? with
  | some ev => ev.time
  | none => r.2.horizon

/-- The node of cut `i`. -/
noncomputable def nodeOf (i : Nat) : Fin (sp r hn).n :=
  match (cuts r hn)[i]? with
  | some c => evNode r hn c.1
  | none => ⟨0, hn⟩

/-- The engine node state of `y` before event `k`. -/
noncomputable def nodeBefore (k : Nat) (y : Fin (sp r hn).n) : NodeState (epbsAC (sp r hn)) :=
  (r.2.stateBefore k (r.2.key y)).st.node

/-- The FG half of the cut law, as a function on `(Σ, Λ)`. -/
noncomputable def fgApply (self : Fin (sp r hn).n)
    (s : Store (sp r hn).toParams (epbsAC (sp r hn)).Payload × FG.Record) :
    Cut (epbsAC (sp r hn)) → Store (sp r hn).toParams (epbsAC (sp r hn)).Payload × FG.Record
  | .fg (.block B true) => ((s.1.onBlock B).getD s.1, s.2)
  | .fg (.attestation a) => (s.1.onAttestation a, s.2)
  | .fg (.attest C (some _)) => match s.1.attest s.2 self C with
    | some (_, Λ) => (s.1, Λ)
    | none => s
  | _ => s

/-- `(Σ, Λ)` after cut `i`: the node's FG state before its event, folded over the event's cuts up to
and including `i`. -/
noncomputable def fgAfter (i : Nat) :
    Store (sp r hn).toParams (epbsAC (sp r hn)).Payload × FG.Record :=
  match (cuts r hn)[i]? with
  | some (k, j, _) =>
    let st := nodeBefore r hn k (evNode r hn k)
    ((evLog r hn k).take (j + 1)).foldl (fun s e => fgApply r hn (evNode r hn k) s e.cut)
      (st.fg, st.record)
  | none => ((nodeBefore r hn 0 ⟨0, hn⟩).fg, (nodeBefore r hn 0 ⟨0, hn⟩).record)

open Classical in
/-- The next cut of the same node after cut `i`, if any. -/
noncomputable def nextOwn (i : Nat) : Option Nat :=
  if h : ∃ j, i < j ∧ j < (cuts r hn).length ∧ nodeOf r hn j = nodeOf r hn i then
    some (Nat.find h) else none

/-- The AC state of `y` at the end of the run. -/
noncomputable def acFinal (y : Fin (sp r hn).n) : (epbsAC (sp r hn)).State :=
  (nodeBefore r hn r.2.events.length y).ac

/-- The AC state after cut `i`, side writes included: the AC state before the node's next cut. -/
noncomputable def acAfter (i : Nat) : (epbsAC (sp r hn)).State :=
  match nextOwn r hn i with
  | some j => ((cuts r hn)[j]?.map fun c => c.2.2.acPre).getD (acFinal r hn (nodeOf r hn i))
  | none => acFinal r hn (nodeOf r hn i)

open Classical in
/-- The AC state of `y` before its first cut (the `ini` of the run core). -/
noncomputable def acStart (y : Fin (sp r hn).n) : (epbsAC (sp r hn)).State :=
  if h : ∃ j, j < (cuts r hn).length ∧ nodeOf r hn j = y then
    ((cuts r hn)[Nat.find h]?.map fun c => c.2.2.acPre).getD (acFinal r hn y)
  else acFinal r hn y

/-- **The run trace of an ePBS run with AC cuts.** -/
noncomputable def trace : RunTrace (epbsAC (sp r hn)) where
  init y := Node.initWith _ (acStart r hn y)
  node i := nodeOf r hn i
  time i := match (cuts r hn)[i]? with
    | some c => evTime r c.1
    | none => r.2.horizon
  event i := match (cuts r hn)[i]? with
    | some c => c.1
    | none => r.2.events.length
  pos i := match (cuts r hn)[i]? with
    | some c => c.2.1
    | none => 0
  label i := (cuts r hn)[i]?.map fun c => c.2.2.cut
  post i := ⟨(fgAfter r hn i).1, acAfter r hn i, (fgAfter r hn i).2⟩
  awake y t := r.1.awake (r.2.key y) t = true

/-- The honest set of the run at each time. -/
def honest (t : Time) : Set (Fin (sp r hn).n) := {y | r.2.key y ∉ r.2.faultyAt t}

/-! ## Obligations

`state_eq` is the replay invariant every field rests on; then the fields of `RunCore`. Sizes are
estimates of the proof lines, with F2's corresponding file in brackets. -/

/-- The replay invariant: before every cut, the trace's state of its node is the engine's node state
at that point of the event (`acPre`; FG state and record by the FG fold). [F2 `Calls`+`Engine`+
`Trace`: 1,233 lines for `(Σ, Λ)` alone; with AC entries from AS4's `*_state` theorems and the
side-write absorption: 700–1,100.] -/
theorem state_eq (i : Nat) {k j : Nat} {e : LogEntry (sp r hn)}
    (hc : (cuts r hn)[i]? = some (k, j, e)) :
    ((trace r hn).state (nodeOf r hn i) i).ac = e.acPre ∧
      (((trace r hn).state (nodeOf r hn i) i).fg, ((trace r hn).state (nodeOf r hn i) i).record) =
        ((evLog r hn k).take j).foldl (fun s e => fgApply r hn (evNode r hn k) s e.cut)
          ((nodeBefore r hn k (evNode r hn k)).fg, (nodeBefore r hn k (evNode r hn k)).record) := by
  sorry

/-- The run core of an ePBS run, for the proposer schedule `proposer`, a collision-free digest `dg`
and any signer map `sg` (unused by `RunCore`). Field estimates:
* `antitone`, `init`, `time_nonneg`, `time_mono`, `finite`: 100–150 [F2 `LocalRun`, part].
* `cutLawFG`: 150–250 (FG half as F2's `exec`; AC half from `entries`: frame and emits).
* `awake_in_horizon`, `awake_of_call`, `restart_of_sleep`, `restart_at_wake`,
  `sleep_of_restart`: 300–450 (engine schedule `ExecutionValid`; no F2 counterpart).
* `tick_unique`, `tick_of_awake`: 150–300 **if true**: an honest proposer's slot-start tick must be
  a `Node.exec (.tick x fgDue)` group including the proposal's `onBlock` cuts, which ePBS runs on an
  AC state with `declarations` and `proposalReceipts` written in between; likely false there.
* `proposerCredential`: 50–100 (`.block` groups only for wire deliveries; `Credentials`).
* `att_unforgeable`: 200–300 [F2 `unforgeable`, open].
* `block_unforgeable`: 150–300, with the open edge case of an own block deferred locally but
  broadcast. -/
theorem runCore (proposer : Nat → Fin (sp r hn).n)
    (dg : Digest (List (FG.Att (sp r hn).n)) (epbsAC (sp r hn)).Payload)
    (sg : (epbsAC (sp r hn)).Msg → Fin (sp r hn).n) (hv : r.2.ExecutionValid) :
    Growing.RunCore proposer dg (honest r hn) sg (trace r hn) (acStart r hn) := by
  sorry

end Consensus.EpbsGoldilocks.P7
