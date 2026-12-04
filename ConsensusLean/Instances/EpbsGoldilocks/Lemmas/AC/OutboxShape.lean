module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

/-! # The carried outbox holds only AC data

A node's outbox collects the AC emissions of its handler calls and the envelopes its release
step queues; duties that emit candidates empty it. So between steps it holds only AC data
messages: no block item, no FG attestation, no forwarded relay. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Every outbox entry is an AC data message. -/
def OutboxAC (L : Local ep p) : Prop := ∀ c ∈ L.outbox, ∃ m, c.1 = .data (.ac m)

theorem outboxAC_iff (L : Local ep p) : OutboxAC L ↔ ∀ c ∈ L.outbox, ∃ m, c.1 = .data (.ac m) :=
  Iff.rfl

private theorem outboxAC_of_eq {L U : Local ep p} (h : OutboxAC L) (he : U.outbox = L.outbox) :
    OutboxAC U := fun c hc => h c (he ▸ hc)

private theorem transition_outboxAC {L : Local ep p}
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (h : OutboxAC L) : OutboxAC (transition L r) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c hc
  · obtain ⟨cut, -, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨_, rfl⟩

private theorem publish_outboxAC {L : Local ep p} (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (h : OutboxAC L) : OutboxAC (publish L origin r) :=
  outboxAC_of_eq (transition_outboxAC r h) rfl

theorem OutboxAC.ingest {L : Local ep p} (h : OutboxAC L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OutboxAC (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · split
    · exact publish_outboxAC _ _ h
    · exact h
  · split
    · exact transition_outboxAC _ h
    · exact h
  · exact h
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := { L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}} }
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : OutboxAC W := publish_outboxAC (L := U) _ _ h
        change OutboxAC (if W.node.fg.blocks B.root = some B then _ else W)
        split
        · exact hw
        · exact hw
      · exact h
    · exact h

theorem OutboxAC.release {L : Local ep p} (h : OutboxAC L) : OutboxAC (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨_, rfl⟩

theorem OutboxAC.retry (k : Nat) {L : Local ep p} (h : OutboxAC L) :
    OutboxAC (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih ((OutboxAC.ingest (L := {L with pending := L.pending.erase e}) h _ _).release)

theorem OutboxAC.process {L : Local ep p} (h : OutboxAC L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OutboxAC (Family.process L o ds) := by
  unfold Family.process
  have h' : OutboxAC (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := OutboxAC) _ _ h'
  intro U hu x _
  exact (hu.ingest x ds).release.retry _

theorem OutboxAC.recordOwn {L : Local ep p} (h : OutboxAC L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OutboxAC (Family.recordOwn L o ds) := by
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu := ((OutboxAC.ingest (L := Family.noteProposals L [o] ds) h o ds).release).retry
    (if L.atTick then 0 else S.pending.length)
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · exact (publish_outboxAC _ _ hu).retry _
    · exact hu
  · exact hu

theorem OutboxAC.act {L : Local ep p} (h : OutboxAC L) (d : Duty) :
    OutboxAC (Family.act L d).1 := by
  classical
  cases d with
  | retry => intro _ hc; cases hc
  | receive t => intro _ hc; cases hc
  | tick t => intro _ hc; cases hc
  | release => intro _ hc; cases hc
  | propose s =>
    simp only [Family.act]
    split <;> exact h
  | offer s =>
    simp only [Family.act]
    split
    · exact h
    · exact h
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact h
      · split <;> exact h
    · rw [Family.act_attest_of_not_public L hp]
      exact h

/-- **The outbox holds only AC data at every cut.** -/
theorem outboxAC_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) : OutboxAC (Reads.atCut r v i) := by
  induction i with
  | zero => intro _ hc; cases hc
  | succ i ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[i]? with
    | none =>
      simpa only [Model.Run.stateBefore, List.take_add_one, he, Option.toList_none,
        List.append_nil] using ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          simp only [Model.Run.step, Function.update_self]
          exact r.2.tick_invariant OutboxAC _ v t (fun s d _ hs => hs.act d)
            (fun s o ds _ hs => hs.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          simp only [Model.Run.step, Function.update_self]
          exact r.2.deliver_invariant OutboxAC _ v o t (fun s d _ hs => hs.act d)
            (fun s x ds _ hs => hs.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          simp only [Model.Run.step, Function.update_self]
          intro _ hc
          cases hc
      · cases e <;> simp only [Model.Event.node] at hw <;>
          simpa only [Model.Run.step, Function.update_of_ne (Ne.symm hw)] using ih

end Consensus.EpbsGoldilocks.Family

end
