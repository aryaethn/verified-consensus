module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Tick
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

public section

/-! # At a slot-start tick, every block of the slot is the node's own proposal

At node `w`'s tick at the start of slot `s + 1`, nothing delivered is ingested: deliveries run in
their own events and leave the inbox empty. The tick ingests only the node's own records and the
retries of queued items. Items queued at earlier events were of slot at most `s` then (an item of
a later slot is ignored on receipt), and only the own proposal is an item among the own records.
So every block call of the tick is on a block of slot at most `s`, or is the own block call of the
propose duty (`slotStart_call`), and every block of slot `s + 1` in the node's tree after the tick
is its proposal at the tick (`slotStart_block_own`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

namespace CallLog

variable {ep : EpbsParams} {p : Model.Public}

/-- Queued items are of slot at most `c`. -/
def PendLe (c : Nat) (L : Local ep p) : Prop :=
  ∀ e ∈ L.pending, ∀ i, e.1.msg = .item i → i.slot ≤ c

theorem pendLe_iff (c : Nat) (L : Local ep p) : PendLe c L ↔
    ∀ e ∈ L.pending, ∀ i, e.1.msg = .item i → i.slot ≤ c := Iff.rfl

/-- Every block call of `log` is on a block of slot at most `c`. -/
def LogLe {sp : Goldilocks.AC.ACParams} (c : Nat) (log : List (LogEntry sp)) : Prop :=
  ∀ e ∈ log, ∀ D acc, e.cut = .fg (.block D acc) → D.slot ≤ c

theorem logLe_iff {sp : Goldilocks.AC.ACParams} (c : Nat) (log : List (LogEntry sp)) :
    LogLe c log ↔ ∀ e ∈ log, ∀ D acc, e.cut = .fg (.block D acc) → D.slot ≤ c := Iff.rfl

theorem LogLe.nil {sp : Goldilocks.AC.ACParams} (c : Nat) : LogLe (sp := sp) c [] :=
  fun _ h => by cases h

theorem LogLe.append {sp : Goldilocks.AC.ACParams} {c : Nat} {l₁ l₂ : List (LogEntry sp)}
    (h₁ : LogLe c l₁) (h₂ : LogLe c l₂) : LogLe c (l₁ ++ l₂) := fun e he =>
  (List.mem_append.mp he).elim (h₁ e) (h₂ e)

theorem PendLe.of_sub {c : Nat} {L U : Local ep p} (h : PendLe c L) (hq : U.pending ⊆ L.pending) :
    PendLe c U := fun e he => h e (hq he)

/-- An object whose items are of slot at most `c`. -/
def ObjLe (c : Nat) (o : Object p.n) : Prop := ∀ i, o.msg = .item i → i.slot ≤ c

theorem objLe_iff (c : Nat) (o : Object p.n) : ObjLe c o ↔ ∀ i, o.msg = .item i → i.slot ≤ c :=
  Iff.rfl

/-- Ingesting an object of slot at most `c`, or one whose dependency holds, keeps `PendLe`. -/
theorem PendLe.ingest {c : Nat} {L : Local ep p} (h : PendLe c L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : ObjLe c o ∨ ¬ missingDependency L o) :
    PendLe c (Family.ingest L o ds) := by
  classical
  by_cases hm : missingDependency L o
  · have ho' := ho.resolve_right (not_not.mpr hm)
    by_cases hw : Forwarding o
    · unfold Family.ingest; simp only [hw, ite_true]; exact h
    by_cases hs : o ∈ L.seen
    · unfold Family.ingest; simp only [hw, hs, ite_true, ite_false]; exact h
    by_cases hf : futureSlot L o
    · unfold Family.ingest; simp only [hw, hs, hf, ite_true, ite_false]; exact h
    unfold Family.ingest
    simp only [hw, hs, hf, hm, ite_true, ite_false]
    intro q hq i hi
    change q ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]) at hq
    split at hq
    · exact h q hq i hi
    · rcases List.mem_append.mp hq with hq | hq
      · exact h q hq i hi
      · obtain rfl := List.mem_singleton.mp hq
        exact ho' i hi
  · exact h.of_sub (ingest_pending_of_not_missing L ds hm ▸ List.Subset.refl _)

/-- The block calls of an ingest are on its object's item. -/
theorem ingestLog_block_item (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) {e}
    (he : e ∈ (ingestLog L o ds origin).2) {D : Beacon p.n} {acc : Bool}
    (hc : e.cut = .fg (.block D acc)) : ∃ i, o.msg = .item i ∧ D.slot = i.slot := by
  classical
  cases hm : o.msg with
  | item i =>
    obtain ⟨dg, k, s, -, -, hB, -⟩ := ingestLog_block L o ds origin hm he hc
    exact ⟨i, rfl, by rw [hB]; rfl⟩
  | data b =>
    exfalso
    unfold ingestLog at he
    split_ifs at he <;> (try simp at he)
    simp only [hm] at he
    cases b with
    | ac m =>
      dsimp only at he
      split_ifs at he
      all_goals first
        | exact (List.not_mem_nil he).elim
        | (obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
           simp only at hc
           subst hc
           simp [Goldilocks.Node.onMessage, Goldilocks.Node.acCall] at hx)
    | fg a =>
      dsimp only at he
      split_ifs at he
      all_goals first
        | exact (List.not_mem_nil he).elim
        | (obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
           simp only at hc
           subst hc
           simp [Goldilocks.Node.onAttestation] at hx)
    | _ => exact (List.not_mem_nil he).elim

/-- Entries of a call whose cuts are no block calls make no block call. -/
theorem LogLe.entries {c : Nat} (L : Local ep p) (o : Origin p.n)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : ∀ x ∈ r.2, ∀ D acc, x ≠ .fg (.block D acc)) : LogLe c (entries L o r) := by
  intro e he D acc hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  exact (hr x hx D acc hc).elim

theorem onMessage_noBlock {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (nd : Goldilocks.NodeState (epbsAC sp)) (t : Time) (m : Message sp.n) :
    ∀ x ∈ (Goldilocks.Node.onMessage k nd t m).2, ∀ D acc, x ≠ .fg (.block D acc) := by
  intro x hx D acc h
  subst h
  simp [Goldilocks.Node.onMessage, Goldilocks.Node.acCall] at hx

theorem ingestLog_le {c : Nat} (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    (h : PendLe c L) (ho : ObjLe c o) :
    PendLe c (ingestLog L o ds origin).1 ∧ LogLe c (ingestLog L o ds origin).2 := by
  refine ⟨by rw [ingestLog_state]; exact h.ingest o ds (Or.inl ho), fun e he D acc hc => ?_⟩
  obtain ⟨i, hi, hD⟩ := ingestLog_block_item L o ds origin he hc
  rw [hD]; exact ho i hi

theorem retryLog_le {c : Nat} (k : Nat) (L : Local ep p) (h : PendLe c L) :
    PendLe c (retryLog k L).1 ∧ LogLe c (retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact ⟨h, LogLe.nil c⟩
  | succ k ih =>
    unfold retryLog
    split
    · exact ⟨h, LogLe.nil c⟩
    · rename_i e hfe
      have hmem := List.mem_of_find?_eq_some hfe
      let L' : Local ep p := {L with pending := L.pending.erase e}
      have h' : PendLe c L' := h.of_sub List.erase_subset
      obtain ⟨h1, h2⟩ := ingestLog_le L' e.1 e.2 (.retry e.1) h' (fun i hi => h e hmem i hi)
      have h3 : PendLe c (release (ingestLog L' e.1 e.2 (.retry e.1)).1) :=
        h1.of_sub (by rw [release_pending])
      obtain ⟨h4, h5⟩ := ih _ h3
      exact ⟨h4, h2.append h5⟩

/-- Recording an own object: the ingest's calls satisfy `P`, the retries' calls are of slot at
most `c`, and `PendLe` stays. -/
theorem recordOwnLog_le {c : Nat} (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty)
    (hp : PendLe c (ingest (noteProposals L [o] ds) o ds)) (P : LogEntry (params L) → Prop)
    (hi : ∀ e ∈ (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2, P e)
    (hl : ∀ e, (∀ D acc, e.cut = .fg (.block D acc) → D.slot ≤ c) → P e) :
    PendLe c (recordOwnLog L o ds d).1 ∧ ∀ e ∈ (recordOwnLog L o ds d).2, P e := by
  classical
  have ha : PendLe c (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1 := by
    rw [ingestLog_state]; exact hp
  have hv : PendLe c (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1) :=
    ha.of_sub (by rw [release_pending])
  have hb := retryLog_le (if L.atTick then 0 else
    (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1).pending.length) _ hv
  have ofLe : ∀ {l : List (LogEntry (params L))}, LogLe c l → ∀ e ∈ l, P e :=
    fun hl' e he => hl e (hl' e he)
  have key : ∀ (q : Prop) [Decidable q] (A B : Local ep p × List (LogEntry (params L))),
      (PendLe c A.1 ∧ ∀ e ∈ A.2, P e) → (PendLe c B.1 ∧ ∀ e ∈ B.2, P e) →
      PendLe c (if q then A else B).1 ∧ ∀ e ∈ (if q then A else B).2, P e := by
    intro q _ A B hA hB; split <;> assumption
  have base : PendLe c (retryLog (if L.atTick then 0 else
      (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1).pending.length)
      (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1)).1 ∧
      ∀ e ∈ (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2 ++ (retryLog
        (if L.atTick then 0 else
          (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1).pending.length)
        (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1)).2, P e := by
    refine ⟨hb.1, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact hi e he
    · exact ofLe hb.2 e he
  unfold recordOwnLog
  dsimp only
  split
  · rename_i en _
    set U := (retryLog (if L.atTick then 0 else
      (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1).pending.length)
      (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1)).1 with hU
    set R := Goldilocks.Node.onMessage U.key U.node U.time
      (.observation ⟨en.slot, en.root, en.payload⟩) with hR
    have hc := retryLog_le (c := c) (if L.atTick then 0 else (publish U none R).pending.length)
      (publish U none R) hb.1
    refine key _ _ _ ⟨hc.1, fun e he => ?_⟩ base
    simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact hi e he
    · exact ofLe hb.2 e he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact hl _ fun D acc hc => (onMessage_noBlock _ _ _ _ x hx D acc hc).elim
    · exact hl e (hc.2 e he)
  · exact base

/-- Recording an object of slot at most `c` makes block calls of slot at most `c`. -/
theorem recordOwnLog_objLe {c : Nat} (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty)
    (h : PendLe c L) (ho : ObjLe c o) :
    PendLe c (recordOwnLog L o ds d).1 ∧ LogLe c (recordOwnLog L o ds d).2 :=
  recordOwnLog_le L o ds d ((show PendLe c (noteProposals L [o] ds) from h).ingest o ds
    (Or.inl ho)) _ (ingestLog_le (noteProposals L [o] ds) o ds _ h ho).2 (fun _ h => h)

/-- A duty other than `.propose`, on a node with an empty inbox, makes no block call of slot
above `c` and keeps `PendLe`. -/
theorem actLog_le {c : Nat} (L : Local ep p) (d : Duty) (hd : ∀ s, d ≠ .propose s)
    (hin : L.inbox = []) (h : PendLe c L) :
    PendLe c (actLog L d).1.1 ∧ LogLe c (actLog L d).2 := by
  classical
  cases d with
  | retry =>
    obtain ⟨h1, h2⟩ := retryLog_le L.pending.length L h
    exact ⟨h1, h2⟩
  | receive t =>
    simp only [actLog, hin, foldLog, List.foldl_nil]
    exact ⟨h, LogLe.nil c⟩
  | tick t =>
    refine ⟨h, LogLe.entries _ _ _ fun x hx D acc hxe => ?_⟩
    obtain rfl := List.mem_singleton.mp hx
    simp [Goldilocks.Node.acCall] at hxe
  | propose s => exact (hd s rfl).elim
  | offer s =>
    refine ⟨?_, LogLe.nil c⟩
    change PendLe c (act L (.offer s)).1
    unfold act; dsimp only
    split <;> exact h
  | release =>
    refine ⟨?_, LogLe.nil c⟩
    change PendLe c (act L .release).1
    exact h.of_sub (release_pending L ▸ List.Subset.refl _)
  | attest =>
    unfold actLog
    dsimp only
    split
    · exact ⟨h, LogLe.nil c⟩
    have hac : ∀ x ∈ [(Goldilocks.Node.acToFG L.node L.time).2.1], ∀ D acc,
        x ≠ .fg (.block D acc) := by
      intro x hx D acc hxe
      obtain rfl := List.mem_singleton.mp hx
      simp [Goldilocks.Node.acToFG] at hxe
    split
    · exact ⟨h, LogLe.entries _ _ _ hac⟩
    · split
      · refine ⟨h, (LogLe.entries _ _ _ hac).append fun e he D acc hc => ?_⟩
        obtain rfl := List.mem_singleton.mp he
        cases hc
      · refine ⟨h, (LogLe.entries _ _ _ hac).append fun e he D acc hc => ?_⟩
        obtain rfl := List.mem_singleton.mp he
        cases hc

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAllLog_le {c : Nat} (y : V) (d : Option Duty) (nd : EngineNode ep E)
    (cs : List (Model.protoOf (epbsFamily ep) E).Object) (hcs : ∀ x ∈ cs, ObjLe c x)
    (h : PendLe c nd.st) :
    PendLe c (releaseAllLog ρ y d nd cs).1.1.st ∧ LogLe c (releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact ⟨h, LogLe.nil c⟩
  | cons x cs ih =>
    have hcs' : ∀ x ∈ cs, ObjLe c x := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    unfold releaseAllLog
    dsimp only
    split
    · obtain ⟨h1, h2⟩ := recordOwnLog_objLe nd.st x (Model.digests ρ.hash x) d h
        (hcs x List.mem_cons_self)
      obtain ⟨h3, h4⟩ := ih ⟨(recordOwnLog nd.st x (Model.digests ρ.hash x) d).1,
        nd.seen ++ [x]⟩ hcs' h1
      exact ⟨h3, h2.append h4⟩
    · exact ih nd hcs' h

/-- A duty other than `.propose`, from a node with an empty inbox and only AC messages to
output, makes block calls of slot at most `c` and keeps `PendLe`. -/
theorem dutyStepLog_le {c : Nat} (y : V) (nd : EngineNode ep E) (d : Duty)
    (hd : ∀ s, d ≠ .propose s) (hin : nd.st.inbox = []) (hO : FGProjection.Calls.OutAc nd.st)
    (h : PendLe c nd.st) :
    PendLe c (dutyStepLog ρ y nd d).1.1.st ∧ LogLe c (dutyStepLog ρ y nd d).2 := by
  classical
  unfold dutyStepLog
  dsimp only
  split
  · obtain ⟨h1, h2⟩ := actLog_le nd.st d hd hin h
    have hcs : ∀ x ∈ ρ.signedCandidate y d (actLog nd.st d).1.2, ObjLe c x := by
      intro x hx i hi
      erw [actLog_state] at hx
      obtain ⟨m, cs, hm, -, -, rfl⟩ := ρ.mem_signedCandidate.mp hx
      obtain ⟨s, rfl, -⟩ := FGProjection.Calls.act_items nd.st hO d _ hm i hi
      exact (hd s rfl).elim
    obtain ⟨h3, h4⟩ := releaseAllLog_le ρ y (some d) ⟨(actLog nd.st d).1.1, nd.seen⟩ _ hcs h1
    exact ⟨h3, h2.append h4⟩
  · exact ⟨h, LogLe.nil c⟩

/-- Duties none of which proposes, from a node with the run's queues, make block calls of slot
at most `c` and keep `PendLe`. -/
theorem runDutiesLog_le {c : Nat} (y : V) (hsel : ρ.ownKey y ∈ ρ.sel .localDuty) :
    ∀ (ds : List Duty) (nd : EngineNode ep E), (∀ d ∈ ds, ∀ s, d ≠ .propose s) →
      FGProjection.RunCuts.Queues ρ y nd.st → PendLe c nd.st →
      PendLe c (ρ.runDuties y nd ds).1.st ∧ LogLe c (runDutiesLog ρ y nd ds).2 := by
  intro ds
  induction ds with
  | nil => intro nd _ _ h; exact ⟨h, LogLe.nil c⟩
  | cons d ds ih =>
    intro nd hds hQ h
    obtain ⟨hO, hI⟩ := (FGProjection.RunCuts.queues_iff ρ).mp hQ
    obtain ⟨h1, h2⟩ := dutyStepLog_le ρ y nd d (hds d List.mem_cons_self) (hI hsel) hO h
    have hst : (dutyStepLog ρ y nd d).1.1 = (ρ.dutyStep y nd d).1 :=
      congrArg Prod.fst (dutyStepLog_state ρ y nd d)
    rw [hst] at h1
    obtain ⟨h3, h4⟩ := ih (ρ.dutyStep y nd d).1 (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))
      (FGProjection.RunCuts.dutyStep_keepsQueues ρ y d nd hQ) h1
    refine ⟨?_, ?_⟩
    · rw (config := {transparency := .default}) [ρ.runDuties_cons]
      exact h3
    · rw [runDutiesLog_cons', hst]
      exact h2.append h4

/-- The gossip records make block calls of slot at most `c` and keep `PendLe`. -/
theorem gossipLog_le {c : Nat} (y : V) (nd : EngineNode ep E) (t : Time) (h : PendLe c nd.st) :
    PendLe c (releaseAllLog ρ y none nd
      (Model.gossipCandidates (Model.protoOf (epbsFamily ep) E) nd.st t)).1.1.st ∧
    LogLe c (releaseAllLog ρ y none nd
      (Model.gossipCandidates (Model.protoOf (epbsFamily ep) E) nd.st t)).2 := by
  classical
  refine releaseAllLog_le ρ y none nd _ (fun x hx i hi => ?_) h
  obtain ⟨mc, hmc, rfl⟩ := Model.mem_gossipCandidates.mp hx
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    cases hi

/-- **The propose duty** of a node with its finalized block held makes block calls of slot at
most `c` and its own direct block call, and keeps `PendLe`. -/
theorem dutyStepLog_propose_le {c : Nat} (y : V) (nd : EngineNode ep E) (s : Nat)
    (hF : nd.st.node.fg.F ∈ nd.st.node.fg.tree) (h : PendLe c nd.st) :
    PendLe c (dutyStepLog ρ y nd (.propose s)).1.1.st ∧
      ∀ e ∈ (dutyStepLog ρ y nd (.propose s)).2, ∀ D acc, e.cut = .fg (.block D acc) →
        D.slot ≤ c ∨ ∃ o, e.origin = .own (some (.propose s)) o true := by
  classical
  unfold dutyStepLog
  dsimp only
  split
  swap
  · exact ⟨h, fun e he => (List.not_mem_nil he).elim⟩
  have hact : (actLog nd.st (.propose s)).1 = act nd.st (.propose s) := actLog_state _ _
  have h1 : PendLe c (actLog nd.st (.propose s)).1.1 := by
    rw [hact]; unfold act; dsimp only; split <;> exact h
  have hlog : LogLe c (actLog nd.st (.propose s)).2 := by
    rw [actLog_propose_log]
    refine LogLe.entries _ _ _ fun x hx D acc hxe => ?_
    obtain rfl := List.mem_singleton.mp hx
    simp [Goldilocks.Node.acProposal] at hxe
  -- the single candidate is the duty's item, whose dependency holds
  have hlen : (ρ.signedCandidate y (.propose s) (actLog nd.st (.propose s)).1.2).length ≤ 1 := by
    rw [hact]
    unfold Model.Run.signedCandidate
    split <;> exact (List.length_filterMap_le _ _).trans
      (FGProjection.Calls.act_propose_length nd.st s)
  have hcand : ∀ x ∈ ρ.signedCandidate y (.propose s) (actLog nd.st (.propose s)).1.2,
      (∃ i, x.msg = .item i) ∧ ∀ ds,
        ¬ missingDependency (noteProposals (actLog nd.st (.propose s)).1.1 [x] ds) x := by
    intro x hx
    rw [hact] at hx ⊢
    obtain ⟨m, cs, hm, -, -, rfl⟩ := ρ.mem_signedCandidate.mp hx
    obtain ⟨i, hi, -⟩ := FGProjection.Calls.act_propose_mem nd.st s _ hm
    dsimp only at hi
    subst hi
    exact ⟨⟨i, rfl⟩, fun ds => FGProjection.Calls.own_item_ready nd.st hF s _ hm i rfl _ rfl ds⟩
  generalize hC : ρ.signedCandidate y (.propose s) (actLog nd.st (.propose s)).1.2 = C
    at hlen hcand ⊢
  match C, hlen, hcand with
  | [], _, _ =>
    exact ⟨h1, fun e he D acc hc => by
      rcases List.mem_append.mp he with he | he
      · exact Or.inl (hlog e he D acc hc)
      · exact (List.not_mem_nil he).elim⟩
  | [x], _, hx =>
    obtain ⟨⟨i, hi⟩, hnm⟩ := hx x List.mem_cons_self
    unfold releaseAllLog
    dsimp only
    split
    · have hp : PendLe c (ingest (noteProposals (actLog nd.st (.propose s)).1.1 [x]
          (Model.digests ρ.hash x)) x (Model.digests ρ.hash x)) :=
        (show PendLe c (noteProposals (actLog nd.st (.propose s)).1.1 [x]
          (Model.digests ρ.hash x)) from h1).ingest _ _ (Or.inr (hnm _))
      obtain ⟨h2, h3⟩ := recordOwnLog_le (c := c) _ x (Model.digests ρ.hash x) (some (.propose s))
        hp (fun e => ∀ D acc, e.cut = .fg (.block D acc) →
          D.slot ≤ c ∨ ∃ o, e.origin = .own (some (.propose s)) o true)
        (fun e he D acc _ => Or.inr ⟨x, ingestLog_origin _ _ _ _ e he⟩)
        (fun e he D acc hc => Or.inl (he D acc hc))
      refine ⟨h2, fun e he D acc hc => ?_⟩
      simp only [releaseAllLog_nil, List.append_nil, List.mem_append] at he
      rcases he with he | he
      · exact Or.inl (hlog e he D acc hc)
      · exact h3 e he D acc hc
    · exact ⟨h1, fun e he D acc hc => by
        simp only [releaseAllLog_nil, List.append_nil] at he
        exact Or.inl (hlog e he D acc hc)⟩

/-- **The direct own entry of a propose duty** comes from ingesting a candidate the duty released,
recorded on the duty's post-act state. -/
theorem dutyStepLog_own_released (y : V) (nd : EngineNode ep E) (s : Nat) {e}
    (he : e ∈ (dutyStepLog ρ y nd (.propose s)).2) {o}
    (ho : e.origin = .own (some (.propose s)) o true) :
    o ∈ (ρ.dutyStep y nd (.propose s)).2 ∧
      e ∈ (ingestLog (noteProposals (act nd.st (.propose s)).1 [o] (Model.digests ρ.hash o)) o
        (Model.digests ρ.hash o) (.own (some (.propose s)) o true)).2 := by
  classical
  have hno : ∀ {l : List (LogEntry (params nd.st))}, (∀ d₀, OwnFor d₀ l) → e ∈ l → False := by
    intro l h hl
    cases (ownFor_iff _ _).mp (h none) e hl _ _ _ ho
  rw [← dutyStepLog_state]
  unfold dutyStepLog at he ⊢
  dsimp only at he ⊢
  split at he
  swap
  · cases he
  rename_i hsel
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
  rcases List.mem_append.mp he with he | he
  · exact (hno (fun d₀ => actLog_ownFor _ _ d₀) he).elim
  have hact : (actLog nd.st (.propose s)).1 = act nd.st (.propose s) := actLog_state _ _
  have hlen : (ρ.signedCandidate y (.propose s) (actLog nd.st (.propose s)).1.2).length ≤ 1 := by
    rw [hact]
    unfold Model.Run.signedCandidate
    split <;> exact (List.length_filterMap_le _ _).trans
      (FGProjection.Calls.act_propose_length nd.st s)
  generalize hC : ρ.signedCandidate y (.propose s) (actLog nd.st (.propose s)).1.2 = C
    at hlen he ⊢
  match C, hlen with
  | [], _ => cases he
  | [x], _ =>
    unfold releaseAllLog at he ⊢
    dsimp only at he ⊢
    split at he
    · rename_i hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      simp only [releaseAllLog_nil, List.append_nil] at he
      have hi := recordOwnLog_direct _ _ _ _ he ho
      have hxo : x = o := by
        have h' := ingestLog_origin (noteProposals (actLog nd.st (Duty.propose s)).1.1 [x]
          (Model.digests ρ.hash x)) x _ _ e hi
        rw [ho] at h'
        injection h' with _ h''
        exact h''.symm
      subst hxo
      refine ⟨List.mem_cons_self, ?_⟩
      rw [hact] at hi
      exact hi
    · cases he

end Engine

end CallLog

section Event

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Queued items before a slot-start tick** are of earlier slots: each was queued at an earlier
event of the node, before the slot started, when a later slot was ignored. -/
theorem pendLe_slotStart (hv : (epbsSystem ep V).Valid r) {k s : Nat} {w : V}
    (htick : r.2.events[k]? = some (.tick w (4 * r.1.ΔAC * (s + 1 : Nat)))) :
    CallLog.PendLe s (Reads.atCut r w k) := by
  have hsel := localDuty_selected hv w
  have hbefore := Family.events_before_slotStart r hv rfl htick
  suffices H : ∀ j ≤ k, CallLog.PendLe s (Reads.atCut r w j) from H k le_rfl
  intro j
  induction j with
  | zero => intro _ q hq; cases hq
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    obtain ⟨hok, hb⟩ := Family.pendingOK_atCut hv w j
    unfold Reads.atCut at ihj hok hb ⊢
    cases he : r.2.events[j]? with
    | none =>
      have hw : r.2.stateBefore (j + 1) = r.2.stateBefore j := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]
      exact ihj
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : w = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          have ht : t < 4 * r.1.ΔAC * (s + 1 : Nat) :=
            hbefore j (by omega) _ he rfl (by simp [Model.Event.phase])
          obtain ⟨htm, -, hsb, -⟩ := (Family.tickOK_iff _ _).mp
            (Family.tick_tickOK r.2 _ w t hsel (hb j le_rfl _ he) hok)
          intro q hq i hi
          have h1 := (Family.slotBound_iff _).mp hsb q hq i hi
          rw [htm] at h1
          exact h1.trans (Family.slot_le_of_lt _ ht)
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ihj
      | deliver v o t =>
        by_cases hy : w = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          have ht : t < 4 * r.1.ΔAC * (s + 1 : Nat) :=
            hbefore j (by omega) _ he rfl (by simp [Model.Event.phase])
          obtain ⟨htm, -, hsb, -⟩ := (Family.deliverOK_iff _ _).mp
            (Family.deliver_deliverOK r.2 _ w o t hsel (hb j le_rfl _ he))
          intro q hq i hi
          have h1 := (Family.slotBound_iff _).mp hsb q hq i hi
          rw [htm] at h1
          exact h1.trans (Family.slot_le_of_lt _ ht)
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ihj
      | restart v t =>
        by_cases hy : w = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          intro q hq; cases hq
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ihj

/-- **The block calls of a slot-start tick**: at node `w`'s tick at the start of slot `s + 1`,
every block call is on a block of slot at most `s` or is a direct own call of the propose duty. -/
theorem slotStart_calls (hv : (epbsSystem ep V).Valid r) {k s : Nat} {w : V}
    (htick : r.2.events[k]? = some (.tick w (4 * r.1.ΔAC * (s + 1 : Nat)))) :
    ∀ e ∈ eventLog r w k, ∀ D acc, e.cut = .fg (.block D acc) →
      D.slot ≤ s ∨ ∃ o, e.origin = .own (some (.propose (s + 1))) o true := by
  classical
  intro e he D acc hc
  set t : Time := 4 * r.1.ΔAC * (s + 1 : Nat) with ht
  have hsel := localDuty_selected hv w
  by_cases haw : r.1.awake w t = false
  · have : eventLog r w k = [] := by
      unfold eventLog; rw [htick]; simp [CallLog.tickLog, haw]
    rw [this] at he; cases he
  have haw' : r.1.awake w t = true := by simpa using haw
  obtain ⟨rest, hd, hn⟩ := duties_slotStart (ep := ep) r.1 (s + 1) (Nat.succ_pos s)
  let start : CallLog.EngineNode ep r.1 :=
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore k w).st t
      (Model.mempool r.2.inbox w t), (r.2.stateBefore k w).seen⟩
  let A := CallLog.dutyStepLog r.2 w start (.tick t)
  let P := CallLog.dutyStepLog r.2 w A.1.1 (.propose (s + 1))
  let all := CallLog.runDutiesLog r.2 w start ((Model.protoOf (epbsFamily ep) r.1).duties t)
  have hg : eventLog r w k = all.2 ++ (CallLog.releaseAllLog r.2 w none all.1.1
      (Model.gossipCandidates (Model.protoOf (epbsFamily ep) r.1) all.1.1.st t)).2 := by
    unfold eventLog
    rw [htick]
    simp only [ite_true]
    unfold CallLog.tickLog
    simp only [haw', ite_true]
    rfl
  have hR : all.2 = A.2 ++ (P.2 ++ (CallLog.runDutiesLog r.2 w P.1.1 rest).2) := by
    change (CallLog.runDutiesLog r.2 w start
      ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 = _
    rw [hd]
    exact (CallLog.runDutiesLog_cons' r.2 w start _ _).trans
      (congrArg (A.2 ++ ·) (CallLog.runDutiesLog_cons' r.2 w A.1.1 _ _))
  -- the start of the tick
  have hP0 : CallLog.PendLe s start.st := pendLe_slotStart hv htick
  have hQ0 : FGProjection.RunCuts.Queues r.2 w start.st := by
    obtain ⟨hO, hI⟩ := (FGProjection.RunCuts.queues_iff r.2).mp
      (FGProjection.RunCuts.runQueues r.2 k w)
    exact (FGProjection.RunCuts.queues_iff r.2).mpr ⟨FGProjection.Calls.outAc_iff.mpr
      fun c hc => FGProjection.Calls.outAc_iff.mp hO c hc, hI⟩
  obtain ⟨hO0, hI0⟩ := (FGProjection.RunCuts.queues_iff r.2).mp hQ0
  obtain ⟨hA1, hA2⟩ := CallLog.dutyStepLog_le r.2 w start (.tick t) (fun _ h => by cases h)
    (hI0 hsel) hO0 hP0
  -- the propose duty reads the proposal read
  have hA : A.1.1 = (r.2.dutyStep w start (.tick t)).1 :=
    congrArg Prod.fst (CallLog.dutyStepLog_state r.2 w start (.tick t))
  have hNC := (Family.lockSlot_proposalRead r hv (s := s) rfl htick).2
  have hF : A.1.1.st.node.fg.F ∈ A.1.1.st.node.fg.tree := by
    rw [hA]
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hNC
    exact (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  obtain ⟨hP1, hP2⟩ := CallLog.dutyStepLog_propose_le r.2 w A.1.1 (s + 1) hF hA1
  have hP : P.1.1 = (r.2.dutyStep w A.1.1 (.propose (s + 1))).1 :=
    congrArg Prod.fst (CallLog.dutyStepLog_state r.2 w A.1.1 (.propose (s + 1)))
  have hQ1 : FGProjection.RunCuts.Queues r.2 w P.1.1.st := by
    rw [hP, hA]
    exact FGProjection.RunCuts.dutyStep_keepsQueues r.2 w _ _
      (FGProjection.RunCuts.dutyStep_keepsQueues r.2 w _ _ hQ0)
  obtain ⟨hR1, hR2⟩ := CallLog.runDutiesLog_le r.2 w hsel rest P.1.1
    (fun d hd' s' h => hn s' (h ▸ hd')) hQ1 hP1
  -- the gossip records
  have hall : all.1.1 = (r.2.runDuties w P.1.1 rest).1 := by
    change (CallLog.runDutiesLog r.2 w start
      ((Model.protoOf (epbsFamily ep) r.1).duties t)).1.1 = _
    erw [CallLog.runDutiesLog_state]
    rw [hd, hP, hA]
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons]
  have hG := (CallLog.gossipLog_le r.2 w all.1.1 t (hall ▸ hR1)).2
  rw [hg, hR] at he
  simp only [List.mem_append] at he
  rcases he with (he | he | he) | he
  · exact Or.inl (hA2 e he D acc hc)
  · exact hP2 e he D acc hc
  · exact Or.inl (hR2 e he D acc hc)
  · exact Or.inl (hG e he D acc hc)

/-- **Every block of the slot after a slot-start tick is the node's own proposal.** At node `w`'s
tick at the start of slot `s > 0`, every block of slot `s` in `w`'s tree at the cut after the tick
is proposed at the tick, by `w`'s key. -/
theorem slotStart_block_own (hv : (epbsSystem ep V).Valid r) {k s : Nat} {w : V} (hs : 0 < s)
    (htick : r.2.events[k]? = some (.tick w (4 * r.1.ΔAC * s)))
    {D : Beacon (Fintype.card V)} (hD : D ∈ (Reads.atCut r w (k + 1)).node.fg.tree)
    (hDs : D.slot = s) :
    Proposed ep r k D ∧ D.proposer = r.2.ownKey w := by
  classical
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  -- the block is new at the tick
  have hold : D ∉ (Reads.atCut r w k).node.fg.tree := fun h => by
    have := (AC.lockSlot_iff.mp (Family.lockSlot_before_slotStart r hv (s := s') rfl htick)).1 D h
    omega
  obtain ⟨⟨hil, e, he, hc⟩, -⟩ := Family.new_block hv w hold hD
  rcases slotStart_calls hv htick e he D true hc with hle | ⟨o, ho⟩
  · omega
  -- the own block call ingests the released proposal
  obtain ⟨t, hev, -, -, -, he'⟩ := eventLog_own_propose he ho
  have htt : t = 4 * r.1.ΔAC * ((s' + 1 : Nat) : Int) := by
    rw [htick] at hev; cases hev; rfl
  subst htt
  let start : CallLog.EngineNode ep r.1 :=
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore k w).st
      (4 * r.1.ΔAC * ((s' + 1 : Nat) : Int))
      (Model.mempool r.2.inbox w (4 * r.1.ΔAC * ((s' + 1 : Nat) : Int))),
      (r.2.stateBefore k w).seen⟩
  have hA : (CallLog.dutyStepLog r.2 w start (.tick (4 * r.1.ΔAC * ((s' + 1 : Nat) : Int)))).1.1 =
      (r.2.dutyStep w start (.tick (4 * r.1.ΔAC * ((s' + 1 : Nat) : Int)))).1 :=
    congrArg Prod.fst (CallLog.dutyStepLog_state r.2 w _ _)
  obtain ⟨hrel, hi⟩ := CallLog.dutyStepLog_own_released r.2 w _ (s' + 1) he' ho
  rw [hA] at hrel
  obtain ⟨-, haw⟩ : True ∧ r.1.awake w (4 * r.1.ΔAC * ((s' + 1 : Nat) : Int)) = true := by
    refine ⟨trivial, ?_⟩
    by_contra hn
    have hn' : r.1.awake w (4 * r.1.ΔAC * ((s' + 1 : Nat) : Int)) = false := by simpa using hn
    have : eventLog r w k = [] := by
      unfold eventLog
      rw [htick]
      simp only [ite_true]
      unfold CallLog.tickLog
      simp only [hn', Bool.false_eq_true, ite_false]
    rw [this] at he; cases he
  -- the released object is in the tick's releases
  have hoR : o ∈ r.2.releasesAt k := by
    obtain ⟨rest, hd, -⟩ := duties_slotStart (ep := ep) r.1 (s' + 1) (Nat.succ_pos s')
    simp only [Model.Run.releasesAt, htick]
    rw [r.2.tick_of_awake _ w _ haw]
    change o ∈ (r.2.runDuties w start ((Model.protoOf (epbsFamily ep) r.1).duties _)).2 ++ _
    rw [hd]
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hrel))
  -- the block is the released item's beacon, under the node's key
  obtain ⟨i, hm, -⟩ := CallLog.ingestLog_block_item _ _ _ _ hi hc
  obtain ⟨dg, kk, s0, hlook, hauth, hB, -, hs0, -⟩ := CallLog.ingestLog_block _ _ _ _ hm hi hc
  have hds : (Model.digests r.2.hash o).lookup i = some (r.2.hash i) := by
    have hp : o ∈ o.parts := by
      rw [Model.Obj.parts_eq]; exact List.mem_cons_self
    exact (CallLog.dsFor_iff _ _ _).mp (CallLog.dsFor_digests (hash := r.2.hash) o o hp) i hm
  have hdg : dg = r.2.hash i := Option.some.inj (hlook.symm.trans hds)
  obtain ⟨-, ⟨args, -, hobj⟩, -⟩ := released_item_propose_read (Nat.succ_pos s') htick hoR hm
  have hkk : kk = r.2.ownKey w := by
    have h2 := hauth.symm.trans (congrArg Model.Obj.auth hobj)
    injection h2
  have hprop : D.proposer = kk := by rw [hB]; rfl
  have hslot : D.slot = i.slot := by rw [hB]; rfl
  have hkw : r.2.key (r.2.ownKey w) = w := r.2.key.apply_symm_apply w
  refine ⟨⟨?_, o, hoR, i, hm, ?_, ?_⟩, hprop.trans hkk⟩
  · rw [hprop, hkk, hkw, hDs]; exact htick
  · rw [hauth, hprop, hslot, hs0]
  · rw [hprop, ← hdg]; exact hB

end Event

end Consensus.EpbsGoldilocks

end
