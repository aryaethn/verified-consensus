module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore

public section

/-! # Blocks are accepted no earlier than their slot

`on_block` ignores a block of a future slot. Every handler that can accept a block runs at
the node's clock, and the clock of an engine event is the event's time. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Family Wire Model

/-- Every accepted block of the fragment is of a slot not after `slotOf t`. -/
private def SlotOK {sp : Goldilocks.AC.ACParams} (t : Time) (log : List (LogEntry sp)) : Prop :=
  ∀ e ∈ log, ∀ B, e.cut = .fg (.block B true) → B.slot ≤ sp.toParams.slotOf t

private theorem SlotOK.nil {sp : Goldilocks.AC.ACParams} (t : Time) :
    SlotOK t ([] : List (LogEntry sp)) := fun _ h => (List.not_mem_nil h).elim

private theorem SlotOK.append {sp : Goldilocks.AC.ACParams} {t : Time} {a b : List (LogEntry sp)}
    (ha : SlotOK t a) (hb : SlotOK t b) : SlotOK t (a ++ b) := fun e he =>
  (List.mem_append.mp he).elim (ha e) (hb e)

private theorem SlotOK.ite {sp : Goldilocks.AC.ACParams} {α : Type} {t : Time} {c : Prop}
    [Decidable c] {a b : α × List (LogEntry sp)} (ha : SlotOK t a.2) (hb : SlotOK t b.2) :
    SlotOK t (if c then a else b).2 := by
  split <;> assumption

section Fragments

variable {ep : EpbsParams} {p : Model.Public}

private theorem SlotOK.entries (L : Local ep p) (o : Origin p.n)
    (r : NodeState (epbsAC (params L)) × List (Cut (epbsAC (params L))))
    (h : ∀ B, .fg (.block B true) ∈ r.2 → B.slot ≤ (params L).toParams.slotOf L.time) :
    SlotOK L.time (CallLog.entries L o r) := by
  intro e he B hc
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
  have hc' : c = .fg (.block B true) := hc
  subst hc'
  exact h B hcm

private theorem SlotOK.noBlock (L : Local ep p) (o : Origin p.n)
    (r : NodeState (epbsAC (params L)) × List (Cut (epbsAC (params L))))
    (h : ∀ B, .fg (.block B true) ∉ r.2) :
    SlotOK L.time (CallLog.entries L o r) :=
  SlotOK.entries L o r fun B hB => (h B hB).elim

private theorem SlotOK.onBlock (M : Local ep p) (o : Origin p.n) (B : Beacon p.n) :
    SlotOK M.time (CallLog.entries M o (Node.onBlock M.key M.node M.time B)) := by
  apply SlotOK.entries
  intro C hC
  unfold Node.onBlock at hC
  split at hC
  · simp at hC
  · rename_i hslot
    split at hC
    · simp only [List.mem_singleton, Cut.fg.injEq] at hC
      cases hC
    · simp only [Node.acCall, List.mem_cons, Cut.fg.injEq, reduceCtorEq,
        or_false, List.not_mem_nil] at hC
      cases hC
      exact Nat.le_of_not_lt hslot

private theorem release_time (L : Local ep p) : (Family.release L).time = L.time := by
  unfold Family.release
  dsimp only
  split <;> rfl

private theorem ingest_time (L : Local ep p) (o : Object p.n) (ds) :
    (Family.ingest L o ds).time = L.time := congrArg Prod.snd (ingest_key_time L o ds)

private theorem ingestLog_time (L : Local ep p) (o : Object p.n) (ds) (origin) :
    (CallLog.ingestLog L o ds origin).1.time = L.time ∧
      SlotOK L.time (CallLog.ingestLog L o ds origin).2 := by
  classical
  refine ⟨by rw [CallLog.ingestLog_state]; exact ingest_time L o ds, ?_⟩
  have nb : ∀ (M : Local ep p)
      (r' : NodeState (epbsAC (params M)) × List (Cut (epbsAC (params M)))),
      M.time = L.time → (∀ B, .fg (.block B true) ∉ r'.2) →
      SlotOK L.time (CallLog.entries M origin r') :=
    fun M r' hM h => hM ▸ SlotOK.noBlock M origin r' h
  unfold CallLog.ingestLog
  split
  · exact SlotOK.nil _
  split
  · exact SlotOK.nil _
  split
  · exact SlotOK.nil _
  split
  · exact SlotOK.nil _
  dsimp only
  split
  · split
    · dsimp only
      exact nb _ _ rfl (by intro B hB; simp [Node.onMessage, Node.acCall] at hB)
    · exact SlotOK.nil _
  · split
    · dsimp only
      exact nb _ _ rfl (by intro B hB; simp [Node.onAttestation] at hB)
    · exact SlotOK.nil _
  · exact SlotOK.nil _
  · split <;> try exact SlotOK.nil _
    split
    · have h : ∀ (M : Local ep p) B, M.time = L.time →
          SlotOK L.time (CallLog.entries M origin (Node.onBlock M.key M.node M.time B)) :=
        fun M B hM => hM ▸ SlotOK.onBlock M origin B
      refine SlotOK.ite ?_ ?_ <;> dsimp only <;> exact h _ _ rfl
    · exact SlotOK.nil _

private theorem retryLog_time (k : Nat) (L : Local ep p) :
    (CallLog.retryLog k L).1.time = L.time ∧ SlotOK L.time (CallLog.retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact ⟨rfl, SlotOK.nil _⟩
  | succ k ih =>
    unfold CallLog.retryLog
    split
    · exact ⟨rfl, SlotOK.nil _⟩
    · rename_i e _
      let M := {L with pending := L.pending.erase e}
      obtain ⟨h₁, h₂⟩ := ingestLog_time M e.1 e.2 (.retry e.1)
      obtain ⟨k₁, k₂⟩ := ih (Family.release (CallLog.ingestLog M e.1 e.2 (.retry e.1)).1)
      have ht : (Family.release (CallLog.ingestLog M e.1 e.2 (.retry e.1)).1).time = L.time := by
        rw [release_time, h₁]
      refine ⟨k₁.trans ht, h₂.append ?_⟩
      rw [ht] at k₂
      exact k₂

private theorem foldLog_time {α : Type} {L₀ : Local ep p}
    (f : Local ep p → α → Local ep p × List (LogEntry (params L₀)))
    (hf : ∀ U x, U.time = L₀.time → (f U x).1.time = U.time ∧ SlotOK U.time (f U x).2)
    (U : Local ep p) (hU : U.time = L₀.time) (xs : List α) :
    (CallLog.foldLog f U xs).1.time = L₀.time ∧ SlotOK L₀.time (CallLog.foldLog f U xs).2 := by
  let step := fun (r : Local ep p × List (LogEntry (params L₀))) a =>
    let v := f r.1 a; (v.1, r.2 ++ v.2)
  suffices ∀ (r : Local ep p × List (LogEntry (params L₀))), r.1.time = L₀.time →
      SlotOK L₀.time r.2 →
      (xs.foldl step r).1.time = L₀.time ∧ SlotOK L₀.time (xs.foldl step r).2 from
    this (U, []) hU (SlotOK.nil _)
  induction xs with
  | nil => intro r h₁ h₂; exact ⟨h₁, h₂⟩
  | cons x xs ih =>
    intro r h₁ h₂
    rw [List.foldl_cons]
    obtain ⟨k₁, k₂⟩ := hf r.1 x h₁
    refine ih _ (k₁.trans h₁) (h₂.append ?_)
    rw [← h₁]
    exact k₂

private theorem processLog_time (L : Local ep p) (o : Object p.n) (ds) (origin) :
    (CallLog.processLog L o ds origin).1.time = L.time ∧
      SlotOK L.time (CallLog.processLog L o ds origin).2 := by
  unfold CallLog.processLog
  refine foldLog_time (L₀ := L) _ (fun U x _ => ?_) (noteProposals L o.parts ds) rfl _
  dsimp only
  obtain ⟨h₁, h₂⟩ := ingestLog_time U x ds origin
  obtain ⟨k₁, k₂⟩ := retryLog_time
    (Family.release (CallLog.ingestLog U x ds origin).1).pending.length
    (Family.release (CallLog.ingestLog U x ds origin).1)
  have ht : (Family.release (CallLog.ingestLog U x ds origin).1).time = U.time := by
    rw [release_time, h₁]
  rw [ht] at k₁ k₂
  exact ⟨k₁, h₂.append k₂⟩

private theorem recordOwnLog_time (L : Local ep p) (o : Object p.n) (ds) (d) :
    SlotOK L.time (CallLog.recordOwnLog L o ds d).2 := by
  classical
  let M := noteProposals L [o] ds
  have hM : M.time = L.time := rfl
  obtain ⟨h₁, h₂⟩ := ingestLog_time M o ds (.own d o true)
  let b := Family.release (CallLog.ingestLog M o ds (.own d o true)).1
  have hb : b.time = L.time := by rw [release_time, h₁, hM]
  obtain ⟨k₁, k₂⟩ := retryLog_time (if L.atTick then 0 else b.pending.length) b
  rw [hb] at k₁ k₂
  rw [hM] at h₂
  have h : SlotOK L.time ((CallLog.ingestLog M o ds (.own d o true)).2 ++
      (CallLog.retryLog (if L.atTick then 0 else b.pending.length) b).2) := h₂.append k₂
  unfold CallLog.recordOwnLog
  dsimp only
  cases hm : o.msg with
  | item => exact h
  | data x =>
    cases x with
    | fg | forwarded | forward | messageForward => exact h
    | ac m =>
      cases m <;> try exact h
      rename_i env
      refine SlotOK.ite ?_ h
      dsimp only
      set c := CallLog.retryLog (if L.atTick then 0 else b.pending.length) b
      have hc : c.1.time = L.time := k₁
      refine SlotOK.append (SlotOK.append h ?_) ?_
      · rw [← hc]
        exact SlotOK.noBlock c.1 (.own d o false)
          (Node.onMessage c.1.key c.1.node c.1.time
            (.observation ⟨env.slot, env.root, env.payload⟩))
          (by intro B hB; simp [Node.onMessage, Node.acCall] at hB)
      · obtain ⟨-, k₂'⟩ := retryLog_time (if L.atTick then 0 else
          (publish c.1 none (Node.onMessage c.1.key c.1.node c.1.time
            (.observation ⟨env.slot, env.root, env.payload⟩))).pending.length)
          (publish c.1 none (Node.onMessage c.1.key c.1.node c.1.time
            (.observation ⟨env.slot, env.root, env.payload⟩)))
        have hp : (publish c.1 none (Node.onMessage c.1.key c.1.node c.1.time
            (.observation ⟨env.slot, env.root, env.payload⟩))).time = L.time := hc
        rw [hp] at k₂'
        exact k₂'

private theorem actLog_time (L : Local ep p) (d : Duty) :
    SlotOK (CallLog.actLog L d).1.1.time (CallLog.actLog L d).2 := by
  classical
  cases d with
  | retry =>
    unfold CallLog.actLog
    dsimp only
    obtain ⟨h₁, h₂⟩ := retryLog_time L.pending.length L
    rw [h₁]
    exact h₂
  | receive t =>
    unfold CallLog.actLog
    dsimp only
    obtain ⟨h₁, h₂⟩ := foldLog_time (L₀ := {L with time := t, inbox := []}) _
      (fun U x _ => processLog_time U x.1 x.2 (.duty (.receive t))) _ rfl L.inbox
    rw [h₁]
    exact h₂
  | tick t =>
    unfold CallLog.actLog
    intro e he B hc
    simp [CallLog.entries, Node.acCall] at he
    rw [he] at hc
    cases hc
  | propose s =>
    unfold CallLog.actLog
    dsimp only
    split <;>
    · intro e he B hc
      simp [CallLog.entries, Node.acProposal] at he
      rw [he] at hc
      cases hc
  | offer | release => intro e he; simp [CallLog.actLog] at he
  | attest =>
    intro e he B hc
    unfold CallLog.actLog at he
    dsimp only at he
    split at he
    · cases he
    · split at he
      · simp [CallLog.entries, Node.acToFG] at he
        rw [he] at hc
        cases hc
      · split at he <;>
        · simp [CallLog.entries, Node.acToFG] at he
          rcases he with he | he <;> rw [he] at hc <;> cases hc

end Fragments

private theorem foldl_log_acc' {α β γ : Type} (f : β → α → β × List γ) (xs : List α) (b : β)
    (acc : List γ) :
    xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) (b, acc) =
      ((CallLog.foldLog f b xs).1, acc ++ (CallLog.foldLog f b xs).2) := by
  induction xs generalizing b acc with
  | nil => simp [CallLog.foldLog]
  | cons x xs ih =>
    simp only [CallLog.foldLog, List.foldl_cons, List.nil_append] at ih ⊢
    rw [ih, ih (acc := (f b x).2)]
    simp

private theorem foldLog_cons' {α β γ : Type} (f : β → α → β × List γ) (b : β) (x : α)
    (xs : List α) :
    CallLog.foldLog f b (x :: xs) =
      ((CallLog.foldLog f (f b x).1 xs).1, (f b x).2 ++ (CallLog.foldLog f (f b x).1 xs).2) := by
  conv_lhs => unfold CallLog.foldLog
  rw [List.foldl_cons]
  exact foldl_log_acc' f xs _ _

section Engine

variable {ep : EpbsParams} {W : Type} [Fintype W] {E : Env W}
  (ρ : Model.Run (epbsFamily ep) E)

private theorem releaseAllLog_time (y : W) (d) (nd : CallLog.EngineNode ep E) (cs) :
    SlotOK nd.st.time (CallLog.releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact SlotOK.nil _
  | cons c cs ih =>
    unfold CallLog.releaseAllLog
    dsimp only
    split
    · refine (recordOwnLog_time _ _ _ _).append ?_
      have h := ih ⟨(CallLog.recordOwnLog nd.st c (digests ρ.hash c) d).1, nd.seen ++ [c]⟩
      have ht : (CallLog.recordOwnLog nd.st c (digests ρ.hash c) d).1.time = nd.st.time := by
        erw [CallLog.recordOwnLog_state]
        exact congrArg Prod.snd (recordOwn_key_time nd.st c _)
      change SlotOK (CallLog.recordOwnLog nd.st c (digests ρ.hash c) d).1.time _ at h
      rw [ht] at h
      exact h
    · exact ih nd

private theorem dutyStepLog_time (y : W) (nd : CallLog.EngineNode ep E) (d : Duty) :
    SlotOK (CallLog.dutyStepLog ρ y nd d).1.1.st.time (CallLog.dutyStepLog ρ y nd d).2 := by
  have hs := CallLog.dutyStepLog_state ρ y nd d
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · rename_i hsel
    have ha := actLog_time nd.st d
    have hr := releaseAllLog_time ρ y (some d) ⟨(CallLog.actLog nd.st d).1.1, nd.seen⟩
      (ρ.signedCandidate y d (CallLog.actLog nd.st d).1.2)
    have hfin : (CallLog.releaseAllLog ρ y (some d) ⟨(CallLog.actLog nd.st d).1.1, nd.seen⟩
        (ρ.signedCandidate y d (CallLog.actLog nd.st d).1.2)).1.1.st.time =
        (CallLog.actLog nd.st d).1.1.time := by
      rw [CallLog.releaseAllLog_state]
      exact releaseAll_invariant (P := protoOf (epbsFamily ep) E)
        (fun s => s.time = (CallLog.actLog nd.st d).1.1.time) ρ.hash _ _ _
        (fun s o hs _ h => (congrArg Prod.snd (recordOwn_key_time s o hs)).trans h) rfl
    rw [hfin]
    exact ha.append hr
  · exact SlotOK.nil _

private theorem runDutiesLog_time (y : W) {t : Time} (ds : List Duty)
    (hds : ∀ d ∈ ds, ∀ t', d = .receive t' → t' = t) (nd : CallLog.EngineNode ep E)
    (ht : nd.st.time = t) :
    (CallLog.runDutiesLog ρ y nd ds).1.1.st.time = t ∧
      SlotOK t (CallLog.runDutiesLog ρ y nd ds).2 := by
  unfold CallLog.runDutiesLog
  generalize hb : (nd, ([] : List (protoOf (epbsFamily ep) E).Object)) = b
  replace ht : b.1.st.time = t := by rw [← hb]; exact ht
  clear hb
  induction ds generalizing b with
  | nil => exact ⟨ht, SlotOK.nil _⟩
  | cons d ds ih =>
    rw [foldLog_cons']
    have hd : (CallLog.dutyStepLog ρ y b.1 d).1.1.st.time = t := by
      rw [CallLog.dutyStepLog_state]
      exact FGProjection.Calls.time_dutyStep ρ y b.1 d ht (hds d List.mem_cons_self)
    have h := dutyStepLog_time ρ y b.1 d
    rw [hd] at h
    obtain ⟨k₁, k₂⟩ := ih (fun d' h => hds d' (List.mem_cons_of_mem _ h))
      ((CallLog.dutyStepLog ρ y b.1 d).1.1, b.2 ++ (CallLog.dutyStepLog ρ y b.1 d).1.2) hd
    exact ⟨k₁, h.append k₂⟩

private theorem tickLog_time (nd : CallLog.EngineNode ep E) (y : W) (t : Time) :
    SlotOK t (CallLog.tickLog ρ nd y t).2 := by
  unfold CallLog.tickLog
  dsimp only
  split
  · have hds : ∀ d ∈ (protoOf (epbsFamily ep) E).duties t, ∀ t', d = .receive t' → t' = t := by
      intro d hd t' he
      subst he
      revert hd
      change Duty.receive t' ∈ [Duty.tick t] ++
        (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then [Duty.propose _] else []) ++
        (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [Duty.offer _] else []) ++
        [.receive t, .release, .attest, .retry] → t' = t
      split_ifs <;> simp
    obtain ⟨h₁, h₂⟩ := runDutiesLog_time ρ y _ hds
      ⟨(protoOf (epbsFamily ep) E).clock nd.st t (mempool ρ.inbox y t), nd.seen⟩ rfl
    refine h₂.append ?_
    have h := releaseAllLog_time ρ y none (CallLog.runDutiesLog ρ y
        ⟨(protoOf (epbsFamily ep) E).clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
        ((protoOf (epbsFamily ep) E).duties t)).1.1
      (gossipCandidates (protoOf (epbsFamily ep) E) (CallLog.runDutiesLog ρ y
        ⟨(protoOf (epbsFamily ep) E).clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
        ((protoOf (epbsFamily ep) E).duties t)).1.1.st t)
    rw [h₁] at h
    exact h
  · exact SlotOK.nil _

private theorem deliverLog_time (nd : CallLog.EngineNode ep E) (y : W) (o) (t : Time)
    (hsel : ρ.ownKey y ∈ ρ.sel .localDuty) :
    SlotOK t (CallLog.deliverLog ρ nd y o t).2 := by
  let P := protoOf (epbsFamily ep) E
  let start : CallLog.EngineNode ep E := ⟨P.process nd.st o (digests ρ.hash o), nd.seen ++ [o]⟩
  let a := CallLog.dutyStepLog ρ y start (.receive t)
  have ha : a.1.1.st.time = t := by
    change (CallLog.dutyStepLog ρ y start (.receive t)).1.1.st.time = t
    unfold CallLog.dutyStepLog
    dsimp only
    split
    · rw [CallLog.releaseAllLog_state]
      refine releaseAll_invariant (P := P) (fun s => s.time = t) ρ.hash _ _ _
        (fun s o hs _ h => (congrArg Prod.snd (recordOwn_key_time s o hs)).trans h) ?_
      have h := congrArg (fun x => x.1.time) (CallLog.actLog_state (start.st : Local ep (pubOf E))
        (.receive t))
      exact h.trans (congrArg Prod.snd (act_key_time start.st (.receive t)))
    · rename_i hn
      exact (hn hsel).elim
  let b := CallLog.dutyStepLog ρ y a.1.1 .release
  have hb : b.1.1.st.time = t := by
    change (CallLog.dutyStepLog ρ y a.1.1 .release).1.1.st.time = t
    rw [CallLog.dutyStepLog_state]
    exact FGProjection.Calls.time_dutyStep ρ y a.1.1 .release ha (fun _ h => by cases h)
  have hrun : CallLog.runDutiesLog ρ y start (P.deliverDuties t) =
      ((b.1.1, a.1.2 ++ b.1.2 ++ []), a.2 ++ (b.2 ++ [])) := by
    unfold CallLog.runDutiesLog
    erw [foldLog_cons', foldLog_cons']
    simp [CallLog.foldLog, a, b]
  unfold CallLog.deliverLog
  dsimp only
  erw [hrun]
  dsimp only
  have h1 := dutyStepLog_time ρ y start (.receive t)
  have h2 := dutyStepLog_time ρ y a.1.1 .release
  change SlotOK a.1.1.st.time a.2 at h1
  change SlotOK b.1.1.st.time b.2 at h2
  rw [ha] at h1
  rw [hb] at h2
  have h3 := releaseAllLog_time ρ y none b.1.1 (gossipCandidates P b.1.1.st t)
  rw [hb] at h3
  exact (h1.append (h2.append (SlotOK.nil _))).append h3

end Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem eventLog_slot (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    SlotOK (evtTime r i) (eventLog r y i) := by
  unfold eventLog
  cases hev : r.2.events[i]? with
  | none => exact SlotOK.nil _
  | some ev =>
    have ht : evtTime r i = ev.time := by simp [evtTime, Model.Run.cutTime, hev]
    rw [ht]
    cases ev with
    | tick v t =>
      dsimp only
      split
      · exact tickLog_time r.2 _ y t
      · exact SlotOK.nil _
    | deliver v o t =>
      dsimp only
      split
      · refine deliverLog_time r.2 _ y o t ?_
        rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
        exact Finset.mem_univ _
      · exact SlotOK.nil _
    | restart v t =>
      dsimp only
      split
      · intro e he B hc
        simp [CallLog.restartLog, CallLog.entries, Node.restart, Node.acCall] at he
        rw [he] at hc
        cases hc
      · exact SlotOK.nil _

/-- **An accepted block is not from the future**: the slot of a block accepted at an event
starts at or before the event's time. -/
theorem slotStart_le_of_accept (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {B : Beacon (Fintype.card V)} (h : AcceptAt r y i B) :
    4 * r.1.ΔAC * B.slot ≤ evtTime r i := by
  obtain ⟨hi, e, he, hc⟩ := h
  have hs := eventLog_slot hv y i e he B hc
  have ht0 : 0 ≤ evtTime r i :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono 0 (i + 1)
      (Nat.zero_le _) hi
  let P := (Family.params (Reads.atCut r y i)).toParams
  have hspec : P.slotTime (P.slotOf (evtTime r i)) ≤ evtTime r i :=
    Nat.findGreatest_spec (P := fun s => P.slotTime s ≤ evtTime r i) (Nat.zero_le _)
      (by rw [P.slotTime_zero]; exact ht0)
  exact (P.slotTime_strictMono.monotone hs).trans hspec

/-- A block held in a store of an event, other than genesis, has a slot that starts at or
before that event's time. -/
theorem slotStart_le_of_held (hv : (epbsSystem ep V).Valid r) {y : V} {k p : Nat}
    (hk : k < r.2.events.length) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (fgBeforeCall r y k p).tree) : 4 * r.1.ΔAC * B.slot ≤ evtTime r k := by
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have ht0 : 0 ≤ evtTime r k := laws.cutTime_mono 0 (k + 1) (Nat.zero_le _) hk
  rcases held_atCut_source (r := r) y (k + 1) ((fgBeforeCall_tree_bounds (r := r) y k p).2 hB) with
    hg | ⟨k₀, hk₀, ha⟩
  · rw [hg]
    have h0 : ((Family.params (Reads.atCut r y (k + 1))).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y (k + 1)))).genesisPayload).slot = 0 := rfl
    rw [h0]
    simpa using ht0
  · exact (slotStart_le_of_accept hv ha).trans (laws.cutTime_mono (k₀ + 1) (k + 1) hk₀ hk)

end Consensus.EpbsGoldilocks

end
