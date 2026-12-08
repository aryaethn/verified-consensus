module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TickHeadCalls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

/-! # A ballot message call is not of a future slot

An ingest calls the AC on a HEAD or PTC ballot only after its future-slot check, at the node's
clock. Within an event the clock is the event time or earlier, so every ballot message call of an
event is of a slot at most the event time's (`eventLog_ballot_slot`). -/

public section

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Every HEAD or PTC message call of `log` is on a ballot of a slot at most `s`. -/
def CallsBelow {sp : Goldilocks.AC.ACParams} (s : Nat) (log : List (LogEntry sp)) : Prop :=
  ∀ e ∈ log, ∀ ℓ, e.cut = .ac ℓ →
    (∀ v, ℓ.call = .message (.head v) → v.slot ≤ s) ∧
      ∀ v, ℓ.call = .message (.ptc v) → v.slot ≤ s

theorem callsBelow_iff {sp : Goldilocks.AC.ACParams} (s : Nat) (log : List (LogEntry sp)) :
    CallsBelow s log ↔ ∀ e ∈ log, ∀ ℓ, e.cut = .ac ℓ →
      (∀ v, ℓ.call = .message (.head v) → v.slot ≤ s) ∧
        ∀ v, ℓ.call = .message (.ptc v) → v.slot ≤ s := Iff.rfl

private theorem CallsBelow.nil {sp : Goldilocks.AC.ACParams} (s : Nat) :
    CallsBelow s ([] : List (LogEntry sp)) := fun _ h => by cases h

private theorem CallsBelow.append {sp : Goldilocks.AC.ACParams} {s : Nat}
    {l₁ l₂ : List (LogEntry sp)} (h₁ : CallsBelow s l₁) (h₂ : CallsBelow s l₂) :
    CallsBelow s (l₁ ++ l₂) := fun e he =>
  (List.mem_append.mp he).elim (h₁ e) (h₂ e)

private theorem CallsBelow.mono {sp : Goldilocks.AC.ACParams} {s s' : Nat}
    {l : List (LogEntry sp)} (h : CallsBelow s l) (hs : s ≤ s') : CallsBelow s' l :=
  fun e he ℓ hc => ⟨fun v hv => ((h e he ℓ hc).1 v hv).trans hs,
    fun v hv => ((h e he ℓ hc).2 v hv).trans hs⟩

/-- Logged cuts with no ballot message call. -/
private theorem CallsBelow.entries {s : Nat} (L : Local ep p) (o : Origin p.n)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : ∀ ℓ, .ac ℓ ∈ r.2 → ∀ m, ℓ.call = .message m → ∃ x, m = .observation x) :
    CallsBelow s (entries L o r) := by
  intro e he ℓ hc
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
  cases c with
  | fg _ => cases hc
  | ac ℓ' =>
    cases hc
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;>
      obtain ⟨x, hx⟩ := hr _ hcm _ hv <;> cases hx

/-- **An ingest calls the AC only on ballots of the clock's slot or earlier.** -/
private theorem ingestLog_callsBelow (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (origin : Origin p.n) :
    CallsBelow ((params L).slot L.time) (ingestLog L o ds origin).2 := by
  classical
  intro e he ℓ hc
  have key : ∀ m, ℓ.call = .message m → o.msg = .data (.ac m) ∧ ¬ futureSlot L o := by
    intro m hm
    unfold ingestLog at he
    split at he
    · cases he
    split at he
    · cases he
    split at he
    · cases he
    rename_i hfut
    split at he
    · cases he
    cases hmsg : o.msg with
    | item i =>
      simp only [hmsg] at he
      split at he
      · split at he
        · split at he <;>
          · obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
            simp only [Goldilocks.Node.onBlock] at hcm
            split at hcm
            · cases hcm
            split at hcm
            · simp only [List.mem_singleton] at hcm
              subst hcm; cases hc
            · simp only [List.mem_cons] at hcm
              rcases hcm with rfl | rfl | h
              · cases hc
              · cases hc; cases hm
              · cases h
        · cases he
      · cases he
    | data d =>
      simp only [hmsg] at he
      cases d with
      | ac m' =>
        dsimp only at he
        split at he
        · obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
          simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall,
            List.mem_singleton] at hcm
          subst hcm
          cases hc
          cases hm
          exact ⟨rfl, hfut⟩
        · cases he
      | fg a =>
        dsimp only at he
        split at he
        · obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
          simp only [Goldilocks.Node.onAttestation, List.mem_singleton] at hcm
          subst hcm
          cases hc
        · cases he
      | _ => cases he
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨hmsg, hfut⟩ := key _ hv
    by_contra hlt
    exact hfut (Or.inl ⟨v, hmsg, Nat.lt_of_not_le hlt⟩)
  · obtain ⟨hmsg, hfut⟩ := key _ hv
    by_contra hlt
    exact hfut (Or.inr (Or.inl ⟨v, hmsg, Nat.lt_of_not_le hlt⟩))

private theorem retryLog_callsBelow (n : Nat) (L : Local ep p) :
    CallsBelow ((params L).slot L.time) (retryLog n L).2 := by
  classical
  induction n generalizing L with
  | zero => exact CallsBelow.nil _
  | succ n ih =>
    unfold retryLog
    split
    · exact CallsBelow.nil _
    · rename_i e _
      let L₁ : Local ep p := {L with pending := L.pending.erase e}
      have hi := ingestLog_callsBelow L₁ e.1 e.2 (.retry e.1)
      have ht : (release (ingestLog L₁ e.1 e.2 (.retry e.1)).1).time = L.time := by
        rw [ingestLog_state, release_time, ingest_time]
      have h₂ := ih (release (ingestLog L₁ e.1 e.2 (.retry e.1)).1)
      rw [ht] at h₂
      exact hi.append h₂

private theorem recordOwnLog_callsBelow (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (d : Option Duty) :
    CallsBelow ((params L).slot L.time) (recordOwnLog L o ds d).2 := by
  classical
  unfold recordOwnLog
  dsimp only
  have hA := ingestLog_callsBelow (noteProposals L [o] ds) o ds (.own d o true)
  have hAt : (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1).time =
      L.time := by
    rw [ingestLog_state, release_time, ingest_time]; rfl
  change CallsBelow ((params L).slot L.time) _ at hA
  generalize ingestLog (noteProposals L [o] ds) o ds (.own d o true) = A at hA hAt ⊢
  generalize (if L.atTick = true then 0 else (release A.1).pending.length) = n
  have hR := retryLog_callsBelow n (release A.1)
  have hRt : (retryLog n (release A.1)).1.time = L.time := by
    rw [retryLog_state, (retry_seen_sub_time n _).2, hAt]
  rw [hAt] at hR
  have h₀ := hA.append hR
  generalize retryLog n (release A.1) = R at h₀ hRt ⊢
  split
  · rename_i ev _
    split
    · have hobs : CallsBelow ((params L).slot L.time) (entries R.1 (.own d o false)
          (Goldilocks.Node.onMessage R.1.key R.1.node R.1.time
            (.observation ⟨ev.slot, ev.root, ev.payload⟩))) := by
        refine CallsBelow.entries _ _ _ ?_
        intro ℓ hℓ m hm
        simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall,
          List.mem_singleton] at hℓ
        cases hℓ
        cases hm
        exact ⟨_, rfl⟩
      have h₅ := fun n => retryLog_callsBelow n (publish R.1 none
        (Goldilocks.Node.onMessage R.1.key R.1.node R.1.time
          (.observation ⟨ev.slot, ev.root, ev.payload⟩)))
      have hpt : (publish R.1 none (Goldilocks.Node.onMessage R.1.key R.1.node R.1.time
          (.observation ⟨ev.slot, ev.root, ev.payload⟩))).time = L.time := by
        unfold publish; rw [← hRt]; rfl
      rw [hpt] at h₅
      exact (h₀.append hobs).append (h₅ _)
    · exact h₀
  · exact h₀

private theorem processLog_callsBelow (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (origin : Origin p.n) :
    CallsBelow ((params L).slot L.time) (processLog L o ds origin).2 := by
  unfold processLog foldLog
  suffices ∀ (xs : List (Object p.n)) (acc : Local ep p × List (LogEntry (params L))),
      acc.1.time = L.time → CallsBelow ((params L).slot L.time) acc.2 →
      CallsBelow ((params L).slot L.time) (xs.foldl (fun (r : Local ep p ×
        List (LogEntry (params L))) x =>
          let u := (fun u x =>
            let a := ingestLog u x ds origin
            let v := release a.1
            let b := retryLog v.pending.length v
            (b.1, a.2 ++ b.2)) r.1 x; (u.1, r.2 ++ u.2)) acc).2 from
    this _ _ rfl (CallsBelow.nil _)
  intro xs
  induction xs with
  | nil => intro acc _ h; exact h
  | cons x xs ih =>
    intro acc ht h
    refine ih _ ?_ ?_
    · dsimp only
      rw [retryLog_state, (retry_seen_sub_time _ _).2, release_time, ingestLog_state,
        ingest_time, ht]
    · have hi := ingestLog_callsBelow acc.1 x ds origin
      have hr := retryLog_callsBelow (release (ingestLog acc.1 x ds origin).1).pending.length
        (release (ingestLog acc.1 x ds origin).1)
      have ht' : (release (ingestLog acc.1 x ds origin).1).time = L.time := by
        rw [release_time, ingestLog_state, ingest_time, ht]
      rw [ht'] at hr
      rw [ht] at hi
      exact h.append (hi.append hr)

/-- The times an act duty runs at: a receipt at its own time, every other duty at the clock. -/
private theorem actLog_callsBelow (L : Local ep p) (d : Duty) {T : Time}
    (hL : L.time ≤ T) (hd : ∀ u, d = .receive u → u ≤ T) :
    CallsBelow ((params L).slot T) (actLog L d).2 := by
  classical
  have hs : (params L).slot L.time ≤ (params L).slot T := clock_slot_mono hL
  cases d with
  | retry => exact (retryLog_callsBelow L.pending.length L).mono hs
  | receive t =>
    have ht : (params L).slot t ≤ (params L).slot T :=
      clock_slot_mono (hd t rfl)
    simp only [actLog, foldLog]
    suffices ∀ (xs : List (Object p.n × List (Item p.n × Nat)))
        (acc : Local ep p × List (LogEntry (params L))),
        acc.1.time = t → CallsBelow ((params L).slot t) acc.2 →
        CallsBelow ((params L).slot t) (xs.foldl (fun (r : Local ep p ×
          List (LogEntry (params L))) x =>
            let u := processLog r.1 x.1 x.2 (.duty (.receive t)); (u.1, r.2 ++ u.2)) acc).2 from
      (this _ _ rfl (CallsBelow.nil _)).mono ht
    intro xs
    induction xs with
    | nil => intro acc _ h; exact h
    | cons x xs ih =>
      intro acc hta h
      refine ih _ ?_ ?_
      · dsimp only
        rw [processLog_state, (process_seen_sub_time _ _ _).2, hta]
      · have := processLog_callsBelow acc.1 x.1 x.2 (.duty (.receive t))
        rw [hta] at this
        exact h.append this
  | tick t =>
    refine CallsBelow.entries _ _ _ ?_
    intro ℓ hℓ m hm
    simp only [Goldilocks.Node.acCall, List.mem_singleton] at hℓ
    cases hℓ
    cases hm
  | propose s =>
    have hl : CallsBelow ((params L).slot T) (entries L (.duty (.propose s))
        ((Goldilocks.Node.acProposal L.node L.time).1,
          [(Goldilocks.Node.acProposal L.node L.time).2.1])) := by
      refine CallsBelow.entries _ _ _ ?_
      intro ℓ hℓ m hm
      simp only [Goldilocks.Node.acProposal, List.mem_singleton] at hℓ
      cases hℓ
      cases hm
    simp only [actLog]
    split <;> exact hl
  | offer s =>
    simp only [actLog, act]
    exact CallsBelow.nil _
  | release => exact CallsBelow.nil _
  | attest =>
    have hl : CallsBelow ((params L).slot T) (entries L (.duty .attest)
        ((Goldilocks.Node.acToFG L.node L.time).1,
          [(Goldilocks.Node.acToFG L.node L.time).2.1])) := by
      refine CallsBelow.entries _ _ _ ?_
      intro ℓ hℓ m hm
      simp only [Goldilocks.Node.acToFG, List.mem_singleton] at hℓ
      cases hℓ
      cases hm
    have hfg : ∀ e : LogEntry (params L), (∀ ℓ, e.cut ≠ .ac ℓ) →
        CallsBelow ((params L).slot T) [e] := by
      intro e he e' he' ℓ hc
      rw [List.mem_singleton.mp he'] at hc
      exact (he ℓ hc).elim
    simp only [actLog]
    split
    · exact CallsBelow.nil _
    · split
      · exact hl
      · split
        · exact hl.append (hfg _ fun ℓ h => by cases h)
        · exact hl.append (hfg _ fun ℓ h => by cases h)

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

private theorem releaseAllLog_callsBelow (y : V) (d : Option Duty) (nd : EngineNode ep E) (cs)
    {T : Time} (hT : nd.st.time ≤ T) :
    CallsBelow ((params nd.st).slot T) (releaseAllLog ρ y d nd cs).2 ∧
      (releaseAllLog ρ y d nd cs).1.1.st.time ≤ T := by
  induction cs generalizing nd with
  | nil => exact ⟨CallsBelow.nil _, hT⟩
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · have h₁ := (recordOwnLog_callsBelow nd.st c (Model.digests ρ.hash c) d).mono
        (clock_slot_mono hT)
      have ht : (recordOwnLog nd.st c (Model.digests ρ.hash c) d).1.time ≤ T := by
        erw [recordOwnLog_state, recordOwn_time]; exact hT
      obtain ⟨h₃, h₄⟩ := ih ⟨(recordOwnLog nd.st c (Model.digests ρ.hash c) d).1,
        nd.seen ++ [c]⟩ ht
      exact ⟨h₁.append h₃, h₄⟩
    · exact ih nd hT

private theorem dutyStepLog_callsBelow (y : V) (nd : EngineNode ep E) (d : Duty) {T : Time}
    (hT : nd.st.time ≤ T) (hd : ∀ u, d = .receive u → u ≤ T) :
    CallsBelow ((params nd.st).slot T) (dutyStepLog ρ y nd d).2 ∧
      (dutyStepLog ρ y nd d).1.1.st.time ≤ T := by
  unfold dutyStepLog
  dsimp only
  split
  · have h₁ := actLog_callsBelow nd.st d hT hd
    have ht : (actLog nd.st d).1.1.time ≤ T := by
      erw [actLog_state, act_time]
      cases d with
      | receive u => exact hd u rfl
      | _ => exact hT
    obtain ⟨h₃, h₄⟩ := releaseAllLog_callsBelow ρ y (some d) ⟨(actLog nd.st d).1.1, nd.seen⟩ _ ht
    exact ⟨h₁.append h₃, h₄⟩
  · exact ⟨CallsBelow.nil _, hT⟩

private theorem runDutiesLog_callsBelow (y : V) (nd : EngineNode ep E) (ds : List Duty)
    {T : Time} (hT : nd.st.time ≤ T) (hds : ∀ d ∈ ds, ∀ u, d = .receive u → u ≤ T) :
    CallsBelow ((params nd.st).slot T) (runDutiesLog ρ y nd ds).2 ∧
      (runDutiesLog ρ y nd ds).1.1.st.time ≤ T := by
  unfold runDutiesLog foldLog
  suffices ∀ (ys : List Duty)
      (acc : (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
        List (LogEntry (params nd.st))),
      (∀ d ∈ ys, ∀ u, d = .receive u → u ≤ T) →
      CallsBelow ((params nd.st).slot T) acc.2 → acc.1.1.st.time ≤ T →
      CallsBelow ((params nd.st).slot T) (ys.foldl (fun r x =>
        let u := (fun (r : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) d =>
          let u := dutyStepLog ρ y r.1 d; ((u.1.1, r.2 ++ u.1.2), u.2)) r.1 x;
        (u.1, r.2 ++ u.2)) acc).2 ∧
      (ys.foldl (fun r x =>
        let u := (fun (r : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) d =>
          let u := dutyStepLog ρ y r.1 d; ((u.1.1, r.2 ++ u.1.2), u.2)) r.1 x;
        (u.1, r.2 ++ u.2)) acc).1.1.st.time ≤ T from
    this ds ((nd, []), []) hds (CallsBelow.nil _) hT
  intro ys
  induction ys with
  | nil => intro acc _ h₁ h₂; exact ⟨h₁, h₂⟩
  | cons d ys ih =>
    intro acc hys h₁ h₂
    obtain ⟨h₄, h₅⟩ := dutyStepLog_callsBelow ρ y acc.1.1 d h₂ (hys d List.mem_cons_self)
    exact ih _ (fun d' hd' => hys d' (List.mem_cons_of_mem _ hd')) (h₁.append h₄) h₅

/-- The duties of a tick and of a delivery at `t` receive at `t` only. -/
private theorem duties_receive {t : Time} {d : Duty}
    (hd : d ∈ (Model.protoOf (epbsFamily ep) E).duties t ∨
      d ∈ (Model.protoOf (epbsFamily ep) E).deliverDuties t) {u : Time}
    (hu : d = .receive u) : u = t := by
  have hd' : d ∈ (List.append ([.tick t] ++
      (if t > 0 ∧ t % (4*E.ΔAC) = 0 then [.propose (t / (4*E.ΔAC)).toNat] else []) ++
      (if t % (4*E.ΔAC) = 2*E.ΔAC then [.offer ((t / (4*E.ΔAC)).toNat+1)] else []))
      [.receive t, .release, .attest, .retry] : List Duty) ∨
      d ∈ ([.receive t, .release] : List Duty) := hd
  subst hu
  rcases hd' with hd | hd <;> (try split_ifs at hd) <;>
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Duty.receive.injEq, reduceCtorEq, false_or] at hd <;> exact hd

private theorem tickLog_callsBelow (nd : EngineNode ep E) (y : V) (t : Time) :
    CallsBelow ((params nd.st).slot t) (tickLog ρ nd y t).2 := by
  unfold tickLog
  dsimp only
  split
  · let start : EngineNode ep E :=
      ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t (Model.mempool ρ.inbox y t), nd.seen⟩
    have hst : start.st.time = t := rfl
    have h₁ := runDutiesLog_callsBelow ρ y start ((Model.protoOf (epbsFamily ep) E).duties t)
      hst.le (fun d hd u hu => (duties_receive (Or.inl hd) hu).le)
    have h₂ := releaseAllLog_callsBelow ρ y none (runDutiesLog ρ y start
      ((Model.protoOf (epbsFamily ep) E).duties t)).1.1 (Model.gossipCandidates _
        (runDutiesLog ρ y start ((Model.protoOf (epbsFamily ep) E).duties t)).1.1.st t)
      (T := t) h₁.2
    exact h₁.1.append h₂.1
  · exact CallsBelow.nil _

private theorem deliverLog_callsBelow (nd : EngineNode ep E) (y : V)
    (o : (Model.protoOf (epbsFamily ep) E).Object) {t : Time} (hT : nd.st.time ≤ t) :
    CallsBelow ((params nd.st).slot t) (deliverLog ρ nd y o t).2 := by
  unfold deliverLog
  dsimp only
  let start : EngineNode ep E := ⟨(Model.protoOf (epbsFamily ep) E).process nd.st o
    (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash o), nd.seen ++ [o]⟩
  have hst : start.st.time ≤ t := hT
  have h₁ := runDutiesLog_callsBelow ρ y start
    ((Model.protoOf (epbsFamily ep) E).deliverDuties t) hst
    (fun d hd u hu => (duties_receive (Or.inr hd) hu).le)
  have h₂ := releaseAllLog_callsBelow ρ y none (runDutiesLog ρ y start
    ((Model.protoOf (epbsFamily ep) E).deliverDuties t)).1.1 (Model.gossipCandidates _
      (runDutiesLog ρ y start ((Model.protoOf (epbsFamily ep) E).deliverDuties t)).1.1.st t)
    (T := t) h₁.2
  exact h₁.1.append h₂.1

end Engine

end Consensus.EpbsGoldilocks.CallLog

namespace Consensus.EpbsGoldilocks

open Family CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **A ballot message call of an event is of a slot at most the event time's.** -/
theorem eventLog_ballot_slot {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {e : LogEntry (params (Reads.atCut r y k))} (he : e ∈ eventLog r y k)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y k)))} (hc : e.cut = .ac ℓ) :
    (∀ v, ℓ.call = .message (.head v) → v.slot ≤ (params (Reads.atCut r y k)).slot (evtTime r k)) ∧
      ∀ v, ℓ.call = .message (.ptc v) →
        v.slot ≤ (params (Reads.atCut r y k)).slot (evtTime r k) := by
  have hkl := lt_length_of_mem_eventLog he
  have htime : (Reads.atCut r y k).time ≤ evtTime r k :=
    (poolBound_iff.mp (poolBound_atCut hv y hkl (poolInv hv y k))).2.1
  unfold eventLog at he
  cases hev : r.2.events[k]? with
  | none => rw [hev] at he; cases he
  | some ev =>
    rw [hev] at he
    have ht : evtTime r k = ev.time := evtTime_of_getElem hev
    cases ev with
    | tick w t =>
      dsimp only at he
      split_ifs at he with hyw
      · subst hyw
        rw [ht]
        exact tickLog_callsBelow r.2 _ y t e he ℓ hc
      · cases he
    | deliver w o t =>
      dsimp only at he
      split_ifs at he with hyw
      · subst hyw
        rw [ht] at htime ⊢
        exact deliverLog_callsBelow r.2 _ y o htime e he ℓ hc
      · cases he
    | restart w t =>
      dsimp only at he
      split_ifs at he with hyw
      · subst hyw
        simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
          List.map_nil, List.mem_singleton] at he
        subst he
        cases hc
        refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;> cases hv
      · cases he

end Consensus.EpbsGoldilocks

end
