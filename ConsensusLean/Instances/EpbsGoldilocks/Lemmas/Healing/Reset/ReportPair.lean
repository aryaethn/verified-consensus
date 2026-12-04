module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine

public section

/-! # The FG attempt paired with a logged report

Only the public attest duty calls `ac_to_fg`, and it logs the FG attempt on the returned
beacon immediately after the report. That duty runs only in a tick, at the tick's time,
so recomputing the report at the event time gives the logged return. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Family Wire

/-- No entry of the fragment is an `ac_to_fg` report. -/
private def NoReport {sp : Goldilocks.AC.ACParams} (log : List (LogEntry sp)) : Prop :=
  ∀ e ∈ log, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .toFG

/-- Each report that returns a beacon when replayed at `t` is followed by the FG attempt
on that beacon. -/
private def Paired {sp : Goldilocks.AC.ACParams} (t : Time) (log : List (LogEntry sp)) : Prop :=
  ∀ q e ℓ B, log[q]? = some e → e.cut = .ac ℓ → ℓ.call = .toFG →
    ((epbsAC sp).toFG e.acPre ℓ.frame t).2 = some B →
    ∃ e' opt, log[q+1]? = some e' ∧ e'.cut = .fg (.attest B opt)

private theorem NoReport.nil {sp : Goldilocks.AC.ACParams} : NoReport ([] : List (LogEntry sp)) :=
  fun _ h => (List.not_mem_nil h).elim

private theorem NoReport.append {sp : Goldilocks.AC.ACParams} {a b : List (LogEntry sp)}
    (ha : NoReport a) (hb : NoReport b) : NoReport (a ++ b) := fun e he =>
  (List.mem_append.mp he).elim (ha e) (hb e)

private theorem NoReport.paired {sp : Goldilocks.AC.ACParams} {log : List (LogEntry sp)}
    (h : NoReport log) (t : Time) : Paired t log := by
  intro q e ℓ B he hc ht _
  exact (h e (List.mem_of_getElem? he) ℓ hc ht).elim

private theorem Paired.append {sp : Goldilocks.AC.ACParams} {t : Time} {a b : List (LogEntry sp)}
    (ha : Paired t a) (hb : Paired t b) : Paired t (a ++ b) := by
  intro q e ℓ B he hc ht hB
  by_cases hq : q < a.length
  · rw [List.getElem?_append_left hq] at he
    obtain ⟨e', opt, he', hc'⟩ := ha q e ℓ B he hc ht hB
    have hq' : q + 1 < a.length := (List.getElem?_eq_some_iff.mp he').1
    exact ⟨e', opt, by rw [List.getElem?_append_left hq']; exact he', hc'⟩
  · rw [List.getElem?_append_right (by omega)] at he
    obtain ⟨e', opt, he', hc'⟩ := hb _ e ℓ B he hc ht hB
    refine ⟨e', opt, ?_, hc'⟩
    rw [List.getElem?_append_right (by omega)]
    rwa [show q + 1 - a.length = q - a.length + 1 by omega]

private theorem foldl_log_acc {α β γ : Type} (f : β → α → β × List γ) (xs : List α) (b : β)
    (acc : List γ) :
    xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) (b, acc) =
      ((CallLog.foldLog f b xs).1, acc ++ (CallLog.foldLog f b xs).2) := by
  induction xs generalizing b acc with
  | nil => simp [CallLog.foldLog]
  | cons x xs ih =>
    simp only [CallLog.foldLog, List.foldl_cons, List.nil_append] at ih ⊢
    rw [ih, ih (acc := (f b x).2)]
    simp

private theorem foldLog_cons {α β γ : Type} (f : β → α → β × List γ) (b : β) (x : α)
    (xs : List α) :
    CallLog.foldLog f b (x :: xs) =
      ((CallLog.foldLog f (f b x).1 xs).1, (f b x).2 ++ (CallLog.foldLog f (f b x).1 xs).2) := by
  conv_lhs => unfold CallLog.foldLog
  rw [List.foldl_cons]
  exact foldl_log_acc f xs _ _

private theorem NoReport.foldLog {α β : Type} {sp : Goldilocks.AC.ACParams}
    (f : β → α → β × List (LogEntry sp)) (hf : ∀ b a, NoReport (f b a).2) (b : β)
    (xs : List α) : NoReport (CallLog.foldLog f b xs).2 := by
  induction xs generalizing b with
  | nil => exact NoReport.nil
  | cons x xs ih =>
    rw [foldLog_cons]
    exact (hf b x).append (ih _)

private theorem noReport_ite {sp : Goldilocks.AC.ACParams} {α : Type} {c : Prop} [Decidable c]
    {a b : α × List (LogEntry sp)} (ha : NoReport a.2) (hb : NoReport b.2) :
    NoReport (if c then a else b).2 := by
  split <;> assumption

section Fragments

variable {ep : EpbsParams} {p : Model.Public}

private theorem NoReport.entries (L : Local ep p) (o : Origin p.n)
    (r : NodeState (epbsAC (params L)) × List (Cut (epbsAC (params L))))
    (h : ∀ ℓ, .ac ℓ ∈ r.2 → ℓ.call ≠ .toFG) : NoReport (CallLog.entries L o r) := by
  intro e he ℓ hc
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
  have hc' : c = .ac ℓ := hc
  subst hc'
  exact h ℓ hcm

private theorem NoReport.ingest (L : Local ep p) (o : Object p.n) (ds) (origin) :
    NoReport (CallLog.ingestLog L o ds origin).2 := by
  classical
  unfold CallLog.ingestLog
  split
  · exact NoReport.nil
  split
  · exact NoReport.nil
  split
  · exact NoReport.nil
  split
  · exact NoReport.nil
  dsimp only
  split
  · split
    · exact NoReport.entries _ _ _ (by simp [Node.onMessage, Node.acCall])
    · exact NoReport.nil
  · split
    · exact NoReport.entries _ _ _ (by simp [Node.onAttestation])
    · exact NoReport.nil
  · exact NoReport.nil
  · split <;> try exact NoReport.nil
    split
    · have h : ∀ (M : Local ep p) B,
          NoReport (CallLog.entries M origin (Node.onBlock M.key M.node M.time B)) := by
        intro M B
        apply NoReport.entries
        unfold Node.onBlock
        split
        · simp
        · split <;> simp [Node.acCall]
      exact noReport_ite (h _ _) (h _ _)
    · exact NoReport.nil

private theorem NoReport.retry (k : Nat) (L : Local ep p) :
    NoReport (CallLog.retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact NoReport.nil
  | succ k ih =>
    unfold CallLog.retryLog
    split
    · exact NoReport.nil
    · exact (NoReport.ingest _ _ _ _).append (ih _)

private theorem NoReport.process (L : Local ep p) (o : Object p.n) (ds) (origin) :
    NoReport (CallLog.processLog L o ds origin).2 :=
  NoReport.foldLog _ (fun u x => by
    dsimp only
    exact (NoReport.ingest u x ds origin).append (NoReport.retry _ _)) _ _

private theorem NoReport.recordOwn (L : Local ep p) (o : Object p.n) (ds) (d) :
    NoReport (CallLog.recordOwnLog L o ds d).2 := by
  classical
  let M := noteProposals L [o] ds
  let a := CallLog.ingestLog M o ds (.own d o true)
  let b := release a.1
  have h : NoReport (a.2 ++ (CallLog.retryLog (if L.atTick then 0 else b.pending.length) b).2) :=
    (NoReport.ingest M o ds _).append (NoReport.retry _ _)
  unfold CallLog.recordOwnLog
  dsimp only
  cases hm : o.msg with
  | item => exact h
  | data x =>
    cases x with
    | fg | forwarded | forward | messageForward => exact h
    | ac m =>
      cases m <;> try exact h
      refine noReport_ite ?_ h
      dsimp only
      refine NoReport.append (NoReport.append h ?_) ?_
      · exact NoReport.entries _ _ _ (by simp [Node.onMessage, Node.acCall])
      · exact NoReport.retry _ _

private theorem act_noReport (L : Local ep p) {d : Duty} (hd : d ≠ .attest) :
    NoReport (CallLog.actLog L d).2 := by
  classical
  cases d with
  | retry => exact NoReport.retry _ _
  | receive t =>
    unfold CallLog.actLog
    exact NoReport.foldLog _ (fun U x => NoReport.process U x.1 x.2 _) _ _
  | tick t =>
    unfold CallLog.actLog
    exact NoReport.entries _ _ _ (by simp [Node.acCall])
  | propose s =>
    unfold CallLog.actLog
    dsimp only
    split <;> exact NoReport.entries _ _ _ (by simp [Node.acProposal])
  | offer | release => exact NoReport.nil
  | attest => exact (hd rfl).elim

private theorem paired_one {sp : Goldilocks.AC.ACParams} {t : Time} (e₀ : LogEntry sp)
    (h₀ : ∀ ℓ, e₀.cut = .ac ℓ → ((epbsAC sp).toFG e₀.acPre ℓ.frame t).2 = none) :
    Paired t [e₀] := by
  intro q e ℓ B he hc _ hB
  cases q with
  | zero =>
    obtain rfl := Option.some.inj he
    rw [h₀ ℓ hc] at hB
    cases hB
  | succ q => simp at he

private theorem paired_two {sp : Goldilocks.AC.ACParams} {t : Time} (e₀ e₁ : LogEntry sp)
    (R : Beacon sp.n) (opt : Option (FG.Att sp.n))
    (h₀ : ∀ ℓ, e₀.cut = .ac ℓ → ((epbsAC sp).toFG e₀.acPre ℓ.frame t).2 = some R)
    (h₁ : e₁.cut = .fg (.attest R opt)) : Paired t [e₀, e₁] := by
  intro q e ℓ B he hc _ hB
  match q with
  | 0 =>
    obtain rfl := Option.some.inj he
    obtain rfl := Option.some.inj ((h₀ ℓ hc).symm.trans hB)
    exact ⟨e₁, opt, rfl, h₁⟩
  | 1 =>
    obtain rfl := Option.some.inj he
    rw [h₁] at hc
    cases hc
  | q + 2 => simp at he

private theorem act_paired (L : Local ep p) (d : Duty) :
    Paired L.time (CallLog.actLog L d).2 := by
  classical
  by_cases hd : d = .attest
  · subst d
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · rw [ite_eq_left hp]
      exact NoReport.nil.paired _
    · rw [ite_eq_right hp]
      dsimp only
      split
      · rename_i hn
        exact paired_one _ (fun ℓ hc => by cases hc; exact hn)
      · rename_i R hR
        split <;> exact paired_two _ _ R _ (fun ℓ hc => by cases hc; exact hR) rfl
  · exact (act_noReport L hd).paired _

end Fragments

section Engine

variable {ep : EpbsParams} {W : Type} [Fintype W] {E : Env W}
  (ρ : Model.Run (epbsFamily ep) E)

open Model

private theorem NoReport.releaseAll (y : W) (d) (nd : CallLog.EngineNode ep E) (cs) :
    NoReport (CallLog.releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact NoReport.nil
  | cons c cs ih =>
    unfold CallLog.releaseAllLog
    dsimp only
    split
    · exact (NoReport.recordOwn _ _ _ _).append (ih _)
    · exact ih nd

private theorem dutyStep_noReport (y : W) (nd : CallLog.EngineNode ep E) {d : Duty}
    (hd : d ≠ .attest) : NoReport (CallLog.dutyStepLog ρ y nd d).2 := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · exact (act_noReport nd.st hd).append (NoReport.releaseAll ρ y _ _ _)
  · exact NoReport.nil

private theorem dutyStep_paired (y : W) (nd : CallLog.EngineNode ep E) (d : Duty) :
    Paired nd.st.time (CallLog.dutyStepLog ρ y nd d).2 := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · exact (act_paired nd.st d).append ((NoReport.releaseAll ρ y _ _ _).paired _)
  · exact NoReport.nil.paired _

private theorem runDuties_noReport (y : W) (ds : List Duty) (hds : ∀ d ∈ ds, d ≠ .attest)
    (nd : CallLog.EngineNode ep E) : NoReport (CallLog.runDutiesLog ρ y nd ds).2 := by
  unfold CallLog.runDutiesLog
  generalize (nd, ([] : List (protoOf (epbsFamily ep) E).Object)) = b
  induction ds generalizing b with
  | nil => exact NoReport.nil
  | cons d ds ih =>
    rw [foldLog_cons]
    exact (dutyStep_noReport ρ y _ (hds d List.mem_cons_self)).append
      (ih (fun d' h => hds d' (List.mem_cons_of_mem _ h)) _)

private theorem runDuties_paired (y : W) {t : Time} (ds : List Duty)
    (hds : ∀ d ∈ ds, ∀ t', d = .receive t' → t' = t) (nd : CallLog.EngineNode ep E)
    (ht : nd.st.time = t) : Paired t (CallLog.runDutiesLog ρ y nd ds).2 := by
  unfold CallLog.runDutiesLog
  generalize hb : (nd, ([] : List (protoOf (epbsFamily ep) E).Object)) = b
  replace ht : b.1.st.time = t := by rw [← hb]; exact ht
  clear hb
  induction ds generalizing b with
  | nil => exact NoReport.nil.paired _
  | cons d ds ih =>
    rw [foldLog_cons]
    have h := dutyStep_paired ρ y b.1 d
    rw [ht] at h
    refine h.append (ih (fun d' h => hds d' (List.mem_cons_of_mem _ h)) _ ?_)
    change (CallLog.dutyStepLog ρ y b.1 d).1.1.st.time = t
    rw [CallLog.dutyStepLog_state]
    exact FGProjection.Calls.time_dutyStep ρ y b.1 d ht (hds d List.mem_cons_self)

private theorem tick_paired (nd : CallLog.EngineNode ep E) (y : W) (t : Time) :
    Paired t (CallLog.tickLog ρ nd y t).2 := by
  unfold CallLog.tickLog
  dsimp only
  split
  · refine (runDuties_paired ρ y _ ?_ _ rfl).append ((NoReport.releaseAll ρ y _ _ _).paired _)
    intro d hd t' he
    subst he
    simp [protoOf, epbsFamily] at hd
    exact hd
  · exact NoReport.nil.paired _

private theorem deliver_noReport (nd : CallLog.EngineNode ep E) (y : W) (o) (t : Time) :
    NoReport (CallLog.deliverLog ρ nd y o t).2 := by
  unfold CallLog.deliverLog
  dsimp only
  exact (runDuties_noReport ρ y _ (by simp [protoOf, epbsFamily]) _).append
    (NoReport.releaseAll ρ y _ _ _)

end Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem eventLog_paired (y : V) (i : Nat) : Paired (evtTime r i) (eventLog r y i) := by
  unfold eventLog
  cases he : r.2.events[i]? with
  | none => exact NoReport.nil.paired _
  | some e =>
    have ht : evtTime r i = e.time := by simp [evtTime, Model.Run.cutTime, he]
    rw [ht]
    cases e with
    | tick v t =>
      dsimp only
      split
      · exact tick_paired r.2 _ y t
      · exact NoReport.nil.paired _
    | deliver v o t =>
      dsimp only
      split
      · exact (deliver_noReport r.2 _ y o t).paired _
      · exact NoReport.nil.paired _
    | restart v t =>
      dsimp only
      split
      · exact (NoReport.entries _ _ _ (by simp [Node.restart, Node.acCall])).paired _
      · exact NoReport.nil.paired _

/-- A logged report is immediately followed, in the same event, by the FG attempt on the
returned beacon. The option is the signed row, or `none` when FG refused to sign. The
attempt does not write the FG store. -/
theorem report_attest_pair {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (h : ReportEntry r y i p Φ E) :
    ∃ e opt, (eventLog r y i)[p+1]? = some e ∧ e.cut = .fg (.attest E opt) ∧
      fgBeforeCall r y i (p+1) = fgBeforeCall r y i p ∧
      fgBeforeCall r y i (p+2) = fgBeforeCall r y i p := by
  obtain ⟨e, he, ℓ, hc, hcall, rfl, hE⟩ := h
  obtain ⟨e', opt, he', hc'⟩ := eventLog_paired y i p e ℓ E he hc hcall hE
  refine ⟨e', opt, he', hc', ?_, ?_⟩
  · unfold fgBeforeCall
    rw [List.take_add_one, he, Option.toList_some, List.foldl_append]
    simp [hc]
  · unfold fgBeforeCall
    rw [show p + 2 = p + 1 + 1 from rfl, List.take_add_one, he', List.take_add_one, he]
    simp [hc, hc']

end Consensus.EpbsGoldilocks

end
