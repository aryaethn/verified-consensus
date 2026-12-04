module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.FinalityPair
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ClientSteps
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # The FG attempt paired with a logged report

Only the public attest duty calls `ac_to_fg`, and it logs the FG attempt on the returned
beacon immediately after the report. That duty runs only in a tick, at the tick's time,
so recomputing the report at the event time gives the logged return. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Family Wire

/-- No entry of the fragment is an `ac_to_fg` report or an FG signing attempt. -/
private def NoReport {sp : Goldilocks.AC.ACParams} (log : List (LogEntry sp)) : Prop :=
  ∀ e ∈ log, (∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .toFG) ∧ ∀ B opt, e.cut ≠ .fg (.attest B opt)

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
  exact ((h e (List.mem_of_getElem? he)).1 ℓ hc ht).elim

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

private theorem foldLog_append {α β γ : Type} (f : β → α → β × List γ) (b : β)
    (xs ys : List α) :
    CallLog.foldLog f b (xs ++ ys) =
      ((CallLog.foldLog f (CallLog.foldLog f b xs).1 ys).1,
        (CallLog.foldLog f b xs).2 ++ (CallLog.foldLog f (CallLog.foldLog f b xs).1 ys).2) := by
  conv_lhs => unfold CallLog.foldLog
  rw [List.foldl_append]
  exact foldl_log_acc f ys _ _

/-- The store fold of `fgBeforeCall`. -/
private noncomputable abbrev fgStep {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :=
  match e.cut with
  | .fg (.block B true) => (fg.onBlock B).getD fg
  | .fg (.attestation a) => fg.onAttestation a
  | _ => fg

/-- Every FG attempt in the fragment is the client's answer for its beacon on the
replayed store, with the given record and key. -/
private def AttestOK {sp : Goldilocks.AC.ACParams} (fg₀ : Store sp.toParams (epbsAC sp).Payload)
    (Λ : FG.Record) (k : Fin sp.n) (log : List (LogEntry sp)) : Prop :=
  ∀ q e B opt, log[q]? = some e → e.cut = .fg (.attest B opt) →
    opt = ((((log.take q).foldl fgStep fg₀).attest Λ k B).map Prod.fst)

private theorem NoReport.attestOK {sp : Goldilocks.AC.ACParams} {log : List (LogEntry sp)}
    (h : NoReport log) (fg₀ : Store sp.toParams (epbsAC sp).Payload) (Λ : FG.Record)
    (k : Fin sp.n) : AttestOK fg₀ Λ k log := by
  intro q e B opt he hc
  exact ((h e (List.mem_of_getElem? he)).2 B opt hc).elim

private theorem AttestOK.clean_left {sp : Goldilocks.AC.ACParams}
    {fg₀ : Store sp.toParams (epbsAC sp).Payload} {Λ : FG.Record} {k : Fin sp.n}
    {a c : List (LogEntry sp)} (ha : NoReport a) (hc : AttestOK (a.foldl fgStep fg₀) Λ k c) :
    AttestOK fg₀ Λ k (a ++ c) := by
  intro q e B opt he hce
  by_cases hq : q < a.length
  · rw [List.getElem?_append_left hq] at he
    exact ((ha e (List.mem_of_getElem? he)).2 B opt hce).elim
  · rw [List.getElem?_append_right (by omega)] at he
    have ht : (a ++ c).take q = a ++ c.take (q - a.length) := by
      rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt hq)]
    rw [hc _ e B opt he hce, ht, List.foldl_append]

private theorem AttestOK.clean_right {sp : Goldilocks.AC.ACParams}
    {fg₀ : Store sp.toParams (epbsAC sp).Payload} {Λ : FG.Record} {k : Fin sp.n}
    {a c : List (LogEntry sp)} (ha : AttestOK fg₀ Λ k a) (hc : NoReport c) :
    AttestOK fg₀ Λ k (a ++ c) := by
  intro q e B opt he hce
  by_cases hq : q < a.length
  · rw [List.getElem?_append_left hq] at he
    rw [ha q e B opt he hce, List.take_append_of_le_length hq.le]
  · rw [List.getElem?_append_right (by omega)] at he
    exact ((hc e (List.mem_of_getElem? he)).2 B opt hce).elim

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
    (h : ∀ c ∈ r.2, (∀ ℓ, c = .ac ℓ → ℓ.call ≠ .toFG) ∧ ∀ B opt, c ≠ .fg (.attest B opt)) :
    NoReport (CallLog.entries L o r) := by
  intro e he
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
  exact h c hcm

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

private theorem act_attestOK (L : Local ep p) :
    AttestOK L.node.fg L.node.record L.key (CallLog.actLog L .attest).2 := by
  classical
  unfold CallLog.actLog
  by_cases hp : ¬ (params L).toParams.IsPublic L.time
  · rw [ite_eq_left hp]
    exact NoReport.nil.attestOK _ _ _
  · rw [ite_eq_right hp]
    dsimp only
    split
    · intro q e B opt he hc
      match q with
      | 0 =>
        obtain rfl := Option.some.inj he
        cases hc
      | q + 1 => simp [CallLog.entries] at he
    · rename_i R hR
      split <;>
      · intro q e B opt he hc
        match q with
        | 0 =>
          simp only [CallLog.entries, List.map_cons, List.map_nil, List.cons_append,
            List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          cases hc
        | 1 =>
          simp only [CallLog.entries, List.map_cons, List.map_nil, List.cons_append,
            List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at he
          subst he
          simp only [Cut.fg.injEq, FGLabel.attest.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          rfl
        | q + 2 => simp [CallLog.entries] at he

end Fragments

section Records

variable {ep : EpbsParams} {p : Model.Public}

private theorem onBlock_record (k : Fin p.n) {L : Local ep p} (st : NodeState (epbsAC (params L)))
    (t : Time) (B : Beacon p.n) : (Node.onBlock k st t B).1.record = st.record := by
  unfold Node.onBlock
  split
  · rfl
  split <;> rfl

private def recOf (L : Local ep p) := L.node.record

private theorem ingest_record (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    recOf (Family.ingest L o ds) = recOf L := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · split <;> rfl
  split
  · split <;> rfl
  · split <;> rfl
  · rfl
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Node.onBlock U.key U.node U.time B)
        have hW : recOf W = recOf L := onBlock_record U.key U.node U.time B
        change recOf (if W.node.fg.blocks B.root = some B then _ else W) = recOf L
        split
        · exact hW
        · exact hW
      · rfl
    · rfl

private theorem release_record (L : Local ep p) : recOf (Family.release L) = recOf L := by
  unfold Family.release
  dsimp only
  split <;> rfl

private theorem retry_record (k : Nat) (L : Local ep p) :
    recOf (Family.retry k L) = recOf L := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    unfold Family.retry
    split
    · rfl
    · rw [ih, release_record, ingest_record]
      rfl

private theorem process_record (L : Local ep p) (o : Object p.n) (ds) :
    recOf (Family.process L o ds) = recOf L := by
  unfold Family.process
  refine List.foldlRecOn (motive := fun (U : Local ep p) => recOf U = recOf L) _ _ rfl ?_
  intro U hU _ _
  rw [retry_record, release_record, ingest_record, ← hU]

private theorem recordOwn_record (L : Local ep p) (o : Object p.n) (ds) :
    recOf (Family.recordOwn L o ds) = recOf L := by
  unfold Family.recordOwn
  dsimp only
  let U := Family.release (Family.ingest (noteProposals L [o] ds) o ds)
  have hp : recOf (Family.retry (if L.atTick then 0 else U.pending.length) U) = recOf L := by
    rw [retry_record, release_record, ingest_record]
    rfl
  split
  · generalize hW : Family.retry (if L.atTick then 0 else U.pending.length) U = W at hp ⊢
    split
    · rw [retry_record]
      exact hp
    · exact hp
  · exact hp

private theorem act_record (L : Local ep p) {d : Duty} (hd : d ≠ .attest) :
    (Family.act L d).1.node.record = L.node.record := by
  classical
  cases d with
  | retry => exact retry_record L.pending.length L
  | receive t =>
    change (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
      {L with time := t, inbox := []}).node.record = _
    refine List.foldlRecOn (motive := fun (U : Local ep p) => recOf U = recOf L)
      _ _ rfl ?_
    intro U hU e _
    exact (process_record U e.1 e.2).trans hU
  | tick t => rfl
  | propose s =>
    unfold Family.act
    dsimp only
    split <;> rfl
  | offer s =>
    unfold Family.act
    dsimp only
    rw [apply_ite (fun x : Local ep p × List (Candidate p.n) => x.1.node.record)]
    split <;> rfl
  | release => exact release_record L
  | attest => exact (hd rfl).elim

private theorem act_attest_record (L : Local ep p) :
    recOf (CallLog.actLog L .attest).1.1 = recOf L ∨
      ∃ e ∈ (CallLog.actLog L .attest).2, ∃ B a, e.cut = .fg (.attest B (some a)) ∧
        recOf (CallLog.actLog L .attest).1.1 = (recOf L).recordAtt a := by
  classical
  unfold CallLog.actLog
  by_cases hp : ¬ (params L).toParams.IsPublic L.time
  · rw [ite_eq_left hp]
    exact Or.inl rfl
  · rw [ite_eq_right hp]
    dsimp only
    split
    · exact Or.inl rfl
    · rename_i R hR
      split
      · exact Or.inl rfl
      · rename_i a rec ha
        refine Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, R, a, ?_, ?_⟩
        · simp [ha]
        · exact (FG.Record.createAtt_some ha).2.1

end Records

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

private theorem dutyStep_keeps (y : W) (nd : CallLog.EngineNode ep E) {d : Duty}
    (hd : d ≠ .attest) :
    recOf (CallLog.dutyStepLog ρ y nd d).1.1.st = recOf nd.st ∧
      (CallLog.dutyStepLog ρ y nd d).1.1.st.key = nd.st.key := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · rw [CallLog.releaseAllLog_state]
    have ha := congrArg Prod.fst (CallLog.actLog_state nd.st d)
    refine ⟨releaseAll_invariant (P := protoOf (epbsFamily ep) E)
      (fun s => recOf s = recOf nd.st) ρ.hash _ _ _
      (fun s o hs _ h => (recordOwn_record s o hs).trans h) ?_,
      releaseAll_invariant (P := protoOf (epbsFamily ep) E)
      (fun s => s.key = nd.st.key) ρ.hash _ _ _
      (fun s o hs _ h => (congrArg Prod.fst (recordOwn_key_time s o hs)).trans h) ?_⟩
    · change recOf (CallLog.actLog nd.st d).1.1 = _
      rw [ha]
      exact act_record nd.st hd
    · change (CallLog.actLog nd.st d).1.1.key = _
      rw [ha]
      exact congrArg Prod.fst (act_key_time nd.st d)
  · exact ⟨rfl, rfl⟩

private theorem runDuties_keeps (y : W) (ds : List Duty) (hds : ∀ d ∈ ds, d ≠ .attest)
    (nd : CallLog.EngineNode ep E) :
    recOf (CallLog.runDutiesLog ρ y nd ds).1.1.st = recOf nd.st ∧
      (CallLog.runDutiesLog ρ y nd ds).1.1.st.key = nd.st.key := by
  unfold CallLog.runDutiesLog
  generalize hb : (nd, ([] : List (protoOf (epbsFamily ep) E).Object)) = b
  replace hb : b.1 = nd := by rw [← hb]
  subst hb
  induction ds generalizing b with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    rw [foldLog_cons]
    obtain ⟨h₁, h₂⟩ := ih (fun d' h => hds d' (List.mem_cons_of_mem _ h))
      ((CallLog.dutyStepLog ρ y b.1 d).1.1, b.2 ++ (CallLog.dutyStepLog ρ y b.1 d).1.2)
    obtain ⟨k₁, k₂⟩ := dutyStep_keeps ρ y b.1 (hds d List.mem_cons_self)
    exact ⟨h₁.trans k₁, h₂.trans k₂⟩

private theorem dutyStep_attestOK (y : W) (nd : CallLog.EngineNode ep E) :
    AttestOK nd.st.node.fg nd.st.node.record nd.st.key
      (CallLog.dutyStepLog ρ y nd .attest).2 := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · exact (act_attestOK nd.st).clean_right (NoReport.releaseAll ρ y _ _ _)
  · exact NoReport.nil.attestOK _ _ _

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

private theorem tick_attestOK (nd : CallLog.EngineNode ep E) (y : W) (t : Time) :
    AttestOK nd.st.node.fg nd.st.node.record nd.st.key (CallLog.tickLog ρ nd y t).2 := by
  unfold CallLog.tickLog
  dsimp only
  split
  · have hn : 0 < (pubOf E).n := Nat.zero_lt_of_lt nd.st.key.isLt
    obtain ⟨pre, hsplit, hpre⟩ := FGProjection.Calls.duties_split (E := E) (ep := ep) hn t
    let P := protoOf (epbsFamily ep) E
    let start : CallLog.EngineNode ep E := ⟨P.clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
    have hlog : (CallLog.runDutiesLog ρ y start (P.duties t)).2 =
        (CallLog.runDutiesLog ρ y start pre).2 ++
          ((CallLog.dutyStepLog ρ y (CallLog.runDutiesLog ρ y start pre).1.1 .attest).2 ++
            ((CallLog.dutyStepLog ρ y
              (CallLog.dutyStepLog ρ y (CallLog.runDutiesLog ρ y start pre).1.1 .attest).1.1
              .retry).2 ++ [])) := by
      unfold CallLog.runDutiesLog
      rw [show P.duties t = pre ++ [.attest, .retry] from hsplit]
      erw [foldLog_append, foldLog_cons, foldLog_cons]
      rfl
    let mid := (CallLog.runDutiesLog ρ y start pre).1.1
    obtain ⟨hrec, hkey⟩ := runDuties_keeps ρ y pre (fun d hd => (hpre d hd).1) start
    have hfg : (CallLog.runDutiesLog ρ y start pre).2.foldl fgStep start.st.node.fg =
        mid.st.node.fg := by
      rw [← runDutiesLog_replay ρ y start pre]
      congr 1
      funext st e
      cases h : e.cut with
      | ac ℓ => simp [fgStep, h]
      | fg l =>
        cases l with
        | block B accepted => cases accepted <;> simp [fgStep, h]
        | attest B a => simp [fgStep, h]
        | attestation a => simp [fgStep, h]
    have hrest : AttestOK ((CallLog.runDutiesLog ρ y start pre).2.foldl fgStep nd.st.node.fg)
        nd.st.node.record nd.st.key
        ((CallLog.dutyStepLog ρ y mid .attest).2 ++
          ((CallLog.dutyStepLog ρ y (CallLog.dutyStepLog ρ y mid .attest).1.1 .retry).2 ++
            [])) := by
      have h := (dutyStep_attestOK ρ y mid).clean_right
        ((dutyStep_noReport ρ y (CallLog.dutyStepLog ρ y mid .attest).1.1 (d := .retry)
          (by intro h; cases h)).append NoReport.nil)
      change AttestOK ((CallLog.runDutiesLog ρ y start pre).2.foldl fgStep start.st.node.fg)
        (recOf start.st) start.st.key _
      rw [hfg, ← hrec, ← hkey]
      exact h
    rw [hlog]
    exact (AttestOK.clean_left (runDuties_noReport ρ y _ (fun d hd => (hpre d hd).1) _)
      hrest).clean_right (NoReport.releaseAll ρ y _ _ _)
  · exact NoReport.nil.attestOK _ _ _

private theorem dutyStep_attest_record (y : W) (nd : CallLog.EngineNode ep E) :
    recOf (CallLog.dutyStepLog ρ y nd .attest).1.1.st = recOf nd.st ∨
      ∃ e ∈ (CallLog.dutyStepLog ρ y nd .attest).2, ∃ B a, e.cut = .fg (.attest B (some a)) ∧
        recOf (CallLog.dutyStepLog ρ y nd .attest).1.1.st = (recOf nd.st).recordAtt a := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · rw [CallLog.releaseAllLog_state]
    have hrel := releaseAll_invariant (P := protoOf (epbsFamily ep) E)
      (fun s => recOf s = recOf (CallLog.actLog nd.st .attest).1.1) ρ.hash (ρ.ownKey y)
      ⟨(CallLog.actLog nd.st .attest).1.1, nd.seen⟩
      (ρ.signedCandidate y .attest (CallLog.actLog nd.st .attest).1.2)
      (fun s o hs _ h => (recordOwn_record s o hs).trans h) rfl
    rcases act_attest_record nd.st with h | ⟨e, he, B, a, hc, h⟩
    · exact Or.inl (hrel.trans h)
    · exact Or.inr ⟨e, List.mem_append_left _ he, B, a, hc, hrel.trans h⟩
  · exact Or.inl rfl

private theorem tick_record (nd : CallLog.EngineNode ep E) (y : W) (t : Time) :
    recOf (CallLog.tickLog ρ nd y t).1.1.st = recOf nd.st ∨
      ∃ e ∈ (CallLog.tickLog ρ nd y t).2, ∃ B a, e.cut = .fg (.attest B (some a)) ∧
        recOf (CallLog.tickLog ρ nd y t).1.1.st = (recOf nd.st).recordAtt a := by
  unfold CallLog.tickLog
  dsimp only
  split
  · have hn : 0 < (pubOf E).n := Nat.zero_lt_of_lt nd.st.key.isLt
    obtain ⟨pre, hsplit, hpre⟩ := FGProjection.Calls.duties_split (E := E) (ep := ep) hn t
    let P := protoOf (epbsFamily ep) E
    let start : CallLog.EngineNode ep E := ⟨P.clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
    let mid := (CallLog.runDutiesLog ρ y start pre).1.1
    let A := (CallLog.dutyStepLog ρ y mid .attest)
    have hrun : CallLog.runDutiesLog ρ y start (P.duties t) =
        (((CallLog.dutyStepLog ρ y A.1.1 .retry).1.1,
          (CallLog.runDutiesLog ρ y start pre).1.2 ++ A.1.2 ++
            (CallLog.dutyStepLog ρ y A.1.1 .retry).1.2),
          (CallLog.runDutiesLog ρ y start pre).2 ++
            (A.2 ++ ((CallLog.dutyStepLog ρ y A.1.1 .retry).2 ++ []))) := by
      unfold CallLog.runDutiesLog
      rw [show P.duties t = pre ++ [.attest, .retry] from hsplit]
      erw [foldLog_append, foldLog_cons, foldLog_cons]
      rfl
    rw [hrun, CallLog.releaseAllLog_state]
    dsimp only
    have hgos := releaseAll_invariant (P := protoOf (epbsFamily ep) E)
      (fun s => recOf s = recOf (CallLog.dutyStepLog ρ y A.1.1 .retry).1.1.st) ρ.hash
      (ρ.ownKey y) (CallLog.dutyStepLog ρ y A.1.1 .retry).1.1
      (gossipCandidates P (CallLog.dutyStepLog ρ y A.1.1 .retry).1.1.st t)
      (fun s o hs _ h => (recordOwn_record s o hs).trans h) rfl
    have hret := (dutyStep_keeps ρ y A.1.1 (d := .retry) (by intro h; cases h)).1
    have hmid := (runDuties_keeps ρ y pre (fun d hd => (hpre d hd).1) start).1
    rcases dutyStep_attest_record ρ y mid with h | ⟨e, he, B, a, hc, h⟩
    · exact Or.inl (hgos.trans (hret.trans (h.trans hmid)))
    · refine Or.inr ⟨e, ?_, B, a, hc, ?_⟩
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ he))
      · rw [hgos, hret, h, hmid]
        rfl
  · exact Or.inl rfl

private theorem deliver_record (nd : CallLog.EngineNode ep E) (y : W) (o) (t : Time) :
    recOf (CallLog.deliverLog ρ nd y o t).1.1.st = recOf nd.st := by
  unfold CallLog.deliverLog
  dsimp only
  rw [CallLog.releaseAllLog_state]
  refine (releaseAll_invariant (P := protoOf (epbsFamily ep) E)
    (fun s => recOf s = recOf (CallLog.runDutiesLog ρ y _ _).1.1.st) ρ.hash _ _ _
    (fun s o hs _ h => (recordOwn_record s o hs).trans h) rfl).trans ?_
  exact (runDuties_keeps ρ y _ (by simp [protoOf, epbsFamily]) _).1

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

/-- Every FG attempt in an event is the client's answer for its beacon on the store
replayed to that log index, with the record and key at the start of the event: only the
attest duty signs, once per tick, and no earlier call writes the record. -/
theorem attest_entry_answer {y : V} {i q : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} {B opt}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .fg (.attest B opt)) :
    opt = ((fgBeforeCall r y i q).attest (Reads.atCut r y i).node.record
      (Reads.atCut r y i).key B).map Prod.fst := by
  have hok : AttestOK (Reads.atCut r y i).node.fg (Reads.atCut r y i).node.record
      (Reads.atCut r y i).key (eventLog r y i) := by
    unfold eventLog Reads.atCut
    cases hev : r.2.events[i]? with
    | none => exact NoReport.nil.attestOK _ _ _
    | some ev =>
      cases ev with
      | tick v t =>
        dsimp only
        split
        · rename_i hv
          subst hv
          exact tick_attestOK r.2 _ y t
        · exact NoReport.nil.attestOK _ _ _
      | deliver v o t =>
        dsimp only
        split
        · exact (deliver_noReport r.2 _ y o t).attestOK _ _ _
        · exact NoReport.nil.attestOK _ _ _
      | restart v t =>
        dsimp only
        split
        · exact (NoReport.entries _ _ _ (by simp [Node.restart, Node.acCall])).attestOK _ _ _
        · exact NoReport.nil.attestOK _ _ _
  have hfb : fgBeforeCall r y i q =
      ((eventLog r y i).take q).foldl fgStep (Reads.atCut r y i).node.fg := by
    unfold fgBeforeCall
    congr 1
    funext st e
    cases h : e.cut with
    | ac ℓ => simp [fgStep, h]
    | fg l =>
      cases l with
      | block B accepted => cases accepted <;> simp [fgStep, h]
      | attest B a => simp [fgStep, h]
      | attestation a => simp [fgStep, h]
  rw [hfb]
  exact hok q e B opt he hc

private theorem fin_lt_of_attest {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} (hr : st.Reachable acp₀) {Λ Λ' : FG.Record} {k : Fin P.n}
    {src : NodeBlock P ACP} {a : FG.Att P.n} (h : st.attest Λ k src = some (a, Λ')) :
    ∀ p ∈ a.fin, p.1 < a.h := by
  obtain ⟨E, hE, hEr, -⟩ := ProtocolBlocks.source_entry hr src
  unfold Store.attest at h
  rw [← hEr] at h
  obtain ⟨-, -, hh, -, hfin, -⟩ := FG.Record.createAtt_some h
  obtain ⟨c, -, -, -, hc⟩ := Store.chain_state_of_chain P ACP acp₀ st hr E hE
  have inv := FG.chain_invariants P.fg _ _ hc
  intro p hp
  rw [hfin] at hp
  rw [hh]
  have hp' : FG.Record.finalityPair Λ (st.σ E.root) = some p := hp
  unfold FG.Record.finalityPair at hp'
  split_ifs at hp' with hb hper
  · cases hp'
    exact inv.2.2.1
  · rcases FG.Record.foldl_newest_mem_or_initial hp' with h0 | hm
    · cases h0
    · rw [List.mem_filter] at hm
      exact (inv.2.2.2.2.2.2.2.1 p hm.1).2.trans_lt inv.2.2.1

private theorem event_record (y : V) (i : Nat) :
    recOf (Reads.atCut r y (i+1)) = recOf (Reads.atCut r y i) ∨
      ∃ e ∈ eventLog r y i, ∃ B a, e.cut = .fg (.attest B (some a)) ∧
        recOf (Reads.atCut r y (i+1)) = (recOf (Reads.atCut r y i)).recordAtt a := by
  unfold Reads.atCut eventLog
  cases he : r.2.events[i]? with
  | none =>
    have h : r.2.stateBefore (i+1) y = r.2.stateBefore i y := by
      simp only [Model.Run.stateBefore, List.take_add_one, he, Option.toList_none,
        List.append_nil]
    exact Or.inl (by rw [h])
  | some ev =>
    rw [r.2.stateBefore_succ he]
    by_cases hw : ev.node = y
    · cases ev with
      | tick w t =>
        change w = y at hw
        subst w
        simp only [Model.Run.step, Function.update_self, ite_true]
        rw [← CallLog.tickLog_state]
        exact tick_record r.2 _ y t
      | deliver w o t =>
        change w = y at hw
        subst w
        simp only [Model.Run.step, Function.update_self, ite_true]
        rw [← CallLog.deliverLog_state]
        exact Or.inl (deliver_record r.2 _ y o t)
      | restart w t =>
        change w = y at hw
        subst w
        simp only [Model.Run.step, Function.update_self, ite_true]
        exact Or.inl rfl
    · left
      cases ev <;> simp only [Model.Event.node] at hw <;>
        simp only [Model.Run.step, Function.update_of_ne (Ne.symm hw)]

/-- Every entry of the signing record at a cut was written by an actual earlier signature:
a recorded target or timeout by a row with that height pair, a lock by a higher row. -/
private theorem record_signed (y : V) (i : Nat) :
    (∀ h T, ((recOf (Reads.atCut r y i)).target h = some T ∨
        T ∈ (recOf (Reads.atCut r y i)).timeout h) →
      ∃ k < i, ∃ a, SignAt r y k a ∧ a.h = h ∧ a.T = T) ∧
    ∀ h T, (recOf (Reads.atCut r y i)).lock h = some T →
      ∃ k < i, ∃ a, SignAt r y k a ∧ h < a.h := by
  induction i with
  | zero =>
    have h0 : recOf (Reads.atCut r y 0) = FG.Record.empty := rfl
    rw [h0]
    refine ⟨fun h T hT => ?_, fun h T hT => ?_⟩ <;> simp [FG.Record.empty] at hT
  | succ i ih =>
    rcases event_record y i with h | ⟨e, he, B, a, hc, h⟩
    · rw [h]
      exact ⟨fun h T hT => (ih.1 h T hT).imp fun k ⟨hk, hs⟩ => ⟨by omega, hs⟩,
        fun h T hT => (ih.2 h T hT).imp fun k ⟨hk, hs⟩ => ⟨by omega, hs⟩⟩
    obtain ⟨q, hqe⟩ := List.mem_iff_getElem?.mp he
    have hq := (List.getElem?_eq_some_iff.mp hqe).1
    have hi : i < r.2.events.length := (isCall_of_log_index hq).1
    have hsign : SignAt r y i a := ⟨B, hi, e, he, hc⟩
    have hans := attest_entry_answer hqe hc
    obtain ⟨Λ', hatt⟩ : ∃ Λ', (fgBeforeCall r y i q).attest (Reads.atCut r y i).node.record
        (Reads.atCut r y i).key B = some (a, Λ') := by
      cases hx : (fgBeforeCall r y i q).attest (Reads.atCut r y i).node.record
        (Reads.atCut r y i).key B with
      | none => rw [hx] at hans; cases hans
      | some x =>
        rw [hx] at hans
        obtain ⟨a', Λ'⟩ := x
        cases Option.some.inj hans
        exact ⟨Λ', rfl⟩
    obtain ⟨-, -, haH, haT, -, -, -, -, htimeout⟩ := FG.Record.createAtt_some hatt
    have hfin := fin_lt_of_attest (reachable_fgBeforeCall y i q) hatt
    rw [h]
    refine ⟨fun h T hT => ?_, fun h T hT => ?_⟩
    · rcases (FG.Record.recordAtt_entry_iff htimeout.mp).mp hT with hold | ⟨rfl, rfl⟩
      · exact (ih.1 h T hold).imp fun k ⟨hk, hs⟩ => ⟨by omega, hs⟩
      · exact ⟨i, by omega, a, hsign, rfl, rfl⟩
    · simp only [FG.Record.recordAtt] at hT
      cases hf : a.fin with
      | none =>
        rw [hf] at hT
        exact (ih.2 h T hT).imp fun k ⟨hk, hs⟩ => ⟨by omega, hs⟩
      | some p =>
        rw [hf] at hT
        by_cases hh : h = p.1
        · subst hh
          exact ⟨i, by omega, a, hsign, hfin p (by simp [hf])⟩
        · have hT' : (recOf (Reads.atCut r y i)).lock h = some T := by
            simpa only [Function.update_of_ne hh] using hT
          exact (ih.2 h T hT').imp fun k ⟨hk, hs⟩ => ⟨by omega, hs⟩

/-- An FG attempt either signs (or has already signed) its source's entry, or the signer
already signed a strictly higher row: a refusal is a repeated entry or a lock, and a lock
was written by a higher signature. -/
theorem attest_row_or_higher {y : V} {i q : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} {B opt}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .fg (.attest B opt)) :
    let fg := fgBeforeCall r y i q
    let σe := fg.σ (fg.σ B.root).Th
    (∃ k ≤ i, ∃ a, SignAt r y k a ∧ a.h = σe.h ∧ a.T = σe.Th) ∨
      ∃ k < i, ∃ a, SignAt r y k a ∧ σe.h < a.h := by
  intro fg σe
  have hi : i < r.2.events.length :=
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hans := attest_entry_answer he hc
  obtain ⟨hent, hlock⟩ := record_signed (r := r) y i
  cases hx : (recOf (Reads.atCut r y i)).createAtt (Reads.atCut r y i).key σe with
  | some x =>
    obtain ⟨a, Λ'⟩ := x
    obtain ⟨-, -, haH, haT, -⟩ := FG.Record.createAtt_some hx
    have hopt : opt = some a := by
      exact hans.trans (congrArg (Option.map Prod.fst) hx)
    subst hopt
    exact Or.inl ⟨i, le_rfl, a, ⟨B, hi, e, List.mem_of_getElem? he, hc⟩, haH, haT⟩
  | none =>
    rcases FG.Record.createAtt_eq_none.mp hx with ⟨hl, hne⟩ | ht | ht
    · obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.mp hl
      exact Or.inr (hlock _ T hT)
    · obtain ⟨k, hk, a, hs, h1, h2⟩ := hent _ _ (Or.inl ht)
      exact Or.inl ⟨k, hk.le, a, hs, h1, h2⟩
    · obtain ⟨k, hk, a, hs, h1, h2⟩ := hent _ _ (Or.inr ht)
      exact Or.inl ⟨k, hk.le, a, hs, h1, h2⟩

/-- A logged report leads its reporter to sign its source's entry, now or earlier, unless it
had already signed a strictly higher row. Read at the report's own store. -/
theorem report_row_or_higher {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (h : ReportEntry r y i p Φ E) :
    let fg := fgBeforeCall r y i p
    let σe := fg.σ (fg.σ E.root).Th
    (∃ k ≤ i, ∃ a, SignAt r y k a ∧ a.h = σe.h ∧ a.T = σe.Th) ∨
      ∃ k < i, ∃ a, SignAt r y k a ∧ σe.h < a.h := by
  obtain ⟨e, opt, he, hc, hfg, -⟩ := report_attest_pair h
  have := attest_row_or_higher he hc
  rwa [hfg] at this

end Consensus.EpbsGoldilocks

end
