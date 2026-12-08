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

-- The log-fragment invariants share the private duty decomposition of one tick.
set_option linter.style.longFile 1900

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
on that beacon, and each FG attempt is preceded by such a report. -/
private def Paired {sp : Goldilocks.AC.ACParams} (t : Time) (log : List (LogEntry sp)) : Prop :=
  (∀ q e ℓ B, log[q]? = some e → e.cut = .ac ℓ → ℓ.call = .toFG →
    ((epbsAC sp).toFG e.acPre ℓ.frame t).2 = some B →
    ∃ e' opt, log[q + 1]? = some e' ∧ e'.cut = .fg (.attest B opt)) ∧
  ∀ m e B opt, log[m]? = some e → e.cut = .fg (.attest B opt) →
    ∃ q e' ℓ, m = q + 1 ∧ log[q]? = some e' ∧ e'.cut = .ac ℓ ∧ ℓ.call = .toFG ∧
      ((epbsAC sp).toFG e'.acPre ℓ.frame t).2 = some B

private theorem NoReport.nil {sp : Goldilocks.AC.ACParams} : NoReport ([] : List (LogEntry sp)) :=
  fun _ h => (List.not_mem_nil h).elim

private theorem NoReport.append {sp : Goldilocks.AC.ACParams} {a b : List (LogEntry sp)}
    (ha : NoReport a) (hb : NoReport b) : NoReport (a ++ b) := fun e he =>
  (List.mem_append.mp he).elim (ha e) (hb e)

private theorem NoReport.paired {sp : Goldilocks.AC.ACParams} {log : List (LogEntry sp)}
    (h : NoReport log) (t : Time) : Paired t log := by
  refine ⟨fun q e ℓ B he hc ht _ => ((h e (List.mem_of_getElem? he)).1 ℓ hc ht).elim,
    fun m e B opt he hc => ((h e (List.mem_of_getElem? he)).2 B opt hc).elim⟩

private theorem Paired.append {sp : Goldilocks.AC.ACParams} {t : Time} {a b : List (LogEntry sp)}
    (ha : Paired t a) (hb : Paired t b) : Paired t (a ++ b) := by
  refine ⟨?_, ?_⟩
  swap
  · intro m e B opt he hc
    by_cases hm : m < a.length
    · rw [List.getElem?_append_left hm] at he
      obtain ⟨q, e', ℓ, rfl, he', hrest⟩ := ha.2 m e B opt he hc
      exact ⟨q, e', ℓ, rfl, by rw [List.getElem?_append_left (by omega)]; exact he', hrest⟩
    · rw [List.getElem?_append_right (by omega)] at he
      obtain ⟨q, e', ℓ, hq, he', hrest⟩ := hb.2 _ e B opt he hc
      refine ⟨q + a.length, e', ℓ, by omega, ?_, hrest⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
      exact he'
  intro q e ℓ B he hc ht hB
  replace ha := ha.1
  replace hb := hb.1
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

/-- At most one `ac_to_fg` report in the fragment. -/
private def OneReport {sp : Goldilocks.AC.ACParams} (log : List (LogEntry sp)) : Prop :=
  ∀ (q q' : Nat) (e e' : LogEntry sp) (ℓ ℓ' : Goldilocks.ACLabel (epbsAC sp)),
    log[q]? = some e → e.cut = .ac ℓ → ℓ.call = .toFG →
    log[q']? = some e' → e'.cut = .ac ℓ' → ℓ'.call = .toFG → q = q'

private theorem NoReport.one {sp : Goldilocks.AC.ACParams} {log : List (LogEntry sp)}
    (h : NoReport log) : OneReport log := by
  intro q q' e e' ℓ ℓ' he hc ht _ _ _
  exact ((h e (List.mem_of_getElem? he)).1 ℓ hc ht).elim

private theorem OneReport.append_noReport {sp : Goldilocks.AC.ACParams}
    {a b : List (LogEntry sp)} (ha : OneReport a) (hb : NoReport b) : OneReport (a ++ b) := by
  intro q q' e e' ℓ ℓ' he hc ht he' hc' ht'
  have hin {m : Nat} {g : LogEntry sp} {l : Goldilocks.ACLabel (epbsAC sp)}
      (hg : (a ++ b)[m]? = some g) (hgc : g.cut = .ac l) (hl : l.call = .toFG) :
      a[m]? = some g := by
    by_cases hm : m < a.length
    · rwa [List.getElem?_append_left hm] at hg
    · rw [List.getElem?_append_right (by omega)] at hg
      exact ((hb g (List.mem_of_getElem? hg)).1 l hgc hl).elim
  exact ha q q' e e' ℓ ℓ' (hin he hc ht) hc ht (hin he' hc' ht') hc' ht'

private theorem OneReport.noReport_append {sp : Goldilocks.AC.ACParams}
    {a b : List (LogEntry sp)} (ha : NoReport a) (hb : OneReport b) : OneReport (a ++ b) := by
  intro q q' e e' ℓ ℓ' he hc ht he' hc' ht'
  have hin {m : Nat} {g : LogEntry sp} {l : Goldilocks.ACLabel (epbsAC sp)}
      (hg : (a ++ b)[m]? = some g) (hgc : g.cut = .ac l) (hl : l.call = .toFG) :
      a.length ≤ m ∧ b[m - a.length]? = some g := by
    by_cases hm : m < a.length
    · rw [List.getElem?_append_left hm] at hg
      exact ((ha g (List.mem_of_getElem? hg)).1 l hgc hl).elim
    · rw [List.getElem?_append_right (by omega)] at hg
      exact ⟨by omega, hg⟩
  obtain ⟨h1, h2⟩ := hin he hc ht
  obtain ⟨h1', h2'⟩ := hin he' hc' ht'
  have := hb _ _ e e' ℓ ℓ' h2 hc ht h2' hc' ht'
  omega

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

/-- Every report of the fragment reads the frame of the store replayed to its index. -/
private def FrameOK {sp : Goldilocks.AC.ACParams} (fg₀ : Store sp.toParams (epbsAC sp).Payload)
    (log : List (LogEntry sp)) : Prop :=
  ∀ (q : Nat) (e : LogEntry sp) (ℓ : Goldilocks.ACLabel (epbsAC sp)), log[q]? = some e →
    e.cut = .ac ℓ → ℓ.call = .toFG → ℓ.frame = ((log.take q).foldl fgStep fg₀).toFrame

private theorem NoReport.frameOK {sp : Goldilocks.AC.ACParams} {log : List (LogEntry sp)}
    (h : NoReport log) (fg₀ : Store sp.toParams (epbsAC sp).Payload) : FrameOK fg₀ log := by
  intro q e ℓ he hc ht
  exact ((h e (List.mem_of_getElem? he)).1 ℓ hc ht).elim

private theorem FrameOK.clean_left {sp : Goldilocks.AC.ACParams}
    {fg₀ : Store sp.toParams (epbsAC sp).Payload} {a c : List (LogEntry sp)} (ha : NoReport a)
    (hc : FrameOK (a.foldl fgStep fg₀) c) : FrameOK fg₀ (a ++ c) := by
  intro q e ℓ he hce ht
  by_cases hq : q < a.length
  · rw [List.getElem?_append_left hq] at he
    exact ((ha e (List.mem_of_getElem? he)).1 ℓ hce ht).elim
  · rw [List.getElem?_append_right (by omega)] at he
    have hT : (a ++ c).take q = a ++ c.take (q - a.length) := by
      rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt hq)]
    rw [hc _ e ℓ he hce ht, hT, List.foldl_append]

private theorem FrameOK.clean_right {sp : Goldilocks.AC.ACParams}
    {fg₀ : Store sp.toParams (epbsAC sp).Payload} {a c : List (LogEntry sp)}
    (ha : FrameOK fg₀ a) (hc : NoReport c) : FrameOK fg₀ (a ++ c) := by
  intro q e ℓ he hce ht
  by_cases hq : q < a.length
  · rw [List.getElem?_append_left hq] at he
    rw [ha q e ℓ he hce ht, List.take_append_of_le_length hq.le]
  · rw [List.getElem?_append_right (by omega)] at he
    exact ((hc e (List.mem_of_getElem? he)).1 ℓ hce ht).elim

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
    (h₀ : ∀ ℓ, e₀.cut = .ac ℓ → ((epbsAC sp).toFG e₀.acPre ℓ.frame t).2 = none)
    (h₁ : ∃ ℓ, e₀.cut = .ac ℓ) :
    Paired t [e₀] := by
  refine ⟨?_, fun m e B opt he hc => ?_⟩
  swap
  · obtain ⟨ℓ, hl⟩ := h₁
    cases m with
    | zero =>
      obtain rfl := Option.some.inj he
      rw [hl] at hc
      cases hc
    | succ m => simp at he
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
    (h₁ : e₁.cut = .fg (.attest R opt)) (h₂ : ∃ ℓ, e₀.cut = .ac ℓ ∧ ℓ.call = .toFG) :
    Paired t [e₀, e₁] := by
  refine ⟨?_, fun m e B opt' he hc => ?_⟩
  swap
  · obtain ⟨ℓ, hl, hcall⟩ := h₂
    match m with
    | 0 =>
      obtain rfl := Option.some.inj he
      rw [hl] at hc
      cases hc
    | 1 =>
      obtain rfl := Option.some.inj he
      rw [h₁] at hc
      simp only [Cut.fg.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      exact ⟨0, e₀, ℓ, rfl, rfl, hl, hcall, h₀ ℓ hl⟩
    | m + 2 => simp at he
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
        exact paired_one _ (fun ℓ hc => by cases hc; exact hn) ⟨_, rfl⟩
      · rename_i R hR
        split <;> exact paired_two _ _ R _ (fun ℓ hc => by cases hc; exact hR) rfl ⟨_, rfl, rfl⟩
  · exact (act_noReport L hd).paired _

private theorem oneReport_pair {sp : Goldilocks.AC.ACParams} (e₀ e₁ : LogEntry sp)
    (h : ∀ l, e₁.cut ≠ .ac l) : OneReport [e₀, e₁] := by
  have h0 : ∀ (m : Nat) (g : LogEntry sp) l, [e₀, e₁][m]? = some g → g.cut = .ac l → m = 0 := by
    intro m g l hg hgc
    match m with
    | 0 => rfl
    | 1 =>
      obtain rfl := Option.some.inj hg
      exact (h l hgc).elim
    | m + 2 => simp at hg
  intro q q' e e' ℓ ℓ' he hc _ he' hc' _
  rw [h0 q e ℓ he hc, h0 q' e' ℓ' he' hc']

private theorem oneReport_single {sp : Goldilocks.AC.ACParams} (e₀ : LogEntry sp) :
    OneReport [e₀] := by
  intro q q' e e' ℓ ℓ' he _ _ he' _ _
  cases q with
  | succ q => simp at he
  | zero =>
    cases q' with
    | succ q' => simp at he'
    | zero => rfl

private theorem act_one (L : Local ep p) (d : Duty) : OneReport (CallLog.actLog L d).2 := by
  classical
  by_cases hd : d = .attest
  · subst d
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · rw [ite_eq_left hp]
      exact NoReport.nil.one
    · rw [ite_eq_right hp]
      dsimp only
      split
      · exact oneReport_single _
      · split <;> exact oneReport_pair _ _ (fun l h => by cases h)
  · exact (act_noReport L hd).one

private theorem act_frameOK (L : Local ep p) (d : Duty) :
    FrameOK L.node.fg (CallLog.actLog L d).2 := by
  classical
  by_cases hd : d = .attest
  · subst d
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · rw [ite_eq_left hp]
      exact NoReport.nil.frameOK _
    · rw [ite_eq_right hp]
      dsimp only
      have key : ∀ (e₀ : LogEntry (params L)), e₀.cut = (Node.acToFG L.node L.time).2.1 →
          ∀ (rest : List (LogEntry (params L))), (∀ g ∈ rest, ∀ l, g.cut ≠ .ac l) →
          FrameOK L.node.fg (e₀ :: rest) := by
        intro e₀ he₀ rest hrest q e ℓ he hc _
        cases q with
        | zero =>
          obtain rfl := Option.some.inj he
          rw [he₀] at hc
          simp only [Node.acToFG] at hc
          cases hc
          rfl
        | succ q =>
          exact (hrest e (List.mem_of_getElem? he) ℓ hc).elim
      split
      · exact key _ rfl [] (by simp)
      · split
        · exact key _ rfl [_] (by simp)
        · exact key _ rfl [_] (by simp)
  · exact (act_noReport L hd).frameOK _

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

/-- Every `ac_to_fg` report of the fragment starts from the AC state `a`. -/
private def PreAt {sp : Goldilocks.AC.ACParams} (a : State sp.n) (log : List (LogEntry sp)) :
    Prop :=
  ∀ e ∈ log, ∀ ℓ, e.cut = .ac ℓ → ℓ.call = .toFG → e.acPre = a

private theorem NoReport.preAt {sp : Goldilocks.AC.ACParams} {log : List (LogEntry sp)}
    (h : NoReport log) (a : State sp.n) : PreAt a log :=
  fun e he ℓ hc ht => ((h e he).1 ℓ hc ht).elim

private theorem PreAt.append {sp : Goldilocks.AC.ACParams} {a : State sp.n}
    {l₁ l₂ : List (LogEntry sp)} (h₁ : PreAt a l₁) (h₂ : PreAt a l₂) : PreAt a (l₁ ++ l₂) :=
  fun e he => (List.mem_append.mp he).elim (h₁ e) (h₂ e)

/-- The attest duty's report starts from the duty's AC state. -/
private theorem act_attest_preAt {ep : EpbsParams} {p : Model.Public} (L : Local ep p) :
    PreAt L.node.ac (CallLog.actLog L .attest).2 := by
  classical
  have hent : ∀ (r : NodeState (epbsAC (params L)) × List (Cut (epbsAC (params L)))),
      PreAt L.node.ac (CallLog.entries L (.duty .attest) r) := by
    intro r e he _ _ _
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
    rfl
  unfold CallLog.actLog
  by_cases hp : ¬ (params L).toParams.IsPublic L.time
  · rw [ite_eq_left hp]
    exact NoReport.nil.preAt _
  · rw [ite_eq_right hp]
    dsimp only
    split
    · exact hent _
    · split <;>
      · refine (hent _).append ?_
        intro e he ℓ hc _
        rw [List.mem_singleton.mp he] at hc
        cases hc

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

private theorem tick_frameOK (nd : CallLog.EngineNode ep E) (y : W) (t : Time) :
    FrameOK nd.st.node.fg (CallLog.tickLog ρ nd y t).2 := by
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
    have hA : FrameOK mid.st.node.fg (CallLog.dutyStepLog ρ y mid .attest).2 := by
      unfold CallLog.dutyStepLog
      dsimp only
      split
      · exact (act_frameOK mid.st .attest).clean_right (NoReport.releaseAll ρ y _ _ _)
      · exact NoReport.nil.frameOK _
    have hrest : FrameOK ((CallLog.runDutiesLog ρ y start pre).2.foldl fgStep nd.st.node.fg)
        ((CallLog.dutyStepLog ρ y mid .attest).2 ++
          ((CallLog.dutyStepLog ρ y (CallLog.dutyStepLog ρ y mid .attest).1.1 .retry).2 ++
            [])) := by
      have h := hA.clean_right
        ((dutyStep_noReport ρ y (CallLog.dutyStepLog ρ y mid .attest).1.1 (d := .retry)
          (by intro h; cases h)).append NoReport.nil)
      change FrameOK ((CallLog.runDutiesLog ρ y start pre).2.foldl fgStep start.st.node.fg) _
      rw [hfg]
      exact h
    rw [hlog]
    exact (FrameOK.clean_left (runDuties_noReport ρ y _ (fun d hd => (hpre d hd).1) _)
      hrest).clean_right (NoReport.releaseAll ρ y _ _ _)
  · exact NoReport.nil.frameOK _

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

private theorem act_attest_candidate (L : Local ep (pubOf E)) {e : LogEntry (params L)} {B}
    {a : FG.Att (pubOf E).n}
    (he : e ∈ (CallLog.actLog L .attest).2) (hc : e.cut = .fg (.attest B (some a))) :
    ((.data (.fg a) : Model.Msg (Item (pubOf E).n) (Body (pubOf E).n)), ([] : List (Object _))) ∈
      (CallLog.actLog L .attest).1.2 := by
  classical
  by_cases hp : (params L).toParams.IsPublic L.time
  · cases hR : (Node.acToFG L.node L.time).2.2 with
    | none =>
      simp [CallLog.actLog, hp, hR, CallLog.entries] at he
      rw [he] at hc
      simp [Node.acToFG] at hc
    | some R =>
      cases hA : (Node.acToFG L.node L.time).1.fg.attest (Node.acToFG L.node L.time).1.record
          L.key R with
      | none =>
        simp [CallLog.actLog, hp, hR, hA, CallLog.entries] at he
        rcases he with rfl | rfl <;> simp [Node.acToFG] at hc
      | some x =>
        obtain ⟨att, rec⟩ := x
        simp [CallLog.actLog, hp, hR, hA, CallLog.entries] at he ⊢
        rcases he with rfl | rfl
        · simp [Node.acToFG] at hc
        · simp at hc
          obtain ⟨-, h2⟩ := hc
          cases Option.some.inj h2
          rfl
  · simp [CallLog.actLog, hp] at he

private theorem mem_releaseAll_of_bare (k : Key (pubOf E)) {c : (protoOf (epbsFamily ep) E).Object}
    (hc : c.carried = []) :
    ∀ (nd : CallLog.EngineNode ep E) (cs : List (protoOf (epbsFamily ep) E).Object), c ∈ cs →
      c ∈ (releaseAll (protoOf (epbsFamily ep) E) ρ.hash k nd cs).2 := by
  intro nd cs hm
  induction cs generalizing nd with
  | nil => cases hm
  | cons d cs ih =>
    unfold releaseAll
    rcases List.mem_cons.mp hm with rfl | hm
    · have hr : releasable nd.seen c = true := by simp [releasable, hc]
      have hd : (protoOf (epbsFamily ep) E).dependencies.ready (closure nd.seen) c = true := rfl
      simp only [hr, hd, Bool.true_and, ite_true]
      exact List.mem_cons_self
    · split
      · exact List.mem_cons_of_mem _ (ih _ hm)
      · exact ih _ hm

private theorem dutyStep_attest_released (y : W) (nd : CallLog.EngineNode ep E)
    {e : LogEntry (params nd.st)} {B} {a : FG.Att (pubOf E).n}
    (he : e ∈ (CallLog.dutyStepLog ρ y nd .attest).2) (hc : e.cut = .fg (.attest B (some a))) :
    ∃ o ∈ (CallLog.dutyStepLog ρ y nd .attest).1.2, o.msg = .data (.fg a) ∧
      o.auth = .signed (ρ.ownKey y) .fg := by
  classical
  unfold CallLog.dutyStepLog at he ⊢
  dsimp only at he ⊢
  split at he
  · rename_i hsel
    rcases List.mem_append.mp he with he | he
    · have hm := act_attest_candidate nd.st he hc
      refine ⟨.mk (.signed (ρ.ownKey y) .fg) (.data (.fg a)) [], ?_, rfl, rfl⟩
      simp only [hsel, ↓reduceIte]
      rw [CallLog.releaseAllLog_state]
      refine mem_releaseAll_of_bare ρ _
        (c := .mk (.signed (ρ.ownKey y) .fg) (.data (.fg a)) []) rfl _ _ ?_
      unfold Model.Run.signedCandidate
      simp only [hsel, ↓reduceIte]
      refine List.mem_filterMap.mpr ⟨_, hm, ?_⟩
      have hr : (protoOf (epbsFamily ep) E).candidateRole Duty.attest (Msg.data (Body.fg a)) =
          (protoOf (epbsFamily ep) E).role Duty.attest := rfl
      dsimp only
      split
      · rfl
      · rename_i hn
        exact (hn (hr ▸ hsel)).elim
    · exact ((NoReport.releaseAll ρ y (some .attest) ⟨(CallLog.actLog nd.st .attest).1.1, nd.seen⟩
        (ρ.signedCandidate y .attest (CallLog.actLog nd.st .attest).1.2) e he).2 B (some a)
        hc).elim
  · cases he

private theorem tick_attest_released (nd : CallLog.EngineNode ep E) (y : W) (t : Time)
    {e : LogEntry (params nd.st)} {B} {a : FG.Att (pubOf E).n}
    (he : e ∈ (CallLog.tickLog ρ nd y t).2) (hc : e.cut = .fg (.attest B (some a))) :
    ∃ o ∈ (CallLog.tickLog ρ nd y t).1.2, o.msg = .data (.fg a) ∧
      o.auth = .signed (ρ.ownKey y) .fg := by
  unfold CallLog.tickLog at he ⊢
  dsimp only at he ⊢
  split at he
  · rename_i hw
    simp only [hw, ↓reduceIte]
    have hn : 0 < (pubOf E).n := Nat.zero_lt_of_lt nd.st.key.isLt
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
    rw [hrun] at he ⊢
    dsimp only at he ⊢
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact ((runDuties_noReport ρ y pre (fun d hd => (hpre d hd).1) start e he).2 B
          (some a) hc).elim
      · rcases List.mem_append.mp he with he | he
        · obtain ⟨o, ho, hm⟩ := dutyStep_attest_released ρ y mid he hc
          exact ⟨o, List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ ho)), hm⟩
        · rw [List.append_nil] at he
          exact ((dutyStep_noReport ρ y A.1.1 (d := .retry) (by intro h; cases h) e he).2 B
            (some a) hc).elim
    · exact ((NoReport.releaseAll ρ y none (CallLog.dutyStepLog ρ y A.1.1 .retry).1.1
        (gossipCandidates P (CallLog.dutyStepLog ρ y A.1.1 .retry).1.1.st t) e he).2 B
        (some a) hc).elim
  · cases he

private theorem tick_one (nd : CallLog.EngineNode ep E) (y : W) (t : Time) :
    OneReport (CallLog.tickLog ρ nd y t).2 := by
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
    rw [hrun]
    dsimp only
    have hA : OneReport A.2 := by
      change OneReport (CallLog.dutyStepLog ρ y mid .attest).2
      unfold CallLog.dutyStepLog
      dsimp only
      split
      · exact (act_one mid.st .attest).append_noReport (NoReport.releaseAll ρ y _ _ _)
      · exact NoReport.nil.one
    refine OneReport.append_noReport (OneReport.noReport_append
      (runDuties_noReport ρ y pre (fun d hd => (hpre d hd).1) start)
      (hA.append_noReport ((dutyStep_noReport ρ y A.1.1 (d := .retry)
        (by intro h; cases h)).append NoReport.nil))) (NoReport.releaseAll ρ y _ _ _)
  · exact NoReport.nil.one

/-- Every report of an awake tick starts from the AC state after the duties before `attest`. -/
private theorem tick_preAt (nd : CallLog.EngineNode ep E) (y : W) (t : Time)
    (pre : List Duty) (hsplit : (protoOf (epbsFamily ep) E).duties t = pre ++ [.attest, .retry])
    (hpre : ∀ d ∈ pre, d ≠ .attest) :
    let start : CallLog.EngineNode ep E :=
      ⟨(protoOf (epbsFamily ep) E).clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
    PreAt (CallLog.runDutiesLog ρ y start pre).1.1.st.node.ac (CallLog.tickLog ρ nd y t).2 := by
  intro start
  unfold CallLog.tickLog
  dsimp only
  split
  · let P := protoOf (epbsFamily ep) E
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
    erw [hrun]
    dsimp only
    have hA : PreAt mid.st.node.ac A.2 := by
      change PreAt _ (CallLog.dutyStepLog ρ y mid .attest).2
      unfold CallLog.dutyStepLog
      dsimp only
      split
      · exact (act_attest_preAt mid.st).append ((NoReport.releaseAll ρ y _ _ _).preAt _)
      · exact NoReport.nil.preAt _
    exact (((runDuties_noReport ρ y pre hpre start).preAt _).append (hA.append
      (((dutyStep_noReport ρ y A.1.1 (d := .retry) (by intro h; cases h)).append
        NoReport.nil).preAt _))).append ((NoReport.releaseAll ρ y _ _ _).preAt _)
  · exact NoReport.nil.preAt _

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
  obtain ⟨e', opt, he', hc'⟩ := (eventLog_paired y i).1 p e ℓ E he hc hcall hE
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
      ∃ k < i, ∃ a, SignAt r y k a ∧ a.fin = some (h, T) ∧ h < a.h := by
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
          have hpT : p.2 = T := by simpa using hT
          refine ⟨i, by omega, a, hsign, ?_, hfin p (by simp [hf])⟩
          rw [hf, ← hpT]
        · have hT' : (recOf (Reads.atCut r y i)).lock h = some T := by
            simpa only [Function.update_of_ne hh] using hT
          exact (ih.2 h T hT').imp fun k ⟨hk, hs⟩ => ⟨by omega, hs⟩

/-- A recorded first target at a height is kept at every later cut. -/
theorem record_target_mono (y : V) {i j : Nat} (hij : i ≤ j) {h T : Nat}
    (hT : (Reads.atCut r y i).node.record.target h = some T) :
    (Reads.atCut r y j).node.record.target h = some T := by
  induction hij with
  | refl => exact hT
  | @step j _ ih =>
    change (recOf (Reads.atCut r y (j+1))).target h = some T
    rcases event_record y j with hr | ⟨e, -, B, a, -, hr⟩
    · rw [hr]; exact ih
    · rw [hr]
      change (recOf (Reads.atCut r y j)).target h = some T at ih
      simp only [FG.Record.recordAtt]
      split
      · rename_i hc
        by_cases hh : h = a.h
        · subst hh
          rw [ih] at hc
          simp at hc
        · rw [Function.update_of_ne hh]; exact ih
      · exact ih

/-- A recorded timeout was written by an own timeout signature with that height pair, made
while a different first target was already recorded at that height. -/
theorem record_timeout_provenance (y : V) (i : Nat) {h T : Nat}
    (hT : T ∈ (Reads.atCut r y i).node.record.timeout h) :
    ∃ k < i, ∃ a, SignAt r y k a ∧ a.h = h ∧ a.T = T ∧
      ∃ T', (Reads.atCut r y k).node.record.target h = some T' ∧ T' ≠ T := by
  induction i with
  | zero => simp [Reads.atCut] at hT; exact absurd hT (by
      change T ∉ (FG.Record.empty).timeout h; simp [FG.Record.empty])
  | succ i ih =>
    change T ∈ (recOf (Reads.atCut r y (i+1))).timeout h at hT
    rcases event_record y i with hr | ⟨e, he, B, a, hc, hr⟩
    · rw [hr] at hT
      exact (ih hT).imp fun k ⟨hk, hs⟩ => ⟨by omega, hs⟩
    rw [hr] at hT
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
    obtain ⟨-, -, -, -, -, -, hne, -, htimeout⟩ := FG.Record.createAtt_some hatt
    simp only [FG.Record.recordAtt] at hT
    split at hT
    · rename_i hto
      by_cases hh : h = a.h
      · subst hh
        rw [Function.update_self] at hT
        rcases Finset.mem_insert.mp hT with rfl | hold
        · have hnone : (Reads.atCut r y i).node.record.target a.h ≠ none := by
            intro hn; exact absurd (htimeout.mpr hn) (by simp [hto])
          obtain ⟨T', hT'⟩ := Option.ne_none_iff_exists'.mp hnone
          exact ⟨i, by omega, a, hsign, rfl, rfl, T', hT', fun h => hne (h ▸ hT')⟩
        · exact (ih hold).imp fun k ⟨hk, hs⟩ => ⟨by omega, hs⟩
      · rw [Function.update_of_ne hh] at hT
        exact (ih hT).imp fun k ⟨hk, hs⟩ => ⟨by omega, hs⟩
    · exact (ih hT).imp fun k ⟨hk, hs⟩ => ⟨by omega, hs⟩

/-- **Record provenance.** Every recorded target or timeout at a cut was written by an actual
earlier own signature with that height pair, and every lock by an earlier own signature with
that finality pair, strictly above the locked height. -/
theorem record_provenance (y : V) (i : Nat) :
    (∀ h T, ((Reads.atCut r y i).node.record.target h = some T ∨
        T ∈ (Reads.atCut r y i).node.record.timeout h) →
      ∃ k < i, ∃ a, SignAt r y k a ∧ a.h = h ∧ a.T = T) ∧
    ∀ h T, (Reads.atCut r y i).node.record.lock h = some T →
      ∃ k < i, ∃ a, SignAt r y k a ∧ a.fin = some (h, T) ∧ h < a.h :=
  record_signed y i

/-- An FG attempt either signs (or has already signed) its source's entry, or the signer
already signed a strictly higher row: a refusal is a repeated entry or a lock, and a lock
was written by a higher signature. -/
theorem attest_row_or_higher {y : V} {i q : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} {B opt}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .fg (.attest B opt)) :
    let fg := fgBeforeCall r y i q
    let σe := fg.σ (fg.σ B.root).Th
    (∃ k ≤ i, ∃ a, SignAt r y k a ∧ a.h = σe.h ∧ a.T = σe.Th) ∨
      ∃ T, T ≠ σe.Th ∧ ∃ k < i, ∃ a, SignAt r y k a ∧ a.fin = some (σe.h, T) ∧ σe.h < a.h := by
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
      exact Or.inr ⟨T, fun h => hne (h ▸ hT), hlock _ T hT⟩
    · obtain ⟨k, hk, a, hs, h1, h2⟩ := hent _ _ (Or.inl ht)
      exact Or.inl ⟨k, hk.le, a, hs, h1, h2⟩
    · obtain ⟨k, hk, a, hs, h1, h2⟩ := hent _ _ (Or.inr ht)
      exact Or.inl ⟨k, hk.le, a, hs, h1, h2⟩

/-- A logged report leads its reporter to sign its source's entry, now or earlier, unless it
holds a lock elsewhere at that height, written by its own earlier strictly higher row with that
finality pair. Read at the report's own store. -/
theorem report_row_or_higher {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (h : ReportEntry r y i p Φ E) :
    let fg := fgBeforeCall r y i p
    let σe := fg.σ (fg.σ E.root).Th
    (∃ k ≤ i, ∃ a, SignAt r y k a ∧ a.h = σe.h ∧ a.T = σe.Th) ∨
      ∃ T, T ≠ σe.Th ∧ ∃ k < i, ∃ a, SignAt r y k a ∧ a.fin = some (σe.h, T) ∧ σe.h < a.h := by
  obtain ⟨e, opt, he, hc, hfg, -⟩ := report_attest_pair h
  have := attest_row_or_higher he hc
  rwa [hfg] at this

/-- A logged signature is released at its own tick event, as the signer's FG object, signed
by the signer's key in the FG role. -/
theorem signAt_released_signed {y : V} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hs : SignAt r y k a) :
    ∃ t o, r.2.SendsAt y k t ∧ o ∈ r.2.releasesAt k ∧ o.msg = .data (.fg a) ∧
      o.auth = .signed (r.2.ownKey y) .fg := by
  obtain ⟨B, hk, e, he, hc⟩ := hs
  unfold eventLog at he
  cases hev : r.2.events[k]? with
  | none => simp [hev] at he
  | some ev =>
    rw [hev] at he
    cases ev with
    | tick v t =>
      dsimp only at he
      split at he
      · rename_i hv
        subst hv
        obtain ⟨o, ho, hm, hau⟩ := tick_attest_released r.2 _ y t he hc
        refine ⟨t, o, Or.inl hev, ?_, hm, hau⟩
        unfold Model.Run.releasesAt
        rw [hev]
        change o ∈ (r.2.tick (r.2.stateBefore k y) y t).2
        rw [← CallLog.tickLog_state]
        exact ho
      · cases he
    | deliver v o t =>
      dsimp only at he
      split at he
      · exact ((deliver_noReport r.2 _ y o t e he).2 B (some _) hc).elim
      · cases he
    | restart v t =>
      dsimp only at he
      split at he
      · exact ((NoReport.entries _ _ _ (by simp [Node.restart, Node.acCall]) e he).2 B
          (some _) hc).elim
      · cases he

/-- A logged signature is released at its own tick event, as the signer's FG object. -/
theorem signAt_released {y : V} {k : Nat} {a : FG.Att (Fintype.card V)} (hs : SignAt r y k a) :
    ∃ t o, r.2.SendsAt y k t ∧ o ∈ r.2.releasesAt k ∧ o.msg = .data (.fg a) := by
  obtain ⟨t, o, h1, h2, h3, -⟩ := signAt_released_signed hs
  exact ⟨t, o, h1, h2, h3⟩

/-- An engine event logs at most one `ac_to_fg` report per validator: only the tick's attest
duty calls it, once. -/
theorem report_index_unique {y : V} {i q q' : Nat}
    {e e' : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ ℓ' : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (he' : (eventLog r y i)[q']? = some e') (hc' : e'.cut = .ac ℓ') (ht' : ℓ'.call = .toFG) :
    q = q' := by
  have hone : OneReport (eventLog r y i) := by
    unfold eventLog
    cases hev : r.2.events[i]? with
    | none => exact NoReport.nil.one
    | some ev =>
      cases ev with
      | tick v t =>
        dsimp only
        split
        · rename_i hv
          subst hv
          exact tick_one r.2 _ y t
        · exact NoReport.nil.one
      | deliver v o t =>
        dsimp only
        split
        · exact (deliver_noReport r.2 _ y o t).one
        · exact NoReport.nil.one
      | restart v t =>
        dsimp only
        split
        · exact (NoReport.entries _ _ _ (by simp [Node.restart, Node.acCall])).one
        · exact NoReport.nil.one
  exact hone q q' e e' ℓ ℓ' he hc ht he' hc' ht'

/-- **The pre-call state of a report call.** A logged `toFG` call is in an awake tick of its
node, and its AC pre-state is the node's AC state after the tick's duties before `attest`, run
from the post-clock node (`Family.tickPre`). -/
theorem toFG_call_acPre_tickPre {y : V} {i p : Nat} {e ℓ} (he : (eventLog r y i)[p]? = some e)
    (hc : e.cut = .ac ℓ) (hcall : ℓ.call = .toFG) :
    ∃ t pre, r.2.events[i]? = some (.tick y t) ∧ r.1.awake y t = true ∧
      (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ [.attest, .retry] ∧
      (∀ d ∈ pre, d ≠ .attest) ∧
      e.acPre = (r.2.runDuties y ⟨(Model.protoOf (epbsFamily ep) r.1).clock
        (r.2.stateBefore i y).st t (Model.mempool r.2.inbox y t), (r.2.stateBefore i y).seen⟩
          pre).1.st.node.ac := by
  have hmem := List.mem_of_getElem? he
  unfold eventLog at hmem
  cases hev : r.2.events[i]? with
  | none => rw [hev] at hmem; cases hmem
  | some ev =>
    rw [hev] at hmem
    cases ev with
    | deliver v o t =>
      dsimp only at hmem
      split at hmem
      · exact ((deliver_noReport r.2 _ y o t e hmem).1 ℓ hc hcall).elim
      · cases hmem
    | restart v t =>
      dsimp only at hmem
      split at hmem
      · exact ((NoReport.entries _ _ _ (by simp [Node.restart, Node.acCall]) e hmem).1 ℓ hc
          hcall).elim
      · cases hmem
    | tick v t =>
      dsimp only at hmem
      split at hmem
      · rename_i hyv
        subst hyv
        have hn : 0 < (Model.pubOf r.1).n := Nat.zero_lt_of_lt (r.2.stateBefore i y).st.key.isLt
        obtain ⟨pre, hsplit, hpre⟩ :=
          FGProjection.Calls.duties_split (E := r.1) (ep := ep) hn t
        have hw : r.1.awake y t = true := by
          by_contra hw
          unfold CallLog.tickLog at hmem
          simp only [hw] at hmem
          cases hmem
        refine ⟨t, pre, rfl, hw, hsplit, fun d hd => (hpre d hd).1, ?_⟩
        have hP := tick_preAt r.2 (r.2.stateBefore i y) y t pre hsplit
          (fun d hd => (hpre d hd).1) e hmem ℓ hc hcall
        rw [hP]
        erw [CallLog.runDutiesLog_state]
      · cases hmem

/-- **A report call happens at an awake tick of its node**, at the event's time. -/
theorem toFG_call_tick {y : V} {i p : Nat} {e ℓ} (he : (eventLog r y i)[p]? = some e)
    (hc : e.cut = .ac ℓ) (hcall : ℓ.call = .toFG) :
    r.2.events[i]? = some (.tick y (evtTime r i)) ∧ r.1.awake y (evtTime r i) = true := by
  obtain ⟨t, -, hev, hw, -⟩ := toFG_call_acPre_tickPre he hc hcall
  have ht : evtTime r i = t := by simp [evtTime, Model.Run.cutTime, hev]; rfl
  exact ht ▸ ⟨hev, hw⟩

/-- **The pre-call state of a report**: `toFG_call_acPre_tickPre` for a `ReportEntry`. -/
theorem report_acPre_tickPre {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {B : Beacon (Fintype.card V)} (h : ReportEntry r y i p Φ B) :
    ∃ t pre e, r.2.events[i]? = some (.tick y t) ∧ r.1.awake y t = true ∧
      (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ [.attest, .retry] ∧
      (∀ d ∈ pre, d ≠ .attest) ∧ (eventLog r y i)[p]? = some e ∧
      e.acPre = (r.2.runDuties y ⟨(Model.protoOf (epbsFamily ep) r.1).clock
        (r.2.stateBefore i y).st t (Model.mempool r.2.inbox y t), (r.2.stateBefore i y).seen⟩
          pre).1.st.node.ac := by
  obtain ⟨e, he, ℓ, hc, hcall, -⟩ := h
  obtain ⟨t, pre, h1, h2, h3, h4, h5⟩ := toFG_call_acPre_tickPre he hc hcall
  exact ⟨t, pre, e, h1, h2, h3, h4, he, h5⟩

/-- **The report behind a signature.** A logged signature is the FG attempt at `q + 1` paired
with an actual report at `q` in the same event, and its height pair is the entry of the
report's source in the store before the report (which the attempt does not change). -/
theorem signAt_report {x : V} {k : Nat} {a : FG.Att (Fintype.card V)} (hs : SignAt r x k a) :
    ∃ q Φ E, ReportEntry r x k q Φ E ∧
      (∃ e, (eventLog r x k)[q + 1]? = some e ∧ e.cut = .fg (.attest E (some a))) ∧
      fgBeforeCall r x k (q+1) = fgBeforeCall r x k q ∧
      let fg := fgBeforeCall r x k q
      a.h = (fg.σ (fg.σ E.root).Th).h ∧ a.T = (fg.σ (fg.σ E.root).Th).Th := by
  obtain ⟨B, -, e, he, hc⟩ := hs
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨q, e', ℓ, rfl, he', hc', hcall, hret⟩ := (eventLog_paired x k).2 m e B (some a) hm hc
  have hrep : ReportEntry r x k q ℓ.frame B := ⟨e', he', ℓ, hc', hcall, rfl, hret⟩
  obtain ⟨-, -, -, -, hfg, -⟩ := report_attest_pair hrep
  refine ⟨q, ℓ.frame, B, hrep, ⟨e, hm, hc⟩, hfg, ?_⟩
  have hans := attest_entry_answer hm hc
  rw [hfg] at hans
  obtain ⟨Λ', hatt⟩ : ∃ Λ', (fgBeforeCall r x k q).attest (Reads.atCut r x k).node.record
      (Reads.atCut r x k).key B = some (a, Λ') := by
    cases hx : (fgBeforeCall r x k q).attest (Reads.atCut r x k).node.record
      (Reads.atCut r x k).key B with
    | none => rw [hx] at hans; cases hans
    | some z =>
      rw [hx] at hans
      obtain ⟨a', Λ'⟩ := z
      cases Option.some.inj hans
      exact ⟨Λ', rfl⟩
  obtain ⟨-, -, hah, haT, -⟩ := FG.Record.createAtt_some hatt
  exact ⟨hah, haT⟩

/-- **The frame a report reads.** A logged `ac_to_fg` call reads the frame of the FG store
replayed to its log index. -/
theorem report_frame_eq_replay {y : V} {i q : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG) :
    ℓ.frame = (fgBeforeCall r y i q).toFrame := by
  have hok : FrameOK (Reads.atCut r y i).node.fg (eventLog r y i) := by
    unfold eventLog Reads.atCut
    cases hev : r.2.events[i]? with
    | none => exact NoReport.nil.frameOK _
    | some ev =>
      cases ev with
      | tick v t =>
        dsimp only
        split
        · rename_i hv
          subst hv
          exact tick_frameOK r.2 _ y t
        · exact NoReport.nil.frameOK _
      | deliver v o t =>
        dsimp only
        split
        · exact (deliver_noReport r.2 _ y o t).frameOK _
        · exact NoReport.nil.frameOK _
      | restart v t =>
        dsimp only
        split
        · exact (NoReport.entries _ _ _ (by simp [Node.restart, Node.acCall])).frameOK _
        · exact NoReport.nil.frameOK _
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
  exact hok q e ℓ he hc ht

end Consensus.EpbsGoldilocks

end
