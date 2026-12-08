module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledSuffix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest

/-! # A tick processes only the node's own HEAD ballots

A tick ingests no delivered object: its delivery queue is empty (deliveries run their own events),
its retries are of queued block items (only an item can miss a dependency), and its own records are
objects the node signs or leaves unsigned. A HEAD message call needs an object authentic for the
ballot, signed by the ballot's signer, so every HEAD message call of a tick is on a ballot of the
node's own key (`eventLog_tick_head_own`). -/

public section

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Every queued entry is a block item. -/
def PendItems (L : Local ep p) : Prop := ∀ e ∈ L.pending, ∃ i, e.1.msg = .item i

theorem pendItems_iff (L : Local ep p) : PendItems L ↔ ∀ e ∈ L.pending, ∃ i, e.1.msg = .item i :=
  Iff.rfl

theorem PendItems.of_sub {L U : Local ep p} (h : PendItems L) (hq : U.pending ⊆ L.pending) :
    PendItems U := fun e he => h e (hq he)

theorem PendItems.ingest {L : Local ep p} (h : PendItems L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : PendItems (Family.ingest L o ds) := by
  classical
  by_cases hm : missingDependency L o
  · by_cases hw : Forwarding o
    · unfold Family.ingest; simp only [hw, ite_true]; exact h
    by_cases hs : o ∈ L.seen
    · unfold Family.ingest; simp only [hw, hs, ite_true, ite_false]; exact h
    by_cases hf : futureSlot L o
    · unfold Family.ingest; simp only [hw, hs, hf, ite_true, ite_false]; exact h
    unfold Family.ingest
    simp only [hw, hs, hf, hm, ite_true, ite_false]
    intro e he
    change e ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]) at he
    split at he
    · exact h e he
    · rcases List.mem_append.mp he with he | he
      · exact h e he
      · obtain rfl := List.mem_singleton.mp he
        obtain ⟨i, hi, -⟩ := hm
        exact ⟨i, hi⟩
  · exact h.of_sub (by rw [ingest_pending_of_not_missing L ds hm])

theorem PendItems.release {L : Local ep p} (h : PendItems L) : PendItems (Family.release L) :=
  h.of_sub (by rw [release_pending])

/-- Every HEAD message call of `log` is on a ballot signed by `k`. -/
def HeadOwn {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) (log : List (LogEntry sp)) : Prop :=
  ∀ e ∈ log, ∀ ℓ b, e.cut = .ac ℓ → ℓ.call = .message (.head b) → b.signer = k

theorem headOwn_iff {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) (log : List (LogEntry sp)) :
    HeadOwn k log ↔ ∀ e ∈ log, ∀ ℓ b, e.cut = .ac ℓ → ℓ.call = .message (.head b) →
      b.signer = k := Iff.rfl

theorem HeadOwn.nil {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) :
    HeadOwn k ([] : List (LogEntry sp)) :=
  fun _ h => by cases h

theorem HeadOwn.of_nil {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {log : List (LogEntry sp)}
    (h : log = []) : HeadOwn k log := by
  subst h; exact fun _ h => by cases h

theorem HeadOwn.append {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {l₁ l₂ : List (LogEntry sp)}
    (h₁ : HeadOwn k l₁) (h₂ : HeadOwn k l₂) : HeadOwn k (l₁ ++ l₂) := fun e he =>
  (List.mem_append.mp he).elim (h₁ e) (h₂ e)

/-- Logged cuts with no HEAD message call. -/
theorem HeadOwn.entries {k : Fin p.n} (L : Local ep p) (o : Origin p.n)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : ∀ ℓ, .ac ℓ ∈ r.2 → ∀ b, ℓ.call ≠ .message (.head b)) : HeadOwn k (entries L o r) := by
  intro e he ℓ b hc hm
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
  cases c with
  | fg _ => cases hc
  | ac ℓ' =>
    cases hc
    exact (hr _ hcm b hm).elim

/-- **A logged HEAD message call of an ingest is on the ingested object's ballot**, which the
object authenticates. -/
theorem ingestLog_head (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (origin : Origin p.n) :
    ∀ e ∈ (ingestLog L o ds origin).2, ∀ ℓ b, e.cut = .ac ℓ → ℓ.call = .message (.head b) →
      o.msg = .data (.ac (.head b)) ∧ authentic o (.head b) := by
  classical
  intro e he ℓ b hc hm
  unfold ingestLog at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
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
    | ac m =>
      dsimp only at he
      split at he
      · rename_i ha
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
        simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall,
          List.mem_singleton] at hcm
        subst hcm
        cases hc
        cases hm
        exact ⟨rfl, ha⟩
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

/-- An object signed by `k` or unsigned. -/
def OwnSigned (k : Fin p.n) (o : Object p.n) : Prop := ∀ k' ro, o.auth = .signed k' ro → k' = k

theorem ownSigned_iff (k : Fin p.n) (o : Object p.n) :
    OwnSigned k o ↔ ∀ k' ro, o.auth = .signed k' ro → k' = k := Iff.rfl

/-- An ingest of a block item logs no HEAD message call; of an object signed by `k` or unsigned,
only calls on ballots signed by `k`. -/
theorem ingestLog_headOwn (k : Fin p.n) (L : Local ep p) (o : Object p.n) (ds) (origin)
    (ho : (∃ i, o.msg = .item i) ∨ OwnSigned k o) :
    HeadOwn k (ingestLog L o ds origin).2 := by
  intro e he ℓ b hc hm
  obtain ⟨h1, h2⟩ := ingestLog_head L o ds origin e he ℓ b hc hm
  rcases ho with ⟨i, hi⟩ | ho
  · rw [hi] at h1; cases h1
  · exact ho b.signer _ h2

theorem retryLog_headOwn (k : Fin p.n) (n : Nat) (L : Local ep p) (h : PendItems L) :
    HeadOwn k (retryLog n L).2 ∧ PendItems (retryLog n L).1 := by
  classical
  induction n generalizing L with
  | zero => exact ⟨HeadOwn.of_nil rfl, h⟩
  | succ n ih =>
    unfold retryLog
    split
    · exact ⟨HeadOwn.of_nil rfl, h⟩
    · rename_i e he
      have hmem := List.mem_of_find?_eq_some he
      let L₁ : Local ep p := {L with pending := L.pending.erase e}
      have h₁ : PendItems L₁ := h.of_sub List.erase_subset
      have hi := ingestLog_headOwn k L₁ e.1 e.2 (.retry e.1) (Or.inl (h e hmem))
      have hp : PendItems (release (ingestLog L₁ e.1 e.2 (.retry e.1)).1) := by
        rw [ingestLog_state]; exact (h₁.ingest _ _).release
      obtain ⟨h₃, h₄⟩ := ih _ hp
      exact ⟨hi.append h₃, h₄⟩

theorem recordOwnLog_headOwn (k : Fin p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (d : Option Duty) (ho : OwnSigned k o) (h : PendItems L) :
    HeadOwn k (recordOwnLog L o ds d).2 ∧ PendItems (recordOwnLog L o ds d).1 := by
  classical
  unfold recordOwnLog
  dsimp only
  have h0 : PendItems (noteProposals L [o] ds) := h
  have hA := ingestLog_headOwn k (noteProposals L [o] ds) o ds (.own d o true) (Or.inr ho)
  have hAp : PendItems (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1) := by
    rw [ingestLog_state]; exact (h0.ingest _ _).release
  generalize ingestLog (noteProposals L [o] ds) o ds (.own d o true) = A at hA hAp ⊢
  generalize (if L.atTick = true then 0 else (release A.1).pending.length) = n
  obtain ⟨hR, hRp⟩ := retryLog_headOwn k n (release A.1) hAp
  have h₀ : HeadOwn k (A.2 ++ (retryLog n (release A.1)).2) := hA.append hR
  generalize retryLog n (release A.1) = R at h₀ hRp ⊢
  split
  · rename_i ev hev
    split
    · have h₅ := fun n => retryLog_headOwn k n (publish R.1 none
        (Goldilocks.Node.onMessage R.1.key R.1.node R.1.time
          (.observation ⟨ev.slot, ev.root, ev.payload⟩))) (hRp.of_sub (fun _ h => h))
      have hobs : HeadOwn k (entries R.1 (.own d o false) (Goldilocks.Node.onMessage R.1.key
          R.1.node R.1.time (.observation ⟨ev.slot, ev.root, ev.payload⟩))) := by
        refine HeadOwn.entries _ _ _ ?_
        intro ℓ hℓ b hb
        simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall, List.mem_singleton] at hℓ
        cases hℓ
        cases hb
      exact ⟨(h₀.append hobs).append (h₅ _).1, (h₅ _).2⟩
    · exact ⟨h₀, hRp⟩
  · exact ⟨h₀, hRp⟩

theorem actLog_headOwn (k : Fin p.n) (L : Local ep p) (d : Duty) (h : PendItems L)
    (hin : L.inbox = []) : HeadOwn k (actLog L d).2 ∧ PendItems (actLog L d).1.1 := by
  classical
  cases d with
  | retry =>
    obtain ⟨h₁, h₂⟩ := retryLog_headOwn k L.pending.length L h
    exact ⟨h₁, h₂⟩
  | receive t =>
    simp only [actLog, hin, foldLog, List.foldl_nil]
    exact ⟨HeadOwn.of_nil rfl, h⟩
  | tick t =>
    refine ⟨HeadOwn.entries _ _ _ ?_, h⟩
    intro ℓ hℓ b hb
    simp only [Goldilocks.Node.acCall, List.mem_singleton] at hℓ
    cases hℓ
    cases hb
  | propose s =>
    have hl : HeadOwn k (entries L (.duty (.propose s))
        ((Goldilocks.Node.acProposal L.node L.time).1,
          [(Goldilocks.Node.acProposal L.node L.time).2.1])) := by
      refine HeadOwn.entries _ _ _ ?_
      intro ℓ hℓ b hb
      simp only [Goldilocks.Node.acProposal, List.mem_singleton] at hℓ
      cases hℓ
      cases hb
    simp only [actLog]
    split
    · exact ⟨hl, h⟩
    · exact ⟨hl, h⟩
  | offer s =>
    simp only [actLog, act]
    split
    · exact ⟨HeadOwn.of_nil rfl, h⟩
    · exact ⟨HeadOwn.of_nil rfl, h⟩
  | release => exact ⟨HeadOwn.of_nil rfl, h.release⟩
  | attest =>
    have hl : HeadOwn k (entries L (.duty .attest)
        ((Goldilocks.Node.acToFG L.node L.time).1,
          [(Goldilocks.Node.acToFG L.node L.time).2.1])) := by
      refine HeadOwn.entries _ _ _ ?_
      intro ℓ hℓ b hb
      simp only [Goldilocks.Node.acToFG, List.mem_singleton] at hℓ
      cases hℓ
      cases hb
    have hfg : ∀ e : LogEntry (params L), (∀ ℓ, e.cut ≠ .ac ℓ) → HeadOwn k [e] := by
      intro e he e' he' ℓ b hc
      rw [List.mem_singleton.mp he'] at hc
      exact (he ℓ hc).elim
    simp only [actLog]
    split
    · exact ⟨HeadOwn.of_nil rfl, h⟩
    · split
      · exact ⟨hl, h⟩
      · split
        · exact ⟨hl.append (hfg _ fun ℓ h => by cases h), h⟩
        · exact ⟨hl.append (hfg _ fun ℓ h => by cases h), h⟩

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAllLog_headOwn (y : V) (d : Option Duty) (nd : EngineNode ep E) (cs)
    (hcs : ∀ c ∈ cs, OwnSigned (ρ.ownKey y) c) (h : PendItems nd.st) :
    HeadOwn (ρ.ownKey y) (releaseAllLog ρ y d nd cs).2 ∧
      PendItems (releaseAllLog ρ y d nd cs).1.1.st := by
  induction cs generalizing nd with
  | nil => exact ⟨HeadOwn.of_nil rfl, h⟩
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · obtain ⟨h₁, h₂⟩ := recordOwnLog_headOwn (ρ.ownKey y) nd.st c (Model.digests ρ.hash c) d
        (hcs c List.mem_cons_self) h
      obtain ⟨h₃, h₄⟩ := ih ⟨(recordOwnLog nd.st c (Model.digests ρ.hash c) d).1, nd.seen ++ [c]⟩
        (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) h₂
      exact ⟨h₁.append h₃, h₄⟩
    · exact ih nd (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) h

theorem signedCandidate_ownSigned (y : V) (d : Duty) (cands) :
    ∀ c ∈ ρ.signedCandidate y d cands, OwnSigned (ρ.ownKey y) c := by
  intro c hc k' ro ha
  unfold Model.Run.signedCandidate at hc
  split at hc
  · obtain ⟨⟨m, cs⟩, -, hm⟩ := List.mem_filterMap.mp hc
    dsimp only at hm
    split at hm
    · cases hm
      cases ha
      rfl
    · cases hm
  · cases hc

theorem dutyStepLog_headOwn (y : V) (nd : EngineNode ep E) (d : Duty)
    (h : PendItems nd.st) (hin : nd.st.inbox = []) :
    HeadOwn (ρ.ownKey y) (dutyStepLog ρ y nd d).2 ∧
      PendItems (dutyStepLog ρ y nd d).1.1.st := by
  unfold dutyStepLog
  dsimp only
  split
  · obtain ⟨h₁, h₂⟩ := actLog_headOwn (ρ.ownKey y) nd.st d h hin
    obtain ⟨h₃, h₄⟩ := releaseAllLog_headOwn ρ y (some d) ⟨(actLog nd.st d).1.1, nd.seen⟩ _
      (signedCandidate_ownSigned ρ y d _) h₂
    exact ⟨h₁.append h₃, h₄⟩
  · exact ⟨HeadOwn.of_nil rfl, h⟩

theorem dutyStep_inbox (y : V) (nd : EngineNode ep E) (d : Duty) (hin : nd.st.inbox = []) :
    (ρ.dutyStep y nd d).1.st.inbox = [] := by
  unfold Model.Run.dutyStep
  dsimp only
  split
  · refine (releaseAll_inbox ρ (ρ.ownKey y) ⟨(Family.act nd.st d).1, nd.seen⟩ _).trans ?_
    rcases act_inbox nd.st d with hi | hi
    · exact hi.trans hin
    · exact hi
  · exact hin

theorem runDutiesLog_headOwn (y : V) (nd : EngineNode ep E) (ds : List Duty)
    (h : PendItems nd.st) (hin : nd.st.inbox = []) :
    HeadOwn (ρ.ownKey y) (runDutiesLog ρ y nd ds).2 ∧
      PendItems (runDutiesLog ρ y nd ds).1.1.st := by
  unfold runDutiesLog foldLog
  suffices ∀ (ys : List Duty)
      (acc : (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
        List (LogEntry (params nd.st))),
      HeadOwn (ρ.ownKey y) acc.2 → PendItems acc.1.1.st → acc.1.1.st.inbox = [] →
      HeadOwn (ρ.ownKey y) (ys.foldl (fun r x =>
        let u := (fun (r : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) d =>
          let u := dutyStepLog ρ y r.1 d; ((u.1.1, r.2 ++ u.1.2), u.2)) r.1 x;
        (u.1, r.2 ++ u.2)) acc).2 ∧
      PendItems (ys.foldl (fun r x =>
        let u := (fun (r : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) d =>
          let u := dutyStepLog ρ y r.1 d; ((u.1.1, r.2 ++ u.1.2), u.2)) r.1 x;
        (u.1, r.2 ++ u.2)) acc).1.1.st from this ds ((nd, []), []) (HeadOwn.nil _) h hin
  intro ys
  induction ys with
  | nil => intro acc h₁ h₂ _; exact ⟨h₁, h₂⟩
  | cons d ys ih =>
    intro acc h₁ h₂ h₃
    obtain ⟨h₄, h₅⟩ := dutyStepLog_headOwn ρ y acc.1.1 d h₂ h₃
    have h₆ : (dutyStepLog ρ y acc.1.1 d).1.1.st.inbox = [] := by
      rw [dutyStepLog_state]; exact dutyStep_inbox ρ y acc.1.1 d h₃
    exact ih _ (h₁.append h₄) h₅ h₆

theorem tickLog_headOwn (nd : EngineNode ep E) (y : V) (t : Time)
    (h : PendItems nd.st) (hin : nd.st.inbox = []) :
    HeadOwn (ρ.ownKey y) (tickLog ρ nd y t).2 := by
  unfold tickLog
  dsimp only
  split
  · obtain ⟨h₁, h₂⟩ := runDutiesLog_headOwn ρ y
      ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t (Model.mempool ρ.inbox y t), nd.seen⟩
      ((Model.protoOf (epbsFamily ep) E).duties t) h hin
    refine h₁.append (releaseAllLog_headOwn ρ y none _ _ ?_ h₂).1
    intro c hc k' ro ha
    obtain ⟨mc, -, rfl⟩ := List.mem_map.mp hc
    cases ha
  · exact HeadOwn.nil _

end Engine

end Consensus.EpbsGoldilocks.CallLog

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Every HEAD message call of a tick is on one of the node's own ballots.** -/
theorem eventLog_tick_head_own {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick y t))
    {e : LogEntry (params (Reads.atCut r y j))} (hej : e ∈ eventLog r y j)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {b : HeadVote (Fintype.card V)} (hm : ℓ.call = .message (.head b)) :
    b.signer = r.2.ownKey y := by
  have hP : PendItems (Reads.atCut r y j) := by
    intro q hq
    rcases (pendingOK_iff _).mp (pendingOK_atCut hv y j).1 q hq with ⟨i, hi, -⟩ | hs
    · exact ⟨i, hi⟩
    · obtain ⟨i, -, hi, -, -⟩ := (stale_iff _ _).mp hs
      exact ⟨i, hi⟩
  have hin : (Reads.atCut r y j).inbox = [] :=
    ((FGProjection.RunCuts.queues_iff r.2).mp (FGProjection.RunCuts.runQueues r.2 j y)).2
      (localDuty_selected hv y)
  unfold eventLog at hej
  rw [he] at hej
  simp only [ite_true] at hej
  exact tickLog_headOwn r.2 _ y t hP hin e hej ℓ b hc hm

end Consensus.EpbsGoldilocks

end
