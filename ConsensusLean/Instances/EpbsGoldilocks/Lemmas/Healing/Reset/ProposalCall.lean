module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnBlock

public section

/-! # The state a logged proposal call reads

Only the propose duty calls the AC `.proposal`, and that duty runs right after the `.tick`
duty of a slot-start tick. So every logged `.proposal` call reads the AC state and frame of
the proposal read (`proposalRead`): the tick's clock and `.tick` duty applied to the cut. The
converse direction, from an honest proposal to its logged call, is `proposal_call_logged`
(`Healing/Reset/Seed.lean`). -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Family Wire

/-- No entry of the fragment is an AC `.proposal` call. -/
private def NoProposal {sp : Goldilocks.AC.ACParams} (log : List (LogEntry sp)) : Prop :=
  ∀ e ∈ log, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .proposal

private theorem NoProposal.nil {sp : Goldilocks.AC.ACParams} :
    NoProposal ([] : List (LogEntry sp)) :=
  fun _ h => (List.not_mem_nil h).elim

private theorem NoProposal.append {sp : Goldilocks.AC.ACParams} {a b : List (LogEntry sp)}
    (ha : NoProposal a) (hb : NoProposal b) : NoProposal (a ++ b) := fun e he =>
  (List.mem_append.mp he).elim (ha e) (hb e)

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

private theorem NoProposal.foldLog {α β : Type} {sp : Goldilocks.AC.ACParams}
    (f : β → α → β × List (LogEntry sp)) (hf : ∀ b a, NoProposal (f b a).2) (b : β)
    (xs : List α) : NoProposal (CallLog.foldLog f b xs).2 := by
  induction xs generalizing b with
  | nil => exact NoProposal.nil
  | cons x xs ih =>
    have h : (CallLog.foldLog f b (x :: xs)).2 =
        (f b x).2 ++ (CallLog.foldLog f (f b x).1 xs).2 := by
      conv_lhs => unfold CallLog.foldLog
      rw [List.foldl_cons]
      exact congrArg Prod.snd (foldl_log_acc f xs _ _)
    rw [h]
    exact (hf b x).append (ih _)

private theorem mem_left_of_noProposal {sp : Goldilocks.AC.ACParams} {a b : List (LogEntry sp)}
    {e : LogEntry sp} (he : e ∈ a ++ b) (hb : NoProposal b) {ℓ} (hc : e.cut = .ac ℓ)
    (hcall : ℓ.call = .proposal) : e ∈ a :=
  (List.mem_append.mp he).resolve_right fun h => hb e h ℓ hc hcall

private theorem mem_right_of_noProposal {sp : Goldilocks.AC.ACParams} {a b : List (LogEntry sp)}
    {e : LogEntry sp} (he : e ∈ a ++ b) (ha : NoProposal a) {ℓ} (hc : e.cut = .ac ℓ)
    (hcall : ℓ.call = .proposal) : e ∈ b :=
  (List.mem_append.mp he).resolve_left fun h => ha e h ℓ hc hcall

private theorem noProposal_ite {sp : Goldilocks.AC.ACParams} {α : Type} {c : Prop}
    [Decidable c] {a b : α × List (LogEntry sp)} (ha : NoProposal a.2) (hb : NoProposal b.2) :
    NoProposal (if c then a else b).2 := by
  split <;> assumption

section Fragments

variable {ep : EpbsParams} {p : Model.Public}

private theorem NoProposal.entries (L : Local ep p) (o : Origin p.n)
    (r : NodeState (epbsAC (params L)) × List (Cut (epbsAC (params L))))
    (h : ∀ c ∈ r.2, ∀ ℓ, c = .ac ℓ → ℓ.call ≠ .proposal) :
    NoProposal (CallLog.entries L o r) := by
  intro e he
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
  exact h c hcm

private theorem NoProposal.ingest (L : Local ep p) (o : Object p.n) (ds) (origin) :
    NoProposal (CallLog.ingestLog L o ds origin).2 := by
  classical
  unfold CallLog.ingestLog
  split
  · exact NoProposal.nil
  split
  · exact NoProposal.nil
  split
  · exact NoProposal.nil
  split
  · exact NoProposal.nil
  dsimp only
  split
  · split
    · exact NoProposal.entries _ _ _ (by simp [Node.onMessage, Node.acCall])
    · exact NoProposal.nil
  · split
    · exact NoProposal.entries _ _ _ (by simp [Node.onAttestation])
    · exact NoProposal.nil
  · exact NoProposal.nil
  · split <;> try exact NoProposal.nil
    split
    · have h : ∀ (M : Local ep p) B,
          NoProposal (CallLog.entries M origin (Node.onBlock M.key M.node M.time B)) := by
        intro M B
        apply NoProposal.entries
        unfold Node.onBlock
        split
        · simp
        · split <;> simp [Node.acCall]
      exact noProposal_ite (h _ _) (h _ _)
    · exact NoProposal.nil

private theorem NoProposal.retry (k : Nat) (L : Local ep p) :
    NoProposal (CallLog.retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact NoProposal.nil
  | succ k ih =>
    unfold CallLog.retryLog
    split
    · exact NoProposal.nil
    · exact (NoProposal.ingest _ _ _ _).append (ih _)

private theorem NoProposal.process (L : Local ep p) (o : Object p.n) (ds) (origin) :
    NoProposal (CallLog.processLog L o ds origin).2 :=
  NoProposal.foldLog _ (fun u x => by
    dsimp only
    exact (NoProposal.ingest u x ds origin).append (NoProposal.retry _ _)) _ _

private theorem NoProposal.recordOwn (L : Local ep p) (o : Object p.n) (ds) (d) :
    NoProposal (CallLog.recordOwnLog L o ds d).2 := by
  classical
  let M := noteProposals L [o] ds
  let a := CallLog.ingestLog M o ds (.own d o true)
  let b := release a.1
  have h : NoProposal
      (a.2 ++ (CallLog.retryLog (if L.atTick then 0 else b.pending.length) b).2) :=
    (NoProposal.ingest M o ds _).append (NoProposal.retry _ _)
  unfold CallLog.recordOwnLog
  dsimp only
  cases hm : o.msg with
  | item => exact h
  | data x =>
    cases x with
    | fg | forwarded | forward | messageForward => exact h
    | ac m =>
      cases m <;> try exact h
      refine noProposal_ite ?_ h
      dsimp only
      refine NoProposal.append (NoProposal.append h ?_) ?_
      · exact NoProposal.entries _ _ _ (by simp [Node.onMessage, Node.acCall])
      · exact NoProposal.retry _ _

private theorem act_noProposal (L : Local ep p) {d : Duty} (hd : ∀ s, d ≠ .propose s) :
    NoProposal (CallLog.actLog L d).2 := by
  classical
  cases d with
  | retry =>
    unfold CallLog.actLog
    exact NoProposal.retry _ _
  | receive t =>
    unfold CallLog.actLog
    exact NoProposal.foldLog _ (fun U x => NoProposal.process U x.1 x.2 _) _ _
  | tick t =>
    unfold CallLog.actLog
    exact NoProposal.entries _ _ _ (by simp [Node.acCall])
  | propose s => exact (hd s rfl).elim
  | offer | release => exact NoProposal.nil
  | attest =>
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · rw [ite_eq_left hp]
      exact NoProposal.nil
    rw [ite_eq_right hp]
    dsimp only
    have h : NoProposal (CallLog.entries L (.duty .attest)
        ((Node.acToFG L.node L.time).1, [(Node.acToFG L.node L.time).2.1])) :=
      NoProposal.entries _ _ _ (by simp [Node.acToFG])
    split
    · exact h
    · split
      · exact h.append (fun e he ℓ hc => by
          obtain rfl := List.mem_singleton.mp he; cases hc)
      · exact h.append (fun e he ℓ hc => by
          obtain rfl := List.mem_singleton.mp he; cases hc)

end Fragments

section Engine

variable {ep : EpbsParams} {W : Type} [Fintype W] {E : Env W}
  (ρ : Model.Run (epbsFamily ep) E)

open Model

private theorem NoProposal.releaseAll (y : W) (d) (nd : CallLog.EngineNode ep E) (cs) :
    NoProposal (CallLog.releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact NoProposal.nil
  | cons c cs ih =>
    unfold CallLog.releaseAllLog
    dsimp only
    split
    · exact (NoProposal.recordOwn _ _ _ _).append (ih _)
    · exact ih nd

private theorem dutyStep_noProposal (y : W) (nd : CallLog.EngineNode ep E) {d : Duty}
    (hd : ∀ s, d ≠ .propose s) : NoProposal (CallLog.dutyStepLog ρ y nd d).2 := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · exact (act_noProposal nd.st hd).append (NoProposal.releaseAll ρ y _ _ _)
  · exact NoProposal.nil

private theorem runDuties_noProposal (y : W) (ds : List Duty)
    (hds : ∀ s, Duty.propose s ∉ ds) (nd : CallLog.EngineNode ep E) :
    NoProposal (CallLog.runDutiesLog ρ y nd ds).2 := by
  induction ds generalizing nd with
  | nil => exact NoProposal.nil
  | cons d ds ih =>
    rw [CallLog.runDutiesLog_cons']
    exact (dutyStep_noProposal ρ y _ (fun s h => hds s (h ▸ List.mem_cons_self))).append
      (ih (fun s h => hds s (List.mem_cons_of_mem _ h)) _)

private theorem deliver_noProposal (nd : CallLog.EngineNode ep E) (y : W) (o) (t : Time) :
    NoProposal (CallLog.deliverLog ρ nd y o t).2 := by
  unfold CallLog.deliverLog
  dsimp only
  exact (runDuties_noProposal ρ y _ (by simp [protoOf, epbsFamily]) _).append
    (NoProposal.releaseAll ρ y _ _ _)

/-- The propose duty's own log: its `.proposal` call on the duty's input state, then entries
that are not `.proposal` calls. -/
private theorem dutyStep_propose_split {y : W} {nd : CallLog.EngineNode ep E} {s : Nat}
    {e : LogEntry (params nd.st)} (he : e ∈ (CallLog.dutyStepLog ρ y nd (.propose s)).2)
    {ℓ : ACLabel (epbsAC (params nd.st))} (hc : e.cut = .ac ℓ) (hcall : ℓ.call = .proposal) :
    e.acPre = nd.st.node.ac ∧ ℓ.frame = Node.frame nd.st.node := by
  unfold CallLog.dutyStepLog at he
  dsimp only at he
  split at he
  swap
  · cases he
  have he := mem_left_of_noProposal he (NoProposal.releaseAll ρ y _ _ _) hc hcall
  rw [CallLog.actLog_propose_log] at he
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
  obtain rfl := List.mem_singleton.mp hcm
  refine ⟨rfl, ?_⟩
  have hcut : (Node.acProposal nd.st.node nd.st.time).2.1 =
      .ac ⟨.proposal, Node.frame nd.st.node, []⟩ := rfl
  have := hc.symm.trans hcut
  cases this
  rfl

end Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

set_option backward.isDefEq.respectTransparency false in
/-- **The state a logged proposal call reads.** A logged AC `.proposal` call is in a tick of
its node at a positive slot start, and reads the AC state and frame of the proposal read
(`proposalRead`) at the event. -/
theorem proposal_call_read {y : V} {i p : Nat} {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : (eventLog r y i)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))} (hc : e.cut = .ac ℓ)
    (hcall : ℓ.call = .proposal) :
    r.2.events[i]? = some (.tick y (evtTime r i)) ∧ 0 < evtTime r i ∧
      evtTime r i % (4 * r.1.ΔAC) = 0 ∧
      e.acPre = (proposalRead ep r i y (evtTime r i)).node.ac ∧
      ℓ.frame = Node.frame (proposalRead ep r i y (evtTime r i)).node := by
  classical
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
      · exact (deliver_noProposal r.2 _ y o t e hmem ℓ hc hcall).elim
      · cases hmem
    | restart v t =>
      dsimp only at hmem
      split at hmem
      · exact (NoProposal.entries _ _ _ (by simp [Node.restart, Node.acCall]) e hmem ℓ hc
          hcall).elim
      · cases hmem
    | tick v t =>
      dsimp only at hmem
      split at hmem
      swap
      · cases hmem
      rename_i hyv
      subst hyv
      have ht : evtTime r i = t := by simp [evtTime, Model.Run.cutTime, hev]; rfl
      rw [ht]
      unfold CallLog.tickLog at hmem
      dsimp only at hmem
      split at hmem
      swap
      · cases hmem
      replace hmem := mem_left_of_noProposal hmem (NoProposal.releaseAll r.2 y _ _ _) hc hcall
      let P := Model.protoOf (epbsFamily ep) r.1
      let start : CallLog.EngineNode ep r.1 :=
        ⟨P.clock (r.2.stateBefore i y).st t (Model.mempool r.2.inbox y t),
          (r.2.stateBefore i y).seen⟩
      change e ∈ (CallLog.runDutiesLog r.2 y start (P.duties t)).2 at hmem
      by_cases hslot : t > 0 ∧ t % (4 * r.1.ΔAC) = 0
      · obtain ⟨rest, hd, hnr⟩ := duties_propose (ep := ep) r.1 hslot.1 hslot.2
        rw [hd, CallLog.runDutiesLog_cons', CallLog.runDutiesLog_cons'] at hmem
        replace hmem := mem_right_of_noProposal hmem
          (dutyStep_noProposal r.2 y start (d := .tick t) (fun s h => by cases h)) hc hcall
        replace hmem := mem_left_of_noProposal hmem (runDuties_noProposal r.2 y rest hnr _) hc
          hcall
        obtain ⟨h1, h2⟩ := dutyStep_propose_split r.2 hmem hc hcall
        have hL : (CallLog.dutyStepLog r.2 y start (.tick t)).1.1.st =
            proposalRead ep r i y t := by
          rw [CallLog.dutyStepLog_state]; rfl
        rw [hL] at h1 h2
        exact ⟨rfl, hslot.1, hslot.2, h1, h2⟩
      · have hno : ∀ s, Duty.propose s ∉ P.duties t := by
          intro s hs
          change Duty.propose s ∈ [Duty.tick t] ++
            (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [.propose (t / (4 * r.1.ΔAC)).toNat]
              else []) ++
            (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)]
              else []) ++ [.receive t, .release, .attest, .retry] at hs
          simp only [hslot, ↓reduceIte] at hs
          split_ifs at hs <;> simp at hs
        exact absurd hcall (runDuties_noProposal r.2 y _ hno start e hmem ℓ hc)

end Consensus.EpbsGoldilocks

end
