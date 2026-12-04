module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog

public section

/-! # Newly seen AC messages are logged as message calls

Every object that a handler adds to the protocol's `seen` list and that carries an authentic AC
message is processed by an AC `message` call recorded in the same handler's call log
(`SeenLogged`). The relation composes along the call-log folds. -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Every authentic AC message newly in `U.seen` has a `message` call in `log`. -/
def SeenLogged (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  ∀ o ∈ U.seen, o ∉ L.seen → ∀ m, o.msg = .data (.ac m) → authentic o m →
    ∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .message m

theorem seenLogged_iff (L U : Local ep p) (log : List (LogEntry (params L))) :
    SeenLogged L U log ↔ ∀ o ∈ U.seen, o ∉ L.seen → ∀ m, o.msg = .data (.ac m) → authentic o m →
      ∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .message m := Iff.rfl

theorem SeenLogged.of_seen {L U : Local ep p} (h : U.seen = L.seen)
    (log : List (LogEntry (params L))) : SeenLogged L U log := by
  intro o ho hn
  exact absurd (h ▸ ho) hn

theorem SeenLogged.trans {L M U : Local ep p} {l₁ l₂ : List (LogEntry (params L))}
    (h₁ : SeenLogged L M l₁) (h₂ : SeenLogged M U l₂) : SeenLogged L U (l₁ ++ l₂) := by
  intro o ho hn m hm ha
  by_cases hM : o ∈ M.seen
  · obtain ⟨e, he, ℓ, hc, hl⟩ := h₁ o hM hn m hm ha
    exact ⟨e, List.mem_append_left _ he, ℓ, hc, hl⟩
  · obtain ⟨e, he, ℓ, hc, hl⟩ := h₂ o ho hM m hm ha
    exact ⟨e, List.mem_append_right _ he, ℓ, hc, hl⟩

theorem SeenLogged.mono {L U : Local ep p} {l l' : List (LogEntry (params L))}
    (h : SeenLogged L U l) (hl : l ⊆ l') : SeenLogged L U l' := by
  intro o ho hn m hm ha
  obtain ⟨e, he, ℓ, hc, hl'⟩ := h o ho hn m hm ha
  exact ⟨e, hl he, ℓ, hc, hl'⟩

theorem transition_seen (L : Local ep p) (r) : (transition L r).seen = L.seen := rfl

theorem release_seen (L : Local ep p) : (release L).seen = L.seen := by
  unfold release
  dsimp only
  split <;> rfl

theorem noteProposals_seen (L : Local ep p) (os) (ds : List (Item p.n × Nat)) :
    (noteProposals L os ds).seen = L.seen := rfl

theorem publish_seen (L : Local ep p) (o r) : (publish L o r).seen = L.seen := rfl

/-- A message object is not a forwarding wrapper. -/
theorem not_forwarding_of_ac {o : Object p.n} {m : Message p.n} (hm : o.msg = .data (.ac m)) :
    ¬ Wire.Forwarding o := by
  rintro ⟨t, h | ⟨m', h⟩⟩ <;> rw [hm] at h <;> cases h

theorem ite_seen {c : Prop} [Decidable c] {a b : Local ep p} {X : List (Object p.n)}
    (ha : a.seen = X) (hb : b.seen = X) : (if c then a else b).seen = X := by
  split <;> assumption

/-- An object that passes the seen, future-slot and dependency checks joins `seen`. -/
theorem ingest_seen_of_pass (L : Local ep p) {o : Object p.n} (ds : List (Item p.n × Nat))
    (hw : ¬ Wire.Forwarding o) (hs : o ∉ L.seen) (hf : ¬ futureSlot L o)
    (hd : ¬ missingDependency L o) : (ingest L o ds).seen = o :: L.seen := by
  classical
  unfold ingest
  simp only [hw, hs, hf, hd, ite_false]
  repeat' split
  all_goals first | rfl | exact ite_seen rfl rfl

/-- Ingestion adds at most the ingested object to `seen`. -/
theorem ingest_seen (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (ingest L o ds).seen = L.seen ∨ (ingest L o ds).seen = o :: L.seen := by
  classical
  by_cases hw : Wire.Forwarding o
  · left; unfold ingest; simp only [hw, ite_true]
  by_cases hs : o ∈ L.seen
  · left; unfold ingest; simp only [hw, hs, ite_true, ite_false]
  by_cases hf : futureSlot L o
  · left; unfold ingest; simp only [hw, hs, hf, ite_true, ite_false]
  by_cases hd : missingDependency L o
  · left; unfold ingest; simp only [hw, hs, hf, hd, ite_true, ite_false]
  exact Or.inr (ingest_seen_of_pass L ds hw hs hf hd)

theorem ingestLog_seenLogged (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) :
    SeenLogged L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  intro x hx hn m hm ha
  rw [ingestLog_state] at hx
  have hxo : x = o := by
    rcases ingest_seen L o ds with h | h <;> rw [h] at hx
    · exact absurd hx hn
    · exact (List.mem_cons.mp hx).resolve_right hn
  subst hxo
  have hw : ¬ Wire.Forwarding x := not_forwarding_of_ac hm
  have hs : x ∉ L.seen := hn
  have hf : ¬ futureSlot L x := by
    intro h
    unfold ingest at hx
    simp only [hw, hs, h, ite_true, ite_false] at hx
  have hd : ¬ missingDependency L x := by
    intro h
    unfold ingest at hx
    simp only [hw, hs, hf, h, ite_true, ite_false] at hx
  unfold ingestLog
  simp only [hw, hs, hf, hd, ite_false]
  rw [hm]
  simp only [ha, ite_true, entries]
  exact ⟨_, List.mem_singleton_self _, _, rfl, rfl⟩

theorem SeenLogged.refl (L : Local ep p) (log : List (LogEntry (params L))) :
    SeenLogged L L log := SeenLogged.of_seen rfl log

theorem retryLog_seenLogged (k : Nat) (L : Local ep p) :
    SeenLogged L (retryLog k L).1 (retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact SeenLogged.refl L _
  | succ k ih =>
    unfold retryLog
    split
    · exact SeenLogged.refl L _
    · rename_i e _
      let L₁ : Local ep p := {L with pending := L.pending.erase e}
      have h₁ : SeenLogged L L₁ [] := SeenLogged.of_seen rfl _
      have h₂ := ingestLog_seenLogged L₁ e.1 e.2 (.retry e.1)
      have h₃ := ih (release (ingestLog L₁ e.1 e.2 (.retry e.1)).1)
      have h₂' := SeenLogged.trans h₂ (SeenLogged.of_seen (release_seen _) [])
      have := SeenLogged.trans (SeenLogged.trans h₁ h₂') h₃
      simpa only [List.nil_append, List.append_nil] using this

theorem foldLog_seenLogged' {α β : Type} (st : β → Local ep p) (start : β)
    (f : β → α → β × List (LogEntry (params (st start))))
    (hf : ∀ u x, SeenLogged (st u) (st (f u x).1) (f u x).2)
    (xs : List α) : SeenLogged (st start) (st (foldLog f start xs).1) (foldLog f start xs).2 := by
  unfold foldLog
  suffices ∀ acc : β × List (LogEntry (params (st start))),
      SeenLogged (st start) (st acc.1) acc.2 →
      SeenLogged (st start) (st (xs.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).1)
        (xs.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).2 from
    this (start, []) (SeenLogged.refl _ [])
  induction xs with
  | nil => intro acc h; exact h
  | cons x xs ih =>
    intro acc h
    exact ih _ (SeenLogged.trans h (hf acc.1 x))

theorem foldLog_seenLogged {α : Type} (start : Local ep p)
    (f : Local ep p → α → Local ep p × List (LogEntry (params start)))
    (hf : ∀ u x, SeenLogged u (f u x).1 (f u x).2)
    (xs : List α) : SeenLogged start (foldLog f start xs).1 (foldLog f start xs).2 :=
  foldLog_seenLogged' id start f hf xs

theorem SeenLogged.ite {L : Local ep p} {c : Prop} [Decidable c]
    {a b : Local ep p × List (LogEntry (params L))} (ha : SeenLogged L a.1 a.2)
    (hb : SeenLogged L b.1 b.2) :
    SeenLogged L (if c then a else b).1 (if c then a else b).2 := by
  split <;> assumption

theorem processLog_seenLogged (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) :
    SeenLogged L (processLog L o ds origin).1 (processLog L o ds origin).2 := by
  unfold processLog
  refine (SeenLogged.trans (SeenLogged.of_seen (noteProposals_seen L o.parts ds) [])
    (foldLog_seenLogged _ _ ?_ _)).mono (by simp)
  intro u x
  exact (SeenLogged.trans (SeenLogged.trans (ingestLog_seenLogged u x ds origin)
    (SeenLogged.of_seen (release_seen _) [])) (retryLog_seenLogged _ _)).mono (by simp)

theorem recordOwnLog_seenLogged (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty) :
    SeenLogged L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := by
  classical
  unfold recordOwnLog
  dsimp only
  have hA := SeenLogged.trans (SeenLogged.of_seen (noteProposals_seen L [o] ds) [])
    (ingestLog_seenLogged (noteProposals L [o] ds) o ds (.own d o true))
  generalize ingestLog (noteProposals L [o] ds) o ds (.own d o true) = A at hA ⊢
  generalize (if L.atTick = true then 0 else (release A.1).pending.length) = k
  have h₀ := (SeenLogged.trans (SeenLogged.trans hA (SeenLogged.of_seen (release_seen _) []))
    (retryLog_seenLogged k (release A.1))).mono (l' := A.2 ++ (retryLog k (release A.1)).2)
    (by simp)
  generalize retryLog k (release A.1) = R at h₀ ⊢
  split
  · refine SeenLogged.ite ?_ h₀
    refine (SeenLogged.trans (SeenLogged.trans h₀ (SeenLogged.of_seen (publish_seen _ _ _) []))
      (retryLog_seenLogged _ _)).mono ?_
    intro e he
    simp only [List.mem_append, List.append_nil] at he ⊢
    tauto
  · exact h₀

theorem actLog_seenLogged (L : Local ep p) (d : Duty) :
    SeenLogged L (actLog L d).1.1 (actLog L d).2 := by
  classical
  cases d with
  | retry => exact retryLog_seenLogged _ _
  | receive t =>
    have h := foldLog_seenLogged {L with time := t, inbox := []}
      (fun (u : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
        processLog u x.1 x.2 (.duty (.receive t))) (fun u x => processLog_seenLogged _ _ _ _)
      L.inbox
    exact SeenLogged.trans (SeenLogged.of_seen rfl []) h
  | tick t => exact SeenLogged.of_seen rfl _
  | propose s =>
    simp only [actLog]
    split <;> exact SeenLogged.of_seen rfl _
  | offer s =>
    simp only [actLog, act]
    split <;> exact SeenLogged.of_seen rfl _
  | release => exact SeenLogged.of_seen (release_seen L) _
  | attest =>
    simp only [actLog]
    split
    · exact SeenLogged.of_seen rfl _
    · split
      · exact SeenLogged.of_seen rfl _
      · split <;> exact SeenLogged.of_seen rfl _

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAllLog_seenLogged (y : V) (d : Option Duty) (nd : EngineNode ep E) (cs) :
    SeenLogged nd.st (releaseAllLog ρ y d nd cs).1.1.st (releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact SeenLogged.refl _ _
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · exact SeenLogged.trans (recordOwnLog_seenLogged nd.st c _ d) (ih _)
    · exact ih nd

theorem dutyStepLog_seenLogged (y : V) (nd : EngineNode ep E) (d : Duty) :
    SeenLogged nd.st (dutyStepLog ρ y nd d).1.1.st (dutyStepLog ρ y nd d).2 := by
  unfold dutyStepLog
  dsimp only
  split
  · exact SeenLogged.trans (actLog_seenLogged nd.st d) (releaseAllLog_seenLogged ρ y _ _ _)
  · exact SeenLogged.refl _ _

theorem runDutiesLog_seenLogged (y : V) (nd : EngineNode ep E) (ds : List Duty) :
    SeenLogged nd.st (runDutiesLog ρ y nd ds).1.1.st (runDutiesLog ρ y nd ds).2 := by
  unfold runDutiesLog
  exact foldLog_seenLogged'
    (fun r : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object => r.1.st) (nd, [])
    (fun r d => let u := dutyStepLog ρ y r.1 d; ((u.1.1, r.2 ++ u.1.2), u.2))
    (fun u x => dutyStepLog_seenLogged ρ y u.1 x) ds

theorem tickLog_seenLogged (nd : EngineNode ep E) (y : V) (t : Time) :
    SeenLogged nd.st (tickLog ρ nd y t).1.1.st (tickLog ρ nd y t).2 := by
  unfold tickLog
  dsimp only
  split
  · exact SeenLogged.trans (SeenLogged.trans (SeenLogged.of_seen rfl [])
      (runDutiesLog_seenLogged ρ y _ _)) (releaseAllLog_seenLogged ρ y _ _ _)
  · exact SeenLogged.of_seen rfl _

theorem deliverLog_seenLogged (nd : EngineNode ep E) (y : V) (o) (t : Time) :
    SeenLogged nd.st (deliverLog ρ nd y o t).1.1.st (deliverLog ρ nd y o t).2 := by
  unfold deliverLog
  dsimp only
  generalize (Model.protoOf (epbsFamily ep) E).deliverDuties t = ds
  exact SeenLogged.trans (SeenLogged.trans (SeenLogged.of_seen rfl [])
    (runDutiesLog_seenLogged ρ y _ _)) (releaseAllLog_seenLogged ρ y _ _ _)

theorem restartLog_seenLogged (nd : EngineNode ep E) (y : V) (t : Time) :
    SeenLogged nd.st (restartLog ρ nd y t).1.st (restartLog ρ nd y t).2 :=
  SeenLogged.of_seen rfl _

end Engine

end Consensus.EpbsGoldilocks.CallLog

end
