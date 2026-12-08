module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding

public section

/-! # Newly seen FG attestations are logged as attestation calls

The FG twin of `SeenLogged`: every object that a handler adds to the protocol's `seen` list and
that is a signed, well-formed FG attestation is processed by an `attestation` call recorded in
the same handler's call log (`SeenLoggedFG`). FG attestations pass ingestion's future-slot and
dependency checks unconditionally. -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Every signed well-formed FG attestation newly in `U.seen` has an `attestation` call in
`log`. -/
def SeenLoggedFG (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  ∀ o ∈ U.seen, o ∉ L.seen → ∀ a, o.msg = .data (.fg a) → o.auth = .signed a.val .fg →
    a.WellFormed → ∃ e ∈ log, e.cut = .fg (.attestation a)

theorem seenLoggedFG_iff (L U : Local ep p) (log : List (LogEntry (params L))) :
    SeenLoggedFG L U log ↔ ∀ o ∈ U.seen, o ∉ L.seen → ∀ a, o.msg = .data (.fg a) →
      o.auth = .signed a.val .fg → a.WellFormed → ∃ e ∈ log, e.cut = .fg (.attestation a) :=
  Iff.rfl

theorem SeenLoggedFG.of_seen {L U : Local ep p} (h : U.seen = L.seen)
    (log : List (LogEntry (params L))) : SeenLoggedFG L U log := by
  intro o ho hn
  exact absurd (h ▸ ho) hn

theorem SeenLoggedFG.trans {L M U : Local ep p} {l₁ l₂ : List (LogEntry (params L))}
    (h₁ : SeenLoggedFG L M l₁) (h₂ : SeenLoggedFG M U l₂) : SeenLoggedFG L U (l₁ ++ l₂) := by
  intro o ho hn a hm ha hw
  by_cases hM : o ∈ M.seen
  · obtain ⟨e, he, hc⟩ := h₁ o hM hn a hm ha hw
    exact ⟨e, List.mem_append_left _ he, hc⟩
  · obtain ⟨e, he, hc⟩ := h₂ o ho hM a hm ha hw
    exact ⟨e, List.mem_append_right _ he, hc⟩

theorem SeenLoggedFG.mono {L U : Local ep p} {l l' : List (LogEntry (params L))}
    (h : SeenLoggedFG L U l) (hl : l ⊆ l') : SeenLoggedFG L U l' := by
  intro o ho hn a hm ha hw
  obtain ⟨e, he, hc⟩ := h o ho hn a hm ha hw
  exact ⟨e, hl he, hc⟩

theorem not_forwarding_of_fg {o : Object p.n} {a : Goldilocks.FG.Att p.n}
    (hm : o.msg = .data (.fg a)) : ¬ Wire.Forwarding o := by
  rintro ⟨t, h | ⟨m', h⟩⟩ <;> rw [hm] at h <;> cases h

theorem not_futureSlot_of_fg {L : Local ep p} {o : Object p.n} {a : Goldilocks.FG.Att p.n}
    (hm : o.msg = .data (.fg a)) : ¬ futureSlot L o := by
  rintro (⟨v, h, -⟩ | ⟨v, h, -⟩ | ⟨i, h, -⟩) <;> rw [hm] at h <;> cases h

theorem not_missingDependency_of_fg {L : Local ep p} {o : Object p.n}
    {a : Goldilocks.FG.Att p.n} (hm : o.msg = .data (.fg a)) : ¬ missingDependency L o := by
  rintro ⟨i, h, -⟩; rw [hm] at h; cases h

theorem ingestLog_seenLoggedFG (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) :
    SeenLoggedFG L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  intro x hx hn a hm ha hwf
  rw [ingestLog_state] at hx
  have hxo : x = o := by
    rcases ingest_seen L o ds with h | h <;> rw [h] at hx
    · exact absurd hx hn
    · exact (List.mem_cons.mp hx).resolve_right hn
  subst hxo
  have hw : ¬ Wire.Forwarding x := not_forwarding_of_fg hm
  have hs : x ∉ L.seen := hn
  unfold ingestLog
  simp only [hw, hs, not_futureSlot_of_fg hm, not_missingDependency_of_fg hm, ite_false]
  rw [hm]
  simp only [ha, hwf, and_self, ite_true, entries, Goldilocks.Node.onAttestation]
  exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem SeenLoggedFG.refl (L : Local ep p) (log : List (LogEntry (params L))) :
    SeenLoggedFG L L log := SeenLoggedFG.of_seen rfl log

theorem retryLog_seenLoggedFG (k : Nat) (L : Local ep p) :
    SeenLoggedFG L (retryLog k L).1 (retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact SeenLoggedFG.refl L _
  | succ k ih =>
    unfold retryLog
    split
    · exact SeenLoggedFG.refl L _
    · rename_i e _
      let L₁ : Local ep p := {L with pending := L.pending.erase e}
      have h₁ : SeenLoggedFG L L₁ [] := SeenLoggedFG.of_seen rfl _
      have h₂ := ingestLog_seenLoggedFG L₁ e.1 e.2 (.retry e.1)
      have h₃ := ih (release (ingestLog L₁ e.1 e.2 (.retry e.1)).1)
      have h₂' := SeenLoggedFG.trans h₂ (SeenLoggedFG.of_seen (release_seen _) [])
      have := SeenLoggedFG.trans (SeenLoggedFG.trans h₁ h₂') h₃
      simpa only [List.nil_append, List.append_nil] using this

theorem foldLog_seenLoggedFG' {α β : Type} (st : β → Local ep p) (start : β)
    (f : β → α → β × List (LogEntry (params (st start))))
    (hf : ∀ u x, SeenLoggedFG (st u) (st (f u x).1) (f u x).2)
    (xs : List α) : SeenLoggedFG (st start) (st (foldLog f start xs).1) (foldLog f start xs).2 := by
  unfold foldLog
  suffices ∀ acc : β × List (LogEntry (params (st start))),
      SeenLoggedFG (st start) (st acc.1) acc.2 →
      SeenLoggedFG (st start) (st (xs.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).1)
        (xs.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).2 from
    this (start, []) (SeenLoggedFG.refl _ [])
  induction xs with
  | nil => intro acc h; exact h
  | cons x xs ih =>
    intro acc h
    exact ih _ (SeenLoggedFG.trans h (hf acc.1 x))

theorem foldLog_seenLoggedFG {α : Type} (start : Local ep p)
    (f : Local ep p → α → Local ep p × List (LogEntry (params start)))
    (hf : ∀ u x, SeenLoggedFG u (f u x).1 (f u x).2)
    (xs : List α) : SeenLoggedFG start (foldLog f start xs).1 (foldLog f start xs).2 :=
  foldLog_seenLoggedFG' id start f hf xs

theorem SeenLoggedFG.ite {L : Local ep p} {c : Prop} [Decidable c]
    {a b : Local ep p × List (LogEntry (params L))} (ha : SeenLoggedFG L a.1 a.2)
    (hb : SeenLoggedFG L b.1 b.2) :
    SeenLoggedFG L (if c then a else b).1 (if c then a else b).2 := by
  split <;> assumption

theorem processLog_seenLoggedFG (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) :
    SeenLoggedFG L (processLog L o ds origin).1 (processLog L o ds origin).2 := by
  unfold processLog
  refine (SeenLoggedFG.trans (SeenLoggedFG.of_seen (noteProposals_seen L o.parts ds) [])
    (foldLog_seenLoggedFG _ _ ?_ _)).mono (by simp)
  intro u x
  exact (SeenLoggedFG.trans (SeenLoggedFG.trans (ingestLog_seenLoggedFG u x ds origin)
    (SeenLoggedFG.of_seen (release_seen _) [])) (retryLog_seenLoggedFG _ _)).mono (by simp)

theorem recordOwnLog_seenLoggedFG (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty) :
    SeenLoggedFG L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := by
  classical
  unfold recordOwnLog
  dsimp only
  have hA := SeenLoggedFG.trans (SeenLoggedFG.of_seen (noteProposals_seen L [o] ds) [])
    (ingestLog_seenLoggedFG (noteProposals L [o] ds) o ds (.own d o true))
  generalize ingestLog (noteProposals L [o] ds) o ds (.own d o true) = A at hA ⊢
  generalize (if L.atTick = true then 0 else (release A.1).pending.length) = k
  have h₀ := (SeenLoggedFG.trans (SeenLoggedFG.trans hA (SeenLoggedFG.of_seen (release_seen _) []))
    (retryLog_seenLoggedFG k (release A.1))).mono (l' := A.2 ++ (retryLog k (release A.1)).2)
    (by simp)
  generalize retryLog k (release A.1) = R at h₀ ⊢
  split
  · refine SeenLoggedFG.ite ?_ h₀
    refine (SeenLoggedFG.trans (SeenLoggedFG.trans h₀
      (SeenLoggedFG.of_seen (Family.publish_seen _ _ _) [])) (retryLog_seenLoggedFG _ _)).mono ?_
    intro e he
    simp only [List.mem_append, List.append_nil] at he ⊢
    tauto
  · exact h₀

theorem actLog_seenLoggedFG (L : Local ep p) (d : Duty) :
    SeenLoggedFG L (actLog L d).1.1 (actLog L d).2 := by
  classical
  cases d with
  | retry => exact retryLog_seenLoggedFG _ _
  | receive t =>
    have h := foldLog_seenLoggedFG {L with time := t, inbox := []}
      (fun (u : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
        processLog u x.1 x.2 (.duty (.receive t))) (fun u x => processLog_seenLoggedFG _ _ _ _)
      L.inbox
    exact SeenLoggedFG.trans (SeenLoggedFG.of_seen rfl []) h
  | tick t => exact SeenLoggedFG.of_seen rfl _
  | propose s =>
    simp only [actLog]
    split <;> exact SeenLoggedFG.of_seen rfl _
  | offer s =>
    simp only [actLog, act]
    split <;> exact SeenLoggedFG.of_seen rfl _
  | release => exact SeenLoggedFG.of_seen (release_seen L) _
  | attest =>
    simp only [actLog]
    split
    · exact SeenLoggedFG.of_seen rfl _
    · split
      · exact SeenLoggedFG.of_seen rfl _
      · split <;> exact SeenLoggedFG.of_seen rfl _

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAllLog_seenLoggedFG (y : V) (d : Option Duty) (nd : EngineNode ep E) (cs) :
    SeenLoggedFG nd.st (releaseAllLog ρ y d nd cs).1.1.st (releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact SeenLoggedFG.refl _ _
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · exact SeenLoggedFG.trans (recordOwnLog_seenLoggedFG nd.st c _ d) (ih _)
    · exact ih nd

theorem dutyStepLog_seenLoggedFG (y : V) (nd : EngineNode ep E) (d : Duty) :
    SeenLoggedFG nd.st (dutyStepLog ρ y nd d).1.1.st (dutyStepLog ρ y nd d).2 := by
  unfold dutyStepLog
  dsimp only
  split
  · exact SeenLoggedFG.trans (actLog_seenLoggedFG nd.st d) (releaseAllLog_seenLoggedFG ρ y _ _ _)
  · exact SeenLoggedFG.refl _ _

theorem runDutiesLog_seenLoggedFG (y : V) (nd : EngineNode ep E) (ds : List Duty) :
    SeenLoggedFG nd.st (runDutiesLog ρ y nd ds).1.1.st (runDutiesLog ρ y nd ds).2 := by
  unfold runDutiesLog
  exact foldLog_seenLoggedFG'
    (fun r : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object => r.1.st) (nd, [])
    (fun r d => let u := dutyStepLog ρ y r.1 d; ((u.1.1, r.2 ++ u.1.2), u.2))
    (fun u x => dutyStepLog_seenLoggedFG ρ y u.1 x) ds

theorem tickLog_seenLoggedFG (nd : EngineNode ep E) (y : V) (t : Time) :
    SeenLoggedFG nd.st (tickLog ρ nd y t).1.1.st (tickLog ρ nd y t).2 := by
  unfold tickLog
  dsimp only
  split
  · exact SeenLoggedFG.trans (SeenLoggedFG.trans (SeenLoggedFG.of_seen rfl [])
      (runDutiesLog_seenLoggedFG ρ y _ _)) (releaseAllLog_seenLoggedFG ρ y _ _ _)
  · exact SeenLoggedFG.of_seen rfl _

theorem deliverLog_seenLoggedFG (nd : EngineNode ep E) (y : V) (o) (t : Time) :
    SeenLoggedFG nd.st (deliverLog ρ nd y o t).1.1.st (deliverLog ρ nd y o t).2 := by
  unfold deliverLog
  dsimp only
  generalize (Model.protoOf (epbsFamily ep) E).deliverDuties t = ds
  exact SeenLoggedFG.trans (SeenLoggedFG.trans (SeenLoggedFG.of_seen rfl [])
    (runDutiesLog_seenLoggedFG ρ y _ _)) (releaseAllLog_seenLoggedFG ρ y _ _ _)

theorem restartLog_seenLoggedFG (nd : EngineNode ep E) (y : V) (t : Time) :
    SeenLoggedFG nd.st (restartLog ρ nd y t).1.st (restartLog ρ nd y t).2 :=
  SeenLoggedFG.of_seen rfl _

end Engine

end Consensus.EpbsGoldilocks.CallLog

end
