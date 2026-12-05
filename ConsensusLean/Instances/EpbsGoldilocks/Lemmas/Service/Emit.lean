module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog

public section

/-! # Logged AC emissions are queued as candidates

Every emission of an AC cut in a handler's call log is queued in the node's outbox by the end of
the handler, and the handler only appends to the outbox (`EmitQueued`). The duties that return
the outbox (`.tick`, `.receive`, `.release`, `.retry`) therefore hand every emission of their
own log to the engine as a candidate (`actLog_emit`). -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- The candidate an emission becomes: its message, carried with some list. -/
def Queued (U : Local ep p) (m : Message p.n) : Prop :=
  ∃ cs, ((.data (.ac m) : Model.Msg (Item p.n) (Body p.n)), cs) ∈ U.outbox

/-- `L`'s outbox is a prefix of `U`'s, and every emission in `log` is queued in `U`. -/
def EmitQueued (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  L.outbox <+: U.outbox ∧
    ∀ e ∈ log, ∀ ℓ, e.cut = .ac ℓ → ∀ em ∈ ℓ.emits, Queued U em.msg

theorem emitQueued_iff (L U : Local ep p) (log : List (LogEntry (params L))) :
    EmitQueued L U log ↔ L.outbox <+: U.outbox ∧
      ∀ e ∈ log, ∀ ℓ, e.cut = .ac ℓ → ∀ em ∈ ℓ.emits, Queued U em.msg := Iff.rfl

theorem queued_iff (U : Local ep p) (m : Message p.n) :
    Queued U m ↔ ∃ cs, ((.data (.ac m) : Model.Msg (Item p.n) (Body p.n)), cs) ∈ U.outbox :=
  Iff.rfl

theorem Queued.mono {L U : Local ep p} {m : Message p.n} (h : Queued L m)
    (hp : L.outbox <+: U.outbox) : Queued U m := by
  obtain ⟨cs, hcs⟩ := h
  exact ⟨cs, hp.subset hcs⟩

theorem EmitQueued.of_outbox {L U : Local ep p} (h : L.outbox <+: U.outbox) :
    EmitQueued L U [] := ⟨h, fun _ he => by cases he⟩

theorem EmitQueued.refl (L : Local ep p) : EmitQueued L L [] :=
  .of_outbox (List.prefix_refl _)

theorem EmitQueued.trans {L M U : Local ep p} {l₁ l₂ : List (LogEntry (params L))}
    (h₁ : EmitQueued L M l₁) (h₂ : EmitQueued M U l₂) : EmitQueued L U (l₁ ++ l₂) := by
  refine ⟨h₁.1.trans h₂.1, fun e he ℓ hc em hem => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact (h₁.2 e he ℓ hc em hem).mono h₂.1
  · exact h₂.2 e he ℓ hc em hem

theorem EmitQueued.mono {L U : Local ep p} {l l' : List (LogEntry (params L))}
    (h : EmitQueued L U l') (hl : l ⊆ l') : EmitQueued L U l :=
  ⟨h.1, fun e he => h.2 e (hl he)⟩

theorem EmitQueued.ite {L : Local ep p} {c : Prop} [Decidable c]
    {X Y : Local ep p × List (LogEntry (params L))} (hX : EmitQueued L X.1 X.2)
    (hY : EmitQueued L Y.1 Y.2) : EmitQueued L (if c then X else Y).1 (if c then X else Y).2 := by
  split <;> assumption

theorem transition_emitQueued (L L' : Local ep p) (hL : L'.outbox = L.outbox) (o : Origin p.n)
    (r : Goldilocks.NodeState (epbsAC (params L')) × List (Goldilocks.Cut (epbsAC (params L')))) :
    EmitQueued L (transition L' r) (entries L' o r) := by
  refine ⟨hL ▸ List.prefix_append _ _, fun e he ℓ hc em hem => ?_⟩
  obtain ⟨c, hcr, rfl⟩ := List.mem_map.mp he
  change c = .ac ℓ at hc
  subst hc
  refine ⟨L'.seen.filter fun o => o.auth ≠ .none, List.mem_append_right _ ?_⟩
  exact List.mem_flatMap.mpr ⟨_, hcr, List.mem_map.mpr ⟨em, hem, rfl⟩⟩

theorem publish_emitQueued (L L' : Local ep p) (hL : L'.outbox = L.outbox) (o : Origin p.n)
    (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L')) × List (Goldilocks.Cut (epbsAC (params L')))) :
    EmitQueued L (publish L' origin r) (entries L' o r) := by
  have h := transition_emitQueued L L' hL o r
  exact ⟨h.1, h.2⟩

theorem ingestLog_emitQueued (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) :
    EmitQueued L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  have hite : ∀ {c : Prop} [Decidable c] {X Y : Local ep p × List (LogEntry (params L))},
      EmitQueued L X.1 X.2 → EmitQueued L Y.1 Y.2 →
      EmitQueued L (if c then X else Y).1 (if c then X else Y).2 := by
    intro c _ X Y hX hY; split; exacts [hX, hY]
  unfold ingestLog
  split
  · exact .refl L
  split
  · exact .refl L
  split
  · exact .refl L
  split
  · exact .of_outbox (List.prefix_refl _)
  dsimp only
  split
  · split
    · exact publish_emitQueued L _ (by rfl) _ (some o) _
    · exact .of_outbox (List.prefix_refl _)
  · split
    · exact transition_emitQueued L _ (by rfl) _ _
    · exact .of_outbox (List.prefix_refl _)
  · exact .of_outbox (List.prefix_refl _)
  · split
    · split
      · refine hite ?_ (publish_emitQueued L _ (by rfl) _ (some o) _)
        unfold EmitQueued Queued
        exact publish_emitQueued L _ (by rfl) _ (some o) _
      · exact .of_outbox (List.prefix_refl _)
    · exact .of_outbox (List.prefix_refl _)

theorem release_outbox_prefix (L : Local ep p) : L.outbox <+: (release L).outbox := by
  unfold Family.release
  dsimp only
  split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem retryLog_emitQueued (k : Nat) (L : Local ep p) :
    EmitQueued L (retryLog k L).1 (retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact .refl L
  | succ k ih =>
    unfold retryLog
    split
    · exact .refl L
    · rename_i e _
      have h₁ := ingestLog_emitQueued {L with pending := L.pending.erase e} e.1 e.2 (.retry e.1)
      have h₂ := EmitQueued.trans (EmitQueued.trans h₁
        (.of_outbox (release_outbox_prefix _))) (ih _)
      exact ⟨h₂.1, fun x hx => h₂.2 x (by simpa using hx)⟩

theorem processLog_emitQueued (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) :
    EmitQueued L (processLog L o ds origin).1 (processLog L o ds origin).2 := by
  unfold processLog foldLog
  suffices ∀ acc : Local ep p × List (LogEntry (params L)), EmitQueued L acc.1 acc.2 →
      EmitQueued L (o.parts.reverse.foldl (fun r x =>
        let u := (fun u x =>
          let a := ingestLog u x ds origin
          let v := release a.1
          let b := retryLog v.pending.length v
          (b.1, a.2 ++ b.2)) r.1 x
        (u.1, r.2 ++ u.2)) acc).1
        (o.parts.reverse.foldl (fun r x =>
        let u := (fun u x =>
          let a := ingestLog u x ds origin
          let v := release a.1
          let b := retryLog v.pending.length v
          (b.1, a.2 ++ b.2)) r.1 x
        (u.1, r.2 ++ u.2)) acc).2 from this _ (.of_outbox (List.prefix_refl _))
  generalize o.parts.reverse = xs
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro acc h
    apply ih
    have h₁ := EmitQueued.trans (EmitQueued.trans (ingestLog_emitQueued acc.1 x ds origin)
      (.of_outbox (release_outbox_prefix _)))
      (retryLog_emitQueued (release (ingestLog acc.1 x ds origin).1).pending.length _)
    have h₂ := EmitQueued.trans h h₁
    exact ⟨h₂.1, fun e he => h₂.2 e (by simpa using he)⟩

theorem recordOwnLog_emitQueued (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty) :
    EmitQueued L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := by
  classical
  unfold recordOwnLog
  dsimp only
  have hA := EmitQueued.trans (EmitQueued.of_outbox (L := L) (U := noteProposals L [o] ds)
    (List.prefix_refl _)) (ingestLog_emitQueued (noteProposals L [o] ds) o ds (.own d o true))
  generalize ingestLog (noteProposals L [o] ds) o ds (.own d o true) = A at hA ⊢
  generalize (if L.atTick = true then 0 else (release A.1).pending.length) = k
  have h₀ := EmitQueued.trans (EmitQueued.trans hA (.of_outbox (release_outbox_prefix _)))
    (retryLog_emitQueued k (release A.1))
  have h₀' : EmitQueued L (retryLog k (release A.1)).1 (A.2 ++ (retryLog k (release A.1)).2) :=
    ⟨h₀.1, fun e he => h₀.2 e (by simpa using he)⟩
  generalize retryLog k (release A.1) = R at h₀' ⊢
  split
  · rename_i e _
    split
    · generalize Goldilocks.Node.onMessage R.1.key R.1.node R.1.time
        (.observation ⟨e.slot, e.root, e.payload⟩) = r
      generalize (if L.atTick = true then 0 else (publish R.1 none r).pending.length) = k₂
      have h₁ : EmitQueued L (publish R.1 none r) (A.2 ++ R.2 ++ entries R.1 (.own d o false) r) :=
        h₀'.trans (publish_emitQueued R.1 R.1 rfl _ none r)
      exact h₁.trans (retryLog_emitQueued k₂ (publish R.1 none r))
    · exact h₀'
  · exact h₀'

theorem foldLog_emitQueued {α : Type} (start : Local ep p)
    (f : Local ep p → α → Local ep p × List (LogEntry (params start)))
    (hf : ∀ u x, EmitQueued u (f u x).1 (f u x).2) (xs : List α) :
    EmitQueued start (foldLog f start xs).1 (foldLog f start xs).2 := by
  unfold foldLog
  suffices ∀ acc : Local ep p × List (LogEntry (params start)),
      EmitQueued start acc.1 acc.2 →
      EmitQueued start (xs.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).1
        (xs.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).2 from
    this (start, []) (.refl start)
  induction xs with
  | nil => intro acc h; exact h
  | cons x xs ih =>
    intro acc h
    exact ih _ (EmitQueued.trans h (hf acc.1 x))

/-- Every AC emission logged by a duty is one of the duty's candidates, or stays queued. -/
theorem actLog_emit (L : Local ep p) (d : Duty) :
    ∀ e ∈ (actLog L d).2, ∀ ℓ, e.cut = .ac ℓ → ∀ em ∈ ℓ.emits,
      (∃ cs, ((.data (.ac em.msg) : Model.Msg (Item p.n) (Body p.n)), cs) ∈ (actLog L d).1.2) ∨
        Queued (actLog L d).1.1 em.msg := by
  classical
  intro e he ℓ hc em hem
  cases d with
  | retry =>
    left
    obtain ⟨cs, h⟩ := (retryLog_emitQueued _ L).2 e he ℓ hc em hem
    exact ⟨cs, List.mem_append_left _ h⟩
  | receive t =>
    left
    have h := foldLog_emitQueued {L with time := t, inbox := []}
      (fun (u : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
        processLog u x.1 x.2 (.duty (.receive t))) (fun u x => processLog_emitQueued _ _ _ _)
      L.inbox
    obtain ⟨cs, h⟩ := h.2 e he ℓ hc em hem
    exact ⟨cs, List.mem_append_left _ h⟩
  | tick t =>
    left
    obtain ⟨cs, h⟩ := (publish_emitQueued L L rfl (.duty (.tick t)) none _).2 e he ℓ hc em hem
    exact ⟨cs, List.mem_append_left _ h⟩
  | propose s =>
    exfalso
    simp only [actLog] at he
    split at he <;>
    · simp only [entries, List.mem_map, List.mem_singleton] at he
      obtain ⟨c, rfl, rfl⟩ := he
      cases hc
      cases hem
  | offer s => cases he
  | release => cases he
  | attest =>
    exfalso
    simp only [actLog] at he
    split at he
    · cases he
    · split at he
      · simp only [entries, List.mem_map, List.mem_singleton] at he
        obtain ⟨c, rfl, rfl⟩ := he
        cases hc
        cases hem
      · split at he <;>
        · rcases List.mem_append.mp he with he | he
          · simp only [entries, List.mem_map, List.mem_singleton] at he
            obtain ⟨c, rfl, rfl⟩ := he
            cases hc
            cases hem
          · obtain rfl := List.mem_singleton.mp he
            cases hc

end Consensus.EpbsGoldilocks.CallLog

end
