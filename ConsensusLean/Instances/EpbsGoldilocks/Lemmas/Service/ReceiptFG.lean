module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLogFG
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # A held FG attestation was processed by an attestation call

The FG twin of `Receipt` and `SeenCall`. Ingestion never drops an FG attestation as of a future
slot or for a missing dependency, so an FG attestation delivered to a node, or released by the
node itself (through `recordOwn`), is in its `seen` list after the event; a signed, well-formed
FG attestation in `seen` was processed by an `attestation` call at an earlier event
(`attCallAt_of_seen`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- Ingesting an FG attestation leaves it in `seen`. The disjunct is kept for the shape of the
AC chain; it never holds (`CallLog.not_futureSlot_of_fg`). -/
theorem mem_ingest_seen_fg (L : Local ep p) {o : Object p.n} (ds : List (Item p.n × Nat))
    {a : Goldilocks.FG.Att p.n} (hm : o.msg = .data (.fg a)) :
    o ∈ (ingest L o ds).seen ∨ futureSlot L o := by
  classical
  by_cases hs : o ∈ L.seen
  · exact Or.inl (ingest_seen_sub L o ds hs)
  left
  rw [CallLog.ingest_seen_of_pass L ds (CallLog.not_forwarding_of_fg hm) hs
    (CallLog.not_futureSlot_of_fg hm) (CallLog.not_missingDependency_of_fg hm)]
  exact List.mem_cons_self

/-- Processing an object leaves each of its FG-attestation parts in `seen`, unless it is of a
future slot at the processing time. -/
theorem mem_process_seen_fg (L : Local ep p) {O o : Object p.n} (ds : List (Item p.n × Nat))
    (ho : o ∈ O.parts) {a : Goldilocks.FG.Att p.n} (hm : o.msg = .data (.fg a)) :
    o ∈ (process L O ds).seen ∨ futureSlot L o := by
  unfold process
  have hmem : o ∈ O.parts.reverse := List.mem_reverse.mpr ho
  generalize O.parts.reverse = xs at hmem
  suffices ∀ U : Local ep p, U.time = L.time →
      (o ∈ U.seen ∨ o ∈ xs ∧ ¬ futureSlot L o) →
      o ∈ (xs.foldl (fun u x => let v := release (ingest u x ds)
        retry v.pending.length v) U).seen ∨ futureSlot L o by
    by_cases hf : futureSlot L o
    · exact Or.inr hf
    · exact this _ rfl (Or.inr ⟨hmem, hf⟩)
  clear hmem
  induction xs with
  | nil =>
    rintro U - (h | ⟨h, -⟩)
    · exact Or.inl h
    · cases h
  | cons x xs ih =>
    intro U hU h
    rw [List.foldl_cons]
    obtain ⟨hr₁, hr₂⟩ := retry_seen_sub_time (release (ingest U x ds)).pending.length
      (release (ingest U x ds))
    have hU' : (retry (release (ingest U x ds)).pending.length (release (ingest U x ds))).time =
        L.time := by rw [hr₂, release_time, ingest_time, hU]
    apply ih _ hU'
    rcases h with h | ⟨h, hf⟩
    · left
      apply hr₁
      rw [CallLog.release_seen]
      exact ingest_seen_sub U x ds h
    rcases List.mem_cons.mp h with rfl | h
    · left
      apply hr₁
      rw [CallLog.release_seen]
      rcases mem_ingest_seen_fg U ds hm with h' | h'
      · exact h'
      · exact absurd ((futureSlot_congr hU o).mp h') hf
    · by_cases hs : o ∈ U.seen
      · left
        apply hr₁
        rw [CallLog.release_seen]
        exact ingest_seen_sub U x ds hs
      · exact Or.inr ⟨h, hf⟩

/-- The receive duty processes the last inbox entry: its FG-attestation parts end up in `seen`
unless they are of a future slot at the duty's time. -/
theorem mem_receive_seen_fg (L : Local ep p) (t : Time)
    {I : List (Object p.n × List (Item p.n × Nat))}
    {O o : Object p.n} {ds : List (Item p.n × Nat)} (hin : L.inbox = I ++ [(O, ds)])
    (ho : o ∈ O.parts) {a : Goldilocks.FG.Att p.n} (hm : o.msg = .data (.fg a)) :
    o ∈ (act L (.receive t)).1.seen ∨ futureSlot {L with time := t} o := by
  rw [act_receive_seen, hin, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases mem_process_seen_fg
    (I.foldl (fun u x => process u x.1 x.2) {L with time := t, inbox := []})
    ds ho hm with h | h
  · exact Or.inl h
  · right
    refine (futureSlot_congr ?_ o).mp h
    rw [foldl_process_time]

/-- Recording an own FG attestation leaves it in `seen`. -/
theorem mem_recordOwn_seen_fg (L : Local ep p) {o : Object p.n} (ds : List (Item p.n × Nat))
    {a : Goldilocks.FG.Att p.n} (hm : o.msg = .data (.fg a)) : o ∈ (recordOwn L o ds).seen := by
  classical
  have h₀ : o ∈ (release (ingest (noteProposals L [o] ds) o ds)).seen := by
    rw [CallLog.release_seen]
    rcases mem_ingest_seen_fg (noteProposals L [o] ds) ds hm with h | h
    · exact h
    · exact absurd h (CallLog.not_futureSlot_of_fg hm)
  unfold recordOwn
  dsimp only
  generalize release (ingest (noteProposals L [o] ds) o ds) = A at h₀ ⊢
  generalize (if L.atTick = true then 0 else A.pending.length) = k
  have h₁ : o ∈ (retry k A).seen := (retry_seen_sub_time k A).1 h₀
  generalize retry k A = R at h₁ ⊢
  split
  · split
    · exact (retry_seen_sub_time _ _).1 h₁
    · exact h₁
  · exact h₁

end Local

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

/-- At a delivery to a node selected for local duties, every FG-attestation part of the delivered
object is in `seen` after the delivery, unless it is of a future slot at the delivery time. -/
theorem mem_deliver_seen_fg (y : V) (hsel : ρ.ownKey y ∈ ρ.sel .localDuty)
    (nd : CallLog.EngineNode ep E) (O : (Model.protoOf (epbsFamily ep) E).Object) (t : Time)
    {o : Object (Fintype.card V)} (ho : o ∈ O.parts) {a : Goldilocks.FG.Att (Fintype.card V)}
    (hm : o.msg = .data (.fg a)) :
    o ∈ (ρ.deliver nd y O t).1.st.seen ∨ futureSlot {nd.st with time := t} o := by
  let P := Model.protoOf (epbsFamily ep) E
  let nd₁ : CallLog.EngineNode ep E := ⟨P.process nd.st O (Model.digests ρ.hash O),
    nd.seen ++ ([O] : List P.Object)⟩
  rcases mem_receive_seen_fg nd₁.st t (I := nd.st.inbox) (O := O) (ds := Model.digests ρ.hash O)
    rfl ho hm with h | h
  · left
    have h₁ := act_seen_sub_dutyStep ρ y nd₁ (.receive t) hsel h
    have h₂ := runDuties_seen_sub ρ y (ρ.dutyStep y nd₁ (.receive t)).1 [.release] h₁
    have h₃ := releaseAll_seen_sub ρ (ρ.ownKey y) _
      (Model.gossipCandidates P (ρ.runDuties y nd₁ (P.deliverDuties t)).1.st t) h₂
    exact h₃
  · exact Or.inr h

/-- Every FG attestation that `releaseAll` releases is in `seen` after it. -/
theorem releaseAll_released_seen_fg (k) : ∀ (cs) (nd : CallLog.EngineNode ep E),
    ∀ c ∈ (Model.releaseAll _ ρ.hash k nd cs).2, ∀ a, c.msg = .data (.fg a) →
      c ∈ (Model.releaseAll _ ρ.hash k nd cs).1.st.seen := by
  intro cs
  induction cs with
  | nil => intro _ c hc; cases hc
  | cons c' cs ih =>
    intro nd c hc a hm
    unfold Model.releaseAll at hc ⊢
    dsimp only at hc ⊢
    split at hc
    · rename_i hb
      simp only [hb, ite_true] at ⊢
      rcases List.mem_cons.mp hc with rfl | hc
      · exact releaseAll_seen_sub ρ _ _ _ (mem_recordOwn_seen_fg nd.st _ hm)
      · exact ih _ c hc a hm
    · rename_i hb
      simp only [hb, ite_false, Bool.false_eq_true] at ⊢
      exact ih nd c hc a hm

theorem dutyStep_released_seen_fg (y : V) (nd : CallLog.EngineNode ep E) (d : Duty) :
    ∀ c ∈ (ρ.dutyStep y nd d).2, ∀ a, c.msg = .data (.fg a) →
      c ∈ (ρ.dutyStep y nd d).1.st.seen := by
  unfold Model.Run.dutyStep
  dsimp only
  split
  · exact releaseAll_released_seen_fg ρ _ _ _
  · intro c hc; cases hc

theorem runDuties_released_seen_fg (y : V) (nd : CallLog.EngineNode ep E) (ds : List Duty) :
    ∀ c ∈ (ρ.runDuties y nd ds).2, ∀ a, c.msg = .data (.fg a) →
      c ∈ (ρ.runDuties y nd ds).1.st.seen := by
  unfold Model.Run.runDuties
  suffices ∀ acc : CallLog.EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object,
      (∀ c ∈ acc.2, ∀ a, c.msg = .data (.fg a) → c ∈ acc.1.st.seen) →
      ∀ c ∈ (ds.foldl (fun r d => let s := ρ.dutyStep y r.1 d; (s.1, r.2 ++ s.2)) acc).2,
        ∀ a, c.msg = .data (.fg a) →
        c ∈ (ds.foldl (fun r d => let s := ρ.dutyStep y r.1 d; (s.1, r.2 ++ s.2)) acc).1.st.seen
    from this (nd, []) (fun c hc => by cases hc)
  induction ds with
  | nil => exact fun _ h => h
  | cons d ds ih =>
    intro acc h
    apply ih
    intro c hc a hm
    rcases List.mem_append.mp hc with hc | hc
    · exact dutyStep_seen_sub ρ y acc.1 d (h c hc a hm)
    · exact dutyStep_released_seen_fg ρ y acc.1 d c hc a hm

/-- Every FG attestation a tick releases is in the node's `seen` after the tick. -/
theorem tick_released_seen_fg (nd : CallLog.EngineNode ep E) (y : V) (t : Time) :
    ∀ c ∈ (ρ.tick nd y t).2, ∀ a, c.msg = .data (.fg a) → c ∈ (ρ.tick nd y t).1.st.seen := by
  unfold Model.Run.tick
  dsimp only
  split
  · intro c hc a hm
    rcases List.mem_append.mp hc with hc | hc
    · exact releaseAll_seen_sub ρ _ _ _ (runDuties_released_seen_fg ρ y _ _ c hc a hm)
    · exact releaseAll_released_seen_fg ρ _ _ _ c hc a hm
  · intro c hc; cases hc

/-- Every FG attestation a delivery releases is in the node's `seen` after the delivery. -/
theorem deliver_released_seen_fg (nd : CallLog.EngineNode ep E) (y : V) (O) (t : Time) :
    ∀ c ∈ (ρ.deliver nd y O t).2, ∀ a, c.msg = .data (.fg a) →
      c ∈ (ρ.deliver nd y O t).1.st.seen := by
  unfold Model.Run.deliver
  dsimp only
  intro c hc a hm
  rcases List.mem_append.mp hc with hc | hc
  · exact releaseAll_seen_sub ρ _ _ _ (runDuties_released_seen_fg ρ y _ _ c hc a hm)
  · exact releaseAll_released_seen_fg ρ _ _ _ c hc a hm

end Engine

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- At a delivery, each FG-attestation part of the delivered object is in `seen` at the next cut,
unless it is of a future slot at the delivery time. -/
theorem mem_seen_of_deliver_fg {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {k : Nat} {y : V} {O : (Model.protoOf (epbsFamily ep) r.1).Object} {t : Time}
    (he : r.2.events[k]? = some (.deliver y O t)) {o : Object (Fintype.card V)}
    (ho : o ∈ O.parts) {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a)) :
    o ∈ (Reads.atCut r y (k+1)).seen ∨ futureSlot {Reads.atCut r y k with time := t} o := by
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step, Function.update_self]
  exact mem_deliver_seen_fg r.2 y (localDuty_selected hv y) _ O t ho hm

/-- An FG attestation released by a node is in its `seen` after the event. -/
theorem mem_seen_of_release_fg (r : (epbsSystem ep V).Run) {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hO : O ∈ r.2.releasesAt k) {a : Goldilocks.FG.Att (Fintype.card V)}
    (hm : O.msg = .data (.fg a)) : O ∈ (Reads.atCut r y (k+1)).seen := by
  unfold Reads.atCut
  rcases hs with he | ⟨o, he⟩ <;> simp only [Model.Run.releasesAt, he] at hO <;>
    rw [r.2.stateBefore_succ he] <;> simp only [Model.Run.step, Function.update_self]
  · exact tick_released_seen_fg r.2 _ y t O hO a hm
  · exact deliver_released_seen_fg r.2 _ y o t O hO a hm

open CallLog in
theorem eventLog_seenLoggedFG (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    CallLog.SeenLoggedFG (Reads.atCut r y k) (Reads.atCut r y (k+1)) (eventLog r y k) := by
  unfold Reads.atCut eventLog
  cases he : r.2.events[k]? with
  | none =>
    have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
      simp [Model.Run.stateBefore, List.take_add_one, he]
    rw [hw]
    exact SeenLoggedFG.refl _ _
  | some e =>
    rw [r.2.stateBefore_succ he]
    cases e with
    | tick v t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        rw [← tickLog_state]
        exact tickLog_seenLoggedFG r.2 _ y t
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact SeenLoggedFG.refl _ _
    | deliver v o t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        rw [← deliverLog_state]
        exact deliverLog_seenLoggedFG r.2 _ y o t
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact SeenLoggedFG.refl _ _
    | restart v t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        exact restartLog_seenLoggedFG r.2 _ y t
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact SeenLoggedFG.refl _ _

/-- A signed, well-formed FG attestation in `seen` at cut `k` was processed by an attestation
call before `k`. -/
theorem attCallAt_of_seen (r : (epbsSystem ep V).Run) (y : V) {k : Nat}
    {o : Object (Fintype.card V)} (ho : o ∈ (Reads.atCut r y k).seen)
    {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a))
    (ha : o.auth = .signed a.val .fg) (hw : a.WellFormed) : ∃ k' < k, AttCallAt r y k' a := by
  induction k with
  | zero => exact absurd ho List.not_mem_nil
  | succ k ih =>
    by_cases hk : o ∈ (Reads.atCut r y k).seen
    · obtain ⟨k', hk', h⟩ := ih hk
      exact ⟨k', Nat.lt_succ_of_lt hk', h⟩
    · obtain ⟨e, he, hc⟩ :=
        (CallLog.seenLoggedFG_iff _ _ _).mp (eventLog_seenLoggedFG r y k) o ho hk a hm ha hw
      exact ⟨k, Nat.lt_succ_self k, lt_length_of_mem_eventLog he, e, he, hc⟩

end Run

end Consensus.EpbsGoldilocks

end
