module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # A delivered AC message is processed unless it is of a future slot

The protocol's `seen` list only grows within a node's handlers, and the handlers keep the local
clock. So at a delivery of an object carrying an AC message, the message ends up in `seen` by
the end of the event, unless `futureSlot` drops it at the delivery time
(`seen_or_future_of_deliver`); then it was processed by a message call at that event or
earlier (`msgCallAt_or_future_of_deliver`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

section Local

variable {ep : EpbsParams} {p : Model.Public}

theorem ingest_seen_sub (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    L.seen ⊆ (ingest L o ds).seen := by
  intro x hx
  rcases CallLog.ingest_seen L o ds with h | h <;> rw [h] <;> simp [hx]

private theorem ite_time {c : Prop} [Decidable c] {a b : Local ep p} {X : Time}
    (ha : a.time = X) (hb : b.time = X) : (if c then a else b).time = X := by
  split <;> assumption

theorem ingest_time (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (ingest L o ds).time = L.time := by
  classical
  unfold ingest
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  repeat' split
  all_goals first | rfl | exact ite_time rfl rfl

theorem release_time (L : Local ep p) : (release L).time = L.time := by
  unfold release
  dsimp only
  split <;> rfl

theorem retry_seen_sub_time (k : Nat) (L : Local ep p) :
    L.seen ⊆ (retry k L).seen ∧ (retry k L).time = L.time := by
  classical
  induction k generalizing L with
  | zero => exact ⟨List.Subset.refl _, rfl⟩
  | succ k ih =>
    rw [retry]
    split
    · exact ⟨List.Subset.refl _, rfl⟩
    · rename_i e _
      obtain ⟨h₁, h₂⟩ := ih (release (ingest {L with pending := L.pending.erase e} e.1 e.2))
      refine ⟨fun x hx => h₁ ?_, ?_⟩
      · rw [CallLog.release_seen]
        exact ingest_seen_sub {L with pending := L.pending.erase e} e.1 e.2 hx
      · rw [h₂, release_time, ingest_time]

theorem process_seen_sub_time (L : Local ep p) (O : Object p.n) (ds : List (Item p.n × Nat)) :
    L.seen ⊆ (process L O ds).seen ∧ (process L O ds).time = L.time := by
  unfold process
  refine List.foldlRecOn (motive := fun (U : Local ep p) => L.seen ⊆ U.seen ∧ U.time = L.time) _ _
    ⟨List.Subset.refl _, rfl⟩ ?_
  intro U hU x _
  obtain ⟨h₁, h₂⟩ := retry_seen_sub_time (release (ingest U x ds)).pending.length
    (release (ingest U x ds))
  refine ⟨fun y hy => h₁ ?_, ?_⟩
  · rw [CallLog.release_seen]
    exact ingest_seen_sub U x ds (hU.1 hy)
  · rw [h₂, release_time, ingest_time, hU.2]

theorem futureSlot_congr {L U : Local ep p} (h : U.time = L.time) (o : Object p.n) :
    futureSlot U o ↔ futureSlot L o := by
  unfold futureSlot
  rw [h]

/-- Ingesting an AC message leaves it in `seen`, unless it is of a future slot. -/
theorem mem_ingest_seen (L : Local ep p) {o : Object p.n} (ds : List (Item p.n × Nat))
    {m : Message p.n} (hm : o.msg = .data (.ac m)) :
    o ∈ (ingest L o ds).seen ∨ futureSlot L o := by
  classical
  by_cases hs : o ∈ L.seen
  · exact Or.inl (ingest_seen_sub L o ds hs)
  by_cases hf : futureSlot L o
  · exact Or.inr hf
  left
  have hd : ¬ missingDependency L o := by
    rintro ⟨i, hi, -⟩
    rw [hm] at hi
    cases hi
  rw [CallLog.ingest_seen_of_pass L ds (CallLog.not_forwarding_of_ac hm) hs hf hd]
  exact List.mem_cons_self

/-- Processing an object leaves each of its AC-message parts in `seen`, unless it is of a
future slot at the processing time. -/
theorem mem_process_seen (L : Local ep p) {O o : Object p.n} (ds : List (Item p.n × Nat))
    (ho : o ∈ O.parts) {m : Message p.n} (hm : o.msg = .data (.ac m)) :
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
      rcases mem_ingest_seen U ds hm with h' | h'
      · exact h'
      · exact absurd ((futureSlot_congr hU o).mp h') hf
    · by_cases hs : o ∈ U.seen
      · left
        apply hr₁
        rw [CallLog.release_seen]
        exact ingest_seen_sub U x ds hs
      · exact Or.inr ⟨h, hf⟩

theorem recordOwn_seen_sub (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    L.seen ⊆ (recordOwn L o ds).seen := by
  classical
  have h₀ : L.seen ⊆ (release (ingest (noteProposals L [o] ds) o ds)).seen := by
    rw [CallLog.release_seen]
    have := ingest_seen_sub (noteProposals L [o] ds) o ds
    rwa [CallLog.noteProposals_seen] at this
  unfold recordOwn
  dsimp only
  generalize release (ingest (noteProposals L [o] ds) o ds) = A at h₀ ⊢
  generalize (if L.atTick = true then 0 else A.pending.length) = k
  have h₁ : L.seen ⊆ (retry k A).seen := fun x hx => (retry_seen_sub_time k A).1 (h₀ hx)
  generalize retry k A = R at h₁ ⊢
  split
  · split
    · exact fun x hx => (retry_seen_sub_time _ _).1 (h₁ hx)
    · exact h₁
  · exact h₁

theorem foldl_process_seen_sub (U : Local ep p) (xs : List (Object p.n × List (Item p.n × Nat))) :
    U.seen ⊆ (xs.foldl (fun u x => process u x.1 x.2) U).seen := by
  induction xs generalizing U with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun y hy => ih _ ((process_seen_sub_time U x.1 x.2).1 hy)

theorem act_seen_sub (L : Local ep p) (d : Duty) : L.seen ⊆ (act L d).1.seen := by
  classical
  cases d with
  | retry => exact (retry_seen_sub_time _ _).1
  | receive t => exact foldl_process_seen_sub {L with time := t, inbox := []} L.inbox
  | tick t => exact fun _ h => h
  | propose s =>
    simp only [act]
    split <;> exact fun _ h => h
  | offer s =>
    simp only [act]
    split <;> exact fun _ h => h
  | release =>
    change L.seen ⊆ (release L).seen
    rw [CallLog.release_seen]
  | attest =>
    simp only [act]
    split
    · exact fun _ h => h
    · split
      · exact fun _ h => h
      · split <;> exact fun _ h => h

theorem foldl_process_time (U : Local ep p) (xs : List (Object p.n × List (Item p.n × Nat))) :
    (xs.foldl (fun u x => process u x.1 x.2) U).time = U.time := by
  induction xs generalizing U with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, (process_seen_sub_time U x.1 x.2).2]

theorem act_receive_seen (L : Local ep p) (t : Time) : (act L (.receive t)).1.seen =
    (L.inbox.foldl (fun u x => process u x.1 x.2) {L with time := t, inbox := []}).seen := rfl

/-- The receive duty processes the last inbox entry: its AC-message parts end up in `seen`
unless they are of a future slot at the duty's time. -/
theorem mem_receive_seen (L : Local ep p) (t : Time) {I : List (Object p.n × List (Item p.n × Nat))}
    {O o : Object p.n} {ds : List (Item p.n × Nat)} (hin : L.inbox = I ++ [(O, ds)])
    (ho : o ∈ O.parts) {m : Message p.n} (hm : o.msg = .data (.ac m)) :
    o ∈ (act L (.receive t)).1.seen ∨ futureSlot {L with time := t} o := by
  rw [act_receive_seen, hin, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases mem_process_seen (I.foldl (fun u x => process u x.1 x.2) {L with time := t, inbox := []})
    ds ho hm with h | h
  · exact Or.inl h
  · right
    refine (futureSlot_congr ?_ o).mp h
    rw [foldl_process_time]

end Local

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAll_seen_sub (k) (nd : CallLog.EngineNode ep E) (cs) :
    nd.st.seen ⊆ (Model.releaseAll _ ρ.hash k nd cs).1.st.seen := by
  induction cs generalizing nd with
  | nil => exact fun _ h => h
  | cons c cs ih =>
    unfold Model.releaseAll
    dsimp only
    split
    · exact fun x hx => ih _ (recordOwn_seen_sub nd.st c _ hx)
    · exact ih nd

theorem dutyStep_seen_sub (y : V) (nd : CallLog.EngineNode ep E) (d : Duty) :
    nd.st.seen ⊆ (ρ.dutyStep y nd d).1.st.seen := by
  unfold Model.Run.dutyStep
  dsimp only
  split
  · exact fun x hx => releaseAll_seen_sub ρ _ _ _ (act_seen_sub nd.st d hx)
  · exact fun _ h => h

theorem act_seen_sub_dutyStep (y : V) (nd : CallLog.EngineNode ep E) (d : Duty)
    (hsel : ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d)) :
    (act nd.st d).1.seen ⊆ (ρ.dutyStep y nd d).1.st.seen := by
  unfold Model.Run.dutyStep
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
  exact releaseAll_seen_sub ρ (ρ.ownKey y) ⟨(act nd.st d).1, nd.seen⟩ _

theorem runDuties_seen_sub (y : V) (nd : CallLog.EngineNode ep E) (ds : List Duty) :
    nd.st.seen ⊆ (ρ.runDuties y nd ds).1.st.seen := by
  unfold Model.Run.runDuties
  suffices ∀ acc : CallLog.EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object,
      nd.st.seen ⊆ acc.1.st.seen → nd.st.seen ⊆ (ds.foldl (fun r d =>
        let s := ρ.dutyStep y r.1 d; (s.1, r.2 ++ s.2)) acc).1.st.seen from
    this (nd, []) (fun _ h => h)
  induction ds with
  | nil => exact fun _ h => h
  | cons d ds ih => exact fun acc h => ih _ (fun x hx => dutyStep_seen_sub ρ y acc.1 d (h hx))

/-- At a delivery to a node selected for local duties, every AC-message part of the delivered
object is in `seen` after the delivery, unless it is of a future slot at the delivery time. -/
theorem mem_deliver_seen (y : V) (hsel : ρ.ownKey y ∈ ρ.sel .localDuty)
    (nd : CallLog.EngineNode ep E) (O : (Model.protoOf (epbsFamily ep) E).Object) (t : Time)
    {o : Object (Fintype.card V)} (ho : o ∈ O.parts) {m : Message (Fintype.card V)}
    (hm : o.msg = .data (.ac m)) :
    o ∈ (ρ.deliver nd y O t).1.st.seen ∨ futureSlot {nd.st with time := t} o := by
  let P := Model.protoOf (epbsFamily ep) E
  let nd₁ : CallLog.EngineNode ep E := ⟨P.process nd.st O (Model.digests ρ.hash O),
    nd.seen ++ ([O] : List P.Object)⟩
  rcases mem_receive_seen nd₁.st t (I := nd.st.inbox) (O := O) (ds := Model.digests ρ.hash O)
    rfl ho hm with h | h
  · left
    have h₁ := act_seen_sub_dutyStep ρ y nd₁ (.receive t) hsel h
    have h₂ := runDuties_seen_sub ρ y (ρ.dutyStep y nd₁ (.receive t)).1 [.release] h₁
    have h₃ := releaseAll_seen_sub ρ (ρ.ownKey y) _
      (Model.gossipCandidates P (ρ.runDuties y nd₁ (P.deliverDuties t)).1.st t) h₂
    exact h₃
  · exact Or.inr h

end Engine

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem localDuty_selected {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (y : V) :
    r.2.ownKey y ∈ r.2.sel .localDuty := by
  have h : r.2.sel .localDuty = Finset.univ := hv.selValid .localDuty
  rw [h]
  exact Finset.mem_univ _

/-- At a delivery, each AC-message part of the delivered object is in `seen` at the next cut,
unless it is of a future slot at the delivery time. -/
theorem mem_seen_of_deliver {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {k : Nat} {y : V} {O : (Model.protoOf (epbsFamily ep) r.1).Object} {t : Time}
    (he : r.2.events[k]? = some (.deliver y O t)) {o : Object (Fintype.card V)}
    (ho : o ∈ O.parts) {m : Message (Fintype.card V)} (hm : o.msg = .data (.ac m)) :
    o ∈ (Reads.atCut r y (k+1)).seen ∨ futureSlot {Reads.atCut r y k with time := t} o := by
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step, Function.update_self]
  exact mem_deliver_seen r.2 y (localDuty_selected hv y) _ O t ho hm

/-- An authentic AC message carried by a delivered object is processed by a message call at
the delivery or earlier, unless it is of a future slot at the delivery time. -/
theorem msgCallAt_of_deliver {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {k : Nat} {y : V} {O : (Model.protoOf (epbsFamily ep) r.1).Object} {t : Time}
    (he : r.2.events[k]? = some (.deliver y O t)) {o : Object (Fintype.card V)}
    (ho : o ∈ O.parts) {m : Message (Fintype.card V)} (hm : o.msg = .data (.ac m))
    (ha : authentic o m) :
    (∃ k' ≤ k, MsgCallAt r y k' m) ∨ futureSlot {Reads.atCut r y k with time := t} o := by
  rcases mem_seen_of_deliver hv he ho hm with h | h
  · obtain ⟨k', hk', hc⟩ := msgCallAt_of_seen r y h hm ha
    exact Or.inl ⟨k', Nat.lt_succ_iff.mp hk', hc⟩
  · exact Or.inr h

end Run

end Consensus.EpbsGoldilocks

end
