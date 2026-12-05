module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Carried
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty

public section

/-! # A received block item stays seen or queued until a restart

Once a node has ingested a block item object that is not of a future slot, the object is in the
node's `seen` list or queued (`Tracked`). Handlers only grow `seen`, and they remove a queued
entry only by retrying it, which marks it seen: a queued item is never of a later slot than the
clock (`SlotBound`), so the retry does not drop it as a future-slot object. Only a restart
clears the queue (`tracked_persist`). With `not_pending_of_ready`, a tracked child whose parent
is stored at an earlier slot with its payload ready is in `seen`. Stock Goldilocks has no
deferral queue. -/

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- `x` is in `seen` or queued with some digests. -/
def Tracked (x : Object p.n) (L : Local ep p) : Prop :=
  x ∈ L.seen ∨ ∃ ds, (x, ds) ∈ L.pending

theorem tracked_iff (x : Object p.n) (L : Local ep p) :
    Tracked x L ↔ x ∈ L.seen ∨ ∃ ds, (x, ds) ∈ L.pending := Iff.rfl

theorem Tracked.mono {x : Object p.n} {L U : Local ep p} (h : Tracked x L)
    (hs : L.seen ⊆ U.seen) (hq : L.pending ⊆ U.pending) : Tracked x U := by
  rcases h with h | ⟨ds, h⟩
  · exact Or.inl (hs h)
  · exact Or.inr ⟨ds, hq h⟩

/-- Ingesting never drops a queued entry. -/
theorem ingest_pending_sub (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    L.pending ⊆ (ingest L o ds).pending := by
  classical
  by_cases hm : missingDependency L o
  · by_cases hw : Forwarding o
    · unfold ingest; simp only [hw, ite_true]; exact fun _ h => h
    by_cases hs : o ∈ L.seen
    · unfold ingest; simp only [hw, hs, ite_true, ite_false]; exact fun _ h => h
    by_cases hf : futureSlot L o
    · unfold ingest; simp only [hw, hs, hf, ite_true, ite_false]; exact fun _ h => h
    unfold ingest
    simp only [hw, hs, hf, hm, ite_true, ite_false]
    intro q hq
    change q ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)])
    split
    · exact hq
    · exact List.mem_append_left _ hq
  · rw [ingest_pending_of_not_missing L ds hm]

theorem Tracked.ingest {x : Object p.n} {L : Local ep p} (h : Tracked x L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Tracked x (Family.ingest L o ds) :=
  h.mono (ingest_seen_sub L o ds) (ingest_pending_sub L o ds)

theorem Tracked.release {x : Object p.n} {L : Local ep p} (h : Tracked x L) :
    Tracked x (Family.release L) :=
  h.mono (by rw [CallLog.release_seen]) (by rw [release_pending])

/-- **Ingesting an item that is not of a future slot tracks it.** -/
theorem tracked_ingest_self (L : Local ep p) {x : Object p.n} {i : Item p.n}
    (hx : x.msg = .item i) (hf : ¬ futureSlot L x) (ds : List (Item p.n × Nat)) :
    Tracked x (Family.ingest L x ds) := by
  classical
  have hw : ¬ Forwarding x := by
    rintro ⟨t, h | ⟨m, h⟩⟩ <;> rw [hx] at h <;> cases h
  by_cases hs : x ∈ L.seen
  · exact Or.inl (ingest_seen_sub L x ds hs)
  by_cases hm : missingDependency L x
  · right
    refine ⟨ds, ?_⟩
    unfold Family.ingest
    simp only [hw, hs, hf, hm, ite_true, ite_false]
    change (x, ds) ∈ (if (x, ds) ∈ L.pending then L.pending else L.pending ++ [(x, ds)])
    split
    · assumption
    · exact List.mem_append_right _ List.mem_cons_self
  · left
    rw [CallLog.ingest_seen_of_pass L ds hw hs hf hm]
    exact List.mem_cons_self

/-- **Retrying keeps a tracked item tracked**: a retried entry is not of a future slot. -/
theorem Tracked.retry {x : Object p.n} {i : Item p.n} (hx : x.msg = .item i) (k : Nat)
    {L : Local ep p} (h : Tracked x L) (hb : SlotBound L) :
    Tracked x (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    rw [Family.retry]
    split
    · exact h
    · rename_i e he
      have hmem := List.mem_of_find?_eq_some he
      have hnm : ¬ missingDependency L e.1 := by simpa using List.find?_some he
      let L' : Local ep p := {L with pending := L.pending.erase e}
      have hb' : SlotBound L' := hb.of_sub List.erase_subset le_rfl
      refine ih ?_ (hb'.ingest _ _).release
      refine Tracked.release ?_
      by_cases hex : e.1 = x
      · by_cases hs : x ∈ L.seen
        · exact Or.inl (ingest_seen_sub L' e.1 e.2 hs)
        · left
          have hw : ¬ Forwarding e.1 := by
            rintro ⟨t, h | ⟨m, h⟩⟩ <;> rw [hex, hx] at h <;> cases h
          have hf : ¬ futureSlot L' e.1 := by
            rintro (⟨v, hv, -⟩ | ⟨v, hv, -⟩ | ⟨j, hj, hlt⟩)
            · rw [hex, hx] at hv; cases hv
            · rw [hex, hx] at hv; cases hv
            · exact absurd ((slotBound_iff L).mp hb e hmem j hj) (not_le.mpr hlt)
          have hnm' : ¬ missingDependency L' e.1 := by rwa [missingDependency_pending]
          rw [CallLog.ingest_seen_of_pass L' e.2 hw (hex ▸ hs) hf hnm', hex]
          exact List.mem_cons_self
      · refine Tracked.ingest ?_ _ _
        rcases h with h | ⟨ds, hds⟩
        · exact Or.inl h
        · refine Or.inr ⟨ds, ?_⟩
          change (x, ds) ∈ L.pending.erase e
          refine (List.mem_erase_of_ne ?_).mpr hds
          rintro rfl
          exact hex rfl

theorem Tracked.process {x : Object p.n} {i : Item p.n} (hx : x.msg = .item i) {L : Local ep p}
    (h : Tracked x L) (hb : SlotBound L) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Tracked x (Family.process L o ds) := by
  unfold Family.process
  have h' : Tracked x (Family.noteProposals L o.parts ds) ∧
      SlotBound (Family.noteProposals L o.parts ds) := ⟨h, hb.noteProposals _ _⟩
  refine (List.foldlRecOn (motive := fun U => Tracked x U ∧ SlotBound U) _ _ h' ?_).1
  intro U hu y _
  exact ⟨(hu.1.ingest y ds).release.retry hx _ (hu.2.ingest y ds).release,
    (hu.2.ingest y ds).release.retry _⟩

theorem Tracked.recordOwn {x : Object p.n} {i : Item p.n} (hx : x.msg = .item i)
    {L : Local ep p} (h : Tracked x L) (hb : SlotBound L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Tracked x (Family.recordOwn L o ds) := by
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hS : Tracked x S := (Tracked.ingest (L := Family.noteProposals L [o] ds) h o ds).release
  have hSb : SlotBound S :=
    (SlotBound.ingest (L := Family.noteProposals L [o] ds) (hb.noteProposals _ _) o ds).release
  have hu := hS.retry hx (if L.atTick then 0 else S.pending.length) hSb
  have hub := hSb.retry (if L.atTick then 0 else S.pending.length)
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu hub ⊢
    split
    · exact Tracked.retry (L := Family.publish U none _) hx _ hu (hub.of_eq rfl rfl)
    · exact hu
  · exact hu

theorem Tracked.act {x : Object p.n} {i : Item p.n} (hx : x.msg = .item i) {L : Local ep p}
    (h : Tracked x L) (hb : SlotBound L) (d : Duty)
    (hd : ∀ t, d = .receive t → SlotBoundAt L t) : Tracked x (Family.act L d).1 := by
  classical
  cases d with
  | retry => exact Tracked.retry (L := L) hx _ h hb
  | receive t =>
    have h₀ : Tracked x ({L with time := t, inbox := []} : Local ep p) ∧
        SlotBound ({L with time := t, inbox := []} : Local ep p) := ⟨h, (hd t rfl).receive_start⟩
    have : Tracked x (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
        ({L with time := t, inbox := []} : Local ep p)) := by
      refine (List.foldlRecOn (motive := fun U => Tracked x U ∧ SlotBound U) _ _ h₀ ?_).1
      intro U hU e _
      exact ⟨hU.1.process hx hU.2 e.1 e.2, hU.2.process e.1 e.2⟩
    exact this
  | tick t => exact h
  | release => exact h.release
  | propose s => simp only [Family.act]; split <;> exact h
  | offer s => simp only [Family.act]; split <;> exact h
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact h
      · split
        · exact h
        · exact h
    · rw [Family.act_attest_of_not_public L hp]
      exact h

/-- **Processing an object tracks each of its item parts** not of a later slot than the clock. -/
theorem tracked_process_part {L : Local ep p} (hb : SlotBound L) {o x : Object p.n}
    {i : Item p.n} (hxo : x ∈ o.parts) (hx : x.msg = .item i)
    (hslot : i.slot ≤ (params L).slot L.time) (ds : List (Item p.n × Nat)) :
    Tracked x (Family.process L o ds) := by
  unfold Family.process
  let f := fun (u : Local ep p) (y : Object p.n) =>
    let v := Family.release (Family.ingest u y ds)
    Family.retry v.pending.length v
  have keep : ∀ (l : List (Object p.n)) U, SlotBound U → Tracked x U → Tracked x (l.foldl f U) := by
    intro l
    induction l with
    | nil => exact fun U _ h => h
    | cons y l ih =>
      intro U hU h
      exact ih _ ((hU.ingest y ds).release.retry _)
        ((h.ingest y ds).release.retry hx _ (hU.ingest y ds).release)
  have main : ∀ (l : List (Object p.n)) U, SlotBound U → U.time = L.time → x ∈ l →
      Tracked x (l.foldl f U) := by
    intro l
    induction l with
    | nil => exact fun _ _ _ h => absurd h List.not_mem_nil
    | cons y l ih =>
      intro U hU ht hm
      have hU' : SlotBound (f U y) := (hU.ingest y ds).release.retry _
      have ht' : (f U y).time = L.time :=
        ((retry_seen_sub_time _ _).2.trans ((release_time _).trans (ingest_time _ _ _))).trans ht
      by_cases hl : x ∈ l
      · exact ih _ hU' ht' hl
      · obtain rfl : x = y := by
          rcases List.mem_cons.mp hm with h | h
          · exact h
          · exact absurd h hl
        refine keep l _ hU' ?_
        refine (Tracked.release ?_).retry hx _ (hU.ingest x ds).release
        refine tracked_ingest_self U hx ?_ ds
        rintro (⟨v, hv, -⟩ | ⟨v, hv, -⟩ | ⟨j, hj, hlt⟩)
        · rw [hx] at hv; cases hv
        · rw [hx] at hv; cases hv
        · rw [hx] at hj
          cases hj
          rw [ht] at hlt
          exact absurd hslot (not_le.mpr hlt)
  exact main _ _ (hb.noteProposals _ _) rfl (List.mem_reverse.mpr hxo)

/-! ## Engine steps -/

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

/-- The clock, the queue bound and tracking of `x`. -/
def TrackQ (x : Object (Model.pubOf E).n) (t : Time) (L : Local ep (Model.pubOf E)) : Prop :=
  L.time = t ∧ SlotBound L ∧ Tracked x L

theorem trackQ_iff (x : Object (Model.pubOf E).n) (t : Time) (L : Local ep (Model.pubOf E)) :
    TrackQ x t L ↔ L.time = t ∧ SlotBound L ∧ Tracked x L := Iff.rfl

theorem TrackQ.recordOwn {x : Object (Model.pubOf E).n} {i : Item (Model.pubOf E).n}
    (hx : x.msg = .item i) {t : Time} {L : Local ep (Model.pubOf E)} (h : TrackQ x t L) (o ds) :
    TrackQ x t (Family.recordOwn L o ds) :=
  ⟨(recordOwn_time L o ds).trans h.1, h.2.1.recordOwn o ds, h.2.2.recordOwn hx h.2.1 o ds⟩

theorem TrackQ.act {x : Object (Model.pubOf E).n} {i : Item (Model.pubOf E).n}
    (hx : x.msg = .item i) {t : Time} {L : Local ep (Model.pubOf E)} (h : TrackQ x t L)
    (d : Duty) (hd : ∀ u, d = .receive u → u = t) : TrackQ x t (Family.act L d).1 := by
  have hd' : ∀ u, d = .receive u → SlotBoundAt L u := by
    intro u hu
    obtain rfl := hd u hu
    rw [← h.1]
    exact (slotBound_iff_at L).mp h.2.1
  refine ⟨?_, h.2.1.act d hd', h.2.2.act hx h.2.1 d hd'⟩
  rw [act_time]
  cases d with
  | receive u => exact hd u rfl
  | _ => exact h.1

/-- **A tick keeps an item tracked.** -/
theorem tick_tracked (nd : CallLog.EngineNode ep E) (y : V) (t : Time)
    {x : Object (Model.pubOf E).n} {i : Item (Model.pubOf E).n} (hx : x.msg = .item i)
    (hb : SlotBoundAt nd.st t) (h : Tracked x nd.st) : Tracked x (ρ.tick nd y t).1.st := by
  cases hw : E.awake y t
  · rw [ρ.tick_of_asleep nd y t hw]
    exact h
  rw [ρ.tick_of_awake nd y t hw]
  refine (releaseAll_pres ρ (TrackQ x t) _ _ _ ?_
    (fun c _ L hL => hL.recordOwn hx _ _)).2.2
  refine runDuties_pres ρ (TrackQ x t) y _ _ ⟨rfl, hb.clock _, h⟩ fun d hd nd' hq => ?_
  exact dutyStep_pres ρ (TrackQ x t) y nd' d hq
    (hq.act hx d fun u hu => duties_receive t u (hu ▸ hd))
    (fun c _ L hL => hL.recordOwn hx _ _)

/-- **A delivery keeps an item tracked.** -/
theorem deliver_tracked (nd : CallLog.EngineNode ep E) (y : V)
    (o : (Model.protoOf (epbsFamily ep) E).Object) (t : Time)
    (hsel : ρ.ownKey y ∈ ρ.sel .localDuty)
    {x : Object (Model.pubOf E).n} {i : Item (Model.pubOf E).n} (hx : x.msg = .item i)
    (hb : SlotBoundAt nd.st t)
    (h : Tracked x nd.st ∨ (x ∈ o.parts ∧ i.slot ≤ (params nd.st).slot t)) :
    TrackQ x t (ρ.deliver nd y o t).1.st := by
  rw [ρ.deliver_eq nd y o t]
  refine releaseAll_pres ρ (TrackQ x t) _ _ _ ?_ (fun c _ L hL => hL.recordOwn hx _ _)
  rw (config := {transparency := .default}) [Model.Run.runDuties_cons, Model.Run.runDuties_cons]
  generalize hS : (⟨(Model.protoOf (epbsFamily ep) E).process nd.st o
    (Model.digests ρ.hash o), nd.seen ++ [o]⟩ : CallLog.EngineNode ep E) = S
  have hS0 : (Tracked x S.st ∨ (x ∈ o.parts ∧ i.slot ≤ (params S.st).slot t)) ∧
      SlotBoundAt S.st t ∧ S.st.inbox = nd.st.inbox ++ ([(o, Model.digests ρ.hash o)] :
        List (Object (Model.pubOf E).n × List (Item (Model.pubOf E).n × Nat))) := by
    subst hS; exact ⟨h, hb.of_sub (List.Subset.refl _), rfl⟩
  have h₁ : TrackQ x t (ρ.dutyStep y S (.receive t)).1.st := by
    refine dutyStep_of_selected ρ (TrackQ x t) y S _ hsel ?_
      (fun c _ L hL => hL.recordOwn hx _ _)
    refine ⟨act_time _ _, SlotBound.act_receive hS0.2.1, ?_⟩
    let S₀ : Local ep (Model.pubOf E) := {S.st with time := t, inbox := []}
    have hA : SlotBound (nd.st.inbox.foldl (fun u e => Family.process u e.1 e.2) S₀) ∧
        (Tracked x S.st →
          Tracked x (nd.st.inbox.foldl (fun u e => Family.process u e.1 e.2) S₀)) := by
      refine List.foldlRecOn (motive := fun U => SlotBound U ∧ (Tracked x S.st → Tracked x U))
        _ _ ⟨hS0.2.1.receive_start, fun h => h⟩ ?_
      intro U hU e _
      exact ⟨hU.1.process e.1 e.2, fun h => (hU.2 h).process hx hU.1 e.1 e.2⟩
    have ht : (nd.st.inbox.foldl (fun u e => Family.process u e.1 e.2) S₀).time = t :=
      foldl_process_time _ _
    have : Tracked x ((S.st.inbox.foldl (fun u e => Family.process u e.1 e.2) S₀)) := by
      rw [hS0.2.2, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases hS0.1 with h' | ⟨hxo, hsl⟩
      · exact (hA.2 h').process hx hA.1 _ _
      · exact tracked_process_part hA.1 hxo hx (by rw [ht]; exact hsl) _
    exact this
  change TrackQ x t (ρ.dutyStep y (ρ.dutyStep y S (.receive t)).1 .release).1.st
  exact dutyStep_pres ρ (TrackQ x t) y _ _ h₁ (h₁.act hx _ fun u hu => by cases hu)
    (fun c _ L hL => hL.recordOwn hx _ _)

end Engine

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A delivered object's item parts are tracked after the delivery**, unless of a later slot. -/
theorem tracked_of_deliver {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {O : (Model.protoOf (epbsFamily ep) r.1).Object} {t : Time}
    (he : r.2.events[k]? = some (.deliver y O t)) {x : Object (Fintype.card V)}
    {i : Item (Fintype.card V)} (hx : x.msg = .item i) (hxo : x ∈ O.parts)
    (hslot : i.slot ≤ (params (Reads.atCut r y k)).slot t) :
    Tracked x (Reads.atCut r y (k + 1)) := by
  have hb := (pendingOK_atCut hv y k).2 k le_rfl _ he
  unfold Reads.atCut at hb hslot ⊢
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step, Function.update_self]
  exact (deliver_tracked r.2 _ y O t (localDuty_selected hv y) hx hb (Or.inr ⟨hxo, hslot⟩)).2.2

/-- **A tracked item stays tracked until the node restarts.** -/
theorem tracked_persist {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (y : V)
    {x : Object (Fintype.card V)} {i : Item (Fintype.card V)} (hx : x.msg = .item i)
    {c c' : Nat} (hcc : c ≤ c') (hT : Tracked x (Reads.atCut r y c))
    (hnr : ∀ l, c ≤ l → l < c' → ∀ t, r.2.events[l]? ≠ some (.restart y t)) :
    Tracked x (Reads.atCut r y c') := by
  induction c', hcc using Nat.le_induction with
  | base => exact hT
  | succ k hck ih =>
    have ih := ih (fun l h1 h2 => hnr l h1 (by omega))
    have hsel := localDuty_selected hv y
    have hb := (pendingOK_atCut hv y k).2 k le_rfl
    unfold Reads.atCut at ih hb ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]
      exact ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact tick_tracked r.2 _ y t hx (hb _ he) ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact (deliver_tracked r.2 _ y o t hsel hx (hb _ he) (Or.inl ih)).2.2
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          exact absurd he (hnr k hck (Nat.lt_succ_self k) t)
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih

/-- **A tracked child whose parent is stored at an earlier slot, with its payload ready when the
child binds it, is seen.** -/
theorem seen_of_tracked_ready {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (y : V) (k : Nat) {x : Object (Fintype.card V)} {i : Item (Fintype.card V)}
    (hx : x.msg = .item i) (hT : Tracked x (Reads.atCut r y k)) {P : Beacon (Fintype.card V)}
    (hP : (Reads.atCut r y k).node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P)
    (hslot : P.slot < i.slot)
    (hready : i.header.parentPayload = some P.acPayload.bid.digest →
      ReadyPayload P (Reads.atCut r y k).node.ac.holds (Reads.atCut r y k).node.ac.sampled id) :
    x ∈ (Reads.atCut r y k).seen := by
  rcases hT with h | ⟨ds, hds⟩
  · exact h
  · exact absurd hds (not_pending_of_ready hv y k hx hP hslot hready)

end Run

end Consensus.EpbsGoldilocks.Family

end
