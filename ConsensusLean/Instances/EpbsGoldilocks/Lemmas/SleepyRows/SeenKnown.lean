module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Canonical.Events
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.Objects

/-! # The local log only holds objects the engine has seen

Every object in a node's `seen` log, deferred queue or inbox is in the closure of the
objects the engine released or delivered to it. So a candidate carrying part of `seen`
is always releasable. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

namespace Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The objects of the local log, of the deferred queue and of the inbox satisfy `S`. -/
def KnownFrom (S : Wire.Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ x ∈ L.seen, S x) ∧ (∀ e ∈ L.pending, S e.1) ∧ ∀ e ∈ L.inbox, S e.1

variable {S : Wire.Object p.n → Prop}

private theorem publish_seen (L : Local ep p) (o : Option (Wire.Object p.n)) r :
    (publish L o r).seen = L.seen := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_seen_sub (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (ingest L o ds).seen ⊆ o :: L.seen := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact fun _ hx => List.mem_cons_of_mem _ hx
  split
  · exact fun _ hx => List.mem_cons_of_mem _ hx
  split
  · exact fun _ hx => List.mem_cons_of_mem _ hx
  split
  · exact fun _ hx => List.mem_cons_of_mem _ hx
  split
  · split <;> exact List.Subset.refl _
  · split <;> exact List.Subset.refl _
  · exact List.Subset.refl _
  · split
    · split
      · simp only [apply_ite (f := Local.seen), publish_seen, ite_self]
        exact List.Subset.refl _
      · exact List.Subset.refl _
    · exact List.Subset.refl _

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_pending_known {L : Local ep p} (hU : ∀ e ∈ L.pending, S e.1)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) (ho : S o) :
    ∀ e ∈ (ingest L o ds).pending, S e.1 := by
  classical
  unfold Family.ingest
  dsimp only
  split; · exact hU
  split; · exact hU
  split; · exact hU
  split
  · intro e he
    split at he
    · exact hU e he
    · rcases List.mem_append.mp he with he | he
      · exact hU e he
      · obtain rfl := List.mem_singleton.mp he
        exact ho
  split
  · split <;> exact hU
  · split <;> exact hU
  · exact hU
  · split
    · split
      · suffices ∀ (T : Local ep p) (b : Prop) (db : Decidable b)
            (rl : List (Wire.Object p.n))
            (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)),
            (@ite _ b db {T with relay := rl, certificates := cs, reservations := rs} T).pending =
              T.pending by
          rw [this]
          exact hU
        intro T b db rl cs rs
        cases db with
        | isTrue hb => rw [ite_eq_left hb]
        | isFalse hb => rw [ite_eq_right hb]
      · exact hU
    · exact hU

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_inbox_known {L : Local ep p} (hU : ∀ e ∈ L.inbox, S e.1)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    ∀ e ∈ (ingest L o ds).inbox, S e.1 := by
  classical
  unfold Family.ingest
  dsimp only
  split; · exact hU
  split; · exact hU
  split; · exact hU
  split; · split <;> exact hU
  split
  · split <;> exact hU
  · split <;> exact hU
  · exact hU
  · split
    · split
      · suffices ∀ (T : Local ep p) (b : Prop) (db : Decidable b)
            (rl : List (Wire.Object p.n))
            (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)),
            (@ite _ b db {T with relay := rl, certificates := cs, reservations := rs} T).inbox =
              T.inbox by
          rw [this]
          exact hU
        intro T b db rl cs rs
        cases db with
        | isTrue hb => rw [ite_eq_left hb]
        | isFalse hb => rw [ite_eq_right hb]
      · exact hU
    · exact hU

private theorem known_ingest {L : Local ep p} (h : KnownFrom S L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (ho : S o) : KnownFrom S (ingest L o ds) := by
  refine ⟨fun x hx => ?_, ingest_pending_known h.2.1 o ds ho, ingest_inbox_known h.2.2 o ds⟩
  rcases List.mem_cons.mp (ingest_seen_sub L o ds hx) with rfl | hx
  · exact ho
  · exact h.1 x hx

private theorem known_release {L : Local ep p} (h : KnownFrom S L) : KnownFrom S (release L) := by
  classical
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem known_retry {L : Local ep p} (h : KnownFrom S L) (k : Nat) :
    KnownFrom S (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have hS := h.2.1 e (List.mem_of_find?_eq_some he)
      apply ih
      apply known_release
      exact known_ingest (L := {L with pending := L.pending.erase e})
        ⟨h.1, fun x hx => h.2.1 x (List.mem_of_mem_erase hx), h.2.2⟩ e.1 e.2 hS

private theorem known_publish {L : Local ep p} (h : KnownFrom S L) o r :
    KnownFrom S (publish L o r) := h

private theorem known_process {L : Local ep p} (h : KnownFrom S L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (ho : ∀ x ∈ o.parts, S x) :
    KnownFrom S (process L o ds) :=
  List.foldlRecOn (motive := KnownFrom S) _ _
    (show KnownFrom S (noteProposals L o.parts ds) from h) fun _ hU x hx =>
    known_retry (known_release (known_ingest hU x ds (ho x (List.mem_reverse.mp hx)))) _

theorem known_recordOwn {L : Local ep p} (h : KnownFrom S L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (ho : S o) : KnownFrom S (recordOwn L o ds) := by
  classical
  let R := noteProposals L [o] ds
  have hR : KnownFrom S R := h
  let W := release (ingest R o ds)
  have hU (k : Nat) : KnownFrom S (retry k W) :=
    known_retry (known_release (known_ingest hR o ds ho)) _
  unfold Family.recordOwn
  dsimp only
  generalize hgU : retry (if L.atTick then 0 else W.pending.length) W = U
  repeat' split
  all_goals (subst hgU; first | exact hU _ |
    exact known_retry (known_publish (hU _) _ _) _)

/-- Every duty keeps the log known, once the inbox objects' parts are known. -/
theorem known_act {L : Local ep p} (h : KnownFrom S L) (d : Duty)
    (hi : ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, S x) : KnownFrom S (act L d).1 := by
  classical
  cases d with
  | receive t =>
    have h0 : KnownFrom S {L with inbox := [], time := t} :=
      ⟨h.1, h.2.1, fun _ he => nomatch he⟩
    exact List.foldlRecOn (motive := KnownFrom S) L.inbox (fun U (o, ds) => process U o ds)
      h0 (fun U hU (o, ds) he => known_process hU o ds (hi (o, ds) he))
  | tick _ => exact h
  | retry => exact known_retry h _
  | release => exact known_release h
  | offer _ | propose _ => simp only [Family.act]; split <;> exact h
  | attest => simp only [Family.act]; split; · exact h
              split; · exact h
              split <;> exact h

end Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- Every object of a node's local log, deferred queue or inbox, with its parts, is in the
closure of what the engine released at it or delivered to it. -/
def SeenKnown (nd : Model.Node (protoOf (epbsFamily ep) r.1)) : Prop :=
  Family.KnownFrom (fun x => ∀ y ∈ x.parts, y ∈ closure nd.seen) nd.st

set_option linter.unusedSectionVars false in
private theorem parts_closed {seen : List (protoOf (epbsFamily ep) r.1).Object}
    {o : (protoOf (epbsFamily ep) r.1).Object} (ho : o ∈ closure seen) :
    ∀ y ∈ o.parts, y ∈ closure seen := by
  intro y hy
  obtain ⟨q, hq, hqo⟩ := (mem_closure_iff _ _).mp ho
  exact (mem_closure_iff _ _).mpr ⟨q, hq, Obj.Contains.trans hqo hy⟩

private theorem seenKnown_mono {nd nd' : Model.Node (protoOf (epbsFamily ep) r.1)}
    (h : SeenKnown r nd) (hs : nd'.st = nd.st) (hsub : ∀ o ∈ nd.seen, o ∈ nd'.seen) :
    SeenKnown r nd' := by
  have incl : ∀ o ∈ closure nd.seen, o ∈ closure nd'.seen := fun _ ho => closure_mono hsub ho
  unfold SeenKnown at *
  rw [hs]
  exact ⟨fun x hx y hy => incl _ (h.1 x hx y hy), fun e he y hy => incl _ (h.2.1 e he y hy),
    fun e he y hy => incl _ (h.2.2 e he y hy)⟩

private theorem seenKnown_releaseAll (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (cs : List (protoOf (epbsFamily ep) r.1).Object) (h : SeenKnown r nd) :
    SeenKnown r (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1 := by
  induction cs generalizing nd with
  | nil => exact h
  | cons c cs ih =>
    simp only [releaseAll]
    split
    · apply ih
      have h' : SeenKnown r ⟨nd.st, nd.seen ++ [c]⟩ :=
        seenKnown_mono r h rfl (fun _ ho => List.mem_append_left _ ho)
      exact Family.known_recordOwn h' c _
        (parts_closed r (mem_closure_of_mem (by simp)))
    · exact ih nd h

theorem seenKnown_runDuties (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (ds : List Duty) (h : SeenKnown r nd) : SeenKnown r (r.2.runDuties v nd ds).1 := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    apply ih
    rw (config := {transparency := .default}) [r.2.dutyStep_eq]
    split
    · apply seenKnown_releaseAll r
      exact Family.known_act h d (fun e he x hx y hy => h.2.2 e he y (Obj.Contains.trans hx hy))
    · exact h

/-- A local log entry is in the closure of what the engine released or delivered. -/
theorem SeenKnown.seen_closure {nd : Model.Node (protoOf (epbsFamily ep) r.1)}
    (h : SeenKnown r nd) {x : Wire.Object (Fintype.card V)} (hx : x ∈ nd.st.seen) :
    x ∈ closure nd.seen :=
  h.1 x hx x (by rw [Obj.parts_eq]; exact List.mem_cons_self)

/-- The clock leaves the log, the deferred queue and the inbox alone. -/
theorem SeenKnown.clock {nd : Model.Node (protoOf (epbsFamily ep) r.1)} (h : SeenKnown r nd)
    (t : Time) (tx : List Tx) :
    SeenKnown r ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t tx, nd.seen⟩ := h

theorem seenKnown_atCut (v : V) (i : Nat) : SeenKnown r (r.2.stateBefore i v) := by
  induction i with
  | zero =>
    refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none,
        List.append_nil] using ih
    | some e =>
      rw (config := {transparency := .default}) [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          let nd := r.2.stateBefore i v
          let U : Model.Node (protoOf (epbsFamily ep) r.1) :=
            ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
          have hU : SeenKnown r U := ih
          cases h : r.1.awake v t
          · rw (config := {transparency := .default}) [r.2.tick_of_asleep nd v t h]
            exact hU
          · rw (config := {transparency := .default}) [r.2.tick_of_awake nd v t h]
            exact seenKnown_releaseAll r v _ _ (seenKnown_runDuties r v U _ hU)
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          let nd := r.2.stateBefore i v
          let U : Model.Node (protoOf (epbsFamily ep) r.1) :=
            ⟨(protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
          have h' : SeenKnown r ⟨nd.st, nd.seen ++ [o]⟩ :=
            seenKnown_mono r ih rfl (fun _ ho => List.mem_append_left _ ho)
          have hU : SeenKnown r U := by
            unfold SeenKnown Family.KnownFrom at h' ⊢
            refine ⟨h'.1, h'.2.1, ?_⟩
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact h'.2.2 e he
            · obtain rfl := List.mem_singleton.mp he
              exact parts_closed r (mem_closure_of_mem
                (List.mem_append_right nd.seen (List.mem_singleton_self o)))
          rw (config := {transparency := .default}) [r.2.deliver_eq nd v o t]
          exact seenKnown_releaseAll r v _ _ (seenKnown_runDuties r v U _ hU)
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          refine ⟨ih.1, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

end Consensus.EpbsGoldilocks

end
