module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # What a node holds

`Held ok L`: every part of every object the node holds (seen, relayed, queued, or carried by a
queued output) satisfies `ok`. Every family step keeps it when every object it admits has `ok`
parts, and every candidate a step outputs carries objects with `ok` parts; an engine step keeps it
when, in addition, every object it releases satisfies `ok` (`held_tick`, `held_deliver`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public} {ok : Object p.n → Prop}

/-- Every part of `x` satisfies `ok`. -/
def AllParts (ok : Object p.n → Prop) (x : Object p.n) : Prop := ∀ w ∈ x.parts, ok w

/-- Every part of every object the node holds satisfies `ok`. -/
def Held (ok : Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ z ∈ L.seen, AllParts ok z) ∧ (∀ z ∈ L.relay, AllParts ok z) ∧
    (∀ e ∈ L.pending ++ L.inbox, AllParts ok e.1) ∧ ∀ c ∈ L.outbox, ∀ z ∈ c.2, AllParts ok z

theorem allParts_iff {x : Object p.n} : AllParts ok x ↔ ∀ w ∈ x.parts, ok w := Iff.rfl

theorem held_iff {L : Local ep p} : Held ok L ↔
    (∀ z ∈ L.seen, AllParts ok z) ∧ (∀ z ∈ L.relay, AllParts ok z) ∧
      (∀ e ∈ L.pending ++ L.inbox, AllParts ok e.1) ∧
      ∀ c ∈ L.outbox, ∀ z ∈ c.2, AllParts ok z := Iff.rfl

theorem AllParts.self {x : Object p.n} (h : AllParts ok x) : ok x := h x (Model.Obj.Contains.refl x)

theorem AllParts.part {x w : Object p.n} (h : AllParts ok x) (hw : w ∈ x.parts) :
    AllParts ok w := fun u hu => h u (Model.Obj.Contains.trans hw hu)

theorem AllParts.mono {ok' : Object p.n → Prop} {x : Object p.n} (h : AllParts ok x)
    (hok : ∀ w, ok w → ok' w) : AllParts ok' x := fun w hw => hok w (h w hw)

theorem AllParts.mk {a : Model.Auth p.n Role} {m : Model.Msg (Item p.n) (Body p.n)}
    {cs : List (Object p.n)} (hm : ok (.mk a m cs)) (hcs : ∀ z ∈ cs, AllParts ok z) :
    AllParts ok (.mk a m cs) := by
  intro w hw
  rw [Model.Obj.parts_eq, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact hm
  · obtain ⟨z, hz, hwz⟩ := List.mem_flatMap.mp hw
    exact hcs z hz w hwz

theorem Held.mono {ok' : Object p.n → Prop} {L : Local ep p} (h : Held ok L)
    (hok : ∀ w, ok w → ok' w) : Held ok' L :=
  ⟨fun z hz => (h.1 z hz).mono hok, fun z hz => (h.2.1 z hz).mono hok,
    fun e he => (h.2.2.1 e he).mono hok, fun c hc z hz => (h.2.2.2 c hc z hz).mono hok⟩

theorem Held.of {L U : Local ep p} (h : Held ok L) (hs : ∀ z ∈ U.seen, z ∈ L.seen)
    (hr : ∀ z ∈ U.relay, z ∈ L.relay)
    (hq : ∀ e ∈ U.pending ++ U.inbox, e ∈ L.pending ++ L.inbox)
    (ho : ∀ c ∈ U.outbox, c ∈ L.outbox) : Held ok U :=
  ⟨fun z hz => h.1 z (hs z hz), fun z hz => h.2.1 z (hr z hz), fun e he => h.2.2.1 e (hq e he),
    fun c hc => h.2.2.2 c (ho c hc)⟩

theorem Held.seen_filter {L : Local ep p} (h : Held ok L) (f : Object p.n → Bool) :
    ∀ z ∈ L.seen.filter f, AllParts ok z := fun z hz => h.1 z (List.mem_filter.mp hz).1

theorem held_noteProposals {L : Local ep p} (h : Held ok L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : Held ok (noteProposals L os ds) := h

theorem held_transition {L : Local ep p} (h : Held ok L)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    Held ok (transition L r) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun c hc => ?_⟩
  change c ∈ L.outbox ++ _ at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h.2.2.2 c hc
  · obtain ⟨cut, -, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact h.seen_filter _

theorem held_ingest {L : Local ep p} (h : Held ok L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : AllParts ok o) : Held ok (ingest L o ds) := by
  classical
  let U : Local ep p := {L with
    seen := o :: L.seen
    relay := if o.auth = .none then L.relay else o :: L.relay}
  have hU : Held ok U := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, h.2.2.1, h.2.2.2⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ho
      · exact h.1 z hz
    · change z ∈ (if o.auth = Model.Auth.none then L.relay else o :: L.relay) at hz
      split at hz
      · exact h.2.1 z hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact ho
        · exact h.2.1 z hz
  have hite : ∀ {c : Prop} [Decidable c] (x : List (Nat × PaymentEvidence p.n))
      (y : List (Bid p.n × Nat)) {W : Local ep p}, Held ok W →
      Held ok (if c then {W with certificates := x, reservations := y} else W) := by
    intro c _ x y W hW; split; exacts [hW, hW]
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · refine ⟨h.1, h.2.1, fun e he => ?_, h.2.2.2⟩
    have he' : e ∈ L.pending ++ L.inbox ∨ e = (o, ds) := by
      change e ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]) ++ L.inbox
        at he
      split at he <;> simp only [List.mem_append, List.mem_singleton] at he ⊢ <;> tauto
    rcases he' with he' | rfl
    · exact h.2.2.1 e he'
    · exact ho
  dsimp only
  split
  · split
    · exact held_transition hU _
    · exact hU
  · split
    · exact held_transition hU _
    · exact hU
  · exact hU
  · split
    · split
      · refine hite _ _ (held_transition ?_ _)
        exact hU
      · exact hU
    · exact hU

theorem held_release {L : Local ep p} (h : Held ok L) : Held ok (release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · refine ⟨h.1, h.2.1, h.2.2.1, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact h.2.2.2 c hc
    · obtain rfl := List.mem_singleton.mp hc
      exact h.seen_filter _

theorem held_retry (k : Nat) {L : Local ep p} (h : Held ok L) : Held ok (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    rw [retry]
    split
    · exact h
    · rename_i e he
      have hU : Held ok {L with pending := L.pending.erase e} :=
        h.of (fun _ h => h) (fun _ h => h) (fun f hf => by
          rcases List.mem_append.mp hf with hf | hf
          · exact List.mem_append_left _ (List.mem_of_mem_erase hf)
          · exact List.mem_append_right _ hf) (fun _ h => h)
      exact ih (held_release (held_ingest hU e.1 e.2
        (h.2.2.1 e (List.mem_append_left _ (List.mem_of_find?_eq_some he)))))

theorem held_process {L : Local ep p} (h : Held ok L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : AllParts ok o) : Held ok (process L o ds) := by
  unfold Family.process
  refine List.foldlRecOn (motive := Held ok) _ _ (h : Held ok (noteProposals L o.parts ds)) ?_
  intro U hU x hx
  exact held_retry _ (held_release (held_ingest hU x ds (ho.part (List.mem_reverse.mp hx))))

theorem held_recordOwn {L : Local ep p} (h : Held ok L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : AllParts ok o) : Held ok (recordOwn L o ds) := by
  classical
  have hU := held_retry (if L.atTick then 0 else
      (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
    (held_release (held_ingest (L := noteProposals L [o] ds) h o ds ho))
  have hite : ∀ {c : Prop} [Decidable c] {X Y : Local ep p}, Held ok X → Held ok Y →
      Held ok (if c then X else Y) := by
    intro c _ X Y hX hY; split; exacts [hX, hY]
  unfold Family.recordOwn
  dsimp only
  split
  · exact hite (held_retry _ (held_transition hU _)) hU
  · exact hU

/-- A duty keeps `Held`, and its candidates carry objects with `ok` parts. -/
theorem held_act {L : Local ep p} (h : Held ok L) (d : Duty) :
    Held ok (act L d).1 ∧ ∀ c ∈ (act L d).2, ∀ z ∈ c.2, AllParts ok z := by
  classical
  have flush : ∀ {U : Local ep p}, Held ok U →
      Held ok {U with outbox := []} ∧ ∀ c ∈ U.outbox, ∀ z ∈ c.2, AllParts ok z :=
    fun hU => ⟨⟨hU.1, hU.2.1, hU.2.2.1, fun _ hc => by cases hc⟩, hU.2.2.2⟩
  cases d with
  | retry => exact ⟨held_retry _ h, fun c hc => by cases hc⟩
  | receive t =>
    have hS : Held ok {L with time := t, inbox := []} :=
      h.of (fun _ h => h) (fun _ h => h) (fun e he => by
        simp only [List.append_nil] at he
        exact List.mem_append_left _ he) (fun _ h => h)
    have hU : Held ok (L.inbox.foldl (fun u e => process u e.1 e.2)
        {L with time := t, inbox := []}) := by
      refine List.foldlRecOn (motive := Held ok) _ _ hS ?_
      intro U hU e he
      exact held_process hU e.1 e.2 (h.2.2.1 e (List.mem_append_right _ he))
    exact flush hU
  | tick t => exact flush (held_transition h _)
  | release => exact flush (held_release h)
  | propose s =>
    generalize hX : act L (.propose s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · exact ⟨h, fun c hc => by cases hc⟩
    · refine ⟨h, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      exact h.seen_filter _
  | offer s =>
    generalize hX : act L (.offer s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · refine ⟨h, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      intro z hz; cases hz
    · exact ⟨h, fun c hc => by cases hc⟩
  | attest =>
    unfold act
    dsimp only
    split
    · exact ⟨h, fun c hc => by cases hc⟩
    split
    · exact ⟨h, fun c hc => by cases hc⟩
    split
    · exact ⟨h, fun c hc => by cases hc⟩
    · refine ⟨h, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      intro z hz; cases hz

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
