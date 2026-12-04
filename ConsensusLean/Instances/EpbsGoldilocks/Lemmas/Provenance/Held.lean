module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # What a node holds

Protocol-generic run provenance for ePBS (used by the FG projection and the ePBS lemmas).
`Held ok L`: every part of every object the node holds (seen, relayed, queued, or carried by a
queued output) satisfies `ok`. Every family step keeps it when every object it admits has `ok`
parts; an engine step keeps it, with `ok` parts for every object of the engine's `seen`, when in
addition every object it releases satisfies `ok` (`held_tick`, `held_deliver`). A released
candidate carries only objects in the closure of `seen` (`releasable`). -/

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

theorem held_publish {L : Local ep p} (h : Held ok L) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    Held ok (publish L origin r) :=
  have hT := held_transition h r
  ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2⟩

theorem held_ingest {L : Local ep p} (h : Held ok L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : AllParts ok o) : Held ok (ingest L o ds) := by
  classical
  let U : Local ep p := {L with seen := o :: L.seen}
  have hU : Held ok U := by
    refine ⟨fun z hz => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ho
    · exact h.1 z hz
  have hrel : ∀ {W : Local ep p}, Held ok W → Held ok {W with relay := o :: W.relay} :=
    fun hW => ⟨hW.1, fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ ho) (hW.2.1 z),
      hW.2.2.1, hW.2.2.2⟩
  have hif : ∀ {c : Prop} [Decidable c] {X Y : Local ep p}, Held ok X → Held ok Y →
      Held ok (if c then X else Y) := by
    intro c _ X Y hX hY; split; exacts [hX, hY]
  have hite : ∀ {c : Prop} [Decidable c] (x : List (Nat × PaymentEvidence p.n))
      (y : List (Bid p.n × Nat)) {W : Local ep p}, Held ok W →
      Held ok (if c then {W with relay := o :: W.relay, certificates := x, reservations := y}
        else W) := by
    intro c _ x y W hW; split
    · exact ⟨hW.1, (hrel hW).2.1, hW.2.2.1, hW.2.2.2⟩
    · exact hW
  unfold Family.ingest
  split
  · exact h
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
    · refine held_publish (L := {U with relay := if ∀ x, _ ≠ Message.observation x then
        o :: L.relay else L.relay}) ⟨hU.1, fun z hz => ?_, hU.2.2.1, hU.2.2.2⟩ _ _
      dsimp only at hz
      split at hz
      exacts [(hrel hU).2.1 z hz, hU.2.1 z hz]
    · exact hU
  · split
    · exact held_transition (hrel hU) _
    · exact hU
  · exact hU
  · split
    · split
      · refine hite _ _ (held_publish ?_ _ _)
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
  · exact hite (held_retry _ (held_publish hU _ _)) hU
  · exact hU

/-- A duty keeps `Held`. What its candidates carry is checked at release (`held_releaseAll`). -/
theorem held_act {L : Local ep p} (h : Held ok L) (d : Duty) : Held ok (act L d).1 := by
  classical
  have flush : ∀ {U : Local ep p}, Held ok U → Held ok {U with outbox := [], forwards := []} :=
    fun hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun _ hc => by cases hc⟩
  cases d with
  | retry => exact flush (held_retry _ h)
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
  | tick t => exact flush (held_publish h _ _)
  | release => exact flush (held_release h)
  | propose s =>
    generalize hX : act L (.propose s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX <;> exact h
  | offer s =>
    generalize hX : act L (.offer s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX <;> exact h
  | attest =>
    unfold act
    dsimp only
    split
    · exact h
    split
    · exact h
    split <;> exact h

/-! ## Engine steps -/

section Engine

open Goldilocks Model

variable {V : Type} [Fintype V] {E : Env V} (rho : Model.Run (epbsFamily ep) E)

/-- The protocol of the run. -/
noncomputable abbrev Pr (ep : EpbsParams) (E : Env V) := protoOf (epbsFamily ep) E

/-! ### What a node holds, along engine steps

An engine step keeps `Held ok` and `ok` parts for the engine's `seen` when every object it
releases satisfies `ok`, and then every object it releases has `ok` parts: what a released
candidate carries is in the closure of `seen` (`releasable`). -/

section HeldSteps

variable {ok : Wire.Object (pubOf E).n → Prop}

/-- What a released candidate carries is in the closure of `seen` (`releasable`), so it has `ok`
parts when every object of `seen` does. -/
theorem allParts_carried_of_releasable {seen : List (Pr ep E).Object}
    (hs : ∀ x ∈ seen, AllParts ok x) {c : (Pr ep E).Object} (hb : releasable seen c = true) :
    ∀ z ∈ c.carried, AllParts ok z := by
  intro z hz
  have hz' : z ∈ closure seen := of_decide_eq_true (List.all_eq_true.mp hb z hz)
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz'
  exact (hs x hx).part hzx

theorem held_releaseAll (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (nd : Model.Node (Pr ep E)) (h : Held ok nd.st) (hseen : ∀ x ∈ nd.seen, AllParts ok x)
    (hrel : ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd cs).2, ok c) :
    Held ok (releaseAll (Pr ep E) rho.hash k nd cs).1.st ∧
      (∀ x ∈ (releaseAll (Pr ep E) rho.hash k nd cs).1.seen, AllParts ok x) ∧
      ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd cs).2, AllParts ok c := by
  induction cs generalizing nd with
  | nil => exact ⟨h, hseen, fun c hc => by cases hc⟩
  | cons c cs ih =>
    unfold releaseAll at hrel ⊢
    by_cases hb : (releasable nd.seen c && (Pr ep E).dependencies.ready (closure nd.seen) c) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at hrel ⊢
      have hc : AllParts ok c := by
        have hcar := allParts_carried_of_releasable hseen (Bool.and_eq_true_iff.mp hb).1
        obtain ⟨a, m, zs⟩ := c
        exact AllParts.mk (hrel _ List.mem_cons_self) hcar
      obtain ⟨h1, h2, h3⟩ := ih ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c),
        nd.seen ++ [c]⟩ (held_recordOwn h c _ hc) (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hseen x hx
          · exact (List.mem_singleton.mp hx) ▸ hc)
        (fun x hx => hrel x (List.mem_cons_of_mem _ hx))
      exact ⟨h1, h2, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (h3 x)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at hrel ⊢
      exact ih nd h hseen hrel

theorem held_dutyStep (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : Held ok nd.st) (hseen : ∀ x ∈ nd.seen, AllParts ok x)
    (hrel : ∀ c ∈ (rho.dutyStep v nd d).2, ok c) :
    Held ok (rho.dutyStep v nd d).1.st ∧ (∀ x ∈ (rho.dutyStep v nd d).1.seen, AllParts ok x) ∧
      ∀ c ∈ (rho.dutyStep v nd d).2, AllParts ok c := by
  rw [Run.dutyStep_eq] at hrel ⊢
  by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at hrel ⊢
    exact held_releaseAll rho _ _ ⟨_, nd.seen⟩ (held_act h d) hseen hrel
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at hrel ⊢
    exact ⟨h, hseen, fun c hc => by cases hc⟩

theorem held_runDuties (v : V) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : Held ok nd.st) (hseen : ∀ x ∈ nd.seen, AllParts ok x)
    (hrel : ∀ c ∈ (rho.runDuties v nd ds).2, ok c) :
    Held ok (rho.runDuties v nd ds).1.st ∧
      (∀ x ∈ (rho.runDuties v nd ds).1.seen, AllParts ok x) ∧
      ∀ c ∈ (rho.runDuties v nd ds).2, AllParts ok c := by
  induction ds generalizing nd with
  | nil => exact ⟨h, hseen, fun c hc => by cases hc⟩
  | cons d ds ih =>
    rw [Run.runDuties_cons] at hrel ⊢
    obtain ⟨h1, h2, h3⟩ := held_dutyStep rho v d nd h hseen
      (fun c hc => hrel c (List.mem_append_left _ hc))
    obtain ⟨h4, h5, h6⟩ := ih _ h1 h2 (fun c hc => hrel c (List.mem_append_right _ hc))
    exact ⟨h4, h5, fun c hc => (List.mem_append.mp hc).elim (h3 c) (h6 c)⟩

theorem held_gossip (k : Key (pubOf E)) (nd : Model.Node (Pr ep E)) (t : Time)
    (h : Held ok nd.st) (hseen : ∀ x ∈ nd.seen, AllParts ok x)
    (hrel : ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).2,
      ok c) :
    Held ok (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).1.st ∧
      (∀ x ∈ (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).1.seen,
        AllParts ok x) ∧
      ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).2,
        AllParts ok c :=
  held_releaseAll rho k _ nd h hseen hrel

theorem held_tick (nd : Model.Node (Pr ep E)) (v : V) (t : Time) (h : Held ok nd.st)
    (hseen : ∀ x ∈ nd.seen, AllParts ok x) (hrel : ∀ c ∈ (rho.tick nd v t).2, ok c) :
    Held ok (rho.tick nd v t).1.st ∧ (∀ x ∈ (rho.tick nd v t).1.seen, AllParts ok x) ∧
      ∀ c ∈ (rho.tick nd v t).2, AllParts ok c := by
  have h₁ : Held ok ((Pr ep E).clock nd.st t (mempool rho.inbox v t)) := by
    obtain ⟨h1, -, h3, h4⟩ := held_iff.mp h
    exact held_iff.mpr ⟨h1, fun z hz => (by
      change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz), h3, h4⟩
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho nd v t hw] at hrel ⊢
    exact ⟨h₁, hseen, fun c hc => by cases hc⟩
  · rw [Run.tick_of_awake rho nd v t hw] at hrel ⊢
    obtain ⟨h1, h2, h3⟩ := held_runDuties rho v _ ⟨_, nd.seen⟩ h₁ hseen
      (fun c hc => hrel c (List.mem_append_left _ hc))
    obtain ⟨h4, h5, h6⟩ := held_gossip rho _ _ t h1 h2
      (fun c hc => hrel c (List.mem_append_right _ hc))
    exact ⟨h4, h5, fun c hc => (List.mem_append.mp hc).elim (h3 c) (h6 c)⟩

theorem held_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time)
    (h : Held ok nd.st) (hseen : ∀ x ∈ nd.seen, AllParts ok x) (ho : AllParts ok o)
    (hrel : ∀ c ∈ (rho.deliver nd v o t).2, ok c) :
    Held ok (rho.deliver nd v o t).1.st ∧ (∀ x ∈ (rho.deliver nd v o t).1.seen, AllParts ok x) ∧
      ∀ c ∈ (rho.deliver nd v o t).2, AllParts ok c := by
  have h₁ : Held ok ((Pr ep E).process nd.st o (digests rho.hash o)) := by
    obtain ⟨h1, -, h3, h4⟩ := held_iff.mp h
    refine held_iff.mpr ⟨h1, fun z hz => (by
      change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz), fun e he => ?_, h4⟩
    rcases List.mem_append.mp he with he | he
    · exact h3 e (List.mem_append_left _ he)
    · rcases List.mem_append.mp he with he | he
      · exact h3 e (List.mem_append_right _ he)
      · obtain rfl := List.mem_singleton.mp he
        exact ho
  rw [Run.deliver_eq] at hrel ⊢
  obtain ⟨h1, h2, h3⟩ := held_runDuties rho v _ ⟨_, nd.seen ++ [o]⟩ h₁ (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hseen x hx
      · exact (List.mem_singleton.mp hx) ▸ ho)
    (fun c hc => hrel c (List.mem_append_left _ hc))
  obtain ⟨h4, h5, h6⟩ := held_gossip rho _ _ t h1 h2
    (fun c hc => hrel c (List.mem_append_right _ hc))
  exact ⟨h4, h5, fun c hc => (List.mem_append.mp hc).elim (h3 c) (h6 c)⟩

theorem held_restore (k : Key (pubOf E)) (L : Local ep (pubOf E)) (t : Time) (h : Held ok L) :
    Held ok ((Pr ep E).restore k ((Pr ep E).durable L) t) := by
  obtain ⟨h1, h2, -, -⟩ := held_iff.mp h
  refine held_iff.mpr ⟨h1, h2, fun e he => ?_, fun c hc => by cases hc⟩
  change e ∈ ([] : List (Wire.Object (pubOf E).n × List (Wire.Item (pubOf E).n × Nat))) ++ []
    at he
  simp at he

end HeldSteps

/-- An event leaves every other node unchanged. -/
theorem step_other [DecidableEq V] (w : V → Model.Node (Pr ep E))
    (e : Event V (Pr ep E).Object) {y : V} (hy : y ≠ e.node) : rho.step w e y = w y := by
  cases e <;> exact Function.update_of_ne hy _ _

end Engine

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
