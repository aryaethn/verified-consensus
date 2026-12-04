module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Truncate

set_option linter.style.longFile 2800

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

private theorem samples_optimistic_eq (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).observations = A.observations := by
  have hr (U : State sp.n) (x : Node) : (AC.record sp U Φ x).observations = U.observations := by
    unfold AC.record
    split <;> rfl
  simp only [AC.optimistic]
  split <;> split_ifs <;> first | rfl | rw [hr]

private theorem samples_tryHead_eq (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.observations = A.observations := by
  simp only [AC.tryHead]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · rw [samples_optimistic_eq]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem samples_message_eq {p : Public} (L : Family.Local ep p) (m : Message p.n) :
    (Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time m)).node.ac.observations =
      (AC.receive (Family.params L) (eraseState L.node.ac) L.time m).observations := by
  let sp := Family.params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  change (AC.tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key).1.observations = _
  rw [samples_tryHead_eq, samples_optimistic_eq]

/-- Processing a successful observation either keeps the original stamp or records this one. -/
theorem record_sample {p : Public} (L : Family.Local ep p) (b : PayloadId) :
    (∃ u, (b,u) ∈ L.node.ac.observations) ∨
      (b,L.time) ∈ (Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time
        (.observation b))).node.ac.observations := by
  classical
  by_cases h : ∃ u, (b,u) ∈ L.node.ac.observations
  · exact Or.inl h
  · right
    suffices (b,L.time) ∈ (AC.receive (Family.params L) (eraseState L.node.ac) L.time
        (.observation b)).observations from (samples_message_eq L (.observation b)).symm ▸ this
    simp only [AC.receive, eraseState, h, ↓reduceIte]
    exact List.mem_cons_self ..

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_observation {p : Public} (L : Family.Local ep p) (b : PayloadId) (ds)
    (ho : observationObject b ∉ L.seen) :
    ∃ u, (b, u) ∈ (Family.ingest L (observationObject b) ds).node.ac.observations := by
  classical
  rw [observationObject_eq] at ho ⊢
  let o : Wire.Object p.n := .mk .none (.data (.ac (.observation b))) []
  change o ∉ L.seen at ho
  change ∃ u, (b, u) ∈ (Family.ingest L o ds).node.ac.observations
  have hf : ¬ Family.futureSlot L o := by
    rintro (⟨_, hm, _⟩ | ⟨_, hm, _⟩ | ⟨_, hm, _⟩) <;> cases hm
  have hd : ¬ Family.missingDependency L o := by
    rintro ⟨_, he, _⟩
    cases he
  let U : Family.Local ep p :=
    {L with seen := o :: L.seen, relay := if o.auth = Auth.none then L.relay else o :: L.relay}
  have hw : ¬ Wire.Forwarding o := by rintro ⟨_, h | ⟨_, h⟩⟩ <;> cases h
  have he : Family.ingest L o ds = Family.publish U (some o)
      (Goldilocks.Node.onMessage U.key U.node U.time (.observation b)) := by
    unfold Family.ingest
    rw [ite_eq_right hw, ite_eq_right ho, ite_eq_right hf, ite_eq_right hd]
    change (if Wire.authentic o (.observation b) then _ else _) = _
    exact ite_eq_left trivial
  rw [he, Family.publish_node, samples_message_eq]
  simp only [AC.receive]
  split
  · assumption
  · exact ⟨L.time, List.mem_cons_self ..⟩

private theorem new_sample_message {p : Public} (L : Family.Local ep p) (m : Message p.n)
    (b : PayloadId) (t : Time)
    (h : (b, t) ∈ (Family.transition L
      (Goldilocks.Node.onMessage L.key L.node L.time m)).node.ac.observations)
    (hold : (b, t) ∉ L.node.ac.observations) : m = .observation b ∧ t = L.time := by
  classical
  rw [samples_message_eq] at h
  cases m <;> simp only [AC.receive] at h
  case observation a =>
    split at h
    · exact (hold h).elim
    · obtain he | he := List.mem_cons.mp h
      · cases he
        exact ⟨rfl, rfl⟩
      · exact (hold he).elim
  all_goals (try split at h) <;> exact (hold h).elim

set_option backward.isDefEq.respectTransparency false in
private theorem samples_block_eq {p : Public} (L : Family.Local ep p) (B : Beacon p.n) :
    (Family.transition L (Goldilocks.Node.onBlock L.key L.node L.time B)).node.ac.observations =
      L.node.ac.observations := by
  classical
  change (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.observations = _
  simp only [Goldilocks.Node.onBlock]
  split
  · rfl
  split
  · rfl
  rename_i fg hfg
  let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
  let A := eraseState L.node.ac
  let C := eraseBlock B
  let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
    {A with blocks := (C,L.time) :: A.blocks}
  let sp := Family.params L
  change (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1.observations = _
  rw [samples_tryHead_eq, samples_optimistic_eq]
  dsimp only [U]; split <;> rfl

private def SampleSource {p : Public} (L U : Family.Local ep p) (o : Wire.Object p.n) : Prop :=
  ∀ x ∈ U.node.ac.observations, x ∈ L.node.ac.observations ∨
    (o.msg = .data (.ac (.observation x.1)) ∧ x.2 = L.time)

private theorem new_sample_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds) : SampleSource L (Family.ingest L o ds) o := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact fun _ h => Or.inl h
  split
  · exact fun _ h => Or.inl h
  split
  · exact fun _ h => Or.inl h
  split
  · split <;> exact fun _ h => Or.inl h
  split
  next m hm =>
    split
    · let U : Family.Local ep p := { L with
        seen := o :: L.seen
        relay := if o.auth = .none then L.relay else o :: L.relay }
      rintro ⟨b,t⟩ h
      by_cases hold : (b,t) ∈ L.node.ac.observations
      · exact Or.inl hold
      obtain ⟨hm', ht⟩ := new_sample_message U m b t h hold
      exact Or.inr ⟨hm' ▸ hm, ht⟩
    · exact fun _ h => Or.inl h
  next => split <;> exact fun _ h => Or.inl h
  next => exact fun _ h => Or.inl h
  next i hi =>
    split
    next k slot digest hk hd =>
      split
      · let B := i.beacon ep.genesisRoot digest k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = slot
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Family.Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay,
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := Family.publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : W.node.ac.observations = L.node.ac.observations := samples_block_eq U B
        change SampleSource L (if W.node.fg.blocks B.root = some B then _ else W) o
        by_cases hb : W.node.fg.blocks B.root = some B
        · rw [ite_eq_left hb]
          exact fun _ h => Or.inl (hw ▸ h)
        · rw [ite_eq_right hb]
          exact fun _ h => Or.inl (hw ▸ h)
      · exact fun _ h => Or.inl h
    next => exact fun _ h => Or.inl h

private theorem samples_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).node.ac.observations = L.node.ac.observations := by
  simp only [Family.release]
  split <;> rfl

private theorem samples_ingest_sound {p : Public} (L : Family.Local ep p)
    (o : Wire.Object p.n) (ds) (Q : PayloadId → Time → Prop)
    (hs : ∀ b t, (b, t) ∈ L.node.ac.observations → Q b t)
    (ho : ∀ b, o.msg = .data (.ac (.observation b)) → Q b L.time) :
    ∀ b t, (b,t) ∈ (Family.ingest L o ds).node.ac.observations → Q b t := by
  intro b t ht
  rcases new_sample_ingest L o ds (b,t) ht with hs' | ⟨hb, he⟩
  · exact hs b t hs'
  · change t = L.time at he
    rw [he]
    exact ho b hb

private def PendingItems {p : Public} (L : Family.Local ep p) : Prop :=
  ∀ e ∈ L.pending, ∃ i, e.1.msg = .item i

private theorem PendingItems.ingest {p : Public} {L : Family.Local ep p} (h : PendingItems L)
    (o : Wire.Object p.n) (ds) : PendingItems (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · rename_i hdep
    split
    · exact h
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h _ he
      · cases List.mem_singleton.mp he
        obtain ⟨i, hi, _⟩ := hdep
        exact ⟨i, hi⟩
  split
  next => split <;> exact h
  next => split <;> exact h
  next => exact h
  next =>
    split
    next =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have he : U.pending = L.pending := by rw [← hU]; rfl
        unfold PendingItems at h ⊢
        split <;> simpa only [he] using h
      · exact h
    next => exact h

private theorem PendingItems.release {p : Public} {L : Family.Local ep p} (h : PendingItems L) :
    PendingItems (Family.release L) := by
  simp only [Family.release]
  split <;> exact h

private theorem sound_retry {p : Public} (L : Family.Local ep p) (k : Nat)
    (Q : PayloadId → Time → Prop) (hp : PendingItems L)
    (hs : ∀ b t, (b, t) ∈ L.node.ac.observations → Q b t) :
    PendingItems (Family.retry k L) ∧
      ∀ b t, (b,t) ∈ (Family.retry k L).node.ac.observations → Q b t := by
  classical
  induction k generalizing L with
  | zero => exact ⟨hp, hs⟩
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact ⟨hp, hs⟩
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      have hU : PendingItems U := fun e he => hp e (List.mem_of_mem_erase he)
      obtain ⟨i, hi⟩ := hp e (List.mem_of_find?_eq_some he)
      apply ih _ ((hU.ingest e.1 e.2).release)
      rw [samples_release]
      refine samples_ingest_sound U e.1 e.2 Q hs ?_
      intro b hb
      rw [hi] at hb
      cases hb

private def SamplesSound {p : Public} (Q : PayloadId → Time → Prop)
    (L : Family.Local ep p) : Prop :=
  ∀ b t, (b,t) ∈ L.node.ac.observations → Q b t

private def ObjectSound {p : Public} (Q : PayloadId → Time → Prop) (t : Time)
    (o : Wire.Object p.n) : Prop :=
  ∀ d ∈ o.parts, ∀ b, d.msg = .data (.ac (.observation b)) → Q b t

theorem pending_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).pending ⊆ L.pending ++ [(o, ds)] := by
  classical
  have hl : L.pending ⊆ L.pending ++ [(o, ds)] := fun _ h => List.mem_append_left _ h
  unfold Family.ingest
  dsimp only
  split
  · exact hl
  split
  · exact hl
  split
  · exact hl
  split
  · split
    · exact hl
    · exact List.Subset.refl _
  split
  next => split <;> exact hl
  next => split <;> exact hl
  next => exact hl
  next =>
    split
    next =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have he : U.pending = L.pending := by rw [← hU]; rfl
        split <;> exact he ▸ hl
      · exact hl
    next => exact hl

private theorem pending_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).pending = L.pending := by
  simp only [Family.release]
  split <;> rfl

private theorem pending_retry {p : Public} (L : Family.Local ep p) (k : Nat) :
    (Family.retry k L).pending ⊆ L.pending := by
  classical
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e he
      intro x hx
      have h := ih _ hx
      rw [pending_release] at h
      rcases List.mem_append.mp (pending_ingest _ _ _ h) with h | h
      · exact List.mem_of_mem_erase h
      · cases List.mem_singleton.mp h
        exact List.mem_of_find?_eq_some he

private theorem PendingItems.retry_envelopes {p : Public} {L : Family.Local ep p}
    (h : PendingItems L) (k : Nat) :
    (Family.retry k L).node.ac.envelopes ⊆ L.node.ac.envelopes := by
  classical
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      have hU : PendingItems U := fun e he => h e (List.mem_of_mem_erase he)
      obtain ⟨i, hi⟩ := h e (List.mem_of_find?_eq_some he)
      intro x hx
      have hx := ih ((hU.ingest e.1 e.2).release) hx
      have hr : (Family.release (Family.ingest U e.1 e.2)).node.ac.envelopes =
          (Family.ingest U e.1 e.2).node.ac.envelopes := by
        simp only [Family.release]
        split <;> rfl
      rw [hr] at hx
      by_contra hn
      obtain ⟨P,t⟩ := x
      obtain ⟨hm, _⟩ := new_envelope_ingest U e.1 e.2 hx hn
      rw [hi] at hm
      cases hm

private theorem new_envelope_process {p : Public} {L : Family.Local ep p}
    (hp : PendingItems L) (o : Wire.Object p.n) (ds) {P : Envelope p.n} {t : Time}
    (h : (P, t) ∈ (Family.process L o ds).node.ac.envelopes)
    (hn : (P, t) ∉ L.node.ac.envelopes) :
    ∃ x ∈ o.parts, x.msg = .data (.ac (.envelope P)) ∧ Wire.authentic x (.envelope P) := by
  unfold Family.process at h
  have go (xs : List (Wire.Object p.n)) (U : Family.Local ep p) (hU : PendingItems U)
      (hx : (P,t) ∈ (xs.foldl (fun u x => let W := Family.release (Family.ingest u x ds)
        Family.retry W.pending.length W) U).node.ac.envelopes) :
      (P,t) ∈ U.node.ac.envelopes ∨
        ∃ x ∈ xs, x.msg = .data (.ac (.envelope P)) ∧ Wire.authentic x (.envelope P) := by
    induction xs generalizing U with
    | nil => exact Or.inl hx
    | cons x xs ih =>
      let Z := Family.ingest U x ds
      let W := Family.release Z
      let R := Family.retry W.pending.length W
      have hW : PendingItems W := (hU.ingest x ds).release
      have hR : PendingItems R := fun e he => hW e (pending_retry W _ he)
      rcases ih R hR hx with hx | ⟨y, hy, hm, ha⟩
      · have ho := hW.retry_envelopes _ hx
        have he (A : Family.Local ep p) :
            (Family.release A).node.ac.envelopes = A.node.ac.envelopes := by
          simp only [Family.release]
          split <;> rfl
        have ho' : (P,t) ∈ Z.node.ac.envelopes := he Z ▸ ho
        classical
        by_cases hold : (P,t) ∈ U.node.ac.envelopes
        · exact Or.inl hold
        · exact Or.inr ⟨x, List.mem_cons_self .., new_envelope_ingest U x ds ho' hold⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hm, ha⟩
  let R := Family.noteProposals L o.parts ds
  have hr : PendingItems R := hp
  obtain ⟨x, hx, hm, ha⟩ := (go o.parts.reverse R hr h).resolve_left hn
  exact ⟨x, List.mem_reverse.mp hx, hm, ha⟩

private theorem new_envelope_receive {p : Public} (L : Family.Local ep p) (u : Time)
    (hp : PendingItems L)
    {P : Envelope p.n} {t : Time}
    (h : (P, t) ∈ (Family.act L (.receive u)).1.node.ac.envelopes)
    (hn : (P, t) ∉ L.node.ac.envelopes) :
    ∃ e ∈ L.inbox, ∃ x ∈ e.1.parts, x.msg = .data (.ac (.envelope P)) ∧
      Wire.authentic x (.envelope P) := by
  let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
    Family.process U e.1 e.2
  have go (xs : List (Wire.Object p.n × List (Wire.Item p.n × Nat)))
      (U : Family.Local ep p) (hU : PendingItems U)
      (hx : (P,t) ∈ (xs.foldl f U).node.ac.envelopes) :
      (P,t) ∈ U.node.ac.envelopes ∨
        ∃ e ∈ xs, ∃ x ∈ e.1.parts, x.msg = .data (.ac (.envelope P)) ∧
          Wire.authentic x (.envelope P) := by
    induction xs generalizing U with
    | nil => exact Or.inl hx
    | cons e xs ih =>
      have hp : PendingItems (f U e) := by
        unfold f Family.process
        have hr : PendingItems (Family.noteProposals U e.1.parts e.2) := hU
        apply List.foldlRecOn (motive := PendingItems) _ _ hr
        intro W hW x _
        let R := Family.release (Family.ingest W x e.2)
        exact fun y hy => (hW.ingest x e.2).release y (pending_retry R _ hy)
      rcases ih (f U e) hp hx with hx | ⟨a, ha, hs⟩
      · classical
        by_cases hold : (P,t) ∈ U.node.ac.envelopes
        · exact Or.inl hold
        · exact Or.inr ⟨e, List.mem_cons_self .., new_envelope_process hU e.1 e.2 hx hold⟩
      · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, hs⟩
  exact (go L.inbox {L with time := u, inbox := []} hp h).resolve_left hn

set_option backward.isDefEq.respectTransparency false in
private theorem new_envelope_recordOwn {p : Public} (L : Family.Local ep p)
    (hp : PendingItems L) (o : Wire.Object p.n) (ds) {P : Envelope p.n} {t : Time}
    (h : (P, t) ∈ (Family.recordOwn L o ds).node.ac.envelopes)
    (hn : (P, t) ∉ L.node.ac.envelopes) :
    o.msg = .data (.ac (.envelope P)) ∧ Wire.authentic o (.envelope P) := by
  classical
  let L' := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest L' o ds)
  let R := Family.retry (if L.atTick then 0 else U.pending.length) U
  have hp' : PendingItems L' := hp
  have hU : PendingItems U := (hp'.ingest o ds).release
  have hR : PendingItems R := fun e he => hU e (pending_retry U _ he)
  have hsub : (Family.recordOwn L o ds).node.ac.envelopes ⊆ R.node.ac.envelopes := by
    simp only [Family.recordOwn]
    cases o.msg with
    | item _ => exact List.Subset.refl _
    | data a =>
      cases a with
      | ac m =>
        cases m <;> try exact List.Subset.refl _
        rename_i e
        let b : PayloadId := ⟨e.slot,e.root,e.payload⟩
        let W := Family.publish R none
          (Goldilocks.Node.onMessage R.key R.node R.time (.observation b))
        change (if e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
            (∃ B u, (B,u) ∈ R.node.ac.blocks ∧ e.Binds B id) then
          Family.retry (if L.atTick then 0 else W.pending.length) W else R).node.ac.envelopes ⊆
            R.node.ac.envelopes
        by_cases hg : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
            (∃ B u, (B,u) ∈ R.node.ac.blocks ∧ e.Binds B id)
        · rw [ite_eq_left hg]
          have hW : PendingItems W := hR
          have he : W.node.ac.envelopes = R.node.ac.envelopes := by
            refine (onMessage_envelopes R (.observation b)).trans ?_
            simp only [AC.receive]
            split <;> rfl
          exact fun x hx => he ▸ hW.retry_envelopes _ hx
        · rw [ite_eq_right hg]
      | fg _ => exact List.Subset.refl _
      | forwarded | forward _ | messageForward _ _ => exact List.Subset.refl _
  have hsame : U.node.ac.envelopes = (Family.ingest L' o ds).node.ac.envelopes := by
    simp only [U, Family.release]
    split <;> rfl
  exact new_envelope_ingest L' o ds (hsame ▸ hU.retry_envelopes _ (hsub h)) hn

private theorem pending_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.recordOwn L o ds).pending ⊆ L.pending ++ [(o,ds)] := by
  classical
  let L' := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest L' o ds)
  let R := Family.retry (if L.atTick then 0 else U.pending.length) U
  have hR : R.pending ⊆ L.pending ++ [(o,ds)] := fun e he =>
    pending_ingest L' o ds (pending_release _ ▸ pending_retry U _ he)
  simp only [Family.recordOwn]
  cases o.msg with
  | item _ => exact hR
  | data a =>
    cases a with
    | ac m =>
      cases m <;> try exact hR
      rename_i e
      let W := Family.publish R none (Goldilocks.Node.onMessage R.key R.node R.time
        (.observation ⟨e.slot,e.root,e.payload⟩))
      change (if e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
          (∃ B u, (B,u) ∈ R.node.ac.blocks ∧ e.Binds B id) then
        Family.retry (if L.atTick then 0 else W.pending.length) W else R).pending ⊆
          L.pending ++ [(o,ds)]
      by_cases hg : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
          (∃ B u, (B,u) ∈ R.node.ac.blocks ∧ e.Binds B id)
      · rw [ite_eq_left hg]
        exact fun _ hx => hR (pending_retry W _ hx)
      · rwa [ite_eq_right hg]
    | fg _ => exact hR
    | forwarded | forward _ | messageForward _ _ => exact hR

private theorem pending_process_parts {p : Public} (L : Family.Local ep p)
    (o : Wire.Object p.n) (ds) :
    ∀ x ∈ (Family.process L o ds).pending, x ∈ L.pending ∨ Obj.Contains o x.1 := by
  unfold Family.process
  refine List.foldlRecOn (motive := fun (U : Family.Local ep p) =>
    ∀ x ∈ U.pending, x ∈ L.pending ∨ Obj.Contains o x.1) _ _ (fun x hx => Or.inl hx) ?_
  intro U hU y hy x hx
  let R := Family.release (Family.ingest U y ds)
  have h := pending_ingest U y ds (pending_release _ ▸ pending_retry R _ hx)
  rcases List.mem_append.mp h with h | h
  · exact hU x h
  · obtain rfl := List.mem_singleton.mp h
    exact Or.inr (List.mem_reverse.mp hy)

private theorem pending_act_sources {p : Public} (L : Family.Local ep p) (d : Duty) :
    ∀ x ∈ (Family.act L d).1.pending, ∃ e ∈ L.pending ++ L.inbox, Obj.Contains e.1 x.1 := by
  classical
  have old x (hx : x ∈ L.pending) : ∃ e ∈ L.pending ++ L.inbox, Obj.Contains e.1 x.1 :=
    ⟨x, List.mem_append_left _ hx, Obj.Contains.refl _⟩
  cases d with
  | receive t =>
    let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      Family.process U e.1 e.2
    change ∀ x ∈ (L.inbox.foldl f {L with time := t, inbox := []}).pending, _
    refine List.foldlRecOn (motive := fun (U : Family.Local ep p) => ∀ x ∈ U.pending,
      ∃ e ∈ L.pending ++ L.inbox, Obj.Contains e.1 x.1) _ _ old ?_
    intro U hU e he x hx
    exact (pending_process_parts U e.1 e.2 x hx).elim (hU x)
      (fun h => ⟨e, List.mem_append_right _ he, h⟩)
  | release => exact fun x hx => old x (pending_release L ▸ hx)
  | retry => exact fun x hx => old x (pending_retry L _ hx)
  | tick t => exact old
  | offer s => simp only [Family.act]; split <;> exact old
  | propose s => simp only [Family.act]; split <;> exact old
  | attest =>
    simp only [Family.act]
    split
    · exact old
    split
    · exact old
    · split <;> exact old

theorem ingest_inbox {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).inbox = L.inbox := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  next => split <;> rfl
  next => split <;> rfl
  next => rfl
  next =>
    split
    next =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have he : U.inbox = L.inbox := by rw [← hU]; rfl
        split <;> exact he
      · rfl
    next => rfl

private theorem ingest_time {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).time = L.time := congrArg Prod.snd (Family.ingest_key_time L o ds)

private theorem release_inbox {p : Public} (L : Family.Local ep p) :
    (Family.release L).inbox = L.inbox := by
  simp only [Family.release]
  split <;> rfl

private theorem retry_inbox {p : Public} (L : Family.Local ep p) (k : Nat) :
    (Family.retry k L).inbox = L.inbox := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, release_inbox, ingest_inbox]

private theorem recordOwn_inbox {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.recordOwn L o ds).inbox = L.inbox := by
  classical
  let R := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hr : (Family.retry (if L.atTick then 0 else R.pending.length) R).inbox = L.inbox := by
    rw [retry_inbox, release_inbox, ingest_inbox]
    rfl
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else R.pending.length) R = U at hr ⊢
    split
    · rw [retry_inbox]
      exact hr
    · exact hr
  · exact hr

private theorem act_inbox {p : Public} (L : Family.Local ep p) (d : Duty) :
    (Family.act L d).1.inbox ⊆ L.inbox := by
  cases d with
  | receive t =>
    let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      Family.process U e.1 e.2
    have list : (L.inbox.foldl f {L with time := t, inbox := []}).inbox = [] := by
      apply List.foldlRecOn (motive := fun U : Family.Local ep p => U.inbox = []) _ _ rfl
      intro U hU e _
      unfold f Family.process
      have hr : (Family.noteProposals U e.1.parts e.2).inbox = [] := hU
      apply List.foldlRecOn (motive := fun U : Family.Local ep p => U.inbox = []) _ _ hr
      intro W hW x _
      rwa [retry_inbox, release_inbox, ingest_inbox]
    change (L.inbox.foldl f {L with time := t, inbox := []}).inbox ⊆ L.inbox
    rw [list]
    exact List.nil_subset _
  | release => exact fun _ h => release_inbox L ▸ h
  | retry => exact fun _ h => retry_inbox L _ ▸ h
  | tick _ => exact List.Subset.refl _
  | offer _ => simp only [Family.act]; split <;> exact List.Subset.refl _
  | propose _ => simp only [Family.act]; split <;> exact List.Subset.refl _
  | attest =>
    simp only [Family.act]
    split
    · exact List.Subset.refl _
    split
    · exact List.Subset.refl _
    · split <;> exact List.Subset.refl _

private theorem release_time {p : Public} (L : Family.Local ep p) :
    (Family.release L).time = L.time := by
  simp only [Family.release]
  split <;> rfl

private theorem retry_time {p : Public} (L : Family.Local ep p) (k : Nat) :
    (Family.retry k L).time = L.time := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, release_time, ingest_time]

private theorem sound_process {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds)
    (Q : PayloadId → Time → Prop) (hp : PendingItems L) (hs : SamplesSound Q L)
    (hparts : ∀ e ∈ L.pending, ObjectSound (p := p) Q L.time e.1)
    (ho : ObjectSound (p := p) Q L.time o) :
    let R := Family.process L o ds
    PendingItems R ∧ SamplesSound Q R ∧ ∀ e ∈ R.pending, ObjectSound (p := p) Q L.time e.1 := by
  unfold Family.process
  suffices h : ∀ xs : List (Wire.Object p.n), (∀ x ∈ xs, x ∈ o.parts) →
      ∀ U : Family.Local ep p, U.time = L.time → PendingItems U → SamplesSound Q U →
        (∀ e ∈ U.pending, ObjectSound (p := p) Q L.time e.1) →
        let R := xs.foldl (fun u x => let W := Family.release (Family.ingest u x ds)
          Family.retry W.pending.length W) U
        PendingItems R ∧ SamplesSound Q R ∧ ∀ e ∈ R.pending, ObjectSound (p := p) Q L.time e.1 by
    exact h _ (fun x hx => List.mem_reverse.mp hx) (Family.noteProposals L o.parts ds)
      rfl hp hs hparts
  intro xs
  induction xs with
  | nil => exact fun _ _ _ hp hs hparts => ⟨hp, hs, hparts⟩
  | cons x xs ih =>
    intro hx U ht hp hs hparts
    simp only [List.foldl_cons]
    let W := Family.release (Family.ingest U x ds)
    have hW : SamplesSound Q W := by
      unfold SamplesSound
      rw [samples_release]
      exact samples_ingest_sound U x ds Q hs (ht.symm ▸ ho x (hx x (List.mem_cons_self ..)))
    obtain ⟨hp', hs'⟩ := sound_retry W _ Q ((hp.ingest x ds).release) hW
    refine ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) _ ?_ hp' hs' ?_
    · exact (retry_time W _).trans ((release_time _).trans ((ingest_time ..).trans ht))
    · intro e he
      have he := pending_retry W _ he
      rw [pending_release] at he
      rcases List.mem_append.mp (pending_ingest U x ds he) with h | h
      · exact hparts e h
      · obtain rfl := List.mem_singleton.mp h
        intro o' ho' b hb
        exact ho o' (Obj.Contains.trans (hx x (List.mem_cons_self ..)) ho') b hb

private theorem process_time {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.process L o ds).time = L.time := by
  unfold Family.process
  have hr : (Family.noteProposals L o.parts ds).time = L.time := rfl
  refine List.foldlRecOn (motive := fun (U : Family.Local ep p) => U.time = L.time) _ _ hr ?_
  intro U hu x _
  rwa [retry_time, release_time, ingest_time]

private theorem samples_retry {p : Public} (k : Nat) (L : Family.Local ep p) :
    L.node.ac.observations ⊆ (Family.retry k L).node.ac.observations := by
  classical
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e _
      let U := {L with pending := L.pending.erase e}
      have h := observations_ingest U e.1 e.2
      apply List.Subset.trans _ (ih _)
      rw [samples_release (Family.ingest U e.1 e.2)]
      exact h

private def SeenSamples {p : Public} (L : Family.Local ep p) : Prop :=
  ∀ b, observationObject b ∈ L.seen → ∃ u, (b,u) ∈ L.node.ac.observations

set_option backward.isDefEq.respectTransparency false in
private theorem SeenSamples.ingest {p : Public} {L : Family.Local ep p} (h : SeenSamples L)
    (o : Wire.Object p.n) (ds) : SeenSamples (Family.ingest L o ds) := by
  classical
  intro b hb
  by_cases hold : observationObject b ∈ L.seen
  · obtain ⟨u, hu⟩ := h b hold
    exact ⟨u, observations_ingest L o ds hu⟩
  suffices he : observationObject b = o by
    subst o
    exact ingest_observation L b ds hold
  have hseen : ∀ a ∈ (Family.ingest L o ds).seen, a = o ∨ a ∈ L.seen := by
    intro a
    unfold Family.ingest
    dsimp only
    split
    · exact fun ha => Or.inr ha
    split
    · exact fun ha => Or.inr ha
    split
    · exact fun ha => Or.inr ha
    split
    · exact fun ha => Or.inr ha
    split
    next => split <;> exact fun ha => List.mem_cons.mp ha
    next => split <;> exact fun ha => List.mem_cons.mp ha
    next => exact fun ha => List.mem_cons.mp ha
    next i _ =>
      split
      next k s digest _ _ =>
        split
        · have go (U : Family.Local ep p) (hU : U.seen = o :: L.seen)
              (c : Prop) [Decidable c] (cs : List (Nat × PaymentEvidence p.n))
              (rs : List (Bid p.n × Nat)) :
              ∀ x ∈ (if c then {U with certificates := cs, reservations := rs} else U).seen,
                x = o ∨ x ∈ L.seen := by
            split <;> exact fun _ hx => List.mem_cons.mp (hU ▸ hx)
          exact @go _ rfl _ (Classical.propDecidable _) _ _ a
        · exact fun ha => List.mem_cons.mp ha
      next => exact fun ha => List.mem_cons.mp ha
  exact (hseen _ hb).resolve_right hold

private theorem SeenSamples.admit {p : Public} {L : Family.Local ep p} (h : SeenSamples L)
    (b : PayloadId) (ds) :
    ∃ u, (b,u) ∈ (Family.ingest L (observationObject b) ds).node.ac.observations := by
  classical
  by_cases hb : observationObject b ∈ L.seen
  · obtain ⟨u, hu⟩ := h b hb
    exact ⟨u, observations_ingest L _ ds hu⟩
  · exact ingest_observation L b ds hb

private theorem SeenSamples.keep {p : Public} {L U : Family.Local ep p} (h : SeenSamples L)
    (hv : U.seen = L.seen) (hs : L.node.ac.observations ⊆ U.node.ac.observations) :
    SeenSamples U := fun b hb => (h b (hv ▸ hb)).imp fun _ hu => hs hu

private theorem SeenSamples.release {p : Public} {L : Family.Local ep p} (h : SeenSamples L) :
    SeenSamples (Family.release L) := by
  apply h.keep
  · simp only [Family.release]
    split <;> rfl
  · rw [samples_release]

private theorem SeenSamples.retry {p : Public} {L : Family.Local ep p} (h : SeenSamples L)
    (k : Nat) : SeenSamples (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      have h' : SeenSamples {L with pending := L.pending.erase e} := h
      exact ih ((h'.ingest _ _).release)

private theorem SeenSamples.process {p : Public} {L : Family.Local ep p} (h : SeenSamples L)
    (o : Wire.Object p.n) (ds) : SeenSamples (Family.process L o ds) := by
  unfold Family.process
  have hr : SeenSamples (Family.noteProposals L o.parts ds) := h
  refine List.foldlRecOn (motive := SeenSamples) _ _ hr ?_
  intro U hu x _
  exact (hu.ingest x ds).release.retry _

private theorem samples_ingest_release {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds) : L.node.ac.observations ⊆
      (Family.release (Family.ingest L o ds)).node.ac.observations := by
  rw [samples_release]
  exact observations_ingest L o ds

private theorem SeenSamples.process_mem {p : Public} {L : Family.Local ep p} (h : SeenSamples L)
    (o : Wire.Object p.n) (ds) (b : PayloadId) (hb : observationObject b ∈ o.parts) :
    ∃ u, (b,u) ∈ (Family.process L o ds).node.ac.observations := by
  classical
  unfold Family.process
  let f := fun (U : Family.Local ep p) (x : Wire.Object p.n) =>
    let W := Family.release (Family.ingest U x ds)
    Family.retry W.pending.length W
  let R := Family.noteProposals L o.parts ds
  have hr : SeenSamples R := h
  change ∃ u, (b,u) ∈ (o.parts.reverse.foldl f R).node.ac.observations
  have mono (xs : List (Wire.Object p.n)) (U : Family.Local ep p) :
      U.node.ac.observations ⊆ (xs.foldl f U).node.ac.observations := by
    induction xs generalizing U with
    | nil => exact List.Subset.refl _
    | cons x xs ih =>
      let Z := Family.release (Family.ingest U x ds)
      exact List.Subset.trans (samples_ingest_release U x ds)
        (List.Subset.trans (samples_retry Z.pending.length Z) (ih (f U x)))
  have hb' : observationObject b ∈ o.parts.reverse := List.mem_reverse.mpr hb
  suffices go : ∀ (xs : List (Wire.Object p.n)) (U : Family.Local ep p),
      SeenSamples U → observationObject b ∈ xs →
      ∃ u, (b,u) ∈ (xs.foldl f U).node.ac.observations from go _ R hr hb'
  intro xs
  induction xs with
  | nil => intro U _ hb'; cases hb'
  | cons x xs ih =>
    intro U hU hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · obtain ⟨u, hu⟩ := hU.admit b ds
      let Z := Family.ingest U (observationObject b) ds
      have hz : (b,u) ∈ (Family.release Z).node.ac.observations := (samples_release Z).symm ▸ hu
      exact ⟨u, mono xs _ (samples_retry _ (Family.release Z) hz)⟩
    · exact ih _ ((hU.ingest x ds).release.retry _) hb'

set_option backward.isDefEq.respectTransparency false in
private theorem SeenSamples.recordOwn {p : Public} {L : Family.Local ep p} (h : SeenSamples L)
    (o : Wire.Object p.n) (ds) : SeenSamples (Family.recordOwn L o ds) := by
  classical
  let R := Family.noteProposals L [o] ds
  have hr : SeenSamples R := h
  let W := Family.release (Family.ingest R o ds)
  have hU : SeenSamples (Family.retry (if L.atTick then 0 else W.pending.length) W) :=
    (hr.ingest o ds).release.retry _
  simp only [Family.recordOwn]
  split
  next P _ =>
    generalize Family.retry (if L.atTick then 0 else W.pending.length) W = U at hU ⊢
    split
    · have hV := observations_onMessage U (.observation ⟨P.slot, P.root, P.payload⟩)
      exact (hU.keep (U := Family.publish U none (Goldilocks.Node.onMessage U.key U.node U.time
        (.observation ⟨P.slot, P.root, P.payload⟩))) rfl hV).retry _
    · exact hU
  next => exact hU

private theorem SeenSamples.act {p : Public} {L : Family.Local ep p} (h : SeenSamples L)
    (d : Duty) : SeenSamples (Family.act L d).1 := by
  have ho := observations_act L d
  cases d with
  | release => exact h.release
  | retry => exact h.retry _
  | receive t =>
    let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      Family.process U e.1 e.2
    suffices ∀ (xs : List (Wire.Object p.n × List (Wire.Item p.n × Nat))) U,
        SeenSamples U → SeenSamples (xs.foldl f U) from
      this L.inbox {L with time := t, inbox := []} h
    intro xs
    induction xs with
    | nil => exact fun _ hU => hU
    | cons e xs ih => exact fun U hU => ih _ (hU.process e.1 e.2)
  | tick t => exact h.keep rfl ho
  | offer s => simp only [Family.act]; split <;> exact h
  | propose s =>
    apply h.keep _ ho
    simp only [Family.act]
    split <;> rfl
  | attest =>
    apply h.keep _ ho
    simp only [Family.act]
    split
    · rfl
    split
    · rfl
    · split <;> rfl

private theorem seenSamples_atCut (ρ : Run (epbsFamily ep) E) (v : V) (i : Nat) :
    SeenSamples (Reads.atCut ⟨E, ρ⟩ v i) := by
  let Q : Family.Local ep (pubOf E) → Prop := SeenSamples
  induction i with
  | zero => intro _ h; cases h
  | succ i ih =>
    change Q (ρ.stateBefore (i + 1) v).st
    cases he : ρ.events[i]? with
    | none =>
      have hlen := List.getElem?_eq_none_iff.mp he
      have htake : ρ.events.take (i + 1) = ρ.events.take i :=
        (List.take_of_length_le (hlen.trans (Nat.le_succ i))).trans
          (List.take_of_length_le hlen).symm
      exact (congrArg (fun es => Q (es.foldl ρ.step ρ.initWorld v).st) htake).mpr ih
    | some e =>
      rw [ρ.stateBefore_succ he]
      cases e with
      | tick w t =>
        by_cases hw : v = w
        · subst w
          rw [Run.step, Function.update_self]
          exact ρ.tick_invariant Q _ _ _ (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        · rw [Run.step, Function.update_of_ne hw]; exact ih
      | deliver w o t =>
        by_cases hw : v = w
        · subst w
          rw [Run.step, Function.update_self]
          have hpre : Q ((protoOf (epbsFamily ep) E).process (ρ.stateBefore i v).st o
              (digests ρ.hash o)) := ih
          exact ρ.deliver_invariant Q _ _ _ _ (fun _ d _ h => h.act d)
            (fun _ x ds _ h => h.recordOwn x ds) hpre
        · rw [Run.step, Function.update_of_ne hw]; exact ih
      | restart w t =>
        by_cases hw : v = w
        · subst w
          rw [Run.step, Function.update_self]; exact ih
        · rw [Run.step, Function.update_of_ne hw]; exact ih

private theorem SeenSamples.receive {p : Public} {L : Family.Local ep p} (h : SeenSamples L)
    (t : Time) (b : PayloadId) (o : Wire.Object p.n) (ds) (ho : (o, ds) ∈ L.inbox)
    (hb : observationObject b ∈ o.parts) :
    ∃ u, (b,u) ∈ (Family.act L (.receive t)).1.node.ac.observations := by
  let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
    Family.process U e.1 e.2
  let U := {L with time := t, inbox := []}
  have mono (xs : List (Wire.Object p.n × List (Wire.Item p.n × Nat))) (W : Family.Local ep p) :
      W.node.ac.observations ⊆ (xs.foldl f W).node.ac.observations := by
    induction xs generalizing W with
    | nil => exact List.Subset.refl _
    | cons x xs ih =>
      have hp (A : Family.Local ep p) (y : Wire.Object p.n) (hs) :
          A.node.ac.observations ⊆ (Family.process A y hs).node.ac.observations := by
        unfold Family.process
        let R := Family.noteProposals A y.parts hs
        have hr : A.node.ac.observations ⊆ R.node.ac.observations := List.Subset.refl _
        refine List.foldlRecOn (motive := fun (U : Family.Local ep p) =>
          A.node.ac.observations ⊆ U.node.ac.observations) _ _ hr ?_
        intro U hU z _
        exact fun _ h => samples_retry _ _ (samples_ingest_release U z hs (hU h))
      exact List.Subset.trans (hp W x.1 x.2) (ih _)
  change ∃ u, (b,u) ∈ (L.inbox.foldl f U).node.ac.observations
  suffices ∀ xs W, (o, ds) ∈ xs → SeenSamples W →
      ∃ u, (b,u) ∈ (List.foldl f W xs).node.ac.observations from this L.inbox U ho h
  intro xs
  induction xs with
  | nil => intro _ hx; cases hx
  | cons x xs ih =>
    intro W hx hW
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨u, hu⟩ := hW.process_mem o ds b hb
      exact ⟨u, mono xs _ hu⟩
    · exact ih _ hx (hW.process x.1 x.2)

set_option backward.isDefEq.respectTransparency false in
theorem samples_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    L.node.ac.observations ⊆ (Family.recordOwn L o ds).node.ac.observations := by
  classical
  let L' := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest L' o ds)
  let R := Family.retry (if L.atTick then 0 else U.pending.length) U
  have h : L.node.ac.observations ⊆ R.node.ac.observations :=
    List.Subset.trans (samples_ingest_release L' o ds) (samples_retry _ U)
  simp only [Family.recordOwn]
  cases o.msg with
  | item _ => exact h
  | data a =>
    cases a with
    | ac m =>
      cases m <;> try exact h
      rename_i e
      let W := Family.publish R none (Goldilocks.Node.onMessage R.key R.node R.time
        (.observation ⟨e.slot, e.root, e.payload⟩))
      change L.node.ac.observations ⊆
        (if e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
            (∃ B u, (B, u) ∈ R.node.ac.blocks ∧ e.Binds B id) then
          Family.retry (if L.atTick then 0 else W.pending.length) W else R).node.ac.observations
      by_cases hg : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
          (∃ B u, (B, u) ∈ R.node.ac.blocks ∧ e.Binds B id)
      · rw [ite_eq_left hg]
        exact List.Subset.trans h
          (List.Subset.trans (observations_onMessage R _) (samples_retry _ W))
      · rw [ite_eq_right hg]
        exact h
    | fg _ => exact h
    | forwarded | forward _ | messageForward _ _ => exact h

set_option backward.isDefEq.respectTransparency false in
theorem recordOwn_sample {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds)
    (P : Envelope p.n) (hm : o.msg = .data (.ac (.envelope P)))
    (hkey : P.signer = L.key) (hauth : Wire.authentic o (.envelope P))
    (hbind : let U := Family.release (Family.ingest L o ds)
      ∃ B u, (B, u) ∈ (Family.retry (if L.atTick then 0 else U.pending.length) U).node.ac.blocks ∧
        P.Binds B id) :
    ∃ u, (envelopePayload P,u) ∈ (Family.recordOwn L o ds).node.ac.observations := by
  classical
  let U := Family.release (Family.ingest L o ds)
  let R := Family.retry (if L.atTick then 0 else U.pending.length) U
  let b := envelopePayload P
  let W := Family.publish R none (Goldilocks.Node.onMessage R.key R.node R.time (.observation b))
  have hg : P.signer = L.key ∧ Wire.authentic o (.envelope P) ∧
      ∃ B u, (B,u) ∈ R.node.ac.blocks ∧ P.Binds B id := ⟨hkey, hauth, hbind⟩
  have hr : Family.noteProposals L [o] ds = L := by
    cases ha : o.auth with
    | none => simp only [Family.noteProposals, List.foldl_cons, List.foldl_nil, hm, ha]; rfl
    | signed k role =>
      cases role <;>
        simp only [Family.noteProposals, List.foldl_cons, List.foldl_nil, hm, ha] <;> rfl
  have hw : Family.recordOwn L o ds =
      Family.retry (if L.atTick then 0 else W.pending.length) W := by
    unfold Family.recordOwn
    dsimp only
    rw [hr, hm]
    dsimp only
    rw [ite_eq_left hg]
    unfold W b
    rw [envelopePayload_eq]
  rw [hw]
  rcases record_sample R b with ⟨u, hu⟩ | hu
  · exact ⟨u, samples_retry _ W (observations_onMessage R (.observation b) hu)⟩
  · exact ⟨R.time, samples_retry _ W hu⟩

set_option backward.isDefEq.respectTransparency false in
private theorem proposed_self_digest {p : Public} (L : Family.Local ep p) (s : Nat)
    (i : Wire.Item p.n) (cs : List (Wire.Object p.n))
    (hk : L.node.ac.proposerKey = L.key)
    (hi : (.item i, cs) ∈ (Family.act L (.propose s)).2)
    (hb : i.header.bid.builder = L.key) : i.input = i.header.bid.digest := by
  classical
  let sp := Family.params L
  let A := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let a := AC.proposal sp A Φ L.time
  have hr : (Goldilocks.Node.acProposal L.node L.time).2.2 = a.2 := rfl
  simp only [Family.act, hr] at hi
  have hjoined : AC.joined sp A L.time := by
    by_contra hn
    have he : a.2 = none := by simp only [a, AC.proposal, hn, not_false_eq_true, ↓reduceIte]
    rw [he] at hi
    exact List.not_mem_nil hi
  simp only [a, AC.proposal, hjoined, not_true_eq_false, ↓reduceIte,
    List.mem_singleton, Prod.mk.injEq, Msg.item.injEq] at hi
  obtain ⟨rfl, _⟩ := hi
  let bids := A.offers.filter fun b => b.slot = sp.slot L.time ∧ b.builder ≠ A.proposerKey
  let own : Bid p.n := ⟨sp.slot L.time, A.proposerKey, A.input, 0⟩
  change (bids.head?.getD own).builder = L.key at hb
  change A.input = (bids.head?.getD own).digest
  cases he : bids.head? with
  | none => rfl
  | some b =>
    rw [he] at hb
    have hmem : b ∈ bids := List.mem_of_getElem? (by simpa only [List.head?_eq_getElem?] using he)
    exact ((of_decide_eq_true (List.mem_filter.mp hmem).2).2 (hb.trans hk.symm)).elim

private theorem proposerKey_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).proposerKey = A.proposerKey := by
  unfold AC.optimistic
  dsimp only
  split <;> split <;> (try rfl) <;> simp only [AC.record] <;> split <;> rfl

private theorem proposerKey_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.proposerKey = A.proposerKey := by
  unfold AC.tryHead
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rw [proposerKey_optimistic]
  unfold AC.receive
  rfl

private theorem proposerKey_message {p : Public} (L : Family.Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.proposerKey = L.node.ac.proposerKey := by
  change (AC.tryHead _
    (AC.optimistic _ (AC.receive _ (eraseState L.node.ac) _ m) _ _) _ _ _).1.proposerKey = _
  rw (config := {transparency := .default}) [proposerKey_tryHead, proposerKey_optimistic]
  cases m <;> simp only [AC.receive] <;> (first | rfl | split <;> rfl)

private theorem proposerKey_block {p : Public} (L : Family.Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.proposerKey = L.node.ac.proposerKey := by
  classical
  unfold Goldilocks.Node.onBlock
  split <;> try rfl
  split <;> try rfl
  change (AC.tryHead _
    (AC.optimistic _ (if _ then eraseState L.node.ac else _) _ _) _ _ _).1.proposerKey = _
  rw (config := {transparency := .default}) [proposerKey_tryHead, proposerKey_optimistic]
  split <;> rfl

private theorem proposerKey_tick (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.proposerKey = A.proposerKey := by
  have hr (s : Nat) : (AC.regular sp A Φ t s).proposerKey = A.proposerKey := by
    unfold AC.regular
    dsimp only
    split <;> (try rfl)
    split <;> (try rfl)
    unfold AC.record
    split <;> rfl
  unfold AC.tick
  dsimp only
  split <;> try rfl
  split
  · exact proposerKey_tryHead ..
  split <;> try rfl
  split <;> dsimp only [AC.receive] <;> split <;> first | rfl | exact hr _

private def localProposer {p : Public} (L : Family.Local ep p) : Fin p.n := L.node.ac.proposerKey

set_option backward.isDefEq.respectTransparency false in
private theorem proposerKey_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    localProposer (Family.ingest L o ds) = localProposer L := by
  classical
  unfold Family.ingest
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  next =>
    split
    · exact proposerKey_message ..
    · rfl
  next => split <;> rfl
  next => rfl
  next =>
    rename_i i _
    split
    next =>
      rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let W : Family.Local ep p := {L with
          seen := o :: L.seen, relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        generalize hU :
          Family.publish W (some o) (Goldilocks.Node.onBlock W.key W.node W.time B) = U
        have he : localProposer U = localProposer L := by
          rw [← hU]
          exact proposerKey_block W B
        split <;> exact he
      · rfl
    next => rfl

private theorem proposerKey_release {p : Public} (L : Family.Local ep p) :
    localProposer (Family.release L) = localProposer L := by
  simp only [Family.release]
  split <;> rfl

private theorem proposerKey_retry {p : Public} (L : Family.Local ep p) (k : Nat) :
    localProposer (Family.retry k L) = localProposer L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, proposerKey_release, proposerKey_ingest]
      rfl

private theorem proposerKey_process {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    localProposer (Family.process L o ds) = localProposer L := by
  unfold Family.process
  have hr : localProposer (Family.noteProposals L o.parts ds) = localProposer L := rfl
  refine List.foldlRecOn (motive := fun U => localProposer U = localProposer L) _ _ hr ?_
  intro U hu x _
  rwa [proposerKey_retry, proposerKey_release, proposerKey_ingest]

private def ProposerKey {p : Public} (L : Family.Local ep p) : Prop :=
  localProposer L = L.key

set_option backward.isDefEq.respectTransparency false in
private theorem ProposerKey.recordOwn {p : Public} {L : Family.Local ep p} (h : ProposerKey L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    ProposerKey (Family.recordOwn L o ds) := by
  have hr : (Family.recordOwn L o ds).key = L.key :=
    congrArg Prod.fst (Family.recordOwn_key_time L o ds)
  unfold ProposerKey
  rw [hr]
  let R := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  let U := Family.retry (if L.atTick then 0 else R.pending.length) R
  have hR : localProposer U = L.key := by
    unfold U
    rw [proposerKey_retry, proposerKey_release, proposerKey_ingest]
    exact h
  simp only [Family.recordOwn]
  cases hm : o.msg with
  | item _ => exact hR
  | data a =>
    cases a with
    | fg | forwarded | forward | messageForward => exact hR
    | ac m =>
      cases m <;> try exact hR
      rename_i e
      let m := Message.observation (n := p.n) ⟨e.slot,e.root,e.payload⟩
      let W := Family.publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hW : localProposer (Family.retry (if L.atTick then 0 else W.pending.length) W) = L.key :=
        (proposerKey_retry W _).trans ((proposerKey_message U m).trans hR)
      by_cases hg : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
          (∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id)
      · exact (congrArg localProposer (ite_eq_left hg)).trans hW
      · exact (congrArg localProposer (ite_eq_right hg)).trans hR

set_option backward.isDefEq.respectTransparency false in
private theorem ProposerKey.act {p : Public} {L : Family.Local ep p} (h : ProposerKey L)
    (d : Duty) : ProposerKey (Family.act L d).1 := by
  unfold ProposerKey
  have hk : (Family.act L d).1.key = L.key := congrArg Prod.fst (Family.act_key_time L d)
  rw [hk]
  cases d with
  | receive t =>
    let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      Family.process U e.1 e.2
    change localProposer (L.inbox.foldl f {L with time := t, inbox := []}) = L.key
    exact List.foldlRecOn (motive := fun U => localProposer U = L.key) L.inbox f
      (b := {L with time := t, inbox := []}) (show localProposer L = L.key from h)
      (fun U hU e _ => (proposerKey_process U e.1 e.2).trans hU)
  | release => exact (proposerKey_release L).trans h
  | retry => exact (proposerKey_retry L _).trans h
  | offer s => simp only [Family.act]; split <;> exact h
  | tick t => exact (proposerKey_tick (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).trans h
  | propose =>
    have hp : (Goldilocks.Node.acProposal L.node L.time).1.ac.proposerKey =
        L.node.ac.proposerKey := by
      change (AC.proposal (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.proposerKey = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    split <;> exact hp.trans h
  | attest =>
    by_cases hg : ¬ (Family.params L).toParams.IsPublic L.time
    · simpa only [Family.act, ite_eq_left hg] using (show localProposer L = L.key from h)
    · simp only [Family.act, ite_eq_right hg]
      cases (Goldilocks.Node.acToFG L.node L.time).2.2 with
      | none => exact h
      | some B =>
        dsimp only
        cases (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B <;> exact h

theorem proposal_key_at_release {r : (epbsSystem ep V).Run} {i s : Nat}
    (w : V) (hpos : 0 < s) (htick : r.2.events[i]? = some (.tick w (4 * r.1.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    it.header.bid.builder = r.2.ownKey w → it.input = it.header.bid.digest := by
  let Q : Family.Local ep (pubOf r.1) → Prop := fun L =>
    ProposerKey L ∧ L.key = r.2.ownKey w
  have ha (L) (d) (h : Q L) : Q (Family.act L d).1 :=
    ⟨h.1.act d, (congrArg Prod.fst (Family.act_key_time L d)).trans h.2⟩
  have hr (L) (x) (ds) (h : Q L) : Q (Family.recordOwn L x ds) :=
    ⟨h.1.recordOwn x ds, (congrArg Prod.fst (Family.recordOwn_key_time L x ds)).trans h.2⟩
  have hcut : ∀ j, Q (Reads.atCut r w j) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      unfold Reads.atCut at ih ⊢
      cases he : r.2.events[j]? with
      | none =>
        simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
          using ih
      | some e =>
        rw [r.2.stateBefore_succ he]
        by_cases hw : e.node = w
        · cases e with
          | tick x t =>
            change x = w at hw
            subst x
            simp only [Run.step, Function.update_self]
            exact r.2.tick_invariant Q _ w t (fun L d _ => ha L d)
              (fun L x ds _ => hr L x ds) ih
          | deliver x o t =>
            change x = w at hw
            subst x
            simp only [Run.step, Function.update_self]
            exact r.2.deliver_invariant Q _ w o t (fun L d _ => ha L d)
              (fun L x ds _ => hr L x ds) ih
          | restart x t =>
            change x = w at hw
            subst x
            simp only [Run.step, Function.update_self]
            exact ih
        · cases e <;> simp only [Event.node] at hw <;>
            simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih
  obtain ⟨L, _, ⟨cs, hc, _⟩, _, _, hL⟩ := released_item_propose hpos htick ho hm
  have h := hL Q ha hr (fun _ _ _ h => h) (hcut i)
  intro hb
  exact proposed_self_digest L s it cs h.1 hc (hb.trans h.2.symm)

/-- Locally offered bytes agree with the digest of the bid that advertised them. -/
def OfferedDigest {p : Public} (L : Family.Local ep p) : Prop :=
  ∀ x ∈ L.offered, x.2 = x.1.digest

theorem offeredDigest_iff {p : Public} (L : Family.Local ep p) :
    OfferedDigest L ↔ ∀ x ∈ L.offered, x.2 = x.1.digest := by rfl

theorem OfferedDigest.lookup {p : Public} {L : Family.Local ep p} (h : OfferedDigest L)
    {b : Bid p.n} {data : Nat} (hb : L.offered.lookup b = some data) : data = b.digest := by
  obtain ⟨xs, ys, hL, _⟩ := List.lookup_eq_some_iff.mp hb
  exact h (b, data) (hL ▸ List.mem_append_right xs List.mem_cons_self)

theorem offered_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).offered = L.offered := by
  unfold Family.ingest
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  next => split <;> rfl
  next => split <;> rfl
  next => rfl
  next =>
    split
    next =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have he : U.offered = L.offered := by rw [← hU]; rfl
        split <;> exact he
      · rfl
    next => rfl

theorem offered_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).offered = L.offered := by
  simp only [Family.release]
  split <;> rfl

private theorem offered_retry {p : Public} (L : Family.Local ep p) (k : Nat) :
    (Family.retry k L).offered = L.offered := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, offered_release, offered_ingest]

private theorem offered_process {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.process L o ds).offered = L.offered := by
  unfold Family.process
  have hr : (Family.noteProposals L o.parts ds).offered = L.offered := rfl
  refine List.foldlRecOn (motive := fun (U : Family.Local ep p) => U.offered = L.offered) _ _ hr ?_
  intro U hu x _
  rwa [offered_retry, offered_release, offered_ingest]

theorem OfferedDigest.recordOwn {p : Public} {L : Family.Local ep p} (h : OfferedDigest L)
    (o : Wire.Object p.n) (ds) : OfferedDigest (Family.recordOwn L o ds) := by
  let R := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hr : (Family.retry (if L.atTick then 0 else R.pending.length) R).offered = L.offered := by
    rw [offered_retry, offered_release, offered_ingest]
    rfl
  have he : (Family.recordOwn L o ds).offered = L.offered := by
    unfold Family.recordOwn
    dsimp only
    split
    next =>
      generalize Family.retry (if L.atTick then 0 else R.pending.length) R = U at hr ⊢
      split
      · rw [offered_retry]; exact hr
      · exact hr
    all_goals exact hr
  intro x hx
  exact h x (he ▸ hx)

theorem OfferedDigest.act {p : Public} {L : Family.Local ep p} (h : OfferedDigest L)
    (d : Duty) : OfferedDigest (Family.act L d).1 := by
  cases d with
  | receive t =>
    intro x hx
    apply h x
    let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      Family.process U e.1 e.2
    change x ∈ (L.inbox.foldl f {L with time := t, inbox := []}).offered at hx
    have he := List.foldlRecOn (motive := fun U : Family.Local ep p => U.offered = L.offered)
      L.inbox f (b := {L with time := t, inbox := []}) rfl
      (fun U hU (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) _ =>
        (offered_process U e.1 e.2).trans hU)
    exact he ▸ hx
  | release => exact fun x hx => h x (offered_release L ▸ hx)
  | retry => exact fun x hx => h x (offered_retry L _ ▸ hx)
  | offer s =>
    simp only [Family.act]
    split
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact h x hx
    · exact h
  | tick => exact h
  | propose => simp only [Family.act]; split <;> exact h
  | attest =>
    simp only [Family.act]
    split <;> (try exact h); split <;> (try exact h); split <;> exact h

private theorem offeredDigest_atCut (ρ : Run (epbsFamily ep) E) (v : V) (i : Nat) :
    OfferedDigest (Reads.atCut ⟨E, ρ⟩ v i) := by
  let Q : Family.Local ep (pubOf E) → Prop := OfferedDigest
  induction i with
  | zero => intro _ h; cases h
  | succ i ih =>
    change Q (ρ.stateBefore (i + 1) v).st
    cases he : ρ.events[i]? with
    | none =>
      have hlen := List.getElem?_eq_none_iff.mp he
      have htake : ρ.events.take (i + 1) = ρ.events.take i :=
        (List.take_of_length_le (hlen.trans (Nat.le_succ i))).trans
          (List.take_of_length_le hlen).symm
      exact (congrArg (fun es => Q (es.foldl ρ.step ρ.initWorld v).st) htake).mpr ih
    | some e =>
      rw [ρ.stateBefore_succ he]
      cases e with
      | tick w t =>
        by_cases hw : v = w
        · subst w
          rw [Run.step, Function.update_self]
          exact ρ.tick_invariant Q _ _ _ (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        · rw [Run.step, Function.update_of_ne hw]; exact ih
      | deliver w o t =>
        by_cases hw : v = w
        · subst w
          rw [Run.step, Function.update_self]
          exact ρ.deliver_invariant Q _ _ _ _ (fun _ d _ h => h.act d)
            (fun _ x ds _ h => h.recordOwn x ds) ih
        · rw [Run.step, Function.update_of_ne hw]; exact ih
      | restart w t =>
        by_cases hw : v = w
        · subst w
          rw [Run.step, Function.update_self]; exact ih
        · rw [Run.step, Function.update_of_ne hw]; exact ih

private theorem releaseAll_samples {p : Public} {F : Protocol p Output}
    (hash : F.Item → Nat) (k : Fin p.n) (samples : F.State → List (PayloadId × Time))
    (b : F.Object → Option PayloadId)
    (keep : ∀ L o, samples L ⊆ samples (F.recordOwn L o (digests hash o)))
    (nd : Model.Node F) (cs : List F.Object)
    (ready : ∀ U : Model.Node F, samples nd.st ⊆ samples U.st → ∀ o ∈ cs, ∀ P,
      b o = some P → ∃ u, (P,u) ∈ samples (F.recordOwn U.st o (digests hash o))) :
    let out := releaseAll F hash k nd cs
    samples nd.st ⊆ samples out.1.st ∧
      ∀ o ∈ out.2, ∀ P, b o = some P → ∃ u, (P,u) ∈ samples out.1.st := by
  induction cs generalizing nd with
  | nil => exact ⟨List.Subset.refl _, fun _ h => (List.not_mem_nil h).elim⟩
  | cons c cs ih =>
    unfold releaseAll
    split
    · let U : Model.Node F := ⟨F.recordOwn nd.st c (digests hash c), nd.seen ++ [c]⟩
      have hkeep := keep nd.st c
      have hrec := ih U (fun W hW o ho P hp =>
        ready W (List.Subset.trans hkeep hW) o (List.mem_cons_of_mem _ ho) P hp)
      refine ⟨List.Subset.trans hkeep hrec.1, fun o ho P hp => ?_⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · obtain ⟨u, hu⟩ := ready nd (List.Subset.refl _) o List.mem_cons_self P hp
        exact ⟨u, hrec.1 hu⟩
      · exact hrec.2 o ho P hp
    · exact ih nd (fun U hU o ho => ready U hU o (List.mem_cons_of_mem _ ho))

set_option backward.isDefEq.respectTransparency false in
theorem new_queued_envelope_binds {p : Public} (L : Family.Local ep p)
    (P : Envelope p.n) (cs : List (Wire.Object p.n))
    (hself : ∀ B u, (B, u) ∈ L.node.ac.blocks → B.proposer = L.key →
      B.acPayload.bid.builder = L.key → B.parent.isSome = true → B.input = B.acPayload.bid.digest)
    (hoffer : ∀ b data, L.offered.lookup b = some data → data = b.digest)
    (hnew : (.data (.ac (.envelope P)), cs) ∉ L.outbox)
    (hout : (.data (.ac (.envelope P)), cs) ∈ (Family.release L).outbox) :
    P.signer = L.key ∧ ∃ B u, (B, u) ∈ L.node.ac.blocks ∧ P.Binds B id := by
  classical
  simp only [Family.release] at hout
  split at hout
  · exact (hnew hout).elim
  rename_i B hchosen
  rcases List.mem_append.mp hout with hout | hout
  · exact (hnew hout).elim
  have ho := List.mem_singleton.mp hout
  injection ho with hm hc
  injection hm with hb
  injection hb with hp
  injection hp with hp'
  subst P
  split at hchosen
  · contradiction
  have hB := List.mem_filter.mp (List.mem_of_find?_eq_some hchosen)
  obtain ⟨⟨D,u⟩, hD, rfl⟩ := List.mem_map.mp hB.1
  have hf := hB.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  have hk : D.acPayload.bid.builder = L.key := hf.1.1
  refine ⟨rfl, D, u, hD, hk.symm, hf.1.2.symm, rfl, ?_⟩
  simp only [id_eq]
  by_cases hs : D.proposer = L.key
  · rw (config := {transparency := .default}) [ite_eq_left hs]
    exact hself D u hD hs hk hf.2
  · rw (config := {transparency := .default}) [ite_eq_right hs]
    have hel := List.find?_some hchosen
    simp only [decide_eq_true_eq] at hel
    rw (config := {transparency := .default}) [ite_eq_right hs] at hel
    cases hlook : L.offered.lookup D.acPayload.bid with
    | none => simp [hlook] at hel
    | some data => exact hoffer _ data hlook

set_option backward.isDefEq.respectTransparency false in
private theorem sound_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds)
    (Q : PayloadId → Time → Prop) (hp : PendingItems L) (hs : SamplesSound Q L)
    (hparts : ∀ e ∈ L.pending, ObjectSound (p := p) Q L.time e.1)
    (ho : ObjectSound (p := p) Q L.time o)
    (he : ∀ P, o.msg = .data (.ac (.envelope P)) → Q (envelopePayload P) L.time) :
    let R := Family.recordOwn L o ds
    R.time = L.time ∧ PendingItems R ∧ SamplesSound Q R ∧
      ∀ e ∈ R.pending, ObjectSound (p := p) Q L.time e.1 := by
  classical
  let L' := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest L' o ds)
  let k := if L.atTick then 0 else U.pending.length
  let R := Family.retry k U
  have hp0 : PendingItems L' := hp
  have hU : SamplesSound Q U := by
    unfold SamplesSound
    rw [samples_release]
    exact samples_ingest_sound L' o ds Q hs (ho o (Obj.Contains.refl _))
  obtain ⟨hp', hs'⟩ := sound_retry U k Q ((hp0.ingest o ds).release) hU
  have ht : R.time = L.time :=
    (retry_time ..).trans ((release_time ..).trans (ingest_time ..))
  have hRp : ∀ e ∈ R.pending, ObjectSound (p := p) Q L.time e.1 := by
    intro e h
    have h := pending_retry U _ h
    rw [pending_release] at h
    rcases List.mem_append.mp (pending_ingest L' o ds h) with h | h
    · exact hparts e h
    · obtain rfl := List.mem_singleton.mp h
      exact ho
  simp only [Family.recordOwn]
  split
  next P hm =>
    let W := Family.publish R none (Goldilocks.Node.onMessage R.key R.node R.time
      (.observation ⟨P.slot, P.root, P.payload⟩))
    let g := P.signer = L.key ∧ Wire.authentic o (.envelope P) ∧
      ∃ B u, (B,u) ∈ R.node.ac.blocks ∧ P.Binds B id
    by_cases hg : g
    · rw [ite_eq_left hg]
      have hW : SamplesSound Q W := by
        intro b t hb
        by_cases hold : (b,t) ∈ R.node.ac.observations
        · exact hs' b t hold
        obtain ⟨h, rfl⟩ := new_sample_message R
          (.observation ⟨P.slot, P.root, P.payload⟩) b t hb hold
        obtain rfl := Message.observation.inj h
        rw [ht, ← envelopePayload_eq P]
        exact he P hm
      obtain ⟨hpW, hsW⟩ := sound_retry W (if L.atTick then 0 else W.pending.length) Q hp' hW
      exact ⟨(retry_time W _).trans ht, hpW, hsW, fun e h => hRp e (pending_retry W _ h)⟩
    · rw [ite_eq_right hg]
      exact ⟨ht, hp', hs', hRp⟩
  next => exact ⟨ht, hp', hs', hRp⟩

private theorem sound_receive {p : Public} (L : Family.Local ep p) (t : Time)
    (Q : PayloadId → Time → Prop) (hi : PendingItems L) (hs : SamplesSound Q L)
    (hp : ∀ e ∈ L.pending ++ L.inbox, ObjectSound (p := p) Q t e.1) :
    let U := (Family.act L (.receive t)).1
    U.time = t ∧ PendingItems U ∧ SamplesSound Q U ∧
      ∀ e ∈ U.pending, ObjectSound (p := p) Q t e.1 := by
  simp only [Family.act]
  suffices h : ∀ (xs : List (Wire.Object p.n × List (Wire.Item p.n × Nat)))
      (U : Family.Local ep p), U.time = t → PendingItems U → SamplesSound Q U →
      (∀ e ∈ U.pending, ObjectSound (p := p) Q t e.1) →
      (∀ e ∈ xs, ObjectSound (p := p) Q t e.1) →
      let R := xs.foldl (fun u (o, ds) => Family.process u o ds) U
      R.time = t ∧ PendingItems R ∧ SamplesSound Q R ∧
        ∀ e ∈ R.pending, ObjectSound (p := p) Q t e.1 by
    exact h L.inbox {L with time := t, inbox := []} rfl hi hs
      (fun e he => hp e (List.mem_append_left _ he))
      (fun e he => hp e (List.mem_append_right _ he))
  intro xs
  induction xs with
  | nil => exact fun _ ht hp hs hparts _ => ⟨ht, hp, hs, hparts⟩
  | cons e xs ih =>
    intro U ht hp hs hparts he
    simp only [List.foldl_cons]
    obtain ⟨hp', hs', hparts'⟩ := sound_process U e.1 e.2 Q hp hs
      (ht.symm ▸ hparts) (ht.symm ▸ he e (List.mem_cons_self ..))
    exact ih _ ((process_time ..).trans ht) hp' hs' (ht ▸ hparts')
      (fun x hx => he x (List.mem_cons_of_mem _ hx))

private theorem samples_tick_eq {p : Public} (L : Family.Local ep p) (t : Time) :
    (Family.act L (.tick t)).1.node.ac.observations = L.node.ac.observations := by
  let sp := Family.params L
  let A := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change (AC.tick sp A Φ t L.key).1.observations = A.observations
  have hr : (AC.regular sp A Φ t (sp.slot t - 1)).observations = A.observations := by
    unfold AC.regular AC.record
    dsimp only
    split <;> (try split_ifs) <;> rfl
  simp only [AC.tick]
  split
  · rfl
  split
  · exact samples_tryHead_eq ..
  split
  · split <;> split <;> first | rfl | exact hr
  · rfl

private theorem sound_act {p : Public} (L : Family.Local ep p) (d : Duty)
    (Q : PayloadId → Time → Prop) (hp : PendingItems L) (hs : SamplesSound Q L)
    (hparts : ∀ e ∈ L.pending ++ L.inbox, ObjectSound (p := p) Q L.time e.1)
    (ht : ∀ t, d = .receive t → t = L.time) :
    let U := (Family.act L d).1
    U.time = L.time ∧ PendingItems U ∧ SamplesSound Q U ∧
      ∀ e ∈ U.pending, ObjectSound (p := p) Q L.time e.1 := by
  cases d with
  | receive t =>
    obtain rfl := ht t rfl
    exact sound_receive L L.time Q hp hs hparts
  | release =>
    exact ⟨release_time _, hp.release, fun b t h => hs b t ((samples_release L) ▸ h),
      fun e h => hparts e (List.mem_append_left _ ((pending_release L) ▸ h))⟩
  | retry =>
    obtain ⟨hp', hs'⟩ := sound_retry L L.pending.length Q hp hs
    exact ⟨retry_time L _, hp', hs', fun e h =>
      hparts e (List.mem_append_left _ (pending_retry L _ h))⟩
  | tick t => exact ⟨rfl, hp, fun b u h => hs b u ((samples_tick_eq L t) ▸ h),
      fun e h => hparts e (List.mem_append_left _ h)⟩
  | offer s =>
    simp only [Family.act]; split <;> exact ⟨rfl, hp, hs,
      fun e h => hparts e (List.mem_append_left _ h)⟩
  | attest =>
    simp only [Family.act]
    split
    · exact ⟨rfl, hp, hs, fun e h => hparts e (List.mem_append_left _ h)⟩
    split
    · exact ⟨rfl, hp, hs, fun e h => hparts e (List.mem_append_left _ h)⟩
    · split <;> exact ⟨rfl, hp, hs, fun e h => hparts e (List.mem_append_left _ h)⟩
  | propose s =>
    have h : (Goldilocks.Node.acProposal L.node L.time).1.ac.observations =
        L.node.ac.observations := by
      change (AC.proposal (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.observations = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    split <;> exact ⟨rfl, hp, (fun b t hb => hs b t (h ▸ hb)),
      fun e he => hparts e (List.mem_append_left _ he)⟩

private theorem samples_of_sources (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (Q : PayloadId → Time → Prop) (mono : ∀ b t u, Q b t → t ≤ u → u ≤ ρ.horizon → Q b u)
    (ownSound : ∀ v o P t, ρ.releases v o t → o.msg = .data (.ac (.envelope P)) →
      Q (envelopePayload P) t)
    (partsSound : ∀ i, ∀ o ∈ ρ.releasesAt i, ∀ x ∈ o.parts, ∀ b,
      x.msg = .data (.ac (.observation b)) → Q b (ρ.cutTime (i + 1)))
    (delSound : ∀ (i : Nat) (v : V) (o : Wire.Object (Fintype.card V)) (t : Time),
      ρ.events[i]? = some (Event.deliver v o t) → ObjectSound (p := pubOf E) Q t o) :
    ∀ v i, i ≤ ρ.events.length → SamplesSound Q (Reads.atCut ⟨E, ρ⟩ v i) := by
  let P (t : Time) (L : Family.Local ep (pubOf E)) := PendingItems L ∧ SamplesSound Q L ∧
    ∀ e ∈ L.pending ++ L.inbox, ObjectSound (p := pubOf E) Q t e.1
  have inv (v : V) (i : Nat) (hi : i ≤ ρ.events.length) :
      P (ρ.cutTime i) (Reads.atCut ⟨E, ρ⟩ v i) := by
    induction i with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ _ h; cases h
      · intro _ h; cases h
    | succ i ih =>
      have hlt : i < ρ.events.length := hi
      have he : ρ.events[i]? = some ρ.events[i] := List.getElem?_eq_getElem hlt
      have hm := (sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, ρ⟩ hv
      have hc : ρ.cutTime i ≤ ρ.cutTime (i+1) := hm.cutTime_mono _ _ (Nat.le_succ i) hi
      obtain ⟨hp, hs, hps⟩ := ih hlt.le
      let nd := ρ.stateBefore i v
      generalize ρ.events[i] = ev at he
      have ht : ρ.cutTime (i+1) = ev.time := by simp only [Run.cutTime, he]
      have hhor := (hv.in_horizon _ (List.mem_of_getElem? he)).2
      have hps' : ∀ e ∈ nd.st.pending ++ nd.st.inbox, ObjectSound (p := pubOf E) Q ev.time e.1 :=
        fun e he x hx b hb => mono _ _ _ (hps e he x hx b hb) (hc.trans_eq ht) hhor
      let Inv (L : Family.Local ep (pubOf E)) := L.time = ev.time ∧ P ev.time L
      have act (L : Family.Local ep (pubOf E)) (d : Duty) (hL : Inv L)
          (hd : ∀ u, d = .receive u → u = ev.time) : Inv (Family.act L d).1 := by
        obtain ⟨h0, hp, hs, hps⟩ := hL
        obtain ⟨h1, hp', hs', hps'⟩ := sound_act L d Q hp hs (h0.symm ▸ hps)
          (fun u he => (hd u he).trans h0.symm)
        refine ⟨h1.trans h0, hp', hs', fun e he => ?_⟩
        exact (List.mem_append.mp he).elim (fun h => h0 ▸ hps' e h)
          (fun h => hps e (List.mem_append_right _ (act_inbox L d h)))
      have recOwn (L : Family.Local ep (pubOf E)) (o : Wire.Object (Fintype.card V)) (ds)
          (hL : Inv L) (hrel : o ∈ ρ.releasesAt i) (hSend : ρ.SendsAt v i ev.time) :
          Inv (Family.recordOwn L o ds) := by
        obtain ⟨h0, hp, hs, hps⟩ := hL
        have ho : ObjectSound (p := pubOf E) Q ev.time o := ht ▸ partsSound i o hrel
        obtain ⟨h1, hp', hs', hps'⟩ := sound_recordOwn L o ds Q hp hs
          (fun e he => h0.symm ▸ hps e (List.mem_append_left _ he))
          (h0.symm ▸ ho) (fun P hm => h0.symm ▸ ownSound v o P ev.time ⟨i, hSend, hrel⟩ hm)
        refine ⟨h1.trans h0, hp', hs', fun e he => ?_⟩
        exact (List.mem_append.mp he).elim (fun h => h0 ▸ hps' e h)
          (fun h => hps e (List.mem_append_right _ (recordOwn_inbox L o ds ▸ h)))
      simp only [Reads.atCut]
      rw [ρ.stateBefore_succ he, ht]
      by_cases hw : ev.node = v
      · cases ev with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact (ρ.tick_invariant Inv nd v t
            (fun L d hd hL => act L d hL (fun u h => tick_receive_time (h ▸ hd)))
            (fun L o ds ho hL => recOwn L o ds hL (by rwa [Run.releasesAt, he]) (Or.inl he))
            ⟨rfl, hp, hs, hps'⟩).2
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self, ρ.deliver_eq]
          have hrecv : ρ.ownKey v ∈ ρ.sel Role.localDuty := by
            have h := hv.selValid Role.localDuty
            change ρ.sel Role.localDuty = Finset.univ at h
            rw [h]; exact Finset.mem_univ _
          have own (L : Family.Local ep (pubOf E)) (x : Wire.Object (Fintype.card V)) (ds)
              (hx : x ∈ (ρ.deliver nd v o t).2) (hL : Inv L) : Inv (Family.recordOwn L x ds) :=
            recOwn L x ds hL (by rwa [Run.releasesAt, he]) (Or.inr ⟨o, he⟩)
          rw [ρ.deliver_eq] at own
          apply And.right (a := _ = t)
          apply releaseAll_invariant (P := protoOf (epbsFamily ep) E) Inv _ _ _ _
            (fun L x ds hx => own L x ds (List.mem_append_right _ hx))
          let pre : Model.Node (protoOf (epbsFamily ep) E) :=
            ⟨(protoOf (epbsFamily ep) E).process nd.st o (digests ρ.hash o), nd.seen ++ [o]⟩
          change Inv (ρ.runDuties v pre (Duty.receive t :: [Duty.release])).1.st
          refine Eq.mpr (congrArg (fun x => Inv x.1.st)
            (ρ.runDuties_cons v pre (.receive t) [.release])) ?_
          apply ρ.runDuties_invariant Inv v [Duty.release]
          · intro L d hd hL
            obtain rfl := List.mem_singleton.mp hd
            exact act L _ hL (fun u hu => Duty.noConfusion hu)
          · intro L x ds hx
            apply own L x ds (List.mem_append_left _ _)
            exact List.mem_append_right _ hx
          · refine Eq.mpr (congrArg (fun x => Inv x.1.st) (ρ.dutyStep_eq v pre (.receive t))) ?_
            simp only [show (protoOf (epbsFamily ep) E).role (.receive t) = .localDuty from rfl,
              hrecv, ↓reduceIte]
            apply releaseAll_invariant (P := protoOf (epbsFamily ep) E) Inv _ _ _ _
            · intro L x ds hx
              apply own L x ds (List.mem_append_left _ _)
              refine Eq.mpr (congrArg (fun y => x ∈ y.2)
                (ρ.runDuties_cons v pre (.receive t) [.release])) (List.mem_append_left _ ?_)
              refine Eq.mpr (congrArg (fun y => x ∈ y.2)
                (ρ.dutyStep_eq v pre (.receive t))) ?_
              simpa only [show (protoOf (epbsFamily ep) E).role (.receive t) = .localDuty from rfl,
                hrecv, ↓reduceIte] using hx
            · have hpre : ∀ x ∈ pre.st.pending ++ pre.st.inbox,
                  ObjectSound (p := pubOf E) Q t x.1 := by
                intro x hx
                change x ∈ nd.st.pending ++ (nd.st.inbox ++ [_]) at hx
                rw [← List.append_assoc] at hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hps' x hx
                · obtain rfl := List.mem_singleton.mp hx
                  exact delSound i v o t he
              obtain ⟨ht', hitems, hs', hpend⟩ := sound_receive pre.st t Q hp hs hpre
              refine ⟨ht', hitems, hs', fun x hx => ?_⟩
              exact (List.mem_append.mp hx).elim (hpend x)
                (fun h => hpre x (List.mem_append_right _ (act_inbox pre.st (.receive t) h)))
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          refine ⟨?_, hs, ?_⟩
          · intro _ h; cases h
          · intro _ h; cases h
      · have keep : P ev.time nd.st := ⟨hp, hs, hps'⟩
        cases ev <;> simp only [Event.node] at hw <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using keep
  exact fun v i hi => (inv v i hi).2.1

/-- Sound deliveries and sound release parts preserve sound observations. Own envelope
observations need no extra delivery. -/
theorem sampleSound_of_sources (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (partsSound : ∀ i, ∀ o ∈ ρ.releasesAt i, ∀ x ∈ o.parts, ∀ b,
      x.msg = .data (.ac (.observation b)) → ReleasedPayload ⟨E, ρ⟩ b (ρ.cutTime (i + 1)))
    (delSound : ∀ (i : Nat) (v : V) (o : Wire.Object (Fintype.card V)) (t : Time),
      ρ.events[i]? = some (Event.deliver v o t) → ∀ x ∈ o.parts, ∀ b,
        x.msg = .data (.ac (.observation b)) → ReleasedPayload ⟨E, ρ⟩ b t) :
    SampleSound ⟨E, ρ⟩ (ReleasedPayload ⟨E, ρ⟩) :=
  fun v i hi _ => samples_of_sources ρ hv _ (fun _ _ _ h hle _ => h.mono hle)
    (fun _ _ _ _ hr hm => ReleasedPayload.intro_release hr hm rfl le_rfl) partsSound delSound v i hi

/-- A sample retained at a cut was recorded no later than that cut. -/
theorem sample_time_le_cut (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) {i : Nat} (hi : i ≤ ρ.events.length) {b : PayloadId} {u : Time}
    (h : (b, u) ∈ Reads.samples (Reads.atCut ⟨E, ρ⟩ v i).node.ac) : u ≤ ρ.cutTime i := by
  let r := ρ.truncate (ρ.cutTime i)
  obtain ⟨es, he, htail⟩ := ρ.truncate_split hv.sorted (ρ.cutTime i)
  have hi' : i ≤ r.events.length := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ j =>
      have hj := List.getElem?_eq_getElem (show j < ρ.events.length from hi)
      have ht : ρ.events[j].time ≤ ρ.cutTime (j + 1) := by simp only [Run.cutTime, hj, le_refl]
      exact Run.truncate_index_lt he htail hj ht
  have hcut : Reads.atCut (ep := ep) ⟨E, r⟩ v i = Reads.atCut ⟨E, ρ⟩ v i := by
    unfold Reads.atCut
    have hh := ρ.stateBefore_append (ρ.truncate (ρ.cutTime i)).events es hi'
    rw [← he, Run.withEvents_eq, Run.withEvents_eq, Run.truncate_eq] at hh
    unfold r
    rw [Run.truncate_eq]
    exact congrArg (fun f => (f v).st) hh.symm
  have hb₀ : 0 ≤ ρ.cutTime i := (sysOf_laws epbsSchema (epbsFamily ep) V).trace
    ⟨E, ρ⟩ hv |>.cutTime_mono 0 i (Nat.zero_le _) hi
  have hb₁ : ρ.cutTime i ≤ ρ.horizon := by
    cases i with
    | zero => exact hv.horizon_nonneg
    | succ j =>
      have hj := List.getElem?_eq_getElem (show j < ρ.events.length from hi)
      rw [Run.cutTime, hj]
      exact (hv.in_horizon _ (List.getElem_mem _)).2
  have hrvalid := ρ.truncate_valid hv hb₀ hb₁
  have hrhor : r.horizon = ρ.cutTime i := by simp only [r, Run.truncate_eq]
  have bounded (t : Time) (ev : Event V (protoOf (epbsFamily ep) E).Object) (hm : ev ∈ r.events)
      (ht : t = ev.time) : t ≤ ρ.cutTime i := by
    exact (ht.trans_le (hrvalid.in_horizon _ hm).2).trans_eq hrhor
  refine samples_of_sources r hrvalid (fun _ t => t ≤ ρ.cutTime i)
    (fun _ _ _ _ _ ht => ht.trans_eq hrhor) ?_ ?_ ?_ v i hi' b u ?_
  · intro w o P t hr hm
    obtain ⟨j, hj, _⟩ := hr
    obtain ⟨e, he, _, ht⟩ := hj.exists_event
    exact bounded _ e (List.mem_of_getElem? he) ht.symm
  · intro j o ho x hx b hm
    cases he : r.events[j]? with
    | none => simp only [Run.releasesAt, he] at ho; cases ho
    | some e => exact bounded _ e (List.mem_of_getElem? he) (by simp only [Run.cutTime, he])
  · intro j v o t he x hx b hm
    exact bounded _ _ (List.mem_of_getElem? he) rfl
  · rw [hcut]
    exact h

private def NoObservation {p : Public} (cs : List (Family.Candidate p.n)) : Prop :=
  ∀ c ∈ cs, ∀ b, c.1 ≠ .data (.ac (.observation b))

private theorem noObservation_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t i).2, ∀ b, e.msg ≠ .observation b := by
  unfold AC.tryHead
  dsimp only
  split
  · simp
  split
  · simp
  split <;> simp

private theorem noObservation_tick (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    ∀ e ∈ (AC.tick sp A Φ t i).2, ∀ b, e.msg ≠ .observation b := by
  unfold AC.tick
  dsimp only
  split
  · simp
  split
  · exact noObservation_tryHead sp A Φ t i
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    split <;> simp
  · simp

private theorem noObservation_transition {p : Public} (L : Family.Local ep p)
    (r : Goldilocks.NodeState (epbsAC (Family.params L)) ×
      List (Goldilocks.Cut (epbsAC (Family.params L))))
    (h : NoObservation (p := p) L.outbox)
    (he : ∀ a, .ac a ∈ r.2 → ∀ e ∈ a.emits, ∀ b, e.msg ≠ .observation b) :
    NoObservation (p := p) (Family.transition L r).outbox := by
  intro c hc b hb
  change c ∈ L.outbox ++ _ at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c hc b hb
  obtain ⟨cut, hcut, hc⟩ := List.mem_flatMap.mp hc
  cases cut with
  | fg _ => cases hc
  | ac l =>
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hc
    exact he l hcut e he' b (Wire.Body.ac.inj (Msg.data.inj hb))

private theorem noObservation_onMessage {p : Public} (L : Family.Local ep p) (m : Message p.n)
    (h : NoObservation (p := p) L.outbox) :
    NoObservation (p := p)
      (Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time m)).outbox := by
  apply noObservation_transition L _ h
  intro a ha
  have he := Goldilocks.Cut.ac.inj (List.mem_singleton.mp ha)
  subst a
  exact noObservation_tryHead (Family.params L) _ _ L.time L.key

private theorem noObservation_onBlock {p : Public} (L : Family.Local ep p) (B : Beacon p.n)
    (h : NoObservation (p := p) L.outbox) :
    NoObservation (p := p) (Family.transition L
      (Goldilocks.Node.onBlock L.key L.node L.time B)).outbox := by
  classical
  apply noObservation_transition L _ h
  unfold Goldilocks.Node.onBlock
  split
  · simp
  split
  · simp
  · intro l hl
    rcases List.mem_cons.mp hl with hbad | hl
    · cases hbad
    · have he := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
      subst l
      exact noObservation_tryHead (Family.params L) _ _ L.time L.key

private theorem noObservation_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds) (h : NoObservation (p := p) L.outbox) :
    NoObservation (p := p) (Family.ingest L o ds).outbox := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  next m hm =>
    split
    · exact noObservation_onMessage _ m h
    · exact h
  next =>
    split
    · exact noObservation_transition _ _ h (by simp [Goldilocks.Node.onAttestation])
    · exact h
  next => exact h
  next i hi =>
    split
    next k slot digest hk hd =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have hU' : NoObservation (p := p) U.outbox := by
          rw [← hU]
          exact noObservation_onBlock _ _ h
        split <;> exact hU'
      · exact h
    next => exact h

private theorem noObservation_release {p : Public} (L : Family.Local ep p)
    (h : NoObservation (p := p) L.outbox) :
    NoObservation (p := p) (Family.release L).outbox := by
  simp only [Family.release]
  split
  · exact h
  · intro c hc b hb
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc b hb
    · obtain rfl := List.mem_singleton.mp hc
      cases hb

private theorem noObservation_retry {p : Public} (L : Family.Local ep p) (k : Nat)
    (h : NoObservation (p := p) L.outbox) : NoObservation (p := p) (Family.retry k L).outbox := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · exact ih _ (noObservation_release _ (noObservation_ingest _ _ _ h))

private theorem noObservation_process {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds) (h : NoObservation (p := p) L.outbox) :
    NoObservation (p := p) (Family.process L o ds).outbox := by
  have hr : NoObservation (p := p) (Family.noteProposals L o.parts ds).outbox := h
  exact List.foldlRecOn (motive := fun (U : Family.Local ep p) => NoObservation (p := p) U.outbox)
    _ _ hr
    (fun U h x _ =>
      noObservation_retry _ _ (noObservation_release _ (noObservation_ingest U x ds h)))

private theorem noObservation_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds) (h : NoObservation (p := p) L.outbox) :
    NoObservation (p := p) (Family.recordOwn L o ds).outbox := by
  let R := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest R o ds)
  have hR : NoObservation (p := p)
      (Family.retry (if L.atTick then 0 else U.pending.length) U).outbox := noObservation_retry U _
    (noObservation_release _ (noObservation_ingest R o ds h))
  simp only [Family.recordOwn]
  split
  next =>
    generalize Family.retry (if L.atTick then 0 else U.pending.length) U = W at hR ⊢
    split
    · exact noObservation_retry (Family.publish W none _) _ (noObservation_onMessage _ _ hR)
    · exact hR
  next => exact hR

private theorem noObservation_act {p : Public} (L : Family.Local ep p) (d : Duty)
    (h : NoObservation (p := p) L.outbox) :
    NoObservation (p := p) (Family.act L d).1.outbox ∧
      NoObservation (p := p) (Family.act L d).2 := by
  have empty : NoObservation (p := p) [] := fun _ h => (List.not_mem_nil h).elim
  have fwd (U : Family.Local ep p) (hU : NoObservation (p := p) U.outbox) :
      NoObservation (p := p) (U.outbox ++ U.forwards.map Family.forwardCandidate) := by
    intro c hc b hb
    rcases List.mem_append.mp hc with hc | hc
    · exact hU c hc b hb
    · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hc
      exact Family.forwardCandidate_ne_ac f _ hb
  cases d with
  | receive t =>
    exact ⟨empty, fwd _ (List.foldlRecOn
      (motive := fun (U : Family.Local ep p) => NoObservation (p := p) U.outbox) _ _ h
      (fun U h e _ => noObservation_process U e.1 e.2 h))⟩
  | release => exact ⟨empty, fwd _ (noObservation_release L h)⟩
  | retry => exact ⟨empty, fwd _ (noObservation_retry L _ h)⟩
  | tick t =>
    refine ⟨empty, fwd _ (noObservation_transition L _ h ?_)⟩
    intro a ha
    have he := Goldilocks.Cut.ac.inj (List.mem_singleton.mp ha)
    subst a
    exact noObservation_tick (Family.params L) _ _ t L.key
  | propose s =>
    simp only [Family.act]
    split
    · exact ⟨h, empty⟩
    · exact ⟨h, fun c hc b hb => by obtain rfl := List.mem_singleton.mp hc; cases hb⟩
  | offer s =>
    simp only [Family.act]
    split
    · exact ⟨h, fun c hc b hb => by obtain rfl := List.mem_singleton.mp hc; cases hb⟩
    · exact ⟨h, empty⟩
  | attest =>
    simp only [Family.act]
    split
    · exact ⟨h, empty⟩
    split
    · exact ⟨h, empty⟩
    split
    · exact ⟨h, empty⟩
    · exact ⟨h, fun c hc b hb => by obtain rfl := List.mem_singleton.mp hc; cases hb⟩

private theorem releases_noObservation (ρ : Run (epbsFamily ep) E) :
    ∀ i, ∀ o ∈ ρ.releasesAt i, ∀ b, o.msg ≠ .data (.ac (.observation b)) := by
  let P (L : Family.Local ep (pubOf E)) := NoObservation (p := pubOf E) L.outbox
  have act (L : Family.Local ep (pubOf E)) (d : Duty) (h : P L) : P (Family.act L d).1 :=
    (noObservation_act L d h).1
  have own (L : Family.Local ep (pubOf E)) (o : Wire.Object (Fintype.card V)) (ds) (h : P L) :
      P (Family.recordOwn L o ds) := noObservation_recordOwn L o ds h
  have state (v : V) (i : Nat) : P (ρ.stateBefore i v).st := by
    induction i with
    | zero => intro c hc; cases hc
    | succ i ih =>
      cases he : ρ.events[i]? with
      | none =>
        simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
          using ih
      | some e =>
        rw [ρ.stateBefore_succ he]
        by_cases hw : e.node = v
        · cases e with
          | tick w t =>
            change w = v at hw
            subst w
            rw [Run.step, Function.update_self]
            exact ρ.tick_invariant P _ v t (fun L d _ => act L d)
              (fun L o ds _ => own L o ds) ih
          | deliver w o t =>
            change w = v at hw
            subst w
            rw [Run.step, Function.update_self]
            exact ρ.deliver_invariant P _ v o t (fun L d _ => act L d)
              (fun L o ds _ => own L o ds) ih
          | restart w t =>
            change w = v at hw
            subst w
            rw [Run.step, Function.update_self]
            intro c hc; cases hc
        · cases e <;> simp only [Event.node] at hw <;>
            simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih
  have sig (v : V) (d : Duty) (L : Family.Local ep (pubOf E))
      (h : P L) {o : Wire.Object (Fintype.card V)}
      (ho : o ∈ ρ.signedCandidate v d (Family.act L d).2) :
      ∀ b, o.msg ≠ .data (.ac (.observation b)) := by
    obtain ⟨m, cs, hm, _, _, rfl⟩ := ρ.mem_signedCandidate.mp ho
    exact (noObservation_act L d h).2 (m,cs) hm
  have gos (L : Family.Local ep (pubOf E)) (t : Time) {o : Wire.Object (Fintype.card V)}
      (ho : o ∈ gossipCandidates (protoOf (epbsFamily ep) E) L t) :
      ∀ b, o.msg ≠ .data (.ac (.observation b)) := by
    obtain ⟨⟨m, cs⟩, hm, rfl⟩ := mem_gossipCandidates.mp ho
    change (m,cs) ∈ (if L.relay.isEmpty then [] else [(.data .forwarded,L.relay)]) at hm
    split at hm
    · cases hm
    · cases List.mem_singleton.mp hm
      intro b h; cases h
  intro i o ho
  cases he : ρ.events[i]? with
  | none => simp [Run.releasesAt, he] at ho
  | some e =>
    cases e with
    | restart => simp [Run.releasesAt, he] at ho
    | tick v t =>
      simp only [Run.releasesAt, he] at ho
      obtain ⟨cs, hcs, hrel, _⟩ := ρ.tick_flat (ρ.stateBefore i v) v t
      rw [hrel] at ho
      rcases hcs o (releaseAll_subset _ _ _ _ _ ho) with h | h
      · obtain ⟨d, _, L, hl, hs⟩ := ρ.dutyCandidate_iff.mp h
        exact sig v d L (TickReach.invariant P (state v i) (fun L d _ => act L d) own hl) hs
      · exact gos _ _ h
    | deliver v x t =>
      simp only [Run.releasesAt, he] at ho
      obtain ⟨cs, hcs, hrel, _⟩ := ρ.deliver_flat (ρ.stateBefore i v) v x t
      rw [hrel] at ho
      rcases hcs o (releaseAll_subset _ _ _ _ _ ho) with h | h
      · obtain ⟨d, _, L, hl, hs⟩ := ρ.deliverCandidate_iff.mp h
        exact sig v d L (TickReach.invariant P (state v i) (fun L d _ => act L d) own hl) hs
      · exact gos _ _ h

/-- Every sample of the covering schedule traces to an actual envelope release. -/
theorem injected_sampleSound (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid) :
    let r := base.injectGST g envelopeObservations
    SampleSound ⟨E, r⟩ (ReleasedPayload ⟨E, r⟩) := by
  obtain ⟨hrel, hdel⟩ := injected_observation_sources base g hv (releases_noObservation _)
  exact sampleSound_of_sources _ hv hrel hdel

/-- Observations, including those recorded on own release, persist through restarts. -/
theorem samples_mono (ρ : Run (epbsFamily ep) E) (v : V) {i j : Nat} (hij : i ≤ j) :
    Reads.samples (Reads.atCut ⟨E, ρ⟩ v i).node.ac ⊆
      Reads.samples (Reads.atCut ⟨E, ρ⟩ v j).node.ac := by
  induction j with
  | zero => exact (Nat.eq_zero_of_le_zero hij) ▸ List.Subset.refl _
  | succ j ih =>
    by_cases h : i ≤ j
    · refine List.Subset.trans (ih h) ?_
      simp only [Reads.samples, Reads.atCut]
      cases he : ρ.events[j]? with
      | none =>
        have hlen := List.getElem?_eq_none_iff.mp he
        have htake : ρ.events.take j = ρ.events.take (j + 1) :=
          (List.take_of_length_le hlen).trans
            (List.take_of_length_le (hlen.trans (Nat.le_succ j))).symm
        exact (congrArg (fun es => (es.foldl ρ.step ρ.initWorld v).st.node.ac.observations)
          htake) ▸
          List.Subset.refl _
      | some e =>
        let Q := fun L : Family.Local ep (pubOf E) =>
          (ρ.stateBefore j v).st.node.ac.observations ⊆ L.node.ac.observations
        rw [ρ.stateBefore_succ he]
        cases e with
        | tick w t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]
            exact ρ.tick_invariant Q _ _ _
              (fun L d _ h => List.Subset.trans h (observations_act L d))
              (fun L o ds _ h => List.Subset.trans h (samples_recordOwn L o ds))
              (List.Subset.refl _)
          · rw [Run.step, Function.update_of_ne hw]
        | deliver w o t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]
            exact ρ.deliver_invariant Q _ _ _ _
              (fun L d _ h => List.Subset.trans h (observations_act L d))
              (fun L o ds _ h => List.Subset.trans h (samples_recordOwn L o ds))
              (List.Subset.refl _)
          · rw [Run.step, Function.update_of_ne hw]
        | restart w t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]; exact List.Subset.refl _
          · rw [Run.step, Function.update_of_ne hw]
    · exact (show i = j + 1 by omega) ▸ List.Subset.refl _

/-- A bare observation delivery leaves a stored sample by the end of the event. -/
theorem received_observation_sample (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    {v : V} {t : Time} {b : PayloadId} {i : Nat}
    (he : ρ.events[i]? = some (.deliver v (observationObject b) t)) :
    ∃ u, (b,u) ∈ Reads.samples (Reads.atCut ⟨E, ρ⟩ v (i + 1)).node.ac := by
  let o : Wire.Object (Fintype.card V) := observationObject b
  let nd := ρ.stateBefore i v
  let Q (L : Family.Local ep (pubOf E)) := ∃ u, (b,u) ∈ L.node.ac.observations
  have hact (L : Family.Local ep (pubOf E)) (d : Duty) (h : Q L) : Q (Family.act L d).1 :=
    h.imp fun _ hu => observations_act L d hu
  have hrec (L : Family.Local ep (pubOf E)) (x : Wire.Object (Fintype.card V)) (ds) (h : Q L) :
      Q (Family.recordOwn L x ds) := h.imp fun _ hu => samples_recordOwn L x ds hu
  change Q (ρ.stateBefore (i + 1) v).st
  rw [ρ.stateBefore_succ he]
  change Q (Function.update (ρ.stateBefore i) v (ρ.deliver nd v o t).1 v).st
  rw [Function.update_self]
  rw (config := {transparency := .default}) [ρ.deliver_eq nd v o t]
  apply releaseAll_invariant (P := protoOf (epbsFamily ep) E) Q _ _ _ _
    (fun L x ds _ => hrec L x ds)
  let pre : Model.Node (protoOf (epbsFamily ep) E) :=
    ⟨(protoOf (epbsFamily ep) E).process nd.st o (digests ρ.hash o),
      nd.seen ++ ([o] : List (protoOf (epbsFamily ep) E).Object)⟩
  change Q (ρ.runDuties v pre (Duty.receive t :: [Duty.release])).1.st
  refine Eq.mpr (congrArg (fun x => Q x.1.st) (ρ.runDuties_cons v pre (.receive t) [.release])) ?_
  apply ρ.runDuties_invariant Q v [Duty.release] _
  · exact fun L d _ => hact L d
  · exact fun L x ds _ => hrec L x ds
  · refine Eq.mpr (congrArg (fun x => Q x.1.st) (ρ.dutyStep_eq v pre (.receive t))) ?_
    have hrecv : ρ.ownKey v ∈ ρ.sel Role.localDuty := by
      have h := hv.selValid Role.localDuty
      change ρ.sel Role.localDuty = Finset.univ at h
      rw [h]; exact Finset.mem_univ _
    simp only [show (protoOf (epbsFamily ep) E).role (.receive t) = .localDuty from rfl,
      hrecv, ↓reduceIte]
    apply releaseAll_invariant (P := protoOf (epbsFamily ep) E) Q _ _ _ _
      (fun L x ds _ => hrec L x ds)
    have hs : SeenSamples pre.st := seenSamples_atCut ρ v i
    have hp : (o, digests ρ.hash o) ∈ pre.st.inbox := by
      change _ ∈ nd.st.inbox ++ [_]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    exact hs.receive t b o _ hp (Obj.Contains.refl o)

/-- A binding envelope in an incoming carrier gets a sample by the end of the same
time layer. The sample and envelope can arrive at different cuts of that layer. -/
theorem delivered_envelope_pair (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    {v : V} {t : Time} {o x : Wire.Object (Fintype.card V)}
    {B : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (hd : (base.injectGST g envelopeObservations).receives v o t)
    (hx : Obj.Contains o x) (hm : x.msg = .data (.ac (.envelope P))) (hb : P.Binds B id)
    {i : Nat} (hi : i ≤ (base.injectGST g envelopeObservations).events.length)
    (ht : (base.injectGST g envelopeObservations).cutTime i = t)
    (he : (P, t) ∈ (Reads.atCut ⟨E, base.injectGST g envelopeObservations⟩ v i).node.ac.envelopes) :
    let r := base.injectGST g envelopeObservations
    ∃ j ≤ r.events.length, r.cutTime j = t ∧
      (P,t) ∈ (Reads.atCut ⟨E, r⟩ v j).node.ac.envelopes ∧
      ∃ u ≤ t, (payloadId B,u) ∈ Reads.samples (Reads.atCut ⟨E, r⟩ v j).node.ac := by
  intro r
  obtain ⟨k, hk⟩ := receives_observation_of_contains base g hv hd hx hm
  change r.events[k]? = some (.deliver v (observationObject (envelopePayload P)) t) at hk
  have hl : k + 1 ≤ r.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hkt : r.cutTime (k + 1) = t := by simp only [Run.cutTime, hk, Event.time]
  have hj : max i (k + 1) ≤ r.events.length := max_le hi hl
  have hjt : r.cutTime (max i (k + 1)) = t := by
    rcases le_total i (k + 1) with h | h
    · rw [max_eq_right h, hkt]
    · rw [max_eq_left h, ht]
  obtain ⟨u, hu⟩ := received_observation_sample r hv hk
  have hu' := samples_mono r v (le_max_right i (k + 1)) hu
  exact ⟨_, hj, hjt, envelope_mono r hv v (le_max_left ..) hj he,
    u, (sample_time_le_cut r hv v hj hu').trans_eq hjt, payloadId_of_binds hb ▸ hu'⟩

private theorem new_envelope_act {p : Public} (L : Family.Local ep p) (d : Duty)
    (hp : PendingItems L)
    {P : Envelope p.n} {t : Time}
    (h : (P, t) ∈ (Family.act L d).1.node.ac.envelopes)
    (hn : (P, t) ∉ L.node.ac.envelopes) :
    ∃ u, d = .receive u ∧ ∃ e ∈ L.inbox, ∃ x ∈ e.1.parts,
      x.msg = .data (.ac (.envelope P)) := by
  cases d with
  | receive u =>
    obtain ⟨e, he, x, hx, hm, _⟩ := new_envelope_receive L u hp h hn
    exact ⟨u, rfl, e, he, x, hx, hm⟩
  | release =>
    change (P,t) ∈ (Family.release L).node.ac.envelopes at h
    simp only [Family.release] at h
    split at h <;> exact (hn h).elim
  | retry => exact (hn (hp.retry_envelopes _ h)).elim
  | tick u =>
    have he : (Family.act L (.tick u)).1.node.ac.envelopes = L.node.ac.envelopes :=
      tick_envelopes (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) u L.key
    exact (hn (he ▸ h)).elim
  | offer s =>
    have he : (Family.act L (.offer s)).1.node.ac.envelopes = L.node.ac.envelopes := by
      classical
      unfold Family.act
      dsimp only
      by_cases hg : ep.bidValue L.key.val ≤ ep.collateral L.key.val
      · rw (config := {transparency := .default}) [ite_eq_left hg]
      · rw (config := {transparency := .default}) [ite_eq_right hg]
    exact (hn (he ▸ h)).elim
  | attest =>
    have he : (Family.act L .attest).1.node.ac.envelopes = L.node.ac.envelopes := by
      classical
      unfold Family.act
      dsimp only
      by_cases hg : ¬ (Family.params L).toParams.IsPublic L.time
      · rw (config := {transparency := .default}) [ite_eq_left hg]
      · rw (config := {transparency := .default}) [ite_eq_right hg]
        dsimp only
        cases (Goldilocks.Node.acToFG L.node L.time).2.2 with
        | none => rfl
        | some B =>
          dsimp only
          cases (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B <;> rfl
    exact (hn (he ▸ h)).elim
  | propose s =>
    have he : (Goldilocks.Node.acProposal L.node L.time).1.ac.envelopes = L.node.ac.envelopes := by
      change (AC.proposal (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.envelopes = _
      simp only [AC.proposal]
      split <;> rfl
    have hr : (Family.act L (.propose s)).1.node.ac.envelopes = L.node.ac.envelopes := by
      simp only [Family.act]
      split <;> exact he
    exact (hn (hr ▸ h)).elim

private theorem envelope_sources (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid) (v : V)
    (Q : Envelope (Fintype.card V) → Time → Prop)
    (source : ∀ (i : Nat) (o : Wire.Object (Fintype.card V)) (t : Time),
      ρ.events[i]? = some (Event.deliver v o t) →
      ∀ x P u, Obj.Contains o x → x.msg = .data (.ac (.envelope P)) → t ≤ u → Q P u)
    (own : ∀ i t o, ρ.SendsAt v i t → o ∈ ρ.releasesAt i → ∀ x P u,
      Obj.Contains o x → x.msg = .data (.ac (.envelope P)) → t ≤ u → Q P u) :
    ∀ i ≤ ρ.events.length, ∀ P t, (P,t) ∈ (Reads.atCut ⟨E, ρ⟩ v i).node.ac.envelopes → Q P t := by
  let Pending (i : Nat) (L : Family.Local ep (pubOf E)) := ∀ e ∈ L.pending ++ L.inbox,
    ∃ j < i, ∃ o t, (ρ.events[j]? = some (.deliver v o t) ∨
      ρ.SendsAt v j t ∧ o ∈ ρ.releasesAt j) ∧ Obj.Contains o e.1
  let Envelopes (L : Family.Local ep (pubOf E)) :=
    ∀ P t, (P,t) ∈ L.node.ac.envelopes → Q P t
  suffices inv : ∀ i ≤ ρ.events.length, let L := (ρ.stateBefore i v).st
      PendingItems L ∧ Pending i L ∧ Envelopes L from fun i hi => (inv i hi).2.2
  intro i hi
  induction i with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ _ h; cases h
  | succ i ih =>
    let nd := ρ.stateBefore i v
    obtain ⟨hitems, hpending, henvelopes⟩ := ih (Nat.le_of_succ_le hi)
    have he : ρ.events[i]? = some ρ.events[i] := List.getElem?_eq_getElem (show i < _ from hi)
    generalize ρ.events[i] = ev at he
    let Inv (L : Family.Local ep (pubOf E)) := L.time = ev.time ∧ PendingItems L ∧
      Pending (i+1) L ∧ Envelopes L
    have hp (U : Family.Local ep (pubOf E)) (d : Duty) (hU : Pending (i+1) U) :
        Pending (i+1) (Family.act U d).1 := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨y, hy, hx⟩ := pending_act_sources U d e he
        obtain ⟨j, hj, o, t, hd, hc⟩ := hU y hy
        exact ⟨j, hj, o, t, hd, hc.trans hx⟩
      · exact hU e (List.mem_append_right _ (act_inbox U d he))
    have act (U : Family.Local ep (pubOf E)) (d : Duty)
        (hU : U.time = ev.time ∧ Pending (i+1) U ∧ Envelopes U)
        (hitems : PendingItems U)
        (ht : ∀ u, d = .receive u → u = ev.time) : Inv (Family.act U d).1 := by
      have hr := receipts_act U d
      have ht' : (match d with
          | .receive u => ({U with time := u} : Family.Local ep _)
          | _ => U).time = ev.time := by
        cases d <;> first | exact hU.1 | exact ht _ rfl
      refine ⟨hr.1.trans ht', ?_, hp U d hU.2.1, ?_⟩
      · cases d with
        | receive u =>
          let f := fun (L : Family.Local ep (pubOf E)) (x : Wire.Object (pubOf E).n × _) =>
            Family.process L x.1 x.2
          change PendingItems (U.inbox.foldl f {U with time := u, inbox := []})
          refine List.foldlRecOn (motive := PendingItems) _ _ hitems ?_
          intro L hL x _
          unfold f Family.process
          refine List.foldlRecOn (motive := PendingItems) _ _ hL ?_
          intro W hW y _ z hz
          exact (hW.ingest y x.2).release z (pending_retry _ _ hz)
        | release => exact hitems.release
        | retry => exact fun e he => hitems e (pending_retry U _ he)
        | tick u => exact hitems
        | offer s =>
          simp only [Family.act]; split <;> exact hitems
        | propose s =>
          simp only [Family.act]; split <;> exact hitems
        | attest =>
          simp only [Family.act]
          split
          · exact hitems
          split
          · exact hitems
          · split <;> exact hitems
      · intro P t h
        classical
        by_cases hold : (P,t) ∈ U.node.ac.envelopes
        · exact hU.2.2 P t hold
        obtain ⟨u, rfl, e, he', x, hx, hm⟩ := new_envelope_act U d hitems h hold
        have hstamp := ((receipts_act U (.receive u)).2.2 (P,t) h).resolve_left hold
        change t = u at hstamp
        obtain ⟨j, hj, o, s, hd, hc⟩ := hU.2.1 e (List.mem_append_right _ he')
        obtain ⟨event, hEvent, htEvent⟩ : ∃ event, ρ.events[j]? = some event ∧ event.time = s := by
          rcases hd with hd | ⟨hd, _⟩
          · exact ⟨_, hd, rfl⟩
          · obtain ⟨event, he, _, ht⟩ := hd.exists_event
            exact ⟨event, he, ht⟩
        have hle : s ≤ ev.time := by
          rw [← htEvent]
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
          · exact ρ.time_le_of_lt hv.sorted hj' he hEvent
          · exact congrArg Event.time (Option.some.inj (hEvent.symm.trans he)) |>.le
        have hs := hle.trans_eq ((ht u rfl).symm.trans hstamp.symm)
        exact hd.elim (fun h => source j o s h x P t (hc.trans hx) hm hs)
          (fun h => own j s o h.1 h.2 x P t (hc.trans hx) hm hs)
    have prior : Pending (i+1) nd.st := by
      intro e he
      obtain ⟨j, hj, o, t, hd, hc⟩ := hpending e he
      exact ⟨j, hj.trans (Nat.lt_succ_self _), o, t, hd, hc⟩
    have recordOwn (U : Family.Local ep (pubOf E)) (o : Wire.Object (Fintype.card V)) (ds)
        (ho : o ∈ ρ.releasesAt i) (hs : ρ.SendsAt v i ev.time) (hU : Inv U) :
        Inv (Family.recordOwn U o ds) := by
      let U' := Family.noteProposals U [o] ds
      let R := Family.release (Family.ingest U' o ds)
      have hU' : PendingItems U' := hU.2.1
      have hR : PendingItems R := (hU'.ingest o ds).release
      have hpend : (Family.recordOwn U o ds).pending ⊆ R.pending := by
        classical
        unfold Family.recordOwn
        cases o.msg with
        | item _ => exact pending_retry R _
        | data a =>
          cases a with
          | ac m =>
            cases m <;> try exact pending_retry R _
            rename_i e
            let W := Family.retry (if U.atTick then 0 else R.pending.length) R
            let Z := Family.publish W none (Goldilocks.Node.onMessage W.key W.node W.time
              (.observation ⟨e.slot,e.root,e.payload⟩))
            have hg : (Family.retry (if U.atTick then 0 else Z.pending.length) Z).pending ⊆
                R.pending :=
              List.Subset.trans (pending_retry Z _) (pending_retry R _)
            change (if e.signer = U.key ∧ Wire.authentic o (.envelope e) ∧
                (∃ B u, (B,u) ∈ W.node.ac.blocks ∧ e.Binds B id) then
              Family.retry (if U.atTick then 0 else Z.pending.length) Z else W).pending ⊆ R.pending
            by_cases h : e.signer = U.key ∧ Wire.authentic o (.envelope e) ∧
                (∃ B u, (B,u) ∈ W.node.ac.blocks ∧ e.Binds B id)
            · simpa only [ite_eq_left h] using hg
            · simpa only [ite_eq_right h] using
                pending_retry R (if U.atTick then 0 else R.pending.length)
          | fg _ => exact pending_retry R _
          | forwarded | forward _ | messageForward _ _ => exact pending_retry R _
      refine ⟨(receipts_recordOwn U o ds).1.trans hU.1, fun e he => hR e (hpend he), ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp (pending_recordOwn U o ds he) with h | h
          · exact hU.2.2.1 e (List.mem_append_left _ h)
          · obtain rfl := List.mem_singleton.mp h
            exact ⟨i, Nat.lt_succ_self _, o, ev.time, Or.inr ⟨hs,ho⟩, Obj.Contains.refl _⟩
        · exact hU.2.2.1 e (List.mem_append_right _ (recordOwn_inbox U o ds ▸ he))
      · intro P t h
        classical
        by_cases hold : (P,t) ∈ U.node.ac.envelopes
        · exact hU.2.2.2 P t hold
        have ht := ((receipts_recordOwn U o ds).2.2 (P,t) h).resolve_left hold
        change t = U.time at ht
        obtain ⟨hm, _⟩ := new_envelope_recordOwn U hU.2.1 o ds h hold
        exact own i ev.time o hs ho o P t (Obj.Contains.refl _) hm (ht.trans hU.1).symm.le
    rw [ρ.stateBefore_succ he]
    by_cases hw : ev.node = v
    · cases ev with
      | tick w t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact (ρ.tick_invariant Inv nd v t
          (fun U d hd h => act U d ⟨h.1, h.2.2⟩ h.2.1
            (fun u he => tick_receive_time (he ▸ hd)))
          (fun U o ds ho h =>
            recordOwn U o ds (by
              rw [Run.releasesAt, he]
              exact ho) (Or.inl he) h)
          ⟨rfl, hitems, prior, henvelopes⟩).2
      | deliver w o t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self, ρ.deliver_eq]
        have hrecv : ρ.ownKey v ∈ ρ.sel Role.localDuty := by
          have h := hv.selValid Role.localDuty
          change ρ.sel Role.localDuty = Finset.univ at h
          rw [h]; exact Finset.mem_univ _
        have record (U : Family.Local ep (pubOf E)) (x : Wire.Object (Fintype.card V)) (ds)
            (hx : x ∈ (ρ.deliver nd v o t).2) (hU : Inv U) : Inv (Family.recordOwn U x ds) :=
          recordOwn U x ds (by simpa only [Run.releasesAt, he] using hx) (Or.inr ⟨o,he⟩) hU
        rw [ρ.deliver_eq] at record
        apply And.right (a := _ = t)
        apply releaseAll_invariant (P := protoOf (epbsFamily ep) E) Inv _ _ _ _
          (fun U x ds hx => record U x ds (List.mem_append_right _ hx))
        let pre : Model.Node (protoOf (epbsFamily ep) E) :=
          ⟨(protoOf (epbsFamily ep) E).process nd.st o (digests ρ.hash o), nd.seen ++ [o]⟩
        change Inv (ρ.runDuties v pre (Duty.receive t :: [Duty.release])).1.st
        refine Eq.mpr (congrArg (fun x => Inv x.1.st)
          (ρ.runDuties_cons v pre (.receive t) [.release])) ?_
        apply ρ.runDuties_invariant Inv v [Duty.release]
        · intro U d hd hU
          obtain rfl := List.mem_singleton.mp hd
          exact act U _ ⟨hU.1, hU.2.2⟩ hU.2.1 (fun u hu => Duty.noConfusion hu)
        · intro U x ds hx
          apply record U x ds (List.mem_append_left _ _)
          refine Eq.mpr (congrArg (fun y => x ∈ y.2)
            (ρ.runDuties_cons v pre (.receive t) [.release])) (List.mem_append_right _ hx)
        · refine Eq.mpr (congrArg (fun x => Inv x.1.st) (ρ.dutyStep_eq v pre (.receive t))) ?_
          simp only [show (protoOf (epbsFamily ep) E).role (.receive t) = .localDuty from rfl,
            hrecv, ↓reduceIte]
          apply releaseAll_invariant (P := protoOf (epbsFamily ep) E) Inv _ _ _ _
          · intro U x ds hx
            apply record U x ds (List.mem_append_left _ _)
            refine Eq.mpr (congrArg (fun y => x ∈ y.2)
              (ρ.runDuties_cons v pre (.receive t) [.release])) (List.mem_append_left _ ?_)
            refine Eq.mpr (congrArg (fun y => x ∈ y.2)
              (ρ.dutyStep_eq v pre (.receive t))) ?_
            simpa only [show (protoOf (epbsFamily ep) E).role (.receive t) = .localDuty from rfl,
              hrecv, ↓reduceIte] using hx
          · -- Receive uses its own clock argument, not the pre-ingress clock.
            let U : Family.Local ep (pubOf E) := {pre.st with time := t}
            change Inv (Family.act U (.receive t)).1
            apply act U _ ⟨rfl, ?_, henvelopes⟩ hitems
              (fun _ hu => (Duty.receive.inj hu).symm)
            intro x hx
            let ds : List (Wire.Item (pubOf E).n × Nat) := digests ρ.hash o
            let root : Wire.Object (pubOf E).n := o
            change x ∈ nd.st.pending ++ (nd.st.inbox ++ [(root, ds)]) at hx
            rw [← List.append_assoc] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact prior x hx
            · obtain rfl := List.mem_singleton.mp hx
              exact ⟨i, Nat.lt_succ_self _, o, t, Or.inl he, Obj.Contains.refl _⟩
      | restart w t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        refine ⟨?_, ?_, henvelopes⟩
        · intro _ h; cases h
        · intro _ h; cases h
    · have hkeep := (show PendingItems nd.st ∧ Pending (i+1) nd.st ∧ Envelopes nd.st from
        ⟨hitems, prior, henvelopes⟩)
      cases ev <;> simp only [Event.node] at hw <;>
        simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using hkeep

/-- Pairing an envelope receipt with a sample at its own time suffices for the strict
service deadline, even when the requested start is later than the receipt. -/
theorem service_of_paired (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (paired : ∀ v B P e, P.Binds B id → (P, e) ∈ (Reads.atCut (ep := ep) ⟨E, ρ⟩ v
      ρ.events.length).node.ac.envelopes →
      ∃ i ≤ ρ.events.length, ρ.cutTime i = e ∧
        (P, e) ∈ (Reads.atCut (ep := ep) ⟨E, ρ⟩ v i).node.ac.envelopes ∧
        ∃ u ≤ e, (payloadId B, u) ∈ Reads.samples (Reads.atCut (ep := ep) ⟨E, ρ⟩ v i).node.ac)
    (sampleMono : ∀ v i j, i ≤ j → j ≤ ρ.events.length →
      Reads.samples (Reads.atCut (ep := ep) ⟨E, ρ⟩ v i).node.ac ⊆
        Reads.samples (Reads.atCut (ep := ep) ⟨E, ρ⟩ v j).node.ac) :
    ServiceR ⟨E, ρ⟩ (ReleasedPayload ⟨E, ρ⟩) := by
  refine ⟨?_, fun _ _ _ h htu _ => h.mono htu, ?_⟩
  · intro v B P o t _ _ hB hR ho _
    exact ReleasedPayload.intro_release hR ho (payloadId_of_binds hB).symm le_rfl
  · intro B P e₀ t v w hB _ hw
    dsimp only
    intro hP _ hd hh ha
    let z := max (max t w) e₀
    let d := if e₀ < max t w + E.ΔAC then max t w + E.ΔAC else e₀ + E.ΔAC
    have hzd : z < d := by
      have hΔ := E.ΔAC_pos
      dsimp only [z, d, Time] at hΔ ⊢
      split <;> omega
    have hwz : w ≤ z := (le_max_right t w).trans (le_max_left ..)
    have hz0 := hw.trans hwz
    have hzh : z ≤ ρ.horizon := hzd.le.trans hd
    have hhonest : ρ.point.HonestAt v z := fun hf => hh (ρ.faultyAt_mono hzd.le hf)
    have htick := hv.tick_total v z hz0 hzh hhonest (ha z hwz hzd.le)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp htick
    have hk' : k + 1 ≤ ρ.events.length := (List.getElem?_eq_some_iff.mp hk).1
    have hcut : ρ.cutTime (k + 1) = z := by simp only [Run.cutTime, hk, Event.time]
    obtain ⟨i, hi, he, hP', u, hu, hs⟩ := paired v B P e₀ hB hP
    let j := max i (k + 1)
    have hij : i ≤ j := le_max_left ..
    have hkj : k + 1 ≤ j := le_max_right ..
    have hj : j ≤ ρ.events.length := max_le hi hk'
    have hez : e₀ ≤ z := le_max_right ..
    have hjz : ρ.cutTime j = z := by
      rcases le_total i (k + 1) with hi' | hi'
      · simpa only [j, max_eq_right hi'] using hcut
      · have hm := (sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, ρ⟩ hv
        have hle : ρ.cutTime (k + 1) ≤ ρ.cutTime i := hm.cutTime_mono _ _ hi' hi
        simpa only [j, max_eq_left hi', he] using (le_antisymm hez (hcut ▸ he ▸ hle))
    refine ⟨j, hj, le_of_eq hjz.symm, hjz ▸ hzd, envelope_mono ρ hv v hij hj hP', ?_⟩
    exact ⟨u, hu.trans (hez.trans_eq hjz.symm), sampleMono v i j hij hj hs⟩

/-- At a sending cut it suffices to sample each root envelope: carried envelopes
are already in the sender's view, or were released earlier in the same event. -/
theorem injected_carried_samples (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    (root : let r := base.injectGST g envelopeObservations
      ∀ v i t o P, r.SendsAt v i t → o ∈ r.releasesAt i →
        o.msg = .data (.ac (.envelope P)) →
        ∃ u, (envelopePayload P, u) ∈ (Reads.atCut ⟨E, r⟩ v (i + 1)).node.ac.observations) :
    let r := base.injectGST g envelopeObservations
    ∀ v i t o x P, r.SendsAt v i t → o ∈ r.releasesAt i → Obj.Contains o x →
      x.msg = .data (.ac (.envelope P)) →
      ∃ j ≤ r.events.length, r.cutTime j ≤ t ∧
        ∃ u, (envelopePayload P, u) ∈ (Reads.atCut ⟨E, r⟩ v j).node.ac.observations := by
  intro r v i t o x P hs ho hx hm
  let Q := fun x : Wire.Object (Fintype.card V) => ∀ P, x.msg = .data (.ac (.envelope P)) →
    ∃ j ≤ r.events.length, r.cutTime j ≤ t ∧
      ∃ u, (envelopePayload P, u) ∈ (Reads.atCut ⟨E, r⟩ v j).node.ac.observations
  obtain ⟨e, he, _, ht⟩ := hs.exists_event
  have hroot (k : Nat) (s : Time) (hs' : r.SendsAt v k s) (hk : k ≤ i)
      (o : Wire.Object (Fintype.card V)) (ho : o ∈ r.releasesAt k) : Q o := by
    intro P hm
    obtain ⟨e', he', _, ht'⟩ := hs'.exists_event
    have hc : r.cutTime (k+1) = s := by simp only [Run.cutTime, he', ht']
    have hst : s ≤ t := by
      rcases hk.lt_or_eq with hk | rfl
      · exact ht' ▸ ht ▸ r.time_le_of_lt hv.sorted hk he he'
      · have heq := congrArg Event.time (Option.some.inj (he'.symm.trans he))
        exact le_of_eq (ht'.symm.trans (heq.trans ht))
    exact ⟨k+1, (List.getElem?_eq_some_iff.mp he').1, hc ▸ hst, root v k s o P hs' ho hm⟩
  have hdeliver (k : Nat) (s : Time) (o : Wire.Object (Fintype.card V))
      (hd : r.events[k]? = some (.deliver v o s)) (hk : k ≤ i) :
      ∀ x, Obj.Contains o x → Q x := by
    intro x hx P hm
    have hst : s ≤ t := by
      rcases hk.lt_or_eq with hk | rfl
      · exact ht ▸ r.time_le_of_lt hv.sorted hk he hd
      · exact le_of_eq ((congrArg Event.time (Option.some.inj (hd.symm.trans he))).trans ht)
    obtain ⟨j, hj⟩ := receives_observation_of_contains base g hv ⟨k, hd⟩ hx hm
    change r.events[j]? = some (.deliver v (observationObject (envelopePayload P)) s) at hj
    have hc : r.cutTime (j+1) = s := by simp only [Run.cutTime, hj, Event.time]
    exact ⟨j+1, (List.getElem?_eq_some_iff.mp hj).1, hc ▸ hst,
      received_observation_sample r hv hj⟩
  have hclosed : ∀ k ≤ i, ∀ o ∈ r.releasesAt k, ∀ s, r.SendsAt v k s →
      ∀ x, Obj.Contains o x → Q x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk a ha s hs' x hx
      have hprev : ∀ z ∈ (r.stateBefore k v).seen, ∀ x, Obj.Contains z x → Q x := by
        intro z hz y hy
        obtain ⟨j, hj, ⟨u, hsj, hr⟩ | ⟨u, hd⟩⟩ := r.seen_source hz
        · exact ih j hj (hj.le.trans hk) z hr u hsj y hy
        · exact hdeliver j u z hd (hj.le.trans hk) y hy
      have hall : ∀ a ∈ r.releasesAt k, Q a := hroot k s hs' hk
      rcases hs' with he' | ⟨z, he'⟩
      · simp only [Run.releasesAt, he'] at ha hall
        obtain ⟨cs, _, hflat, _⟩ := r.tick_flat (r.stateBefore k v) v s
        rw [hflat] at ha hall
        exact (releaseAll_preserves r.hash _ Q _ cs hprev hall).2 a ha x hx
      · simp only [Run.releasesAt, he'] at ha hall
        obtain ⟨cs, _, hflat, _⟩ := r.deliver_flat (r.stateBefore k v) v z s
        rw [hflat] at ha hall
        apply (releaseAll_preserves r.hash _ Q _ cs ?_ hall).2 a ha x hx
        intro z' hz' y hy
        rcases List.mem_append.mp hz' with hz' | hz'
        · exact hprev z' hz' y hy
        · exact hdeliver k s z he' hk y (List.mem_singleton.mp hz' ▸ hy)
  exact hclosed i le_rfl o ho t hs x hx P hm

/-- For service, the only samples not supplied by the injection schedule are those
of envelopes carried in a reader's own releases. Earlier samples survive replays. -/
theorem injected_service_of_own (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    (own : let r := base.injectGST g envelopeObservations
      ∀ v i t o x P B, r.SendsAt v i t → o ∈ r.releasesAt i → Obj.Contains o x →
        x.msg = .data (.ac (.envelope P)) → P.Binds B id →
        ∃ j ≤ r.events.length, r.cutTime j ≤ t ∧
          ∃ u, (payloadId B, u) ∈ Reads.samples (Reads.atCut ⟨E, r⟩ v j).node.ac) :
    let r := base.injectGST g envelopeObservations
    ServiceR ⟨E, r⟩ (ReleasedPayload ⟨E, r⟩) := by
  intro r
  apply service_of_paired r hv
  · intro v B P t hB hP
    let Q (P : Envelope (Fintype.card V)) (t : Time) :=
      ∀ C, P.Binds C id → ∃ j ≤ r.events.length, r.cutTime j ≤ t ∧
        ∃ u, (payloadId C,u) ∈ Reads.samples (Reads.atCut ⟨E, r⟩ v j).node.ac
    have hQ := envelope_sources r hv v Q ?_ ?_ _ le_rfl P t hP
    · obtain ⟨j, hj, hjt, u, hu⟩ := hQ B hB
      obtain ⟨i, hi, hit, hiP⟩ := envelope_receipt_cut r hv v le_rfl hP
      change r.cutTime i = t at hit
      let k := max i j
      have hk : k ≤ r.events.length := max_le hi hj
      have hkt : r.cutTime k = t := by
        rcases le_total j i with h | h
        · simpa only [k, max_eq_left h] using hit
        · have hm := (sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, r⟩ hv
          have hle := hm.cutTime_mono i j h hj
          simpa only [k, max_eq_right h] using le_antisymm hjt (hit ▸ hle)
      have hs := samples_mono r v (le_max_right i j) hu
      exact ⟨k, hk, hkt, envelope_mono r hv v (le_max_left i j) hk hiP,
        u, (sample_time_le_cut r hv v hk hs).trans_eq hkt, hs⟩
    · intro i o s hd x P t hx hm hst C hB
      obtain ⟨j, hj⟩ := receives_observation_of_contains base g hv ⟨i,hd⟩ hx hm
      change r.events[j]? = some (.deliver v (observationObject (envelopePayload P)) s) at hj
      have ht : r.cutTime (j+1) = s := by simp only [Run.cutTime, hj, Event.time]
      obtain ⟨u, hu⟩ := received_observation_sample r hv hj
      exact ⟨j+1, (List.getElem?_eq_some_iff.mp hj).1, ht ▸ hst,
        u, payloadId_of_binds hB ▸ hu⟩
    · intro i s o hs ho x P t hx hm hst C hB
      obtain ⟨j, hj, hjs, hsample⟩ := own v i s o x P C hs ho hx hm hB
      exact ⟨j, hj, hjs.trans hst, hsample⟩
  · exact fun v i j hij _ _ hb => samples_mono r v hij hb

end Consensus.EpbsGoldilocks

end
