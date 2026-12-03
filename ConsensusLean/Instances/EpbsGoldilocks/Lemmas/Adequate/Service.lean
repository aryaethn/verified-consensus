module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws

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

private theorem new_sample_message {p : Public} (L : Family.Local ep p) (m : Message p.n)
    (b : PayloadId) (t : Time)
    (h : (b,t) ∈ (Family.transition L
      (Goldilocks.Node.onMessage L.key L.node L.time m)).node.ac.observations)
    (hold : (b,t) ∉ L.node.ac.observations) : m = .observation b ∧ t = L.time := by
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
      · have go (U : Family.Local ep p) (hU : SampleSource L U o) (b : Prop) [Decidable b]
            (certs : List (Nat × PaymentEvidence p.n)) (reservations : List (Bid p.n × Nat)) :
            SampleSource L (if b then {U with certificates := certs, reservations} else U) o := by
          split <;> exact hU
        apply go
        intro x h
        refine Or.inl ?_
        generalize hU : ({ L with seen := _, relay := _, node := _ } : Family.Local ep p) = U at h
        have he := samples_block_eq U (i.beacon ep.genesisRoot digest k)
        rw [← hU] at he h
        exact he ▸ h
      · exact fun _ h => Or.inl h
    next => exact fun _ h => Or.inl h

private theorem samples_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).node.ac.observations = L.node.ac.observations := by
  simp only [Family.release]
  split <;> rfl

private theorem samples_ingest_sound {p : Public} (L : Family.Local ep p)
    (o : Wire.Object p.n) (ds) (Q : PayloadId → Time → Prop)
    (hs : ∀ b t, (b,t) ∈ L.node.ac.observations → Q b t)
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
      · generalize hU : Family.transition _ _ = U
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
    (hs : ∀ b t, (b,t) ∈ L.node.ac.observations → Q b t) :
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

private theorem ingest_time {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).time = L.time := by
  classical
  unfold Family.ingest
  dsimp only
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
      · generalize hU : Family.transition _ _ = U
        have he : U.time = L.time := by rw [← hU]; rfl
        split <;> exact he
      · rfl
    next => rfl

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
    (ho : ObjectSound (p := p) Q L.time o) :
    PendingItems (Family.process L o ds) ∧ SamplesSound Q (Family.process L o ds) := by
  unfold Family.process
  suffices h : ∀ xs : List (Wire.Object p.n), (∀ x ∈ xs, x ∈ o.parts) →
      ∀ U : Family.Local ep p, U.time = L.time → PendingItems U → SamplesSound Q U →
        let R := xs.foldl (fun u x => let W := Family.release (Family.ingest u x ds)
          Family.retry W.pending.length W) U
        PendingItems R ∧ SamplesSound Q R by
    exact h _ (fun x hx => List.mem_reverse.mp hx) L rfl hp hs
  intro xs
  induction xs with
  | nil => exact fun _ _ _ hp hs => ⟨hp, hs⟩
  | cons x xs ih =>
    intro hx U ht hp hs
    simp only [List.foldl_cons]
    let W := Family.release (Family.ingest U x ds)
    have hW : SamplesSound Q W := by
      unfold SamplesSound
      rw [samples_release]
      exact samples_ingest_sound U x ds Q hs (ht.symm ▸ ho x (hx x (List.mem_cons_self ..)))
    obtain ⟨hp', hs'⟩ := sound_retry W _ Q ((hp.ingest x ds).release) hW
    apply ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) _ _ hp' hs'
    exact (retry_time W _).trans ((release_time _).trans ((ingest_time ..).trans ht))

private theorem process_time {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.process L o ds).time = L.time := by
  unfold Family.process
  generalize o.parts.reverse = xs
  induction xs generalizing L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, retry_time, release_time, ingest_time]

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

set_option backward.isDefEq.respectTransparency false in
private theorem samples_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    L.node.ac.observations ⊆ (Family.recordOwn L o ds).node.ac.observations := by
  classical
  let U := Family.release (Family.ingest L o ds)
  have h : L.node.ac.observations ⊆ (Family.retry U.pending.length U).node.ac.observations :=
    List.Subset.trans ((samples_release (Family.ingest L o ds)).symm ▸ observations_ingest L o ds)
      (samples_retry _ U)
  simp only [Family.recordOwn]
  cases o.msg with
  | item _ => exact h
  | data a =>
    cases a with
    | ac m =>
      cases m <;> try exact h
      rename_i e
      let R := Family.retry U.pending.length U
      let W := Family.transition R (Goldilocks.Node.onMessage R.key R.node R.time
        (.observation ⟨e.slot, e.root, e.payload⟩))
      change L.node.ac.observations ⊆
        (if e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
            (∃ B u, (B, u) ∈ R.node.ac.blocks ∧ e.Binds B id) then
          Family.retry W.pending.length W else R).node.ac.observations
      by_cases hg : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
          (∃ B u, (B, u) ∈ R.node.ac.blocks ∧ e.Binds B id)
      · rw [ite_eq_left hg]
        exact List.Subset.trans h
          (List.Subset.trans (observations_onMessage R _) (samples_retry _ W))
      · rw [ite_eq_right hg]
        exact h
    | fg _ => exact h
    | forwarded => exact h

set_option backward.isDefEq.respectTransparency false in
private theorem sound_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds)
    (Q : PayloadId → Time → Prop) (hp : PendingItems L) (hs : SamplesSound Q L)
    (ho : ∀ b, o.msg = .data (.ac (.observation b)) → Q b L.time)
    (he : ∀ P, o.msg = .data (.ac (.envelope P)) → Q (envelopePayload P) L.time) :
    PendingItems (Family.recordOwn L o ds) ∧ SamplesSound Q (Family.recordOwn L o ds) := by
  classical
  let U := Family.release (Family.ingest L o ds)
  let R := Family.retry U.pending.length U
  have hU : SamplesSound Q U := by
    unfold SamplesSound
    rw [samples_release]
    exact samples_ingest_sound L o ds Q hs ho
  obtain ⟨hp', hs'⟩ := sound_retry U U.pending.length Q ((hp.ingest o ds).release) hU
  have ht : R.time = L.time :=
    (retry_time ..).trans ((release_time ..).trans (ingest_time ..))
  simp only [Family.recordOwn]
  split
  next P hm =>
    split
    · let W := Family.transition R (Goldilocks.Node.onMessage R.key R.node R.time
        (.observation ⟨P.slot, P.root, P.payload⟩))
      have hW : SamplesSound Q W := by
        intro b t hb
        by_cases hold : (b,t) ∈ R.node.ac.observations
        · exact hs' b t hold
        obtain ⟨h, rfl⟩ := new_sample_message R
          (.observation ⟨P.slot, P.root, P.payload⟩) b t hb hold
        obtain rfl := Message.observation.inj h
        rw [ht, ← envelopePayload_eq P]
        exact he P hm
      exact sound_retry W W.pending.length Q hp' hW
    · exact ⟨hp', hs'⟩
  next => exact ⟨hp', hs'⟩

private theorem sound_receive {p : Public} (L : Family.Local ep p) (t : Time)
    (Q : PayloadId → Time → Prop) (hs : SamplesSound Q L)
    (hp : ∀ e ∈ L.pending, ObjectSound (p := p) Q t e.1) :
    let U := (Family.act L (.receive t)).1
    U.time = t ∧ PendingItems U ∧ SamplesSound Q U := by
  simp only [Family.act]
  suffices h : ∀ (xs : List (Wire.Object p.n × List (Wire.Item p.n × Nat)))
      (U : Family.Local ep p), U.time = t → PendingItems U → SamplesSound Q U →
      (∀ e ∈ xs, ObjectSound (p := p) Q t e.1) →
      let R := xs.foldl (fun u (o, ds) => Family.process u o ds) U
      R.time = t ∧ PendingItems R ∧ SamplesSound Q R by
    exact h L.pending {L with time := t, pending := []} rfl (by simp [PendingItems]) hs hp
  intro xs
  induction xs with
  | nil => exact fun _ ht hp hs _ => ⟨ht, hp, hs⟩
  | cons e xs ih =>
    intro U ht hp hs he
    simp only [List.foldl_cons]
    obtain ⟨hp', hs'⟩ := sound_process U e.1 e.2 Q hp hs (ht.symm ▸ he e (List.mem_cons_self ..))
    exact ih _ ((process_time ..).trans ht) hp' hs' (fun x hx => he x (List.mem_cons_of_mem _ hx))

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
    (hparts : ∀ e ∈ L.pending, ObjectSound (p := p) Q L.time e.1)
    (ht : ∀ t, d = .receive t → t = L.time) :
    let U := (Family.act L d).1
    U.time = L.time ∧ PendingItems U ∧ SamplesSound Q U := by
  cases d with
  | receive t =>
    obtain rfl := ht t rfl
    exact sound_receive L L.time Q hs hparts
  | release =>
    exact ⟨release_time _, hp.release, fun b t h => hs b t ((samples_release L) ▸ h)⟩
  | tick t => exact ⟨rfl, hp, fun b u h => hs b u ((samples_tick_eq L t) ▸ h)⟩
  | offer s => simp only [Family.act]; split <;> exact ⟨rfl, hp, hs⟩
  | attest =>
    simp only [Family.act]
    split
    · exact ⟨rfl, hp, hs⟩
    split
    · exact ⟨rfl, hp, hs⟩
    · split <;> exact ⟨rfl, hp, hs⟩
  | propose s =>
    have h : (Goldilocks.Node.acProposal L.node L.time).1.ac.observations =
        L.node.ac.observations := by
      change (AC.proposal (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.observations = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    exact (by split <;> exact ⟨rfl, hp, fun b t hb => hs b t (h ▸ hb)⟩)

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

end Consensus.EpbsGoldilocks

end
