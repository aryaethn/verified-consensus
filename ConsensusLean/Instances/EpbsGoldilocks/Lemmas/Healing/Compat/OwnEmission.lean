module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

/-! # Own HEADs come from recorded emissions

Stock `HonestObjects.pool_vote` (`Goldilocks/Milestones/Spec/AC/Events.lean:135-136`) is an
obligation there; here it is proved. An own HEAD enters the outbox only as a `tryHead` emission,
and the pool only as that emission or as a received ballot; `tryHead` records the emission in the
voter tally it appends (`modifyHead ... emittedHead := some ballot`), and tallies only grow by
prepending. So, across one node event, every own HEAD that is newly queued, released, or in the
pool (unless backed by a seen object) is the emitted HEAD of a tally the event appended
(`EFresh`, `EFreshOut`). -/

public section

namespace Consensus.EpbsGoldilocks.Compat

open Goldilocks.AC (ACParams)

section AC

variable {sp : ACParams}

private theorem optimistic_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ∃ qs, (AC.optimistic sp A Φ t).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.emittedHead = none := by
  classical
  have record (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
    unfold AC.record
    split <;> rfl
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp⟩
    | (simp only [record]; first | exact ⟨[], rfl, by simp⟩ | exact ⟨[_], rfl, by simp⟩)

private theorem receive_tallies (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).tallies = A.tallies := by
  cases m <;> simp only [AC.receive] <;> try (split <;> rfl)

private theorem receive_heads (A : State sp.n) (t : Time) (m : Message sp.n) :
    ∀ e ∈ (AC.receive sp A t m).heads, e ∈ A.heads ∨ m = .head e.1 := by
  classical
  intro e he
  cases m with
  | head b =>
    change e ∈ A.heads.receive sp t (fun _ => True) b at he
    rcases AC.pool_receive_sub A.heads t _ b he with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h])
  | ptc _ => exact Or.inl he
  | bid _ => simp only [AC.receive] at he; split at he <;> exact Or.inl he
  | envelope _ => simp only [AC.receive] at he; split at he <;> exact Or.inl he
  | observation _ => simp only [AC.receive] at he; split at he <;> exact Or.inl he

/-- One AC call from `A` to `U` with emissions `es`: a prefix `qs` of new tallies records every
emitted HEAD, and every new pool entry is the received ballot or a recorded emission. -/
def EmitStep (A U : State sp.n) (es : List (AC.Em sp)) (m : Option (Message sp.n)) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧
    (∀ e ∈ es, ∀ h, e.msg = .head h → ∃ q ∈ qs, q.emittedHead = some h) ∧
    ∀ e ∈ U.heads, e ∈ A.heads ∨ m = some (.head e.1) ∨ ∃ q ∈ qs, q.emittedHead = some e.1

theorem emitStep_iff {A U : State sp.n} {es : List (AC.Em sp)} {m : Option (Message sp.n)} :
    EmitStep A U es m ↔ ∃ qs, U.tallies = qs ++ A.tallies ∧
      (∀ e ∈ es, ∀ h, e.msg = .head h → ∃ q ∈ qs, q.emittedHead = some h) ∧
      ∀ e ∈ U.heads, e ∈ A.heads ∨ m = some (.head e.1) ∨
        ∃ q ∈ qs, q.emittedHead = some e.1 := Iff.rfl

private theorem EmitStep.of_eq {A U : State sp.n} {m : Option (Message sp.n)}
    (ht : U.tallies = A.tallies) (hh : U.heads = A.heads) : EmitStep A U [] m :=
  ⟨[], ht, fun _ h => (List.not_mem_nil h).elim, fun _ he => Or.inl (hh ▸ he)⟩

/-- A step without emissions followed by one with. -/
private theorem EmitStep.trans {A B C : State sp.n} {es : List (AC.Em sp)}
    {m : Option (Message sp.n)} (h₁ : EmitStep A B [] m) (h₂ : EmitStep B C es none) :
    EmitStep A C es m := by
  obtain ⟨xs, hx, -, hxh⟩ := h₁
  obtain ⟨ys, hy, hye, hyh⟩ := h₂
  refine ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun e he h hm => ?_, fun e he => ?_⟩
  · obtain ⟨q, hq, hqe⟩ := hye e he h hm
    exact ⟨q, List.mem_append_left _ hq, hqe⟩
  · rcases hyh e he with h | h | ⟨q, hq, hqe⟩
    · rcases hxh e h with h | h | ⟨q, hq, hqe⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨q, List.mem_append_right _ hq, hqe⟩)
    · cases h
    · exact Or.inr (Or.inr ⟨q, List.mem_append_left _ hq, hqe⟩)

private theorem emitStep_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (m : Option (Message sp.n)) : EmitStep A (AC.optimistic sp A Φ t) [] m := by
  obtain ⟨qs, hqs, -⟩ := optimistic_tallies A Φ t
  exact ⟨qs, hqs, fun _ h => (List.not_mem_nil h).elim,
    fun e he => Or.inl (AC.optimistic_pool ▸ he)⟩

/-- The voting branch of `tryHead`: the voter tally now records `b`, `b` is received, then the
optimistic step. -/
private theorem emitStep_vote {A R : State sp.n} (Φ : Frame sp.n) (t : Time) {b : HeadVote sp.n}
    {es : List (AC.Em sp)} (hR : ∃ q, R.tallies = q :: A.tallies ∧ q.emittedHead = some b)
    (hRh : R.heads = A.heads) (hes : ∀ e ∈ es, ∀ h, e.msg = .head h → h = b) :
    EmitStep A (AC.optimistic sp (AC.receive sp R t (.head b)) Φ t) es none := by
  obtain ⟨q, hq, hqb⟩ := hR
  obtain ⟨qs, hqs, -⟩ := optimistic_tallies (AC.receive sp R t (.head b)) Φ t
  refine ⟨qs ++ [q], ?_, fun e he h hm => ⟨q, List.mem_append_right _ (List.mem_singleton_self _),
    by rw [hqb, hes e he h hm]⟩, fun e he => ?_⟩
  · rw [hqs, receive_tallies, hq]; simp
  · rw [AC.optimistic_pool] at he
    rcases receive_heads R t _ e he with h | h
    · exact Or.inl (hRh ▸ h)
    · injection h with h
      exact Or.inr (Or.inr ⟨q, List.mem_append_right _ (List.mem_singleton_self _), by rw [hqb, h]⟩)

theorem emitStep_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    EmitStep A (AC.tryHead sp A Φ t self).1 (AC.tryHead sp A Φ t self).2 none := by
  classical
  unfold AC.tryHead
  dsimp -zeta only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  extract_lets
  split
  · exact .of_eq rfl rfl
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hH := congrArg (fun w : State sp.n × Node × _ => w.1.heads) hw
  dsimp only at hT hH
  have hshape : ∃ q, U.tallies = q :: A.tallies := by
    rw [← hT]
    exact ⟨_, rfl⟩
  have hUh : U.heads = A.heads := by rw [← hH]; rfl
  obtain ⟨q₀, hU⟩ := hshape
  split
  · exact .of_eq rfl rfl
  split
  · exact ⟨[q₀], hU, fun _ h => (List.not_mem_nil h).elim, fun e he => Or.inl (hUh ▸ he)⟩
  have hmod : ∀ f : Tally sp.n → Tally sp.n, List.modifyHead f U.tallies = f q₀ :: A.tallies :=
    fun f => by rw [hU]; rfl
  refine emitStep_vote Φ t ⟨_, hmod _, rfl⟩ (by rw [← hUh]) ?_
  intro e he h hm
  obtain rfl := List.mem_singleton.mp he
  injection hm with hm
  exact hm.symm

private theorem regular_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ qs, (AC.regular sp A Φ t s).tallies = qs ++ A.tallies := by
  unfold AC.regular
  dsimp only
  split
  · exact ⟨[_], rfl⟩
  · simp only [AC.record]
    split_ifs <;> exact ⟨[_], rfl⟩

private theorem regular_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).heads = A.heads := by
  unfold AC.regular
  dsimp only
  split
  · rfl
  · simp only [AC.record]
    split_ifs <;> rfl

theorem emitStep_tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    EmitStep A (AC.tick sp A Φ t self).1 (AC.tick sp A Φ t self).2 none := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact .of_eq rfl rfl
  split
  · exact emitStep_tryHead A Φ t self
  split
  · have hU : ∃ qs, (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).tallies =
          qs ++ A.tallies ∧
        (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).heads = A.heads := by
      split
      · exact ⟨[], rfl, rfl⟩
      · obtain ⟨qs, h⟩ := regular_tallies A Φ t (sp.slot t - 1)
        exact ⟨qs, h, regular_heads A Φ t _⟩
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    obtain ⟨qs, hqs, hh⟩ := hU
    split
    · obtain ⟨q, hq⟩ : ∃ q, (AC.walk sp U Φ t false true).1.tallies = q :: U.tallies :=
        ⟨_, rfl⟩
      refine ⟨q :: qs, ?_, fun e he h hm => ?_, fun e he => Or.inl (hh ▸ he)⟩
      · change (AC.walk sp U Φ t false true).1.tallies = _
        rw [hq, hqs]
        rfl
      · obtain rfl := List.mem_singleton.mp he
        cases hm
    · exact ⟨qs, hqs, fun _ h => (List.not_mem_nil h).elim, fun e he => Or.inl (hh ▸ he)⟩
  · exact .of_eq rfl rfl

/-- **Every AC call but a restart is an emission step**, with the received message for a
message call. -/
theorem emitStep_step (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) (m : Option (Message sp.n))
    (hm : ∀ m', c = .message m' → m = some m') :
    EmitStep A ((epbsAC sp).step self A Ψ t c).1 ((epbsAC sp).step self A Ψ t c).2 m := by
  have hE : EmitStep A (eraseState A) [] m := .of_eq rfl rfl
  cases c with
  | tick => exact hE.trans (emitStep_tick _ _ _ _)
  | proposal =>
    change EmitStep A (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1 [] m
    unfold AC.proposal
    dsimp only
    split
    · exact hE
    · exact ⟨[_], rfl, fun _ h => (List.not_mem_nil h).elim, fun e he => Or.inl he⟩
  | toFG => exact hE
  | restart => exact absurd rfl hc
  | message m' =>
    obtain rfl := hm m' rfl
    have h₁ : EmitStep A (AC.receive sp (eraseState A) t m') [] (some m') :=
      ⟨[], receive_tallies _ _ _, fun _ h => (List.not_mem_nil h).elim, fun e he => by
        rcases receive_heads _ t m' e he with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by rw [h]))⟩
    exact (h₁.trans (emitStep_optimistic _ _ _ none)).trans (emitStep_tryHead _ _ _ _)
  | block B =>
    refine hE.trans (EmitStep.trans ?_ (emitStep_tryHead _ _ _ _))
    refine EmitStep.trans ?_ (emitStep_optimistic _ _ _ none)
    split
    · exact .of_eq rfl rfl
    · exact .of_eq rfl rfl

end AC

section Local

open Family

variable {ep : EpbsParams} {p : Model.Public}

/-- `a` is the ballot of a HEAD candidate in `cs`. -/
def QHead (cs : List (Candidate p.n)) (a : HeadVote p.n) : Prop :=
  ∃ c ∈ cs, c.1 = .data (.ac (.head a))

theorem qHead_iff {cs : List (Candidate p.n)} {a : HeadVote p.n} :
    QHead cs a ↔ ∃ c ∈ cs, c.1 = .data (.ac (.head a)) := Iff.rfl

theorem qHead_append {cs ds : List (Candidate p.n)} {a : HeadVote p.n} :
    QHead (cs ++ ds) a ↔ QHead cs a ∨ QHead ds a := by
  constructor
  · rintro ⟨c, hc, h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, List.mem_append_left _ hc, h⟩
    · exact ⟨c, List.mem_append_right _ hc, h⟩

/-- `a` is the HEAD of an object among `os`. -/
def RelHeadIn (os : List (Wire.Object p.n)) (a : HeadVote p.n) : Prop :=
  ∃ o ∈ os, o.msg = .data (.ac (.head a))

/-- **From `L` to `U`, releasing `os`**: the key is kept, `seen` and the tallies grow (by a
prefix `qs`), every HEAD queued at `U` or released in `os` was queued at `L` or is recorded in
`qs`, and every own pool HEAD of `U` was in `L`'s pool, is recorded in `qs`, or is backed by a
seen object. -/
def EOut (L U : Local ep p) (os : List (Wire.Object p.n)) : Prop :=
  U.key = L.key ∧ L.seen ⊆ U.seen ∧ ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧
    (∀ a, QHead U.outbox a ∨ RelHeadIn os a →
      QHead L.outbox a ∨ ∃ q ∈ qs, q.emittedHead = some a) ∧
    ∀ e ∈ U.node.ac.heads, e.1.signer = U.key →
      e ∈ L.node.ac.heads ∨ (∃ q ∈ qs, q.emittedHead = some e.1) ∨ Wire.backed U.seen (.head e.1)

theorem eOut_iff {L U : Local ep p} {os : List (Wire.Object p.n)} : EOut L U os ↔
    U.key = L.key ∧ L.seen ⊆ U.seen ∧ ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧
      (∀ a, QHead U.outbox a ∨ RelHeadIn os a →
        QHead L.outbox a ∨ ∃ q ∈ qs, q.emittedHead = some a) ∧
      ∀ e ∈ U.node.ac.heads, e.1.signer = U.key →
        e ∈ L.node.ac.heads ∨ (∃ q ∈ qs, q.emittedHead = some e.1) ∨
          Wire.backed U.seen (.head e.1) := Iff.rfl

private theorem RelHeadIn.nil {a : HeadVote p.n} : ¬ RelHeadIn ([] : List (Wire.Object p.n)) a :=
  fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim

/-- No change of the node, the outbox or the key, and `seen` grows. -/
private theorem EOut.of_eq {L U : Local ep p} (hk : U.key = L.key) (hs : L.seen ⊆ U.seen)
    (ht : U.node.ac.tallies = L.node.ac.tallies) (hh : U.node.ac.heads = L.node.ac.heads)
    (ho : ∀ a, QHead U.outbox a → QHead L.outbox a) : EOut L U [] := by
  refine ⟨hk, hs, [], ht, fun a ha => ?_, fun e he hke => ?_⟩
  · rcases ha with ha | ha
    · exact Or.inl (ho a ha)
    · exact (RelHeadIn.nil ha).elim
  · rw [hh] at he
    exact Or.inl he

private theorem EOut.refl (L : Local ep p) : EOut L L [] :=
  .of_eq rfl (fun _ h => h) rfl rfl fun _ h => h

private theorem EOut.trans {L M U : Local ep p} {os os' : List (Wire.Object p.n)}
    (h₁ : EOut L M os) (h₂ : EOut M U os') : EOut L U (os ++ os') := by
  obtain ⟨hk₁, hs₁, xs, hx, ho₁, hh₁⟩ := h₁
  obtain ⟨hk₂, hs₂, ys, hy, ho₂, hh₂⟩ := h₂
  have hM : ∀ a, QHead M.outbox a ∨ (∃ q ∈ ys, q.emittedHead = some a) →
      QHead L.outbox a ∨ ∃ q ∈ ys ++ xs, q.emittedHead = some a := by
    rintro a (ha | ⟨q, hq, he⟩)
    · rcases ho₁ a (Or.inl ha) with ha | ⟨q, hq, he⟩
      · exact Or.inl ha
      · exact Or.inr ⟨q, List.mem_append_right _ hq, he⟩
    · exact Or.inr ⟨q, List.mem_append_left _ hq, he⟩
  refine ⟨hk₂.trans hk₁, List.Subset.trans hs₁ hs₂, ys ++ xs, by rw [hy, hx, List.append_assoc],
    fun a ha => ?_, fun e he hke => ?_⟩
  · rcases ha with ha | ⟨o, ho, hm⟩
    · exact hM a (ho₂ a (Or.inl ha))
    · rcases List.mem_append.mp ho with ho | ho
      · rcases ho₁ a (Or.inr ⟨o, ho, hm⟩) with ha | ⟨q, hq, he⟩
        · exact Or.inl ha
        · exact Or.inr ⟨q, List.mem_append_right _ hq, he⟩
      · exact hM a (ho₂ a (Or.inr ⟨o, ho, hm⟩))
  · rcases hh₂ e he hke with h | ⟨q, hq, hqe⟩ | h
    · rcases hh₁ e h (hk₂ ▸ hke) with h | ⟨q, hq, hqe⟩ | ⟨o, ho, hm⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨q, List.mem_append_right _ hq, hqe⟩)
      · exact Or.inr (Or.inr ⟨o, hs₂ ho, hm⟩)
    · exact Or.inr (Or.inl ⟨q, List.mem_append_left _ hq, hqe⟩)
    · exact Or.inr (Or.inr h)

/-- An AC call as a transition, with the received message's backing. -/
private theorem eOut_transition {L : Local ep p} {c : (epbsAC (params L)).Call} {t : Time}
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac)
    (hc : c ≠ .restart) (m : Option (Message p.n))
    (hm : ∀ m', c = .message m' → m = some m')
    (hb : ∀ a, m = some (.head a) → Wire.backed L.seen (.head a))
    (cuts : List (Goldilocks.Cut (epbsAC (params L))))
    (hcuts : ∀ l, .ac l ∈ cuts → l.emits = ((epbsAC (params L)).step L.key nd.ac
      (Goldilocks.Node.frame nd) t c).2) :
    EOut L (transition L ((Goldilocks.Node.acCall L.key nd t c).1, cuts)) [] := by
  obtain ⟨qs, hqs, hes, hhs⟩ := emitStep_step nd.ac (Goldilocks.Node.frame nd) t L.key c hc m hm
  refine ⟨rfl, fun _ h => h, qs, by rw [← hnd]; exact hqs, fun a ha => ?_, fun e he hke => ?_⟩
  · rcases ha with ha | ha
    · change QHead (L.outbox ++ _) a at ha
      rcases qHead_append.mp ha with ha | ha
      · exact Or.inl ha
      obtain ⟨c', hc', ha⟩ := ha
      right
      obtain ⟨cut, hcut, hc'⟩ := List.mem_flatMap.mp hc'
      cases cut with
      | fg _ => cases hc'
      | ac l =>
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc'
        have hm' : e.msg = .head a := by injection ha with ha; injection ha
        exact hes e (hcuts l hcut ▸ he) a hm'
    · exact (RelHeadIn.nil ha).elim
  · rcases hhs e he with h | h | h
    · exact Or.inl (hnd ▸ h)
    · exact Or.inr (Or.inr (hb e.1 h))
    · exact Or.inr (Or.inl h)

private theorem eOut_onMessage (L : Local ep p) (m : Message p.n)
    (hb : ∀ a, m = .head a → Wire.backed L.seen (.head a)) :
    EOut L (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) [] :=
  eOut_transition (c := .message m) (t := L.time) L.node rfl nofun
    (some m) (fun _ h => by cases h; rfl)
    (fun a h => hb a (Option.some.inj h)) _ (fun l hl => by
      have hl' := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
      subst l
      rfl)

private theorem eOut_onBlock (L : Local ep p) (B : Beacon p.n) :
    EOut L (transition L (Goldilocks.Node.onBlock L.key L.node L.time B)) [] := by
  unfold Goldilocks.Node.onBlock
  split
  · exact .of_eq rfl (fun _ h => h) rfl rfl fun a ha => by
      change QHead (L.outbox ++ _) a at ha
      exact (qHead_append.mp ha).resolve_right fun ⟨_, h, _⟩ => by cases h
  split
  · exact .of_eq rfl (fun _ h => h) rfl rfl fun a ha => by
      change QHead (L.outbox ++ _) a at ha
      exact (qHead_append.mp ha).resolve_right fun ⟨_, h, _⟩ => by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
        cases h
  · rename_i fg _
    exact eOut_transition (c := .block B) (t := L.time) {L.node with fg := fg} rfl nofun
      none (fun _ h => by cases h)
      (fun _ h => by cases h) _ (fun l hl => by
        rcases List.mem_cons.mp hl with hbad | hl
        · cases hbad
        have hl' := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
        subst l
        rfl)

/-- Seen grows by `o`, nothing else changes. -/
private theorem eOut_see (L : Local ep p) (o : Wire.Object p.n) (rl : List (Wire.Object p.n)) :
    EOut L {L with seen := o :: L.seen, relay := rl} [] :=
  .of_eq rfl (fun _ h => List.mem_cons_of_mem _ h) rfl rfl fun _ h => h

private theorem eOut_ingest (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : EOut L (ingest L o ds) [] := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact .refl _
  split
  · exact .refl _
  split
  · exact .refl _
  split
  · exact .of_eq rfl (fun _ h => h) rfl rfl fun _ h => h
  have hS : EOut L {L with seen := o :: L.seen} [] :=
    .of_eq rfl (fun _ h => List.mem_cons_of_mem _ h) rfl rfl fun _ h => h
  split
  · rename_i m hm
    split
    · rename_i ha
      let L' : Local ep p := { L with
        seen := o :: L.seen
        relay := if ∀ x, m ≠ .observation x then o :: L.relay else L.relay }
      refine (eOut_see L o _ : EOut L L' []).trans
        (eOut_onMessage L' m fun a hma => ⟨o, List.mem_cons_self, ?_, ?_⟩)
      · rw [hm, hma]
      · subst hma; exact ha
    · exact hS
  · split
    · rename_i a _ _
      let L' : Local ep p := { L with
        seen := o :: L.seen
        relay := o :: L.relay }
      refine (eOut_see L o (o :: L.relay) : EOut L L' []).trans
        (.of_eq rfl (fun _ h => h) rfl rfl fun x hx => ?_)
      change QHead (L'.outbox ++ _) x at hx
      exact (qHead_append.mp hx).resolve_right fun ⟨_, h, _⟩ => by
        cases h
    · exact hS
  · exact hS
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := { L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}} }
        have hU : EOut L U [] :=
          hS.trans ⟨rfl, fun _ h => h, [], rfl, fun a ha => ha.elim Or.inl
            (fun h => (RelHeadIn.nil h).elim), fun e he _ => Or.inl he⟩
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : EOut L W [] := hU.trans (eOut_onBlock U B)
        change EOut L (if W.node.fg.blocks B.root = some B then _ else W) []
        split
        · exact hw.trans (.of_eq rfl (fun _ h => h) rfl rfl fun _ h => h)
        · exact hw
      · exact hS
    · exact hS

private theorem eOut_release (L : Local ep p) : EOut L (release L) [] := by
  unfold Family.release
  dsimp only
  split
  · exact .of_eq rfl (fun _ h => h) rfl rfl fun _ h => h
  · exact .of_eq rfl (fun _ h => h) rfl rfl fun a ha => by
      change QHead (L.outbox ++ _) a at ha
      exact (qHead_append.mp ha).resolve_right fun ⟨c, hc, hca⟩ => by
        obtain rfl := List.mem_singleton.mp hc
        cases hca

private theorem eOut_retry (k : Nat) (L : Local ep p) : EOut L (retry k L) [] := by
  classical
  induction k generalizing L with
  | zero => exact .refl _
  | succ k ih =>
    rw [Family.retry]
    split
    · exact .refl _
    · rename_i e he
      exact ((EOut.of_eq (U := {L with pending := L.pending.erase e}) rfl (fun _ h => h) rfl
        rfl fun _ h => h).trans (eOut_ingest _ _ _)).trans ((eOut_release _).trans (ih _))

private theorem eOut_process (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : EOut L (process L o ds) [] := by
  unfold Family.process
  refine List.foldlRecOn (motive := fun U => EOut L U []) _ _
    (.of_eq rfl (fun _ h => h) rfl rfl fun _ h => h) ?_
  · intro U hu x _
    exact hu.trans ((eOut_ingest U x ds).trans ((eOut_release _).trans (eOut_retry _ _)))

private theorem eOut_flush (U : Local ep p) :
    EOut U {({U with outbox := [], forwards := []} : Local ep p) with
      outbox := [] ++ (U.outbox ++ U.forwards.map forwardCandidate)} [] :=
  .of_eq rfl (fun _ h => h) rfl rfl fun a ha => by
    change QHead ([] ++ (U.outbox ++ U.forwards.map forwardCandidate)) a at ha
    rw [List.nil_append] at ha
    refine (qHead_append.mp ha).resolve_right fun ⟨c, hc, hca⟩ => ?_
    obtain ⟨⟨t, _ | m, cs⟩, -, rfl⟩ := List.mem_map.mp hc <;> cases hca

private theorem eOut_append_noHead {L U : Local ep p} (hk : U.key = L.key)
    (hs : L.seen ⊆ U.seen) (ht : U.node.ac.tallies = L.node.ac.tallies)
    (hh : U.node.ac.heads = L.node.ac.heads) {cs : List (Candidate p.n)}
    (ho : U.outbox = L.outbox ++ cs) (hc : ∀ a, ¬ QHead cs a) : EOut L U [] :=
  .of_eq hk hs ht hh fun a ha => by
    rw [ho] at ha
    exact (qHead_append.mp ha).resolve_right (hc a)

private theorem eOut_recordOwn (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : EOut L (recordOwn L o ds) [] := by
  let R := Family.noteProposals L [o] ds
  let W := Family.release (Family.ingest R o ds)
  have hf : EOut L (Family.retry (if L.atTick then 0 else W.pending.length) W) [] :=
    ((EOut.of_eq (U := R) rfl (fun _ h => h) rfl rfl fun _ h => h).trans
      (eOut_ingest R o ds)).trans ((eOut_release _).trans (eOut_retry _ _))
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else W.pending.length) W = U at hf ⊢
    split
    · exact (hf.trans (eOut_onMessage U _ fun _ h => by cases h)).trans (eOut_retry _ _)
    · exact hf
  · exact hf

private theorem eOut_act (L : Local ep p) (d : Duty) :
    EOut L {(Family.act L d).1 with
      outbox := (Family.act L d).1.outbox ++ (Family.act L d).2} [] := by
  classical
  cases d with
  | receive t =>
    let S : Local ep p := {L with time := t, inbox := []}
    let U := L.inbox.foldl (fun u (o, ds) => Family.process u o ds) S
    have hu : EOut S U [] := List.foldlRecOn
      (motive := fun U => EOut S U []) _ _ (.refl _)
      (fun _ hw e _ => hw.trans (eOut_process _ e.1 e.2))
    exact ((EOut.of_eq (U := S) rfl (fun _ h => h) rfl rfl fun _ h => h).trans hu).trans
      (eOut_flush U)
  | tick t =>
    let r := Goldilocks.Node.acCall L.key L.node t .tick
    let U := publish L none (r.1, [r.2])
    have hU : EOut L U [] := eOut_transition (c := .tick) (t := t) L.node rfl nofun none
      nofun (fun _ h => by cases h) _ (fun l hl => by
        have hl' := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
        subst l
        rfl)
    exact hU.trans (eOut_flush U)
  | propose s =>
    obtain ⟨qs, hqs, -, hhs⟩ := emitStep_step L.node.ac (Goldilocks.Node.frame L.node) L.time
      L.key .proposal nofun none nofun
    have hk : EOut L {L with node := (Goldilocks.Node.acProposal L.node L.time).1} [] :=
      ⟨rfl, fun _ h => h, qs, hqs, fun a ha => ha.elim Or.inl
        (fun h => (RelHeadIn.nil h).elim), fun e he _ => by
          rcases hhs e he with h | h | h
          · exact Or.inl h
          · cases h
          · exact Or.inr (Or.inl h)⟩
    unfold Family.act
    dsimp only
    split
    · exact hk.trans (eOut_append_noHead rfl (fun _ h => h) rfl rfl rfl
        (fun _ ⟨_, hc, _⟩ => by cases hc))
    · exact hk.trans (eOut_append_noHead rfl (fun _ h => h) rfl rfl rfl
        (fun a ⟨c, hc, hca⟩ => by
          obtain rfl := List.mem_singleton.mp hc
          cases hca))
  | offer s =>
    generalize hX : Family.act L (.offer s) = X
    unfold Family.act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · exact eOut_append_noHead rfl (fun _ h => h) rfl rfl rfl (fun a ⟨c, hc, hca⟩ => by
        obtain rfl := List.mem_singleton.mp hc
        cases hca)
    · exact eOut_append_noHead rfl (fun _ h => h) rfl rfl rfl (fun _ ⟨_, hc, _⟩ => by cases hc)
  | release => exact (eOut_release L).trans (eOut_flush _)
  | retry => exact (eOut_retry _ L).trans (eOut_flush _)
  | attest =>
    generalize hX : Family.act L .attest = X
    unfold Family.act at hX
    dsimp only at hX
    split at hX
    · subst hX
      exact eOut_append_noHead rfl (fun _ h => h) rfl rfl rfl (fun _ ⟨_, hc, _⟩ => by cases hc)
    split at hX
    · subst hX
      exact eOut_append_noHead rfl (fun _ h => h) rfl rfl rfl (fun _ ⟨_, hc, _⟩ => by cases hc)
    · split at hX <;> subst hX
      · exact eOut_append_noHead rfl (fun _ h => h) rfl rfl rfl
          (fun _ ⟨_, hc, _⟩ => by cases hc)
      · exact eOut_append_noHead rfl (fun _ h => h) rfl rfl rfl (fun a ⟨c, hc, hca⟩ => by
          obtain rfl := List.mem_singleton.mp hc
          cases hca)

end Local

section Engine

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

set_option linter.unusedSectionVars false in
private theorem eOut_releaseAll (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (cs : List (Wire.Object (Fintype.card V))) :
    EOut nd.st (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.st [] :=
  releaseAll_invariant (P := protoOf (epbsFamily ep) r.1) (fun U => EOut nd.st U []) _ _ _ _
    (fun s o ds _ hs => hs.trans (eOut_recordOwn s o ds)) (.refl _)

private theorem eOut_dutyStep (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (d : Duty) :
    EOut nd.st (r.2.dutyStep v nd d).1.st (r.2.dutyStep v nd d).2 := by
  by_cases hk : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d)
  · let U := Family.act nd.st d
    let start : Model.Node (protoOf (epbsFamily ep) r.1) := ⟨U.1, nd.seen⟩
    let cs := r.2.signedCandidate v d U.2
    let post := releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) start cs
    have heq : r.2.dutyStep v nd d = post := by
      rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hk]
      rfl
    rw [heq]
    have hA := eOut_act nd.st d
    obtain ⟨hk₂, hs₂, ys, hy, ho₂, hh₂⟩ := eOut_iff.mp (eOut_releaseAll r v start cs)
    have hM : EOut {U.1 with outbox := U.1.outbox ++ U.2} post.1.st post.2 := by
      refine ⟨hk₂, hs₂, ys, hy, fun a ha => ?_, hh₂⟩
      rcases ha with ha | ⟨o, ho, hm⟩
      · rcases ho₂ a (Or.inl ha) with ha | ha
        · exact Or.inl (qHead_append.mpr (Or.inl ha))
        · exact Or.inr ha
      · obtain ⟨m, parts, hmem, _, _, rfl⟩ := (r.2.mem_signedCandidate).mp
          (releaseAll_subset r.2.hash (r.2.ownKey v) start cs o ho)
        exact Or.inl (qHead_append.mpr (Or.inr ⟨(m, parts), hmem, hm⟩))
    exact List.nil_append post.2 ▸ hA.trans hM
  · have heq : r.2.dutyStep v nd d = (nd, []) := by
      rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_right hk]
    rw [heq]
    exact .refl _

private theorem eOut_runDuties (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (ds : List Duty) :
    EOut nd.st (r.2.runDuties v nd ds).1.st (r.2.runDuties v nd ds).2 := by
  induction ds generalizing nd with
  | nil =>
    rw (config := {transparency := .default}) [r.2.runDuties_nil]
    exact .refl _
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    exact (eOut_dutyStep r v nd d).trans (ih _)

private theorem eOut_gossip (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (t : Time) :
    let g := releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)
    EOut nd.st g.1.st g.2 := by
  obtain ⟨hk, hs, qs, hq, ho, hh⟩ := eOut_iff.mp <| eOut_releaseAll r v nd
    (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)
  refine ⟨hk, hs, qs, hq, fun a ha => ?_, hh⟩
  rcases ha with ha | ⟨o, hor, hm⟩
  · exact ho a (Or.inl ha)
  · exfalso
    have hc := releaseAll_subset (P := protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) _ _
      o hor
    obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp hc
    change mc ∈ (if nd.st.relay.isEmpty then [] else
      [(Model.Msg.data Wire.Body.forwarded, nd.st.relay)] :
        List (Family.Candidate (Fintype.card V))) at hmc
    split at hmc
    · cases hmc
    · obtain rfl := List.mem_singleton.mp hmc
      cases hm

/-- **One tick**: from the node before it to the node after, releasing what it releases. -/
theorem eOut_tick (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (t : Time) :
    EOut nd.st (r.2.tick nd v t).1.st (r.2.tick nd v t).2 := by
  let start : Model.Node (protoOf (epbsFamily ep) r.1) :=
    ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  have h0 : EOut nd.st start.st [] := .of_eq rfl (fun _ h => h) rfl rfl fun _ h => h
  cases hw : r.1.awake v t
  · rw (config := {transparency := .default}) [r.2.tick_of_asleep _ _ _ hw]
    exact h0
  · rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ hw]
    exact h0.trans ((eOut_runDuties r v start _).trans (eOut_gossip r v _ t))

/-- **One delivery**: from the node before it to the node after, releasing what it releases. -/
theorem eOut_deliver (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (o : (protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    EOut nd.st (r.2.deliver nd v o t).1.st (r.2.deliver nd v o t).2 := by
  let start : Model.Node (protoOf (epbsFamily ep) r.1) :=
    ⟨(protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
  have h0 : EOut nd.st start.st [] := .of_eq rfl (fun _ h => h) rfl rfl fun a ha => ha
  rw (config := {transparency := .default}) [r.2.deliver_eq]
  exact h0.trans ((eOut_runDuties r v start _).trans (eOut_gossip r v _ t))

/-- The tallies an event appends, as `talliesAt`. -/
private theorem mem_talliesAt {v : V} {j : Nat} {qs}
    (h : (Reads.atCut r v (j + 1)).node.ac.tallies = qs ++ (Reads.atCut r v j).node.ac.tallies)
    {q : Tally (Fintype.card V)} : q ∈ Reads.talliesAt r v j ↔ q ∈ qs := by
  unfold Reads.talliesAt
  dsimp only
  rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]
  exact List.mem_reverse

/-- Every own HEAD queued or in the pool at cut `i`, or released at an event before `i`, is
recorded by a tally of an event before `i`, the pool one unless backed by a seen object. -/
private def OwnInv (v : V) (i : Nat) : Prop :=
  let L := Reads.atCut r v i
  let Em := fun (a : HeadVote (Fintype.card V)) (j : Nat) =>
    ∃ q ∈ Reads.talliesAt r v j, q.emittedHead = some a
  (∀ a, QHead L.outbox a → ∃ j < i, Em a j) ∧
  (∀ e ∈ L.node.ac.heads, e.1.signer = L.key →
    (∃ j < i, Em e.1 j) ∨ Wire.backed L.seen (.head e.1)) ∧
  ∀ j < i, ∀ τ, r.2.SendsAt v j τ → ∀ a, RelHeadIn (r.2.releasesAt j) a → ∃ j' ≤ j, Em a j'

private theorem talliesAt_same {v : V} {j : Nat}
    (h : (Reads.atCut r v (j + 1)).node.ac.tallies = (Reads.atCut r v j).node.ac.tallies) :
    Reads.talliesAt r v j = [] := by
  unfold Reads.talliesAt
  dsimp only
  rw [h, Nat.sub_self, List.take_zero, List.reverse_nil]

private theorem ownInv_step {v : V} {i : Nat} {R : List (Wire.Object (Fintype.card V))}
    (ih : OwnInv r v i) (hE : EOut (Reads.atCut r v i) (Reads.atCut r v (i + 1)) R)
    (hR : ∀ τ, r.2.SendsAt v i τ → r.2.releasesAt i = R) : OwnInv r v (i + 1) := by
  unfold OwnInv at ih ⊢
  dsimp only at ih ⊢
  obtain ⟨ho, hh, hr⟩ := ih
  obtain ⟨hk, hs, qs, hq, ho', hh'⟩ := eOut_iff.mp hE
  have hnew : ∀ a, (∃ q ∈ qs, q.emittedHead = some a) →
      ∃ q ∈ Reads.talliesAt r v i, q.emittedHead = some a := fun a ⟨q, hq', he⟩ =>
    ⟨q, (mem_talliesAt r hq).mpr hq', he⟩
  refine ⟨fun a ha => ?_, fun e he hke => ?_, fun j hj τ hsd a ha => ?_⟩
  · rcases ho' a (Or.inl ha) with ha | ha
    · obtain ⟨j, hj, h⟩ := ho a ha
      exact ⟨j, by omega, h⟩
    · exact ⟨i, Nat.lt_succ_self i, hnew a ha⟩
  · rcases hh' e he hke with h | h | h
    · rcases hh e h (hk ▸ hke) with ⟨j, hj, h⟩ | ⟨o, hoS, hm⟩
      · exact Or.inl ⟨j, by omega, h⟩
      · exact Or.inr ⟨o, hs hoS, hm⟩
    · exact Or.inl ⟨i, Nat.lt_succ_self i, hnew e.1 h⟩
    · exact Or.inr h
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact hr j hj τ hsd a ha
    · rw [hR τ hsd] at ha
      rcases ho' a (Or.inr ha) with ha | ha
      · obtain ⟨j', hj', h⟩ := ho a ha
        exact ⟨j', hj'.le, h⟩
      · exact ⟨j, le_rfl, hnew a ha⟩

private theorem ownInv_atCut (v : V) : ∀ i, OwnInv r v i := by
  intro i
  induction i with
  | zero =>
    unfold OwnInv
    dsimp only
    refine ⟨fun a ha => ?_, fun e he => ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · obtain ⟨c, hc, _⟩ := qHead_iff.mp ha
      change c ∈ ([] : List _) at hc
      cases hc
    · change e ∈ ([] : List _) at he
      cases he
  | succ i ih =>
    unfold OwnInv at ih ⊢
    dsimp only at ih ⊢
    obtain ⟨ho, hh, hr⟩ := ih
    -- earlier releases are unchanged
    have hold : ∀ j < i, ∀ τ, r.2.SendsAt v j τ → ∀ a, RelHeadIn (r.2.releasesAt j) a →
        ∃ j' ≤ j, ∃ q ∈ Reads.talliesAt r v j', q.emittedHead = some a := hr
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      have hst : r.2.stateBefore (i + 1) = r.2.stateBefore i := by
        unfold Model.Run.stateBefore
        rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ i))]
      have hL : Reads.atCut r v (i + 1) = Reads.atCut r v i := by
        unfold Reads.atCut; rw [hst]
      rw [hL]
      refine ⟨fun a ha => ?_, fun e he' hk => ?_, fun j hj τ hs a ha => ?_⟩
      · obtain ⟨j, hj, h⟩ := ho a ha; exact ⟨j, by omega, h⟩
      · rcases hh e he' hk with ⟨j, hj, h⟩ | h
        · exact Or.inl ⟨j, by omega, h⟩
        · exact Or.inr h
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
        · exact hold j hj τ hs a ha
        · exfalso
          rcases hs with h | ⟨_, h⟩ <;> rw [he] at h <;> cases h
    | some e =>
      have hstep : Reads.atCut r v (i + 1) = (r.2.step (r.2.stateBefore i) e v).st := by
        unfold Reads.atCut; rw [r.2.stateBefore_succ he]
      have ih' : OwnInv r v i := by unfold OwnInv; exact ⟨ho, hh, hr⟩
      revert ih'
      unfold OwnInv
      dsimp only
      intro ih'
      have key : ∃ R, EOut (Reads.atCut r v i) (Reads.atCut r v (i + 1)) R ∧
          ∀ τ, r.2.SendsAt v i τ → r.2.releasesAt i = R := by
        by_cases hw : e.node = v
        · cases e with
          | tick w t =>
            change w = v at hw
            subst w
            refine ⟨(r.2.tick (r.2.stateBefore i v) v t).2, ?_,
              fun _ _ => by simp only [Model.Run.releasesAt, he]⟩
            rw [hstep]
            simp only [Model.Run.step]
            rw [Function.update_self]
            exact eOut_tick r v _ t
          | deliver w o t =>
            change w = v at hw
            subst w
            refine ⟨(r.2.deliver (r.2.stateBefore i v) v o t).2, ?_,
              fun _ _ => by simp only [Model.Run.releasesAt, he]⟩
            rw [hstep]
            simp only [Model.Run.step]
            rw [Function.update_self]
            exact eOut_deliver r v _ o t
          | restart w t =>
            change w = v at hw
            subst w
            refine ⟨[], ?_, fun τ hs => by
              rcases hs with h | ⟨_, h⟩ <;> rw [he] at h <;> cases h⟩
            rw [hstep]
            simp only [Model.Run.step]
            rw [Function.update_self]
            refine eOut_iff.mpr ⟨rfl, fun _ h => h, [], rfl, fun a ha => ?_, fun e he _ => ?_⟩
            · rcases ha with ⟨c, hc, _⟩ | ha
              · change c ∈ ([] : List _) at hc
                cases hc
              · exact (RelHeadIn.nil ha).elim
            · change e ∈ ([] : List _) at he
              cases he
        · refine ⟨[], ?_, fun τ hs => by
            rcases hs with h | ⟨_, h⟩ <;> rw [he] at h <;> cases h <;> exact absurd rfl hw⟩
          rw [hstep]
          have hu : r.2.step (r.2.stateBefore i) e v = r.2.stateBefore i v := by
            cases e <;> exact Function.update_of_ne (Ne.symm hw) ..
          rw [hu]
          exact .refl _
      obtain ⟨R, hE, hR⟩ := key
      have := ownInv_step r (by unfold OwnInv; exact ih') hE hR
      unfold OwnInv at this
      exact this

/-- **A HEAD released at the top level by `v` at event `j` is recorded** by a tally that `v`
appended at event `j` or before. -/
theorem recorded_of_release {v : V} {j : Nat} {τ : Time} (hs : r.2.SendsAt v j τ)
    {x : Wire.Object (Fintype.card V)} (hx : x ∈ r.2.releasesAt j)
    {a : HeadVote (Fintype.card V)} (hm : x.msg = .data (.ac (.head a))) :
    ∃ j' ≤ j, ∃ q ∈ Reads.talliesAt r v j', q.emittedHead = some a := by
  have h := ownInv_atCut r v (j + 1)
  unfold OwnInv at h
  exact h.2.2 j (Nat.lt_succ_self j) τ hs a ⟨x, hx, hm⟩

/-- **An own HEAD in the pool at cut `i` is recorded** by a tally appended before `i`, or is
backed by a seen object. -/
theorem recorded_or_backed_of_own (v : V) (i : Nat) {a : HeadVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v i).node.ac.heads) (hk : a.signer = (Reads.atCut r v i).key) :
    (∃ j < i, ∃ q ∈ Reads.talliesAt r v j, q.emittedHead = some a) ∨
      Wire.backed (Reads.atCut r v i).seen (.head a) := by
  have h := ownInv_atCut r v i
  unfold OwnInv at h
  exact h.2.1 (a, u) ha hk

end Engine

end Consensus.EpbsGoldilocks.Compat

end
