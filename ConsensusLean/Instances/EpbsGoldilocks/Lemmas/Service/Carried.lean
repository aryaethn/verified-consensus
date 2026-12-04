module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding

public section

/-! # What a node releases, it has seen or signed

The relay list and the carried lists of queued outbox candidates are drawn from the node's
`seen` list; the carried lists of queued signed forwards are in `seen` or signed by the node
itself (its own AC emissions and its parent block wrappers, which are never marked seen); the
wrapper map holds only the node's own wrappers (`CarriedSeen`). Every handler keeps this, so every
object a node releases carries only objects in its `seen` list after the event or signed by it
(`carried_seen_of_release`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- `x` is in `L`'s `seen` list or signed by `L`'s key. -/
def Owned (L : Local ep p) (x : Object p.n) : Prop := x ∈ L.seen ∨ x.signer? = some L.key

theorem owned_iff (L : Local ep p) (x : Object p.n) :
    Owned L x ↔ x ∈ L.seen ∨ x.signer? = some L.key := Iff.rfl

/-- The queues of a node carry only objects of its `seen` list, or for signed forwards objects
it signed; its wrapper map holds only its own wrappers. -/
def CarriedSeen (L : Local ep p) : Prop :=
  L.relay ⊆ L.seen ∧ (∀ c ∈ L.outbox, c.2 ⊆ L.seen) ∧
    (∀ f ∈ L.forwards, ∀ x ∈ f.2.2, Owned L x) ∧ ∀ w ∈ L.wrappers, w.2.signer? = some L.key

theorem carriedSeen_iff (L : Local ep p) :
    CarriedSeen L ↔ L.relay ⊆ L.seen ∧ (∀ c ∈ L.outbox, c.2 ⊆ L.seen) ∧
      (∀ f ∈ L.forwards, ∀ x ∈ f.2.2, Owned L x) ∧
      ∀ w ∈ L.wrappers, w.2.signer? = some L.key := Iff.rfl

theorem Owned.mono {L U : Local ep p} {x : Object p.n} (h : Owned L x) (hs : L.seen ⊆ U.seen)
    (hk : U.key = L.key) : Owned U x := by
  rcases h with h | h
  · exact Or.inl (hs h)
  · exact Or.inr (hk ▸ h)

theorem CarriedSeen.mono {L U : Local ep p} (h : CarriedSeen L) (hs : L.seen ⊆ U.seen)
    (hk : U.key = L.key) (hr : U.relay = L.relay) (ho : U.outbox = L.outbox)
    (hf : U.forwards = L.forwards) (hw : U.wrappers = L.wrappers) : CarriedSeen U := by
  refine ⟨fun x hx => hs (h.1 (hr ▸ hx)), fun c hc x hx => hs (h.2.1 c (ho ▸ hc) hx),
    fun f hf' x hx => (h.2.2.1 f (hf ▸ hf') x hx).mono hs hk, fun w hw' => ?_⟩
  rw [hk]
  exact h.2.2.2 w (hw ▸ hw')

theorem CarriedSeen.of_eq {L U : Local ep p} (h : CarriedSeen L) (hs : U.seen = L.seen)
    (hk : U.key = L.key) (hr : U.relay = L.relay) (ho : U.outbox = L.outbox)
    (hf : U.forwards = L.forwards) (hw : U.wrappers = L.wrappers) : CarriedSeen U :=
  h.mono (hs ▸ fun _ hx => hx) hk hr ho hf hw

theorem filter_sub_seen (L : Local ep p) :
    (L.seen.filter fun o => o.auth ≠ .none) ⊆ L.seen :=
  fun _ hx => (List.mem_filter.mp hx).1

theorem carriedSeen_transition {L : Local ep p} (h : CarriedSeen L) (r) :
    CarriedSeen (transition L r) := by
  refine ⟨h.1, fun c hc => ?_, h.2.2.1, h.2.2.2⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact h.2.1 c hc
  · obtain ⟨cut, -, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg => cases hc
    | ac l =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact filter_sub_seen L

private theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    by_cases hk : a = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true] at h
      cases h
      exact List.mem_cons_self
    · have : (a == k) = false := beq_false_of_ne hk
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup l a b h)

private theorem queueAccepted_owned (L : Local ep p) {o : Object p.n} (ho : o ∈ L.seen)
    (W : List (Nat × Object p.n) × List (Forward p.n))
    (hW : (∀ f ∈ W.2, ∀ x ∈ f.2.2, Owned L x) ∧ ∀ w ∈ W.1, w.2.signer? = some L.key)
    (B : Beacon p.n) :
    (∀ f ∈ (queueAccepted L o W B).2, ∀ x ∈ f.2.2, Owned L x) ∧
      ∀ w ∈ (queueAccepted L o W B).1, w.2.signer? = some L.key := by
  classical
  unfold queueAccepted
  dsimp only
  split
  · exact hW
  · rename_i q hq
    have hq' : ∀ x ∈ q.toList, x.signer? = some L.key := by
      intro x hx
      cases q with
      | none => cases hx
      | some x' =>
        have hx' : x = x' := by simpa using hx
        subst hx'
        split at hq
        · cases hq
        · split at hq
          · cases hq
          · obtain ⟨v, hv, hvx⟩ := Option.map_eq_some_iff.mp hq
            cases hvx
            exact hW.2 _ (mem_of_lookup _ _ _ hv)
    refine ⟨fun f hf x hx => ?_, fun w hw => ?_⟩
    · rcases List.mem_append.mp hf with hf | hf
      · exact hW.1 f hf x hx
      · obtain rfl := List.mem_singleton.mp hf
        rcases List.mem_append.mp hx with hx | hx
        · exact Or.inr (hq' x hx)
        · obtain rfl := List.mem_singleton.mp hx
          exact Or.inl ho
    · rcases List.mem_cons.mp hw with rfl | hw
      · rfl
      · exact hW.2 w hw

/-- `publish` keeps `CarriedSeen` when its origin object is in `seen`. -/
theorem carriedSeen_publish {L : Local ep p} (h : CarriedSeen L) (origin : Option (Object p.n))
    (ho : ∀ o ∈ origin, o ∈ L.seen) (r) : CarriedSeen (publish L origin r) := by
  classical
  have ht := carriedSeen_transition h r
  have hq : (∀ f ∈ (origin.elim (L.wrappers, L.forwards) fun o =>
        (r.2.filterMap fun c => match c with
          | .fg (.block B true) => some B
          | _ => none).foldl (queueAccepted L o) (L.wrappers, L.forwards)).2,
        ∀ x ∈ f.2.2, Owned L x) ∧
      ∀ w ∈ (origin.elim (L.wrappers, L.forwards) fun o =>
        (r.2.filterMap fun c => match c with
          | .fg (.block B true) => some B
          | _ => none).foldl (queueAccepted L o) (L.wrappers, L.forwards)).1,
        w.2.signer? = some L.key := by
    cases origin with
    | none => exact ⟨h.2.2.1, h.2.2.2⟩
    | some o =>
      have hos : o ∈ L.seen := ho o rfl
      refine List.foldlRecOn (motive := fun (W : List (Nat × Object p.n) × List (Forward p.n)) =>
        (∀ f ∈ W.2, ∀ x ∈ f.2.2, Owned L x) ∧
        ∀ w ∈ W.1, w.2.signer? = some L.key) _ _ ⟨h.2.2.1, h.2.2.2⟩ ?_
      intro W hW B _
      exact queueAccepted_owned L hos W hW B
  unfold publish
  dsimp only
  refine ⟨ht.1, ht.2.1, fun f hf x hx => ?_, hq.2⟩
  rcases List.mem_append.mp hf with hf | hf
  · exact hq.1 f hf x hx
  · obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp hf
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain rfl := List.mem_singleton.mp hx
    split at ho'
    · cases ho'
      exact Or.inr rfl
    · exact Or.inl (ho _ ho')

theorem carriedSeen_ite {c : Prop} [Decidable c] {X Y : Local ep p} (hX : CarriedSeen X)
    (hY : CarriedSeen Y) : CarriedSeen (if c then X else Y) := by
  split <;> assumption

/-- Adding an object of `seen` to the relay list keeps `CarriedSeen`. -/
theorem CarriedSeen.relay_cons {L : Local ep p} (h : CarriedSeen L) {o : Object p.n}
    (ho : o ∈ L.seen) : CarriedSeen {L with relay := o :: L.relay} := by
  refine ⟨fun z hz => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ho
  · exact h.1 hz

theorem carriedSeen_ingest {L : Local ep p} (h : CarriedSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : CarriedSeen (ingest L o ds) := by
  classical
  let U : Local ep p := {L with seen := o :: L.seen}
  have hU : CarriedSeen U :=
    h.mono (fun _ h => List.mem_cons_of_mem _ h) rfl rfl rfl rfl rfl
  have hoU : o ∈ U.seen := List.mem_cons_self
  have hite : ∀ {c : Prop} [Decidable c] (z : List (Object p.n))
      (x : List (Nat × PaymentEvidence p.n)) (y : List (Bid p.n × Nat)) {W : Local ep p},
      CarriedSeen W → (z = o :: W.relay ∧ o ∈ W.seen) →
      CarriedSeen (if c then {W with relay := z, certificates := x, reservations := y} else W) := by
    intro c _ z x y W hW ⟨hz, ho⟩
    split
    · subst hz
      exact (hW.relay_cons ho).of_eq rfl rfl rfl rfl rfl rfl
    · exact hW
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h.of_eq rfl rfl rfl rfl rfl rfl
  dsimp only
  split
  · split
    · refine carriedSeen_publish ?_ (some o) ?_ _
      · split
        · exact hU.relay_cons hoU
        · exact hU.of_eq rfl rfl rfl rfl rfl rfl
      · intro x hx
        obtain rfl := Option.mem_some_iff.mp hx
        exact hoU
    · exact hU
  · split
    · exact carriedSeen_transition (hU.relay_cons hoU) _
    · exact hU
  · exact hU
  · split
    · split
      · refine hite _ _ _ (carriedSeen_publish ?_ (some o) ?_ _) ⟨rfl, hoU⟩
        · exact hU.of_eq rfl rfl rfl rfl rfl rfl
        · intro x hx
          obtain rfl := Option.mem_some_iff.mp hx
          exact hoU
      · exact hU
    · exact hU

theorem carriedSeen_release {L : Local ep p} (h : CarriedSeen L) : CarriedSeen (release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · refine ⟨h.1, fun c hc => ?_, h.2.2.1, h.2.2.2⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact h.2.1 c hc
    · obtain rfl := List.mem_singleton.mp hc
      exact filter_sub_seen L

theorem carriedSeen_retry (k : Nat) {L : Local ep p} (h : CarriedSeen L) :
    CarriedSeen (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    rw [retry]
    split
    · exact h
    · rename_i e _
      exact ih (carriedSeen_release (carriedSeen_ingest
        (L := {L with pending := L.pending.erase e}) (h.of_eq rfl rfl rfl rfl rfl rfl) _ _))

theorem carriedSeen_process {L : Local ep p} (h : CarriedSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : CarriedSeen (process L o ds) := by
  unfold Family.process
  refine List.foldlRecOn (motive := CarriedSeen) _ _
    (h.of_eq rfl rfl rfl rfl rfl rfl : CarriedSeen (noteProposals L o.parts ds)) ?_
  intro U hU x _
  exact carriedSeen_retry _ (carriedSeen_release (carriedSeen_ingest hU x ds))

theorem carriedSeen_recordOwn {L : Local ep p} (h : CarriedSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : CarriedSeen (recordOwn L o ds) := by
  classical
  have hU := carriedSeen_retry (if L.atTick then 0 else
      (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
    (carriedSeen_release (carriedSeen_ingest (L := noteProposals L [o] ds)
      (h.of_eq rfl rfl rfl rfl rfl rfl) o ds))
  unfold Family.recordOwn
  dsimp only
  split
  · exact carriedSeen_ite (carriedSeen_retry _
      (carriedSeen_publish hU none (fun _ h => by cases h) _)) hU
  · exact hU

/-- What a duty hands to the engine carries only objects owned by the resulting node. -/
def CandOwned (U : Local ep p) (cs : List (Candidate p.n)) : Prop :=
  ∀ c ∈ cs, ∀ x ∈ c.2, Owned U x

theorem candOwned_iff (U : Local ep p) (cs : List (Candidate p.n)) :
    CandOwned U cs ↔ ∀ c ∈ cs, ∀ x ∈ c.2, Owned U x := Iff.rfl

/-- A duty keeps `CarriedSeen`, and its candidates carry only objects of the resulting `seen` or
signed by the node. -/
theorem carriedSeen_act {L : Local ep p} (h : CarriedSeen L) (d : Duty) :
    CarriedSeen (act L d).1 ∧ CandOwned (act L d).1 (act L d).2 := by
  classical
  have flush : ∀ {U : Local ep p}, CarriedSeen U →
      CarriedSeen {U with outbox := [], forwards := []} ∧
        CandOwned {U with outbox := [], forwards := []}
          (U.outbox ++ U.forwards.map forwardCandidate) := by
    intro U hU
    refine ⟨⟨hU.1, fun _ hc => (by cases hc), fun _ hc => (by cases hc), hU.2.2.2⟩, ?_⟩
    intro c hc x hx
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl (hU.2.1 c hc hx)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
      rw [Family.forwardCandidate_carried] at hx
      exact hU.2.2.1 _ hf x hx
  have none_ok : ∀ {U : Local ep p}, CandOwned U [] := fun _ hc => (by cases hc)
  cases d with
  | retry => exact flush (carriedSeen_retry _ h)
  | receive t =>
    have hU : CarriedSeen (L.inbox.foldl (fun u e => process u e.1 e.2)
        {L with time := t, inbox := []}) := by
      refine List.foldlRecOn (motive := CarriedSeen) _ _
        (h.of_eq rfl rfl rfl rfl rfl rfl) ?_
      intro U hU e _
      exact carriedSeen_process hU e.1 e.2
    exact flush hU
  | tick t => exact flush (carriedSeen_publish h none (fun _ h => by cases h) _)
  | release => exact flush (carriedSeen_release h)
  | propose s =>
    generalize hX : act L (.propose s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · exact ⟨h.of_eq rfl rfl rfl rfl rfl rfl, none_ok⟩
    · refine ⟨h.of_eq rfl rfl rfl rfl rfl rfl, fun c hc x hx => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      exact Or.inl (filter_sub_seen L hx)
  | offer s =>
    generalize hX : act L (.offer s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · refine ⟨h.of_eq rfl rfl rfl rfl rfl rfl, fun c hc x hx => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      cases hx
    · exact ⟨h, none_ok⟩
  | attest =>
    unfold act
    dsimp only
    split
    · exact ⟨h, none_ok⟩
    split
    · exact ⟨h.of_eq rfl rfl rfl rfl rfl rfl, none_ok⟩
    split
    · exact ⟨h.of_eq rfl rfl rfl rfl rfl rfl, none_ok⟩
    · refine ⟨h.of_eq rfl rfl rfl rfl rfl rfl, fun c hc x hx => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      cases hx

end Local

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

/-- Engine-level invariant step: the node keeps `CarriedSeen`, and what it released carries only
objects of its final `seen` or signed by it. -/
def CarriedStep (nd : CallLog.EngineNode ep E)
    (rel : List (Model.protoOf (epbsFamily ep) E).Object) : Prop :=
  CarriedSeen nd.st ∧ ∀ O ∈ rel, ∀ x ∈ O.carried, Owned nd.st x

theorem releaseAll_key (k) (nd : CallLog.EngineNode ep E) (cs) :
    (Model.releaseAll _ ρ.hash k nd cs).1.st.key = nd.st.key := by
  induction cs generalizing nd with
  | nil => rfl
  | cons c cs ih =>
    unfold Model.releaseAll
    dsimp only
    split
    · exact (ih _).trans (congrArg Prod.fst (recordOwn_key_time nd.st c _))
    · exact ih nd

theorem dutyStep_key (y : V) (nd : CallLog.EngineNode ep E) (d : Duty) :
    (ρ.dutyStep y nd d).1.st.key = nd.st.key := by
  unfold Model.Run.dutyStep
  dsimp only
  split
  · exact (releaseAll_key ρ _ ⟨(act nd.st d).1, nd.seen⟩ _).trans
      (congrArg Prod.fst (act_key_time nd.st d))
  · rfl

theorem runDuties_key (y : V) (nd : CallLog.EngineNode ep E)
    (ds : List (Model.protoOf (epbsFamily ep) E).Duty) :
    (ρ.runDuties y nd ds).1.st.key = nd.st.key := by
  induction ds generalizing nd with
  | nil => rfl
  | cons d ds ih =>
    rw [Model.Run.runDuties_cons]
    exact (ih _).trans (dutyStep_key ρ y nd d)

theorem releaseAll_carried (k) (nd : CallLog.EngineNode ep E) (cs)
    (h : CarriedSeen nd.st) (hcs : ∀ c ∈ cs, ∀ x ∈ c.carried, Owned nd.st x) :
    CarriedStep (Model.releaseAll _ ρ.hash k nd cs).1 (Model.releaseAll _ ρ.hash k nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact ⟨h, fun _ hO => by cases hO⟩
  | cons c cs ih =>
    unfold Model.releaseAll
    dsimp only
    split
    · have hs := recordOwn_seen_sub nd.st c (Model.digests ρ.hash c)
      have hk := congrArg Prod.fst (recordOwn_key_time nd.st c (Model.digests ρ.hash c))
      obtain ⟨h₁, h₂⟩ := ih ⟨Family.recordOwn nd.st c (Model.digests ρ.hash c), nd.seen ++ [c]⟩
        (carriedSeen_recordOwn h c _)
        (fun c' hc' x hx => (hcs c' (List.mem_cons_of_mem _ hc') x hx).mono hs hk)
      refine ⟨h₁, fun O hO x hx => ?_⟩
      rcases List.mem_cons.mp hO with rfl | hO
      · exact ((hcs O List.mem_cons_self x hx).mono hs hk).mono
          (releaseAll_seen_sub ρ k ⟨Family.recordOwn nd.st O (Model.digests ρ.hash O),
            nd.seen ++ [O]⟩ cs)
          (releaseAll_key ρ k ⟨Family.recordOwn nd.st O (Model.digests ρ.hash O),
            nd.seen ++ [O]⟩ cs)
      · exact h₂ O hO x hx
    · exact ih nd h (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))

theorem dutyStep_carried (y : V) (nd : CallLog.EngineNode ep E) (d : Duty)
    (h : CarriedSeen nd.st) : CarriedStep (ρ.dutyStep y nd d).1 (ρ.dutyStep y nd d).2 := by
  unfold Model.Run.dutyStep
  dsimp only
  split
  · obtain ⟨ha, hc⟩ := carriedSeen_act h d
    refine releaseAll_carried ρ _ ⟨(act nd.st d).1, nd.seen⟩ _ ha ?_
    intro c hc'
    obtain ⟨m, cs, hm, -, -, rfl⟩ := (ρ.mem_signedCandidate).mp hc'
    exact hc (m, cs) hm
  · exact ⟨h, fun _ hO => by cases hO⟩

theorem runDuties_carried (y : V) (nd : CallLog.EngineNode ep E)
    (ds : List (Model.protoOf (epbsFamily ep) E).Duty)
    (h : CarriedSeen nd.st) : CarriedStep (ρ.runDuties y nd ds).1 (ρ.runDuties y nd ds).2 := by
  induction ds generalizing nd with
  | nil => exact ⟨h, fun _ hO => by cases hO⟩
  | cons d ds ih =>
    rw [Model.Run.runDuties_cons]
    obtain ⟨h₁, h₂⟩ := dutyStep_carried ρ y nd d h
    obtain ⟨h₃, h₄⟩ := ih (ρ.dutyStep y nd d).1 h₁
    refine ⟨h₃, fun O hO x hx => ?_⟩
    rcases List.mem_append.mp hO with hO | hO
    · exact (h₂ O hO x hx).mono (runDuties_seen_sub ρ y _ ds) (runDuties_key ρ y _ ds)
    · exact h₄ O hO x hx

theorem gossip_carried (k) (nd : CallLog.EngineNode ep E) (t : Time) (h : CarriedSeen nd.st) :
    CarriedStep (Model.releaseAll _ ρ.hash k nd (Model.gossipCandidates _ nd.st t)).1
      (Model.releaseAll _ ρ.hash k nd (Model.gossipCandidates _ nd.st t)).2 := by
  refine releaseAll_carried ρ k nd _ h ?_
  intro c hc x hx
  obtain ⟨mc, hmc, rfl⟩ := Model.mem_gossipCandidates.mp hc
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    exact Or.inl (h.1 hx)

theorem tick_carried (nd : CallLog.EngineNode ep E) (y : V) (t : Time)
    (h : CarriedSeen nd.st) : CarriedStep (ρ.tick nd y t).1 (ρ.tick nd y t).2 := by
  have hc : CarriedSeen ((Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t)) := ⟨fun _ hx => (by cases hx), h.2⟩
  cases hw : E.awake y t
  · rw [ρ.tick_of_asleep nd y t hw]
    exact ⟨hc, fun _ hO => by cases hO⟩
  · rw [ρ.tick_of_awake nd y t hw]
    obtain ⟨h₁, h₂⟩ := runDuties_carried ρ y ⟨_, nd.seen⟩
      ((Model.protoOf (epbsFamily ep) E).duties t) hc
    obtain ⟨h₃, h₄⟩ := gossip_carried ρ (ρ.ownKey y) _ t h₁
    refine ⟨h₃, fun O hO x hx => ?_⟩
    rcases List.mem_append.mp hO with hO | hO
    · exact (h₂ O hO x hx).mono (releaseAll_seen_sub ρ _ _ _) (releaseAll_key ρ _ _ _)
    · exact h₄ O hO x hx

theorem deliver_carried (nd : CallLog.EngineNode ep E) (y : V) (o) (t : Time)
    (h : CarriedSeen nd.st) : CarriedStep (ρ.deliver nd y o t).1 (ρ.deliver nd y o t).2 := by
  have hc : CarriedSeen ((Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests ρ.hash o)) := ⟨fun _ hx => (by cases hx), h.2⟩
  rw [ρ.deliver_eq nd y o t]
  obtain ⟨h₁, h₂⟩ := runDuties_carried ρ y ⟨_, nd.seen ++ [o]⟩
    ((Model.protoOf (epbsFamily ep) E).deliverDuties t) hc
  obtain ⟨h₃, h₄⟩ := gossip_carried ρ (ρ.ownKey y) _ t h₁
  refine ⟨h₃, fun O hO x hx => ?_⟩
  rcases List.mem_append.mp hO with hO | hO
  · exact (h₂ O hO x hx).mono (releaseAll_seen_sub ρ _ _ _) (releaseAll_key ρ _ _ _)
  · exact h₄ O hO x hx

end Engine

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem carriedSeen_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    CarriedSeen (Reads.atCut r y k) := by
  induction k generalizing y with
  | zero =>
    exact ⟨fun _ hx => (by cases hx), fun _ hc => (by cases hc), fun _ hc => (by cases hc),
      fun _ hc => (by cases hc)⟩
  | succ k ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]
      exact ih y
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact (tick_carried r.2 _ y t (ih y)).1
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih y
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact (deliver_carried r.2 _ y o t (ih y)).1
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih y
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact ⟨(ih y).1, fun _ hc => (by cases hc), (ih y).2.2.1, (ih y).2.2.2⟩
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih y

/-- **What a node releases, it has seen or signed.** Signed forwards carry the node's own
emissions and its parent block wrappers, which are not in `seen`. -/
theorem carried_seen_of_release (r : (epbsSystem ep V).Run) {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hO : O ∈ r.2.releasesAt k) : ∀ o ∈ O.carried, Owned (Reads.atCut r y (k+1)) o := by
  have h := carriedSeen_atCut r y k
  unfold Reads.atCut at h ⊢
  rcases hs with he | ⟨o', he⟩ <;> simp only [Model.Run.releasesAt, he] at hO <;>
    rw [r.2.stateBefore_succ he] <;> simp only [Model.Run.step, Function.update_self]
  · exact (tick_carried r.2 _ y t h).2 O hO
  · exact (deliver_carried r.2 _ y o' t h).2 O hO

end Run

end Consensus.EpbsGoldilocks

end
