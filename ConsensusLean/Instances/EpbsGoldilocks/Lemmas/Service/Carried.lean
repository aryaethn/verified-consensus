module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # What a node releases, it has seen

The relay list and the carried lists of queued candidates are drawn from the node's `seen`
list (`CarriedSeen`), and every handler keeps this. So every object a node releases carries
only objects in its `seen` list after the event (`carried_seen_of_release`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- The relay list and every queued candidate's carried list are in `seen`. -/
def CarriedSeen (L : Local ep p) : Prop :=
  L.relay ⊆ L.seen ∧ ∀ c ∈ L.outbox, c.2 ⊆ L.seen

theorem carriedSeen_iff (L : Local ep p) :
    CarriedSeen L ↔ L.relay ⊆ L.seen ∧ ∀ c ∈ L.outbox, c.2 ⊆ L.seen := Iff.rfl

theorem CarriedSeen.mono {L U : Local ep p} (h : CarriedSeen L) (hs : L.seen ⊆ U.seen)
    (hr : U.relay = L.relay) (ho : U.outbox = L.outbox) : CarriedSeen U := by
  refine ⟨fun x hx => hs (h.1 (hr ▸ hx)), fun c hc x hx => hs (h.2 c (ho ▸ hc) hx)⟩

theorem CarriedSeen.of_eq {L U : Local ep p} (h : CarriedSeen L) (hs : U.seen = L.seen)
    (hr : U.relay = L.relay) (ho : U.outbox = L.outbox) : CarriedSeen U :=
  h.mono (hs ▸ fun _ hx => hx) hr ho

theorem filter_sub_seen (L : Local ep p) :
    (L.seen.filter fun o => o.auth ≠ .none) ⊆ L.seen :=
  fun _ hx => (List.mem_filter.mp hx).1

theorem carriedSeen_transition {L : Local ep p} (h : CarriedSeen L) (r) :
    CarriedSeen (transition L r) := by
  refine ⟨h.1, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact h.2 c hc
  · obtain ⟨cut, -, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg => cases hc
    | ac l =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact filter_sub_seen L

theorem carriedSeen_ite {c : Prop} [Decidable c] {X Y : Local ep p} (hX : CarriedSeen X)
    (hY : CarriedSeen Y) : CarriedSeen (if c then X else Y) := by
  split <;> assumption

theorem carriedSeen_ingest {L : Local ep p} (h : CarriedSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : CarriedSeen (ingest L o ds) := by
  classical
  let U : Local ep p := {L with
    seen := o :: L.seen
    relay := if o.auth = .none then L.relay else o :: L.relay}
  have hU : CarriedSeen U := by
    refine ⟨fun z hz => ?_, fun c hc z hz => List.mem_cons_of_mem _ (h.2 c hc hz)⟩
    change z ∈ (if o.auth = Model.Auth.none then L.relay else o :: L.relay) at hz
    change z ∈ o :: L.seen
    split at hz
    · exact List.mem_cons_of_mem _ (h.1 hz)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.1 hz)
  have hite : ∀ {c : Prop} [Decidable c] (x : List (Nat × PaymentEvidence p.n))
      (y : List (Bid p.n × Nat)) {W : Local ep p}, CarriedSeen W →
      CarriedSeen (if c then {W with certificates := x, reservations := y} else W) := by
    intro c _ x y W hW; split; exacts [hW, hW]
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · exact h.of_eq rfl rfl rfl
  dsimp only
  split
  · split
    · exact carriedSeen_transition hU _
    · exact hU
  · split
    · exact carriedSeen_transition hU _
    · exact hU
  · exact hU
  · split
    · split
      · refine hite _ _ (carriedSeen_transition ?_ _)
        exact hU.of_eq rfl rfl rfl
      · exact hU
    · exact hU

theorem carriedSeen_release {L : Local ep p} (h : CarriedSeen L) : CarriedSeen (release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · refine ⟨h.1, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact h.2 c hc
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
        (L := {L with pending := L.pending.erase e}) (h.of_eq rfl rfl rfl) _ _))

theorem carriedSeen_process {L : Local ep p} (h : CarriedSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : CarriedSeen (process L o ds) := by
  unfold Family.process
  refine List.foldlRecOn (motive := CarriedSeen) _ _
    (h.of_eq rfl rfl rfl : CarriedSeen (noteProposals L o.parts ds)) ?_
  intro U hU x _
  exact carriedSeen_retry _ (carriedSeen_release (carriedSeen_ingest hU x ds))

theorem carriedSeen_recordOwn {L : Local ep p} (h : CarriedSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : CarriedSeen (recordOwn L o ds) := by
  classical
  have hU := carriedSeen_retry (if L.atTick then 0 else
      (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
    (carriedSeen_release (carriedSeen_ingest (L := noteProposals L [o] ds)
      (h.of_eq rfl rfl rfl) o ds))
  unfold Family.recordOwn
  dsimp only
  split
  · exact carriedSeen_ite (carriedSeen_retry _ (carriedSeen_transition hU _)) hU
  · exact hU

/-- A duty keeps `CarriedSeen`, and its candidates carry only objects of the resulting `seen`. -/
theorem carriedSeen_act {L : Local ep p} (h : CarriedSeen L) (d : Duty) :
    CarriedSeen (act L d).1 ∧ ∀ c ∈ (act L d).2, c.2 ⊆ (act L d).1.seen := by
  classical
  have flush : ∀ {U : Local ep p}, CarriedSeen U →
      CarriedSeen {U with outbox := []} ∧ ∀ c ∈ U.outbox, c.2 ⊆ U.seen :=
    fun hU => ⟨⟨hU.1, fun _ hc => by cases hc⟩, hU.2⟩
  cases d with
  | retry => exact ⟨carriedSeen_retry _ h, fun c hc => by cases hc⟩
  | receive t =>
    have hU : CarriedSeen (L.inbox.foldl (fun u e => process u e.1 e.2)
        {L with time := t, inbox := []}) := by
      refine List.foldlRecOn (motive := CarriedSeen) _ _ (h.of_eq rfl rfl rfl) ?_
      intro U hU e _
      exact carriedSeen_process hU e.1 e.2
    exact flush hU
  | tick t => exact flush (carriedSeen_transition h _)
  | release => exact flush (carriedSeen_release h)
  | propose s =>
    generalize hX : act L (.propose s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · exact ⟨h.of_eq rfl rfl rfl, fun c hc => by cases hc⟩
    · refine ⟨h.of_eq rfl rfl rfl, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      exact filter_sub_seen L
  | offer s =>
    generalize hX : act L (.offer s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · refine ⟨h.of_eq rfl rfl rfl, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      intro z hz; cases hz
    · exact ⟨h, fun c hc => by cases hc⟩
  | attest =>
    unfold act
    dsimp only
    split
    · exact ⟨h, fun c hc => by cases hc⟩
    split
    · exact ⟨h.of_eq rfl rfl rfl, fun c hc => by cases hc⟩
    split
    · exact ⟨h.of_eq rfl rfl rfl, fun c hc => by cases hc⟩
    · refine ⟨h.of_eq rfl rfl rfl, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      intro z hz; cases hz

end Local

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

/-- Engine-level invariant step: the node keeps `CarriedSeen`, and what it released carries only
objects of its final `seen`. -/
def CarriedStep (nd : CallLog.EngineNode ep E)
    (rel : List (Model.protoOf (epbsFamily ep) E).Object) : Prop :=
  CarriedSeen nd.st ∧ ∀ O ∈ rel, O.carried ⊆ nd.st.seen

theorem releaseAll_carried (k) (nd : CallLog.EngineNode ep E) (cs)
    (h : CarriedSeen nd.st) (hcs : ∀ c ∈ cs, c.carried ⊆ nd.st.seen) :
    CarriedStep (Model.releaseAll _ ρ.hash k nd cs).1 (Model.releaseAll _ ρ.hash k nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact ⟨h, fun _ hO => by cases hO⟩
  | cons c cs ih =>
    unfold Model.releaseAll
    dsimp only
    split
    · have hs := recordOwn_seen_sub nd.st c (Model.digests ρ.hash c)
      obtain ⟨h₁, h₂⟩ := ih ⟨Family.recordOwn nd.st c (Model.digests ρ.hash c), nd.seen ++ [c]⟩
        (carriedSeen_recordOwn h c _)
        (fun c' hc' x hx => hs (hcs c' (List.mem_cons_of_mem _ hc') hx))
      refine ⟨h₁, fun O hO x hx => ?_⟩
      rcases List.mem_cons.mp hO with rfl | hO
      · exact releaseAll_seen_sub ρ k _ cs (hs (hcs O List.mem_cons_self hx))
      · exact h₂ O hO hx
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
    · exact runDuties_seen_sub ρ y _ ds (h₂ O hO hx)
    · exact h₄ O hO hx

theorem gossip_carried (k) (nd : CallLog.EngineNode ep E) (t : Time) (h : CarriedSeen nd.st) :
    CarriedStep (Model.releaseAll _ ρ.hash k nd (Model.gossipCandidates _ nd.st t)).1
      (Model.releaseAll _ ρ.hash k nd (Model.gossipCandidates _ nd.st t)).2 := by
  refine releaseAll_carried ρ k nd _ h ?_
  intro c hc
  obtain ⟨mc, hmc, rfl⟩ := Model.mem_gossipCandidates.mp hc
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    exact h.1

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
    · exact releaseAll_seen_sub ρ _ _ _ (h₂ O hO hx)
    · exact h₄ O hO hx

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
  · exact releaseAll_seen_sub ρ _ _ _ (h₂ O hO hx)
  · exact h₄ O hO hx

end Engine

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem carriedSeen_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    CarriedSeen (Reads.atCut r y k) := by
  induction k generalizing y with
  | zero => exact ⟨fun _ hx => (by cases hx), fun _ hc => (by cases hc)⟩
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
          exact ⟨(ih y).1, fun _ hc => (by cases hc)⟩
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih y

/-- **What a node releases, it has seen.** -/
theorem carried_seen_of_release (r : (epbsSystem ep V).Run) {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hO : O ∈ r.2.releasesAt k) : ∀ o ∈ O.carried, o ∈ (Reads.atCut r y (k+1)).seen := by
  have h := carriedSeen_atCut r y k
  unfold Reads.atCut at h ⊢
  rcases hs with he | ⟨o', he⟩ <;> simp only [Model.Run.releasesAt, he] at hO <;>
    rw [r.2.stateBefore_succ he] <;> simp only [Model.Run.step, Function.update_self]
  · exact (tick_carried r.2 _ y t h).2 O hO
  · exact (deliver_carried r.2 _ y o' t h).2 O hO

end Run

end Consensus.EpbsGoldilocks

end
