module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Blocked
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Tick
public import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # What the engine steps keep

The engine steps keep what a node holds (`Held`), the shape of its output queue (`OutAc`, with
the delivery queue emptied by `.receive`), and grow its `seen`. -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Goldilocks Model Consensus.EpbsGoldilocks.Family

variable {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E)

/-- The protocol of the run. -/
noncomputable abbrev Pr (ep : EpbsParams) (E : Env V) := protoOf (epbsFamily ep) E

/-! ## What a node holds, along engine steps

An engine step keeps `Held ok` when every object it releases satisfies `ok`, and then every object
it releases has `ok` parts. -/

section HeldSteps

variable {ok : Wire.Object (pubOf E).n → Prop}

theorem held_releaseAll (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (hcs : ∀ c ∈ cs, ∀ z ∈ c.carried, AllParts ok z) (nd : Model.Node (Pr ep E))
    (h : Held ok nd.st) (hrel : ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd cs).2, ok c) :
    Held ok (releaseAll (Pr ep E) rho.hash k nd cs).1.st ∧
      ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd cs).2, AllParts ok c := by
  induction cs generalizing nd with
  | nil => exact ⟨h, fun c hc => by cases hc⟩
  | cons c cs ih =>
    have hcs' : ∀ c ∈ cs, ∀ z ∈ c.carried, AllParts ok z := fun c hc =>
      hcs c (List.mem_cons_of_mem _ hc)
    unfold releaseAll at hrel ⊢
    by_cases hb : (releasable nd.seen c && (Pr ep E).dependencies.ready (closure nd.seen) c) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at hrel ⊢
      have hc : AllParts ok c := by
        obtain ⟨a, m, zs⟩ := c
        exact AllParts.mk (hrel _ List.mem_cons_self) (hcs _ List.mem_cons_self)
      obtain ⟨h1, h2⟩ := ih hcs' ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c),
        nd.seen ++ [c]⟩ (held_recordOwn h c _ hc) (fun x hx => hrel x (List.mem_cons_of_mem _ hx))
      exact ⟨h1, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (h2 x)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at hrel ⊢
      exact ih hcs' nd h hrel

theorem held_dutyStep (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : Held ok nd.st) (hrel : ∀ c ∈ (rho.dutyStep v nd d).2, ok c) :
    Held ok (rho.dutyStep v nd d).1.st ∧ ∀ c ∈ (rho.dutyStep v nd d).2, AllParts ok c := by
  rw [Run.dutyStep_eq] at hrel ⊢
  by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at hrel ⊢
    obtain ⟨hA, hout⟩ := held_act h d
    refine held_releaseAll rho _ _ (fun c hc z hz => ?_) ⟨_, nd.seen⟩ hA hrel
    obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate.mp hc
    exact hout _ hm z hz
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at hrel ⊢
    exact ⟨h, fun c hc => by cases hc⟩

theorem held_runDuties (v : V) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : Held ok nd.st) (hrel : ∀ c ∈ (rho.runDuties v nd ds).2, ok c) :
    Held ok (rho.runDuties v nd ds).1.st ∧ ∀ c ∈ (rho.runDuties v nd ds).2, AllParts ok c := by
  induction ds generalizing nd with
  | nil => exact ⟨h, fun c hc => by cases hc⟩
  | cons d ds ih =>
    rw [Run.runDuties_cons] at hrel ⊢
    obtain ⟨h1, h2⟩ := held_dutyStep rho v d nd h
      (fun c hc => hrel c (List.mem_append_left _ hc))
    obtain ⟨h3, h4⟩ := ih _ h1 (fun c hc => hrel c (List.mem_append_right _ hc))
    exact ⟨h3, fun c hc => (List.mem_append.mp hc).elim (h2 c) (h4 c)⟩

theorem held_gossip (k : Key (pubOf E)) (nd : Model.Node (Pr ep E)) (t : Time)
    (h : Held ok nd.st)
    (hrel : ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).2,
      ok c) :
    Held ok (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).1.st ∧
      ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).2,
        AllParts ok c := by
  refine held_releaseAll rho k _ (fun c hc z hz => ?_) nd h hrel
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp hc
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    exact (held_iff.mp h).2.1 z hz

theorem held_tick (nd : Model.Node (Pr ep E)) (v : V) (t : Time) (h : Held ok nd.st)
    (hrel : ∀ c ∈ (rho.tick nd v t).2, ok c) :
    Held ok (rho.tick nd v t).1.st ∧ ∀ c ∈ (rho.tick nd v t).2, AllParts ok c := by
  have h₁ : Held ok ((Pr ep E).clock nd.st t (mempool rho.inbox v t)) := by
    obtain ⟨h1, -, h3, h4⟩ := held_iff.mp h
    exact held_iff.mpr ⟨h1, fun z hz => (by
      change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz), h3, h4⟩
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho nd v t hw] at hrel ⊢
    exact ⟨h₁, fun c hc => by cases hc⟩
  · rw [Run.tick_of_awake rho nd v t hw] at hrel ⊢
    obtain ⟨h1, h2⟩ := held_runDuties rho v _ ⟨_, nd.seen⟩ h₁
      (fun c hc => hrel c (List.mem_append_left _ hc))
    obtain ⟨h3, h4⟩ := held_gossip rho _ _ t h1 (fun c hc => hrel c (List.mem_append_right _ hc))
    exact ⟨h3, fun c hc => (List.mem_append.mp hc).elim (h2 c) (h4 c)⟩

theorem held_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time)
    (h : Held ok nd.st) (ho : AllParts ok o) (hrel : ∀ c ∈ (rho.deliver nd v o t).2, ok c) :
    Held ok (rho.deliver nd v o t).1.st ∧ ∀ c ∈ (rho.deliver nd v o t).2, AllParts ok c := by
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
  obtain ⟨h1, h2⟩ := held_runDuties rho v _ ⟨_, nd.seen ++ [o]⟩ h₁
    (fun c hc => hrel c (List.mem_append_left _ hc))
  obtain ⟨h3, h4⟩ := held_gossip rho _ _ t h1 (fun c hc => hrel c (List.mem_append_right _ hc))
  exact ⟨h3, fun c hc => (List.mem_append.mp hc).elim (h2 c) (h4 c)⟩

theorem held_restore (k : Key (pubOf E)) (L : Local ep (pubOf E)) (t : Time) (h : Held ok L) :
    Held ok ((Pr ep E).restore k ((Pr ep E).durable L) t) := by
  obtain ⟨h1, h2, -, -⟩ := held_iff.mp h
  refine held_iff.mpr ⟨h1, h2, fun e he => ?_, fun c hc => by cases hc⟩
  change e ∈ ([] : List (Wire.Object (pubOf E).n × List (Wire.Item (pubOf E).n × Nat))) ++ []
    at he
  simp at he

end HeldSteps

/-! ## The output queue along engine steps -/

theorem releaseAll_keeps (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (nd : Model.Node (Pr ep E)) : Keeps nd.st (releaseAll (Pr ep E) rho.hash k nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact Keeps.refl _
  | cons c cs ih =>
    unfold releaseAll
    split
    · exact (keeps_recordOwn nd.st c (digests rho.hash c)).trans
        (ih ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c), nd.seen ++ [c]⟩)
    · exact ih nd

/-- One duty: `OutAc` is kept; the delivery queue is kept, except that a running `.receive`
empties it. -/
theorem dutyStep_queues (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (hO : OutAc nd.st) :
    OutAc (rho.dutyStep v nd d).1.st ∧
      ((∀ t, d ≠ .receive t) → (rho.dutyStep v nd d).1.st.inbox = nd.st.inbox) ∧
      (∀ t, d = .receive t → rho.ownKey v ∈ rho.sel ((Pr ep E).role d) →
        (rho.dutyStep v nd d).1.st.inbox = []) ∧
      (rho.ownKey v ∉ rho.sel ((Pr ep E).role d) → (rho.dutyStep v nd d).1 = nd) := by
  rw [Run.dutyStep_eq]
  by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have hR := keeps_iff.mp (releaseAll_keeps rho (rho.ownKey v)
      (rho.signedCandidate v d ((Pr ep E).act nd.st d).2) ⟨((Pr ep E).act nd.st d).1, nd.seen⟩)
    by_cases hr : ∃ t, d = .receive t
    · obtain ⟨t, rfl⟩ := hr
      obtain ⟨-, h2, h3⟩ := act_receive nd.st t
      exact ⟨hR.2.2 h3, fun h => absurd rfl (h t), fun _ _ _ => hR.2.1.trans h2,
        fun h => absurd hs h⟩
    · push Not at hr
      have hk := keeps_iff.mp (keeps_act nd.st hr)
      exact ⟨hR.2.2 (hk.2.2 hO), fun _ => hR.2.1.trans hk.2.1, fun t h => absurd h (hr t),
        fun h => absurd hs h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact ⟨hO, fun _ => rfl, fun _ _ h => absurd h hs, fun _ => rfl⟩

/-! ## `seen` only grows along engine steps -/

theorem seen_releaseAll (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (nd : Model.Node (Pr ep E)) :
    nd.st.seen ⊆ (releaseAll (Pr ep E) rho.hash k nd cs).1.st.seen := by
  induction cs generalizing nd with
  | nil => exact fun _ h => h
  | cons c cs ih =>
    unfold releaseAll
    split
    · exact fun w hw => ih _ (seen_recordOwn nd.st c _ hw)
    · exact ih nd

theorem seen_dutyStep (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E)) :
    nd.st.seen ⊆ (rho.dutyStep v nd d).1.st.seen := by
  rw [Run.dutyStep_eq]
  split
  · exact fun w hw => seen_releaseAll rho _ _ ⟨_, nd.seen⟩ (seen_act nd.st d hw)
  · exact fun _ h => h

theorem seen_runDuties (v : V) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E)) :
    nd.st.seen ⊆ (rho.runDuties v nd ds).1.st.seen := by
  induction ds generalizing nd with
  | nil => exact fun _ h => h
  | cons d ds ih =>
    rw [Run.runDuties_cons]
    exact fun w hw => ih _ (seen_dutyStep rho v d nd hw)

theorem seen_tick (nd : Model.Node (Pr ep E)) (v : V) (t : Time) :
    nd.st.seen ⊆ (rho.tick nd v t).1.st.seen := by
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho nd v t hw]; exact fun _ h => h
  · rw [Run.tick_of_awake rho nd v t hw]
    exact fun w hw => seen_releaseAll rho _ _ _ (seen_runDuties rho v _ ⟨_, nd.seen⟩ hw)

theorem seen_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time) :
    nd.st.seen ⊆ (rho.deliver nd v o t).1.st.seen := by
  rw [Run.deliver_eq]
  exact fun w hw => seen_releaseAll rho _ _ _ (seen_runDuties rho v _ ⟨_, nd.seen ++ [o]⟩ hw)


end Consensus.EpbsGoldilocks.FGProjection.Calls

end
