module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Calls
public import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # ePBS runs: the FG calls of the engine steps

The engine runs the family steps: at a tick the clock, the due duties (each followed by the
release, and `recordOwn`, of its candidates) and gossip; at a delivery the queueing `process`,
the delivery duties and gossip; at a restart `restore`. `releaseAllCalls`, `dutyStepCalls`,
`runDutiesCalls`, `tickCalls`, `deliverCalls` and `stepCalls` record their FG calls, and each forms
an FG chain from the node's `(Σ, Λ)` before the step to its `(Σ, Λ)` after it. -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Goldilocks Model Consensus.EpbsGoldilocks.Family

variable {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- The protocol of the run. -/
noncomputable abbrev Pr (ep : EpbsParams) (E : Env V) := protoOf (epbsFamily ep) E

/-- The FG calls of releasing the candidates `cs` in order: `recordOwn` of each released one. -/
noncomputable def releaseAllCalls :
    Model.Node (Pr ep E) → List (Pr ep E).Object → List (Label ep (pubOf E) hn)
  | _, [] => []
  | nd, c :: cs =>
    if releasable nd.seen c && (Pr ep E).dependencies.ready (closure nd.seen) c then
      recordOwnCalls hn nd.st c (digests rho.hash c) ++
        releaseAllCalls ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c), nd.seen ++ [c]⟩ cs
    else releaseAllCalls nd cs

theorem key'_recordOwn (L : Local ep (pubOf E)) (o : Wire.Object (pubOf E).n)
    (ds : List (Wire.Item (pubOf E).n × Nat)) : key' hn (recordOwn L o ds) = key' hn L :=
  key'_congr hn (Prod.mk.inj (recordOwn_key_time L o ds)).1

theorem releaseAll_fgChain (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (nd : Model.Node (Pr ep E)) :
    FGChain (key' hn nd.st) (fgState hn nd.st) (releaseAllCalls rho hn nd cs)
      (fgState hn (releaseAll (Pr ep E) rho.hash k nd cs).1.st) := by
  induction cs generalizing nd with
  | nil => exact .nil _
  | cons c cs ih =>
    unfold releaseAll releaseAllCalls
    cases hc : (releasable nd.seen c && (Pr ep E).dependencies.ready (closure nd.seen) c)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih nd
    · simp only [↓reduceIte]
      have h1 := recordOwn_fgChain hn nd.st c (digests rho.hash c)
      have h2 := ih ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c), nd.seen ++ [c]⟩
      have hk : key' hn ((Pr ep E).recordOwn nd.st c (digests rho.hash c)) = key' hn nd.st :=
        key'_recordOwn hn _ _ _
      rw [hk] at h2
      exact h1.append h2

/-- The FG calls of one duty of validator `v`: when selected, the duty's own calls, then the
release of its candidates. -/
noncomputable def dutyStepCalls (v : V) (nd : Model.Node (Pr ep E)) (d : (Pr ep E).Duty) :
    List (Label ep (pubOf E) hn) :=
  if rho.ownKey v ∈ rho.sel ((Pr ep E).role d) then
    actCalls hn nd.st d ++ releaseAllCalls rho hn ⟨((Pr ep E).act nd.st d).1, nd.seen⟩
      (rho.signedCandidate v d ((Pr ep E).act nd.st d).2)
  else []

theorem key'_act (L : Local ep (pubOf E)) (d : Duty) : key' hn (act L d).1 = key' hn L :=
  key'_congr hn (Prod.mk.inj (act_key_time L d)).1

theorem dutyStep_fgChain (v : V) (nd : Model.Node (Pr ep E)) (d : (Pr ep E).Duty) :
    FGChain (key' hn nd.st) (fgState hn nd.st) (dutyStepCalls rho hn v nd d)
      (fgState hn (rho.dutyStep v nd d).1.st) := by
  rw [Run.dutyStep_eq]
  unfold dutyStepCalls
  by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
  · simp only [hs, ↓reduceIte]
    have h1 := act_fgChain hn nd.st d
    have h2 := releaseAll_fgChain rho hn (rho.ownKey v)
      (rho.signedCandidate v d ((Pr ep E).act nd.st d).2) ⟨((Pr ep E).act nd.st d).1, nd.seen⟩
    have hk : key' hn ((Pr ep E).act nd.st d).1 = key' hn nd.st := key'_act hn _ _
    rw [hk] at h2
    exact h1.append h2
  · simp only [hs, ↓reduceIte]
    exact .nil _

theorem key'_dutyStep (v : V) (nd : Model.Node (Pr ep E)) (d : (Pr ep E).Duty) :
    key' hn (rho.dutyStep v nd d).1.st = key' hn nd.st := by
  rw [Run.dutyStep_eq]
  split
  · exact releaseAll_invariant (P := Pr ep E) (fun s => key' hn s = key' hn nd.st) rho.hash _ _ _
      (fun s o hs _ h => (key'_recordOwn hn s o hs).trans h) (key'_act hn _ _)
  · rfl

/-- The FG calls of the duties `ds` in order. -/
noncomputable def runDutiesCalls (v : V) :
    Model.Node (Pr ep E) → List (Pr ep E).Duty → List (Label ep (pubOf E) hn)
  | _, [] => []
  | nd, d :: ds => dutyStepCalls rho hn v nd d ++ runDutiesCalls v (rho.dutyStep v nd d).1 ds

theorem runDuties_fgChain (v : V) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E)) :
    FGChain (key' hn nd.st) (fgState hn nd.st) (runDutiesCalls rho hn v nd ds)
      (fgState hn (rho.runDuties v nd ds).1.st) ∧
      key' hn (rho.runDuties v nd ds).1.st = key' hn nd.st := by
  induction ds generalizing nd with
  | nil => exact ⟨.nil _, rfl⟩
  | cons d ds ih =>
    rw [Run.runDuties_cons]
    obtain ⟨h2, hk2⟩ := ih (rho.dutyStep v nd d).1
    have hk := key'_dutyStep rho hn v nd d
    rw [hk] at h2 hk2
    exact ⟨(dutyStep_fgChain rho hn v nd d).append h2, hk2⟩

/-- The FG calls of a tick of `v` at `t`: the duties after the clock, then gossip. -/
noncomputable def tickCalls (nd : Model.Node (Pr ep E)) (v : V) (t : Time) :
    List (Label ep (pubOf E) hn) :=
  let nd₁ : Model.Node (Pr ep E) :=
    ⟨(Pr ep E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩
  if E.awake v t then
    runDutiesCalls rho hn v nd₁ ((Pr ep E).duties t) ++
      releaseAllCalls rho hn (rho.runDuties v nd₁ ((Pr ep E).duties t)).1
        (gossipCandidates (Pr ep E) (rho.runDuties v nd₁ ((Pr ep E).duties t)).1.st t)
  else []

theorem tick_fgChain (nd : Model.Node (Pr ep E)) (v : V) (t : Time) :
    FGChain (key' hn nd.st) (fgState hn nd.st) (tickCalls rho hn nd v t)
      (fgState hn (rho.tick nd v t).1.st) := by
  unfold tickCalls
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho nd v t hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .nil _
  · rw [Run.tick_of_awake rho nd v t hw]
    simp only [↓reduceIte]
    obtain ⟨h1, hk⟩ := runDuties_fgChain rho hn v ((Pr ep E).duties t)
      ⟨(Pr ep E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩
    have h2 := releaseAll_fgChain rho hn (rho.ownKey v)
      (gossipCandidates (Pr ep E) (rho.runDuties v
        ⟨(Pr ep E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩ ((Pr ep E).duties t)).1.st t)
      (rho.runDuties v ⟨(Pr ep E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩
        ((Pr ep E).duties t)).1
    rw [hk] at h2
    have hk0 : key' hn ((Pr ep E).clock nd.st t (mempool rho.inbox v t)) = key' hn nd.st :=
      key'_congr hn rfl
    rw [hk0] at h1 h2
    exact FGChain.of_start rfl (h1.append h2)

/-- The FG calls of a delivery of `o` to `v` at `t`: the delivery duties after queueing `o`, then
gossip. -/
noncomputable def deliverCalls (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object)
    (t : Time) : List (Label ep (pubOf E) hn) :=
  let nd₁ : Model.Node (Pr ep E) :=
    ⟨(Pr ep E).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩
  runDutiesCalls rho hn v nd₁ ((Pr ep E).deliverDuties t) ++
    releaseAllCalls rho hn (rho.runDuties v nd₁ ((Pr ep E).deliverDuties t)).1
      (gossipCandidates (Pr ep E) (rho.runDuties v nd₁ ((Pr ep E).deliverDuties t)).1.st t)

theorem deliver_fgChain (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time) :
    FGChain (key' hn nd.st) (fgState hn nd.st) (deliverCalls rho hn nd v o t)
      (fgState hn (rho.deliver nd v o t).1.st) := by
  obtain ⟨h1, hk⟩ := runDuties_fgChain rho hn v ((Pr ep E).deliverDuties t)
    ⟨(Pr ep E).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩
  have h2 := releaseAll_fgChain rho hn (rho.ownKey v)
    (gossipCandidates (Pr ep E) (rho.runDuties v
      ⟨(Pr ep E).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩
        ((Pr ep E).deliverDuties t)).1.st t)
    (rho.runDuties v ⟨(Pr ep E).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩
      ((Pr ep E).deliverDuties t)).1
  rw [hk] at h2
  have hk0 : key' hn ((Pr ep E).process nd.st o (digests rho.hash o)) = key' hn nd.st :=
    key'_congr hn rfl
  rw [hk0] at h1 h2
  exact FGChain.of_start rfl (h1.append h2)

theorem key'_releaseAll (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (nd : Model.Node (Pr ep E)) :
    key' hn (releaseAll (Pr ep E) rho.hash k nd cs).1.st = key' hn nd.st :=
  releaseAll_invariant (P := Pr ep E) (fun s => key' hn s = key' hn nd.st) rho.hash _ _ _
    (fun s o hs _ h => (key'_recordOwn hn s o hs).trans h) rfl

theorem key'_tick (nd : Model.Node (Pr ep E)) (v : V) (t : Time) :
    key' hn (rho.tick nd v t).1.st = key' hn nd.st := by
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho nd v t hw]; exact key'_congr hn rfl
  · rw [Run.tick_of_awake rho nd v t hw]
    exact (key'_releaseAll rho hn _ _ _).trans
      ((runDuties_fgChain rho hn v _ _).2.trans (key'_congr hn rfl))

theorem key'_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time) :
    key' hn (rho.deliver nd v o t).1.st = key' hn nd.st :=
  (key'_releaseAll rho hn _ _ _).trans
    ((runDuties_fgChain rho hn v _ _).2.trans (key'_congr hn rfl))

/-- The FG calls of an event, at its node. -/
noncomputable def eventCalls (w : V → Model.Node (Pr ep E)) :
    Event V (Pr ep E).Object → List (Label ep (pubOf E) hn)
  | .tick v t => tickCalls rho hn (w v) v t
  | .deliver v o t => deliverCalls rho hn (w v) v o t
  | .restart _ _ => []

theorem event_fgChain [DecidableEq V] (w : V → Model.Node (Pr ep E))
    (e : Event V (Pr ep E).Object) :
    FGChain (key' hn (w e.node).st) (fgState hn (w e.node).st) (eventCalls rho hn w e)
      (fgState hn (rho.step w e e.node).st) ∧
      key' hn (rho.step w e e.node).st = key' hn (w e.node).st := by
  cases e with
  | tick v t =>
    simp only [Event.node, Run.step, Function.update_self]
    exact ⟨tick_fgChain rho hn _ v t, key'_tick rho hn _ v t⟩
  | deliver v o t =>
    simp only [Event.node, Run.step, Function.update_self]
    exact ⟨deliver_fgChain rho hn _ v o t, key'_deliver rho hn _ v o t⟩
  | restart v t =>
    simp only [Event.node, Run.step, Function.update_self]
    exact ⟨.nil _, key'_congr hn rfl⟩

/-- An event leaves every other node unchanged. -/
theorem step_other [DecidableEq V] (w : V → Model.Node (Pr ep E))
    (e : Event V (Pr ep E).Object) {y : V} (hy : y ≠ e.node) : rho.step w e y = w y := by
  cases e <;> exact Function.update_of_ne hy _ _

/-! ## Which calls sign -/

theorem releaseAllCalls_noAttest (cs : List (Pr ep E).Object) (nd : Model.Node (Pr ep E)) :
    NoAttest (releaseAllCalls rho hn nd cs) := by
  induction cs generalizing nd with
  | nil => exact NoAttest.nil
  | cons c cs ih =>
    unfold releaseAllCalls
    split
    · exact (recordOwnCalls_noAttest hn _ _ _).append (ih _)
    · exact ih _

theorem dutyStepCalls_attestPublic (v : V) (nd : Model.Node (Pr ep E)) (d : (Pr ep E).Duty) :
    AttestPublic nd.st.time (dutyStepCalls rho hn v nd d) := by
  unfold dutyStepCalls
  split
  · exact (actCalls_attestPublic hn _ _).append
      ((releaseAllCalls_noAttest rho hn _ _).attestPublic _)
  · exact NoAttest.nil.attestPublic _

theorem dutyStepCalls_noAttest (v : V) (nd : Model.Node (Pr ep E)) {d : (Pr ep E).Duty}
    (hd : d ≠ .attest) : NoAttest (dutyStepCalls rho hn v nd d) := by
  unfold dutyStepCalls
  split
  · exact (actCalls_noAttest hn _ hd).append (releaseAllCalls_noAttest rho hn _ _)
  · exact NoAttest.nil

/-- A duty keeps the node's time, except that `.receive t` sets it to `t`. -/
theorem time_dutyStep (v : V) (nd : Model.Node (Pr ep E)) (d : (Pr ep E).Duty) {t : Time}
    (ht : nd.st.time = t) (hd : ∀ t', d = .receive t' → t' = t) :
    (rho.dutyStep v nd d).1.st.time = t := by
  rw [Run.dutyStep_eq]
  split
  · refine releaseAll_invariant (P := Pr ep E) (fun s => s.time = t) rho.hash _ _ _
      (fun s o hs _ h => (congrArg Prod.snd (recordOwn_key_time s o hs)).trans h) ?_
    change (act nd.st d).1.time = t
    have h := congrArg Prod.snd (act_key_time nd.st d)
    dsimp only at h
    rw [h]
    cases d with
    | receive t' => exact hd t' rfl
    | _ => exact ht
  · exact ht

theorem runDutiesCalls_attestPublic (v : V) (t : Time) (ds : List (Pr ep E).Duty)
    (hds : ∀ d ∈ ds, ∀ t', d = .receive t' → t' = t) (nd : Model.Node (Pr ep E))
    (ht : nd.st.time = t) : AttestPublic t (runDutiesCalls rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => exact NoAttest.nil.attestPublic _
  | cons d ds ih =>
    unfold runDutiesCalls
    refine AttestPublic.append ?_ (ih (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) _
      (time_dutyStep rho v nd d ht (hds d List.mem_cons_self)))
    have h := dutyStepCalls_attestPublic rho hn v nd d
    rw [ht] at h
    exact h

theorem runDutiesCalls_noAttest (v : V) (ds : List (Pr ep E).Duty)
    (hds : ∀ d ∈ ds, d ≠ .attest) (nd : Model.Node (Pr ep E)) :
    NoAttest (runDutiesCalls rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => exact NoAttest.nil
  | cons d ds ih =>
    unfold runDutiesCalls
    exact (dutyStepCalls_noAttest rho hn v nd (hds d List.mem_cons_self)).append
      (ih (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) _)

/-- An event's `attest` calls are at public times: the event's own time. -/
theorem eventCalls_attestPublic (w : V → Model.Node (Pr ep E)) (e : Event V (Pr ep E).Object) :
    AttestPublic e.time (eventCalls rho hn w e) := by
  cases e with
  | tick v t =>
    change AttestPublic t (tickCalls rho hn (w v) v t)
    unfold tickCalls
    split
    · refine AttestPublic.append ?_ ((releaseAllCalls_noAttest rho hn _ _).attestPublic _)
      refine runDutiesCalls_attestPublic rho hn v t _ ?_ _ rfl
      intro d hd t' hdt
      subst hdt
      change Duty.receive t' ∈ [Duty.tick t] ++
        (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then [Duty.propose (t / (4 * E.ΔAC)).toNat] else []) ++
        (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [Duty.offer ((t / (4 * E.ΔAC)).toNat + 1)]
          else []) ++ [.receive t, .release, .attest, .retry] at hd
      split at hd <;> split at hd <;> simp at hd <;> exact hd
    · exact NoAttest.nil.attestPublic _
  | deliver v o t =>
    refine NoAttest.attestPublic ?_ _
    change NoAttest (deliverCalls rho hn (w v) v o t)
    unfold deliverCalls
    refine NoAttest.append (runDutiesCalls_noAttest rho hn v _ ?_ _)
      (releaseAllCalls_noAttest rho hn _ _)
    intro d hd hda
    subst hda
    change Duty.attest ∈ [Duty.receive t, .release] at hd
    simp at hd
  | restart v t => exact NoAttest.nil.attestPublic _

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
