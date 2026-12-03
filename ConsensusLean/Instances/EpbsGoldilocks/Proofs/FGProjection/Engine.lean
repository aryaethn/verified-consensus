module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Calls
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Apply
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Tick
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.HeldSteps
public import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.ProposalReady
import ConsensusLean.Lemmas.Model.DutyFold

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

theorem eventCalls_tick (w : V → Model.Node (Pr ep E)) (v : V) (t : Time) :
    eventCalls rho hn w (.tick v t) = tickCalls rho hn (w v) v t := by rfl

theorem eventCalls_deliver (w : V → Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object)
    (t : Time) : eventCalls rho hn w (.deliver v o t) = deliverCalls rho hn (w v) v o t := by rfl

theorem eventCalls_restart (w : V → Model.Node (Pr ep E)) (v : V) (t : Time) :
    eventCalls rho hn w (.restart v t) = [] := by rfl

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

/-- A delivery signs nothing. -/
theorem deliverCalls_noAttest (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object)
    (t : Time) : NoAttest (deliverCalls rho hn nd v o t) := by
  unfold deliverCalls
  refine NoAttest.append (runDutiesCalls_noAttest rho hn v _ ?_ _)
    (releaseAllCalls_noAttest rho hn _ _)
  intro d hd hda
  subst hda
  change Duty.attest ∈ [Duty.receive t, .release] at hd
  simp at hd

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

/-! ## Processed attestations

An engine step keeps the processed-attestation invariant `AttInv A hon` of its node: its FG
calls process, with an honest signer, only attestations of `A` or signed by an earlier call of
the step (`Good`), and every FG attestation it releases is of `A` or signed by one of its
calls (`StepOk`). -/

section Processed

variable {A : FG.Att (pubOf E).n → Prop} {hon : Fin (pubOf E).n → Prop}

/-- An engine step's conclusion: its calls are `Good`, its node keeps `AttInv` with the
attestations it signed added, and it releases FG attestations only of `A` or signed by a call. -/
def StepOk (A : FG.Att (pubOf E).n → Prop) (hon : Fin (pubOf E).n → Prop)
    (ℓs : List (Label ep (pubOf E) hn)) (nd : Model.Node (Pr ep E)) (out : List (Pr ep E).Object) :
    Prop :=
  Good A hon ℓs ∧ AttInv (fun a => A a ∨ signedIn ℓs a) hon nd.st ∧
    ∀ o ∈ out, ∀ a, o.msg = .data (.fg a) → A a ∨ signedIn ℓs a

theorem stepOk_iff {ℓs : List (Label ep (pubOf E) hn)} {nd : Model.Node (Pr ep E)}
    {out : List (Pr ep E).Object} :
    StepOk hn A hon ℓs nd out ↔ Good A hon ℓs ∧ AttInv (fun a => A a ∨ signedIn ℓs a) hon nd.st ∧
      ∀ o ∈ out, ∀ a, o.msg = .data (.fg a) → A a ∨ signedIn ℓs a := Iff.rfl

/-- `StepOk` from calls that process only attestations of `A`. -/
theorem StepOk.of_callsOk {ℓs : List (Label ep (pubOf E) hn)} {nd : Model.Node (Pr ep E)}
    {out : List (Pr ep E).Object} (hc : CallsOk A hon ℓs) (h : AttInv A hon nd.st)
    (ho : ∀ o ∈ out, ∀ a, o.msg = .data (.fg a) → A a) : StepOk hn A hon ℓs nd out :=
  ⟨hc.good, h.mono fun _ h => Or.inl h, fun o hoo a ha => Or.inl (ho o hoo a ha)⟩

/-- Two steps in sequence. -/
theorem StepOk.append {ℓs ℓs' : List (Label ep (pubOf E) hn)} {nd nd' : Model.Node (Pr ep E)}
    {out out' : List (Pr ep E).Object} (h : StepOk hn A hon ℓs nd out)
    (h' : StepOk hn (fun a => A a ∨ signedIn ℓs a) hon ℓs' nd' out') :
    StepOk hn A hon (ℓs ++ ℓs') nd' (out ++ out') := by
  have hA : ∀ a, ((A a ∨ signedIn ℓs a) ∨ signedIn ℓs' a) → A a ∨ signedIn (ℓs ++ ℓs') a := by
    intro a ha
    rcases ha with (ha | ha) | ha
    exacts [Or.inl ha, Or.inr (signedIn_append.mpr (Or.inl ha)),
      Or.inr (signedIn_append.mpr (Or.inr ha))]
  refine ⟨h.1.append h'.1, h'.2.1.mono hA, fun o ho a ha => ?_⟩
  rcases List.mem_append.mp ho with ho | ho
  · exact (h.2.2 o ho a ha).imp id fun h => (signedIn_append.mpr (Or.inl h))
  · exact hA a (h'.2.2 o ho a ha)

theorem attInv_releaseAll (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (hcs : ∀ c ∈ cs, PartsOk A hon c) (nd : Model.Node (Pr ep E)) (h : AttInv A hon nd.st) :
    CallsOk A hon (releaseAllCalls rho hn nd cs) ∧
      AttInv A hon (releaseAll (Pr ep E) rho.hash k nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact ⟨CallsOk.nil, h⟩
  | cons c cs ih =>
    unfold releaseAll releaseAllCalls
    have hcs' : ∀ c ∈ cs, PartsOk A hon c := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    split
    · obtain ⟨hc, hU⟩ := attInv_recordOwn hn h c (digests rho.hash c) (hcs c List.mem_cons_self)
      obtain ⟨hc', hU'⟩ := ih hcs' ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c),
        nd.seen ++ [c]⟩ hU
      exact ⟨hc.append hc', hU'⟩
    · exact ih hcs' nd h

/-- Releasing candidates whose parts are `FgOk` and whose FG attestations are of `A`. -/
theorem stepOk_releaseAll (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (hcs : ∀ c ∈ cs, PartsOk A hon c) (hfg : ∀ c ∈ cs, ∀ a, c.msg = .data (.fg a) → A a)
    (nd : Model.Node (Pr ep E)) (h : AttInv A hon nd.st) :
    StepOk hn A hon (releaseAllCalls rho hn nd cs) (releaseAll (Pr ep E) rho.hash k nd cs).1
      (releaseAll (Pr ep E) rho.hash k nd cs).2 :=
  let r := attInv_releaseAll rho hn k cs hcs nd h
  .of_callsOk hn r.1 r.2 fun o ho => hfg o (releaseAll_subset _ _ _ _ o ho)

theorem stepOk_dutyStep (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : AttInv A hon nd.st) :
    StepOk hn A hon (dutyStepCalls rho hn v nd d) (rho.dutyStep v nd d).1
      (rho.dutyStep v nd d).2 := by
  rw [Run.dutyStep_eq]
  unfold dutyStepCalls
  by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs)]
    obtain ⟨hc, hU, hout⟩ := attInv_act hn h d
    have hcand : ∀ o ∈ rho.signedCandidate v d ((Pr ep E).act nd.st d).2,
        ∃ m cs, (m, cs) ∈ (act nd.st d).2 ∧ o = .mk (.signed (rho.ownKey v)
          ((Pr ep E).candidateRole d m)) m cs := by
      intro o ho
      obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate.mp ho
      exact ⟨m, cs, hm, rfl⟩
    have hR := stepOk_releaseAll rho hn (A := fun a => A a ∨ signedIn (actCalls hn nd.st d) a)
      (rho.ownKey v) (rho.signedCandidate v d ((Pr ep E).act nd.st d).2)
      (fun o ho => by
        obtain ⟨m, cs, hm, rfl⟩ := hcand o ho
        exact PartsOk.mk (outOk_iff.mp (hout _ hm)).1 (outOk_iff.mp (hout _ hm)).2)
      (fun o ho a ha => by
        obtain ⟨m, cs, hm, rfl⟩ := hcand o ho
        exact (outOk_iff.mp (hout _ hm)).1 a ha)
      ⟨((Pr ep E).act nd.st d).1, nd.seen⟩ (hU.mono fun _ h => Or.inl h)
    have h0 : StepOk hn A hon (actCalls hn nd.st d) ⟨((Pr ep E).act nd.st d).1, nd.seen⟩ [] :=
      .of_callsOk hn hc hU (fun o ho => by cases ho)
    exact h0.append hn hR
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact .of_callsOk hn CallsOk.nil h (fun o ho => by cases ho)

theorem stepOk_runDuties (v : V) (ds : List (Pr ep E).Duty) :
    ∀ {A : FG.Att (pubOf E).n → Prop} (nd : Model.Node (Pr ep E)), AttInv A hon nd.st →
      StepOk hn A hon (runDutiesCalls rho hn v nd ds) (rho.runDuties v nd ds).1
        (rho.runDuties v nd ds).2 := by
  induction ds with
  | nil => intro A nd h; exact .of_callsOk hn CallsOk.nil h (fun o ho => by cases ho)
  | cons d ds ih =>
    intro A nd h
    rw [Run.runDuties_cons]
    unfold runDutiesCalls
    have h1 := stepOk_dutyStep rho hn v d nd h
    exact h1.append hn (ih _ h1.2.1)

/-- Gossip forwards the relayed objects, unsigned. -/
theorem stepOk_gossip (k : Key (pubOf E)) (nd : Model.Node (Pr ep E)) (t : Time)
    (h : AttInv A hon nd.st) :
    StepOk hn A hon (releaseAllCalls rho hn nd (gossipCandidates (Pr ep E) nd.st t))
      (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).1
      (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).2 := by
  have hg : ∀ o ∈ gossipCandidates (Pr ep E) nd.st t,
      o = .mk .none (.data .forwarded) nd.st.relay := by
    intro o ho
    obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp ho
    change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
    split at hmc
    · cases hmc
    · obtain rfl := List.mem_singleton.mp hmc
      rfl
  refine stepOk_releaseAll rho hn k _ (fun o ho => ?_) (fun o ho a ha => ?_) nd h
  · rw [hg o ho]
    exact PartsOk.mk (fun b hb => by cases hb) ((attInv_iff.mp h).2.1)
  · rw [hg o ho] at ha
    cases ha

theorem stepOk_tick (nd : Model.Node (Pr ep E)) (v : V) (t : Time) (h : AttInv A hon nd.st) :
    StepOk hn A hon (tickCalls rho hn nd v t) (rho.tick nd v t).1 (rho.tick nd v t).2 := by
  have h₁ : AttInv A hon ((Pr ep E).clock nd.st t (mempool rho.inbox v t)) := by
    obtain ⟨h1, -, h3, h4⟩ := attInv_iff.mp h
    exact attInv_iff.mpr ⟨h1, fun z hz => (by
      change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz), h3, h4⟩
  unfold tickCalls
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho nd v t hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .of_callsOk hn CallsOk.nil h₁ (fun o ho => by cases ho)
  · rw [Run.tick_of_awake rho nd v t hw]
    simp only [↓reduceIte]
    have hD := stepOk_runDuties rho hn v ((Pr ep E).duties t) (nd := ⟨_, nd.seen⟩) h₁
    exact hD.append hn (stepOk_gossip rho hn _ _ t hD.2.1)

theorem stepOk_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time)
    (h : AttInv A hon nd.st) (ho : PartsOk A hon o) :
    StepOk hn A hon (deliverCalls rho hn nd v o t) (rho.deliver nd v o t).1
      (rho.deliver nd v o t).2 := by
  have h₁ : AttInv A hon ((Pr ep E).process nd.st o (digests rho.hash o)) := by
    obtain ⟨h1, -, h3, h4⟩ := attInv_iff.mp h
    refine attInv_iff.mpr ⟨h1, fun z hz => (by
      change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz), fun e he => ?_, h4⟩
    rcases List.mem_append.mp he with he | he
    · exact h3 e (List.mem_append_left _ he)
    · rcases List.mem_append.mp he with he | he
      · exact h3 e (List.mem_append_right _ he)
      · obtain rfl := List.mem_singleton.mp he
        exact ho
  rw [Run.deliver_eq]
  unfold deliverCalls
  have hD := stepOk_runDuties rho hn v ((Pr ep E).deliverDuties t) (nd := ⟨_, nd.seen ++ [o]⟩) h₁
  exact hD.append hn (stepOk_gossip rho hn _ _ t hD.2.1)

/-- A restart keeps what the node saw and relays, and empties its queues. -/
theorem attInv_restore (k : Key (pubOf E)) (L : Local ep (pubOf E)) (t : Time)
    (h : AttInv A hon L) :
    AttInv A hon ((Pr ep E).restore k ((Pr ep E).durable L) t) := by
  obtain ⟨h1, h2, -, -⟩ := attInv_iff.mp h
  refine attInv_iff.mpr ⟨h1, h2, fun e he => ?_, fun c hc => by cases hc⟩
  change e ∈ ([] : List (Wire.Object (pubOf E).n × List (Wire.Item (pubOf E).n × Nat))) ++ []
    at he
  simp at he

end Processed

/-! ## Own payloads

Every own block that an engine step accepts carries only attestations of the node's store at the
acceptance (`OwnAt`), and the step keeps `PayInv` for the node's store. -/

section Payload

/-- Every own block that the `j`-th call accepts has its payload in the store the earlier calls
leave. -/
def OwnAt {P : Goldilocks.Params} {ACP : Type} (v : Fin P.n) (s : FGState P ACP)
    (ℓs : List (FGLabel P ACP)) : Prop :=
  ∀ j (hj : j < ℓs.length) B, ℓs[j] = .block B true → B.proposer = v →
    ∀ a ∈ B.fgPayload, a ∈ (fgFold v s (ℓs.take j)).1.atts

section Generic

variable {P : Goldilocks.Params} {ACP : Type} {v : Fin P.n}

theorem ownAt_iff {s : FGState P ACP} {ℓs : List (FGLabel P ACP)} : OwnAt v s ℓs ↔
    ∀ j (hj : j < ℓs.length) B, ℓs[j] = .block B true → B.proposer = v →
      ∀ a ∈ B.fgPayload, a ∈ (fgFold v s (ℓs.take j)).1.atts := Iff.rfl

theorem OwnCalls.ownAt {S : List (FG.Att P.n)} {s : FGState P ACP} {ℓs : List (FGLabel P ACP)}
    (h : OwnCalls v S ℓs) (hS : ∀ a ∈ S, a ∈ s.1.atts) : OwnAt v s ℓs :=
  fun _ hj B hB hp a ha =>
    atts_fgFold v s _ (hS a (ownCalls_iff.mp h B (hB ▸ List.getElem_mem hj) hp a ha))

theorem OwnAt.append {s : FGState P ACP} {ℓs ℓs' : List (FGLabel P ACP)} (h : OwnAt v s ℓs)
    (h' : OwnAt v (fgFold v s ℓs) ℓs') : OwnAt v s (ℓs ++ ℓs') := by
  intro j hj B hB hp a ha
  by_cases hjl : j < ℓs.length
  · rw [List.getElem_append_left hjl] at hB
    rw [List.take_append_of_le_length hjl.le]
    exact h j hjl B hB hp a ha
  · have hj' : j - ℓs.length < ℓs'.length := by simp at hj; omega
    rw [List.getElem_append_right (by omega)] at hB
    rw [List.take_append, List.take_of_length_le (by omega), fgFold_append]
    exact h' _ hj' B hB hp a ha

end Generic

variable {K : Fin (pubOf E).n} {S : List (FG.Att (pubOf E).n)} {v₀ : V}

theorem key_act' (L : Local ep (pubOf E)) (d : Duty) : (act L d).1.key = L.key :=
  (Prod.mk.inj (act_key_time L d)).1

theorem key_recordOwn' (L : Local ep (pubOf E)) (o : Wire.Object (pubOf E).n)
    (ds : List (Wire.Item (pubOf E).n × Nat)) : (recordOwn L o ds).key = L.key :=
  (Prod.mk.inj (recordOwn_key_time L o ds)).1

theorem payInv_releaseAll (cs : List (Pr ep E).Object) (hcs : ∀ c ∈ cs, PayOk K S c)
    (nd : Model.Node (Pr ep E)) (h : PayInv K S nd.st) (hK : nd.st.key = K) :
    OwnCalls K S (releaseAllCalls rho hn nd cs) ∧
      PayInv K S (releaseAll (Pr ep E) rho.hash (rho.ownKey v₀) nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact ⟨OwnCalls.nil, h⟩
  | cons c cs ih =>
    unfold releaseAll releaseAllCalls
    have hcs' : ∀ c ∈ cs, PayOk K S c := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    split
    · obtain ⟨hc, hU⟩ := payInv_recordOwn hn h hK c (digests rho.hash c) (hcs c List.mem_cons_self)
      obtain ⟨hc', hU'⟩ := ih hcs' ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c),
        nd.seen ++ [c]⟩ hU ((key_recordOwn' _ _ _).trans hK)
      exact ⟨hc.append hc', hU'⟩
    · exact ih hcs' nd h hK

/-- One duty, from the store `S` of the node at its start. -/
theorem payInv_dutyStep (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : PayInv K nd.st.node.fg.atts nd.st) (hK : nd.st.key = K) :
    OwnCalls K nd.st.node.fg.atts (dutyStepCalls rho hn v nd d) ∧
      PayInv K nd.st.node.fg.atts (rho.dutyStep v nd d).1.st ∧
      ∀ o ∈ (rho.dutyStep v nd d).2, PayOk K nd.st.node.fg.atts o := by
  rw [Run.dutyStep_eq]
  unfold dutyStepCalls
  by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs)]
    obtain ⟨hc, hU, hout⟩ := payInv_act hn h hK (fun _ h => h) d
    have hcand : ∀ o ∈ rho.signedCandidate v d ((Pr ep E).act nd.st d).2,
        PayOk K nd.st.node.fg.atts o := by
      intro o ho
      obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate.mp ho
      exact PayOk.mk (fun i s hi _ => (hout _ hm).1 i hi) (hout _ hm).2
    have hK' : ((Pr ep E).act nd.st d).1.key = K := (key_act' _ _).trans hK
    obtain ⟨hc', hU'⟩ := payInv_releaseAll rho hn (v₀ := v) _ hcand
      ⟨((Pr ep E).act nd.st d).1, nd.seen⟩ hU hK'
    exact ⟨hc.append hc', hU', fun o ho => hcand o (releaseAll_subset _ _ _ _ o ho)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact ⟨OwnCalls.nil, h, fun o ho => by cases ho⟩

/-- An engine step's own payloads: own blocks accepted with payloads of the store, the node's
invariant for its final store, and its releases `PayOk` for it. -/
def PayStep (K : Fin (pubOf E).n) (ℓs : List (Label ep (pubOf E) hn))
    (nd nd' : Model.Node (Pr ep E))
    (out : List (Pr ep E).Object) : Prop :=
  OwnAt (key' hn nd.st) (fgState hn nd.st) ℓs ∧
    PayInv K nd'.st.node.fg.atts nd'.st ∧ ∀ o ∈ out, PayOk K nd'.st.node.fg.atts o

theorem payStep_iff {ℓs : List (Label ep (pubOf E) hn)} {nd nd' : Model.Node (Pr ep E)}
    {out : List (Pr ep E).Object} : PayStep hn K ℓs nd nd' out ↔
      OwnAt (key' hn nd.st) (fgState hn nd.st) ℓs ∧
        PayInv K nd'.st.node.fg.atts nd'.st ∧ ∀ o ∈ out, PayOk K nd'.st.node.fg.atts o := Iff.rfl

/-- A `PayStep` from a static store `S` of the start, given the step's FG chain. -/
theorem PayStep.of_static {ℓs : List (Label ep (pubOf E) hn)} {nd nd' : Model.Node (Pr ep E)}
    {out : List (Pr ep E).Object}
    (hch : FGChain (key' hn nd.st) (fgState hn nd.st) ℓs (fgState hn nd'.st))
    (hK : nd.st.key = K)
    (hc : OwnCalls K nd.st.node.fg.atts ℓs) (h : PayInv K nd.st.node.fg.atts nd'.st)
    (ho : ∀ o ∈ out, PayOk K nd.st.node.fg.atts o) : PayStep hn K ℓs nd nd' out := by
  have hm : nd.st.node.fg.atts ⊆ nd'.st.node.fg.atts := hch.atts_mono
  have hK' : key' hn nd.st = K := (key'_eq hn nd.st).trans hK
  subst hK
  rw [← hK'] at hc
  exact ⟨hc.ownAt fun _ h => h, h.mono hm, fun o hoo => (ho o hoo).mono hm⟩

theorem PayStep.append {ℓs ℓs' : List (Label ep (pubOf E) hn)} {nd nd' nd'' : Model.Node (Pr ep E)}
    {out out' : List (Pr ep E).Object}
    (hch : FGChain (key' hn nd.st) (fgState hn nd.st) ℓs (fgState hn nd'.st))
    (hch' : FGChain (key' hn nd'.st) (fgState hn nd'.st) ℓs' (fgState hn nd''.st))
    (hk : key' hn nd'.st = key' hn nd.st)
    (h : PayStep hn K ℓs nd nd' out) (h' : PayStep hn K ℓs' nd' nd'' out') :
    PayStep hn K (ℓs ++ ℓs') nd nd'' (out ++ out') := by
  have hm : nd'.st.node.fg.atts ⊆ nd''.st.node.fg.atts := hch'.atts_mono
  refine ⟨h.1.append ?_, h'.2.1, fun o ho => ?_⟩
  · rw [← hch.eq_fold, ← hk]; exact h'.1
  · rcases List.mem_append.mp ho with ho | ho
    · exact (h.2.2 o ho).mono hm
    · exact h'.2.2 o ho

theorem payStep_runDuties (v : V) (ds : List (Pr ep E).Duty) :
    ∀ (nd : Model.Node (Pr ep E)), PayInv K nd.st.node.fg.atts nd.st → nd.st.key = K →
      PayStep hn K (runDutiesCalls rho hn v nd ds) nd (rho.runDuties v nd ds).1
        (rho.runDuties v nd ds).2 := by
  induction ds with
  | nil =>
    intro nd h hK
    exact PayStep.of_static hn (.nil _) hK OwnCalls.nil h (fun o ho => by cases ho)
  | cons d ds ih =>
    intro nd h hK
    rw [Run.runDuties_cons]
    unfold runDutiesCalls
    obtain ⟨hc, hU, ho⟩ := payInv_dutyStep rho hn v d nd h hK
    have hch := dutyStep_fgChain rho hn v nd d
    have hk := key'_dutyStep rho hn v nd d
    have hK' : (rho.dutyStep v nd d).1.st.key = K := by
      have := hk; erw [key'_eq, key'_eq] at this; exact this.trans hK
    have h1 : PayStep hn K (dutyStepCalls rho hn v nd d) nd (rho.dutyStep v nd d).1
        (rho.dutyStep v nd d).2 := PayStep.of_static hn hch hK hc hU ho
    have h2 := ih (rho.dutyStep v nd d).1
      (h1.2.1) hK'
    have hch2 := (runDuties_fgChain rho hn v ds (rho.dutyStep v nd d).1).1
    exact PayStep.append hn hch hch2 hk h1 h2

theorem payStep_gossip (nd : Model.Node (Pr ep E)) (t : Time)
    (h : PayInv K nd.st.node.fg.atts nd.st) (hK : nd.st.key = K) :
    PayStep hn K (releaseAllCalls rho hn nd (gossipCandidates (Pr ep E) nd.st t)) nd
      (releaseAll (Pr ep E) rho.hash (rho.ownKey v₀) nd (gossipCandidates (Pr ep E) nd.st t)).1
      (releaseAll (Pr ep E) rho.hash (rho.ownKey v₀) nd
        (gossipCandidates (Pr ep E) nd.st t)).2 := by
  have hg : ∀ o ∈ gossipCandidates (Pr ep E) nd.st t, PayOk K nd.st.node.fg.atts o := by
    intro o ho
    obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp ho
    change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
    split at hmc
    · cases hmc
    · obtain rfl := List.mem_singleton.mp hmc
      exact PayOk.mk (fun i s hi => by cases hi) ((payInv_iff.mp h).2.1)
  obtain ⟨hc, hU⟩ := payInv_releaseAll rho hn (v₀ := v₀) _ hg nd h hK
  exact PayStep.of_static hn (releaseAll_fgChain rho hn _ _ nd) hK hc hU
    (fun o ho => hg o (releaseAll_subset _ _ _ _ o ho))

theorem payStep_tick (nd : Model.Node (Pr ep E)) (v : V) (t : Time)
    (h : PayInv K nd.st.node.fg.atts nd.st) (hK : nd.st.key = K) :
    PayStep hn K (tickCalls rho hn nd v t) nd (rho.tick nd v t).1 (rho.tick nd v t).2 := by
  have h₁ : PayInv K nd.st.node.fg.atts ((Pr ep E).clock nd.st t (mempool rho.inbox v t)) := by
    obtain ⟨h1, -, h3, h4⟩ := payInv_iff.mp h
    exact payInv_iff.mpr ⟨h1, fun z hz => (by
      change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz), h3, h4⟩
  unfold tickCalls
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho nd v t hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact PayStep.of_static hn (.nil _) hK OwnCalls.nil h₁ (fun o ho => by cases ho)
  · rw [Run.tick_of_awake rho nd v t hw]
    simp only [↓reduceIte]
    let nd₁ : Model.Node (Pr ep E) := ⟨(Pr ep E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩
    have hD := payStep_runDuties rho hn v ((Pr ep E).duties t) nd₁ h₁ hK
    obtain ⟨hch1, hk1⟩ := runDuties_fgChain rho hn v ((Pr ep E).duties t) nd₁
    have hK' : (rho.runDuties v nd₁ ((Pr ep E).duties t)).1.st.key = K := by
      have := hk1; erw [key'_eq, key'_eq] at this; exact this.trans hK
    have hG := payStep_gossip rho hn (v₀ := v) _ t hD.2.1 hK'
    have hch2 := releaseAll_fgChain rho hn (rho.ownKey v)
      (gossipCandidates (Pr ep E) (rho.runDuties v nd₁ ((Pr ep E).duties t)).1.st t)
      (rho.runDuties v nd₁ ((Pr ep E).duties t)).1
    have hR := PayStep.append hn hch1 hch2 hk1 hD hG
    have hk0 : key' hn nd₁.st = key' hn nd.st := key'_congr hn rfl
    have h0 := hR.1
    rw [hk0] at h0
    exact ⟨h0, hR.2⟩

theorem payStep_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time)
    (h : PayInv K nd.st.node.fg.atts nd.st) (hK : nd.st.key = K)
    (ho : PayOk K nd.st.node.fg.atts o) :
    PayStep hn K (deliverCalls rho hn nd v o t) nd (rho.deliver nd v o t).1
      (rho.deliver nd v o t).2 := by
  have h₁ : PayInv K nd.st.node.fg.atts ((Pr ep E).process nd.st o (digests rho.hash o)) := by
    obtain ⟨h1, -, h3, h4⟩ := payInv_iff.mp h
    refine payInv_iff.mpr ⟨h1, fun z hz => (by
      change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz), fun e he => ?_, h4⟩
    rcases List.mem_append.mp he with he | he
    · exact h3 e (List.mem_append_left _ he)
    · rcases List.mem_append.mp he with he | he
      · exact h3 e (List.mem_append_right _ he)
      · obtain rfl := List.mem_singleton.mp he
        exact ho
  rw [Run.deliver_eq]
  unfold deliverCalls
  let nd₁ : Model.Node (Pr ep E) :=
    ⟨(Pr ep E).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩
  have hD := payStep_runDuties rho hn v ((Pr ep E).deliverDuties t) nd₁ h₁ hK
  obtain ⟨hch1, hk1⟩ := runDuties_fgChain rho hn v ((Pr ep E).deliverDuties t) nd₁
  have hK' : (rho.runDuties v nd₁ ((Pr ep E).deliverDuties t)).1.st.key = K := by
    have := hk1; erw [key'_eq, key'_eq] at this; exact this.trans hK
  have hG := payStep_gossip rho hn (v₀ := v) _ t hD.2.1 hK'
  have hch2 := releaseAll_fgChain rho hn (rho.ownKey v)
    (gossipCandidates (Pr ep E) (rho.runDuties v nd₁ ((Pr ep E).deliverDuties t)).1.st t)
    (rho.runDuties v nd₁ ((Pr ep E).deliverDuties t)).1
  have hR := PayStep.append hn hch1 hch2 hk1 hD hG
  have hk0 : key' hn nd₁.st = key' hn nd.st := key'_congr hn rfl
  have h0 := hR.1
  rw [hk0] at h0
  exact ⟨h0, hR.2⟩

end Payload

/-! ## The calls of a tick before its `attest` call

Within a tick, the tick flag is set, so the own objects that the duties release are recorded
without retries; the delivery queue is empty (every delivery processes it), so `.receive` makes no
call. Before `.attest`, the tick's calls are therefore the admissions of its own proposal: block
calls on a beacon of the node's key and of the tick's slot (`tickCalls_split`). -/

section TickOrder

/-- `ℓs` are block calls on beacons of proposer `K` and slot time `t`. -/
def OwnBlocks (K : Fin (pubOf E).n) (t : Time) (ℓs : List (Label ep (pubOf E) hn)) : Prop :=
  ∀ ℓ ∈ ℓs, ∃ B acc, ℓ = .block B acc ∧ (B.proposer : Fin (pubOf E).n) = K ∧
    (clock ep (pubOf E) hn).toParams.slotTime B.slot = t

theorem ownBlocks_iff {K : Fin (pubOf E).n} {t : Time} {ℓs : List (Label ep (pubOf E) hn)} :
    OwnBlocks hn K t ℓs ↔ ∀ ℓ ∈ ℓs, ∃ B acc, ℓ = .block B acc ∧
      (B.proposer : Fin (pubOf E).n) = K ∧ (clock ep (pubOf E) hn).toParams.slotTime B.slot = t :=
  Iff.rfl

theorem OwnBlocks.nil {K : Fin (pubOf E).n} {t : Time} : OwnBlocks (ep := ep) hn K t [] :=
  fun _ h => by cases h

theorem OwnBlocks.append {K : Fin (pubOf E).n} {t : Time} {ℓs ℓs' : List (Label ep (pubOf E) hn)}
    (h : OwnBlocks hn K t ℓs) (h' : OwnBlocks hn K t ℓs') : OwnBlocks hn K t (ℓs ++ ℓs') :=
  fun ℓ hℓ => (List.mem_append.mp hℓ).elim (h ℓ) (h' ℓ)

theorem OwnBlocks.noAttest {K : Fin (pubOf E).n} {t : Time} {ℓs : List (Label ep (pubOf E) hn)}
    (h : OwnBlocks hn K t ℓs) : NoAttest ℓs := noAttest_iff.mpr fun src signed hm => by
  obtain ⟨B, acc, hB, -⟩ := h _ hm
  cases hB

theorem releaseAll_ownBlocks {t : Time} (v : V) (cs : List (Pr ep E).Object)
    (hcs : ∀ c ∈ cs, (∀ a, c.msg ≠ .data (.fg a)) ∧
      (∀ k r, c.auth = .signed k r → k = rho.ownKey v) ∧
      ∀ i, c.msg = .item i → (clock ep (pubOf E) hn).toParams.slotTime i.slot = t)
    (nd : Model.Node (Pr ep E)) (hat : nd.st.atTick = true) :
    OwnBlocks hn (rho.ownKey v) t (releaseAllCalls rho hn nd cs) ∧
      Keeps nd.st (releaseAll (Pr ep E) rho.hash (rho.ownKey v) nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact ⟨OwnBlocks.nil hn, Keeps.refl _⟩
  | cons c cs ih =>
    unfold releaseAll releaseAllCalls
    have hcs' : ∀ c ∈ cs, _ := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    split
    · obtain ⟨hfg, hk, hit⟩ := hcs c List.mem_cons_self
      have hK := keeps_recordOwn nd.st c (digests rho.hash c)
      obtain ⟨h1, h2⟩ := ih hcs' ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c),
        nd.seen ++ [c]⟩ ((keeps_iff.mp hK).1.trans hat)
      refine ⟨OwnBlocks.append hn ?_ h1, hK.trans h2⟩
      erw [recordOwnCalls_atTick hn hat]
      intro ℓ hℓ
      obtain ⟨B, acc, rfl, i, s, hm, ha, hs⟩ := ingestCalls_block _ c _ hfg ℓ hℓ
      exact ⟨B, acc, rfl, hk _ _ ha, by rw [hs]; exact hit i hm⟩
    · exact ih hcs' nd hat

/-- A duty other than `.attest` and `.retry`, at a tick at `t` (a proposal only of the slot of
`t`), with an empty delivery queue if `.receive` runs. -/
theorem dutyStep_ownBlocks {t : Time} (v : V) (d : (Pr ep E).Duty) (hda : d ≠ .attest)
    (hdr : d ≠ .retry)
    (hdp : ∀ s, d = .propose s → (clock ep (pubOf E) hn).toParams.slotTime s = t)
    (nd : Model.Node (Pr ep E)) (hat : nd.st.atTick = true) (hO : OutAc nd.st)
    (hin : ∀ t', d = .receive t' → rho.ownKey v ∈ rho.sel ((Pr ep E).role d) →
      nd.st.inbox = []) :
    OwnBlocks hn (rho.ownKey v) t (dutyStepCalls rho hn v nd d) ∧
      (rho.dutyStep v nd d).1.st.atTick = true ∧ OutAc (rho.dutyStep v nd d).1.st ∧
      ((∀ t', d ≠ .receive t') → (rho.dutyStep v nd d).1.st.inbox = nd.st.inbox) ∧
      (∀ t', d = .receive t' → rho.ownKey v ∈ rho.sel ((Pr ep E).role d) →
        (rho.dutyStep v nd d).1.st.inbox = []) := by
  rw [Run.dutyStep_eq]
  unfold dutyStepCalls
  by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs)]
    -- the state after `act`
    have hA : ((Pr ep E).act nd.st d).1.atTick = true ∧ OutAc ((Pr ep E).act nd.st d).1 ∧
        ((∀ t', d ≠ .receive t') → ((Pr ep E).act nd.st d).1.inbox = nd.st.inbox) ∧
        (∀ t', d = .receive t' → ((Pr ep E).act nd.st d).1.inbox = []) := by
      by_cases hr : ∃ t', d = .receive t'
      · obtain ⟨t', rfl⟩ := hr
        obtain ⟨h1, h2, h3⟩ := act_receive nd.st t'
        exact ⟨h1.trans hat, h3, fun h => absurd rfl (h t'), fun _ _ => h2⟩
      · push Not at hr
        have hk := keeps_iff.mp (keeps_act nd.st hr)
        exact ⟨hk.1.trans hat, hk.2.2 hO, fun _ => hk.2.1,
          fun t' h => absurd h (hr t')⟩
    have hcalls : actCalls hn nd.st d = [] := actCalls_eq_nil hn nd.st hdr hda
      (fun t' h => hin t' h hs)
    have hcand := act_candidates nd.st hO hda
    obtain ⟨h1, h2⟩ := releaseAll_ownBlocks rho hn v (t := t)
      (rho.signedCandidate v d ((Pr ep E).act nd.st d).2) (fun c hc => by
        obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate.mp hc
        obtain ⟨hf, hi⟩ := hcand _ hm
        refine ⟨hf, fun k r hk => ?_, fun i hit => ?_⟩
        · cases hk; rfl
        · obtain ⟨s, rfl, rfl⟩ := hi i hit
          exact hdp _ rfl)
      ⟨((Pr ep E).act nd.st d).1, nd.seen⟩ hA.1
    have h2' := keeps_iff.mp h2
    refine ⟨?_, h2'.1.trans hA.1, h2'.2.2 hA.2.1, fun h => h2'.2.1.trans (hA.2.2.1 h),
      fun t' h _ => h2'.2.1.trans (hA.2.2.2 t' h)⟩
    rw [hcalls, List.nil_append]
    exact h1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact ⟨OwnBlocks.nil hn, hat, hO, fun _ => rfl, fun _ _ h => absurd h hs⟩

theorem runDutiesCalls_append (v : V) (ds ds' : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E)) :
    runDutiesCalls rho hn v nd (ds ++ ds') =
      runDutiesCalls rho hn v nd ds ++ runDutiesCalls rho hn v (rho.runDuties v nd ds).1 ds' := by
  induction ds generalizing nd with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, runDutiesCalls, Run.runDuties_cons, ih, List.append_assoc]

/-- The duties of a tick before `.attest`. -/
theorem runDuties_ownBlocks {t : Time} (v : V) (ds : List (Pr ep E).Duty)
    (hds : ∀ d ∈ ds, d ≠ .attest ∧ d ≠ .retry ∧
      ∀ s, d = .propose s → (clock ep (pubOf E) hn).toParams.slotTime s = t)
    (nd : Model.Node (Pr ep E)) (hat : nd.st.atTick = true) (hO : OutAc nd.st)
    (hin : ∀ t', rho.ownKey v ∈ rho.sel ((Pr ep E).role (.receive t')) → nd.st.inbox = []) :
    OwnBlocks hn (rho.ownKey v) t (runDutiesCalls rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => exact OwnBlocks.nil hn
  | cons d ds ih =>
    obtain ⟨hda, hdr, hdp⟩ := hds d List.mem_cons_self
    obtain ⟨h1, h2, h3, h4, h5⟩ := dutyStep_ownBlocks rho hn v d hda hdr hdp nd hat hO
      (fun t' h hs => hin t' (h ▸ hs))
    unfold runDutiesCalls
    refine OwnBlocks.append hn h1 (ih (fun d hd => hds d (List.mem_cons_of_mem _ hd)) _ h2 h3
      fun t' hs => ?_)
    by_cases hr : ∃ t'', d = .receive t''
    · obtain ⟨t'', rfl⟩ := hr
      exact h5 t'' rfl hs
    · push Not at hr
      exact (h4 hr).trans (hin t' hs)

/-- The calls of the `.attest` duty: its own `attest` call (at most one), then calls without
`attest`. -/
theorem dutyStepCalls_attest (v : V) (nd : Model.Node (Pr ep E)) :
    ∃ Z W, dutyStepCalls rho hn v nd .attest = Z ++ W ∧ Z.length ≤ 1 ∧ NoAttest W := by
  unfold dutyStepCalls
  split
  · exact ⟨_, _, rfl, actCalls_attest_length hn _, releaseAllCalls_noAttest rho hn _ _⟩
  · exact ⟨[], [], rfl, by simp, NoAttest.nil⟩

theorem slotTime_of_dvd {t : Time} (h : t > 0 ∧ t % (4 * E.ΔAC) = 0) :
    (clock ep (pubOf E) hn).toParams.slotTime (t / (4 * E.ΔAC)).toNat = t := by
  change 4 * E.ΔAC * ((t / (4 * E.ΔAC)).toNat : Int) = t
  have hΔ : (0 : Int) < E.ΔAC := E.ΔAC_pos
  have hpos : (0 : Int) < 4 * E.ΔAC := Int.mul_pos (by decide) hΔ
  have hq : 0 ≤ t / (4 * E.ΔAC) := Int.ediv_nonneg (le_of_lt h.1) hpos.le
  rw [Int.toNat_of_nonneg hq]
  exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.2)

/-- The duties of a tick: those before `.attest` (no `.retry`, a proposal only of the tick's
slot), then `.attest` and `.retry`. -/
theorem duties_split (t : Time) : ∃ pre : List (Pr ep E).Duty,
    (Pr ep E).duties t = pre ++ [.attest, .retry] ∧ ∀ d ∈ pre, d ≠ .attest ∧ d ≠ .retry ∧
      ∀ s, d = .propose s → (clock ep (pubOf E) hn).toParams.slotTime s = t := by
  refine ⟨[Duty.tick t] ++
      (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then [Duty.propose (t / (4 * E.ΔAC)).toNat] else []) ++
      (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [Duty.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
      [.receive t, .release], ?_, ?_⟩
  · change _ ++ [Duty.receive t, .release, .attest, .retry] = _
    split <;> split <;> rfl
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_append.mp hd with hd | hd
      · obtain rfl := List.mem_singleton.mp hd
        exact ⟨fun h => (by cases h), fun h => (by cases h), fun s hs => by cases hs⟩
      · by_cases h1 : t > 0 ∧ t % (4 * E.ΔAC) = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hd
          obtain rfl := List.mem_singleton.mp hd
          exact ⟨fun h => (by cases h), fun h => (by cases h),
            fun s hs => by cases hs; exact slotTime_of_dvd hn h1⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hd; cases hd
    · by_cases h2 : t % (4 * E.ΔAC) = 2 * E.ΔAC
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hd
        obtain rfl := List.mem_singleton.mp hd
        exact ⟨fun h => (by cases h), fun h => (by cases h), fun s hs => by cases hs⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hd; cases hd
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨fun h => (by cases h), fun h => (by cases h), fun s hs => by cases hs⟩
    · obtain rfl := List.mem_singleton.mp hd
      exact ⟨fun h => (by cases h), fun h => (by cases h), fun s hs => by cases hs⟩

/-- **The calls of a tick.** Own-proposal block calls, then at most one call (the `attest`
call), then calls without `attest`. -/
theorem tickCalls_split (nd : Model.Node (Pr ep E)) (v : V) (t : Time) (hO : OutAc nd.st)
    (hin : ∀ t', rho.ownKey v ∈ rho.sel ((Pr ep E).role (.receive t')) → nd.st.inbox = []) :
    ∃ X Z W, tickCalls rho hn nd v t = X ++ Z ++ W ∧ OwnBlocks hn (rho.ownKey v) t X ∧
      Z.length ≤ 1 ∧ NoAttest W := by
  unfold tickCalls
  split
  · let nd₁ : Model.Node (Pr ep E) :=
      ⟨(Pr ep E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩
    obtain ⟨pre, hds, hpre⟩ := duties_split hn t
    obtain ⟨Z, W, hZW, hZ, hW⟩ := dutyStepCalls_attest rho hn v
      (rho.runDuties v nd₁ pre).1
    refine ⟨runDutiesCalls rho hn v nd₁ pre, Z,
      W ++ runDutiesCalls rho hn v (rho.dutyStep v (rho.runDuties v nd₁ pre).1 .attest).1
        [.retry] ++ releaseAllCalls rho hn (rho.runDuties v nd₁ ((Pr ep E).duties t)).1
          (gossipCandidates (Pr ep E) (rho.runDuties v nd₁ ((Pr ep E).duties t)).1.st t),
        ?_, ?_, hZ, ?_⟩
    · have hs := runDutiesCalls_append rho hn v pre ([.attest, .retry] : List (Pr ep E).Duty) nd₁
      have h2 : runDutiesCalls rho hn v (rho.runDuties v nd₁ pre).1
          ([.attest, .retry] : List (Pr ep E).Duty) =
          Z ++ W ++ runDutiesCalls rho hn v
            (rho.dutyStep v (rho.runDuties v nd₁ pre).1 .attest).1 [.retry] := by
        change dutyStepCalls rho hn v _ _ ++ _ = _
        rw [hZW]
      dsimp only
      rw [hds, hs, h2]
      simp only [List.append_assoc]
      rfl
    · exact runDuties_ownBlocks rho hn v pre hpre nd₁ rfl
        (outAc_iff.mpr fun c hc => outAc_iff.mp hO c hc) hin
    · refine (hW.append (runDutiesCalls_noAttest rho hn v _ ?_ _)).append
        (releaseAllCalls_noAttest rho hn _ _)
      intro d hd
      obtain rfl := List.mem_singleton.mp hd
      exact fun h => by cases h
  · exact ⟨[], [], [], rfl, OwnBlocks.nil hn, by simp, NoAttest.nil⟩

end TickOrder


/-! ## No second admission of a seen own proposal, along engine steps -/

section BlockedSteps

variable {ok : Wire.Object (pubOf E).n → Prop} {y : Fin (pubOf E).n} {s : Nat}

theorem blocked_releaseAll (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (hcs : ∀ c ∈ cs, ∀ z ∈ c.carried, AllParts ok z) (nd : Model.Node (Pr ep E))
    (h : Held ok nd.st) (hB : Blocked ok y s nd.st)
    (hrel : ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd cs).2, ok c) :
    NoOwn (y : Fin (clock ep (pubOf E) hn).toParams.n) s (releaseAllCalls rho hn nd cs) ∧
      Blocked ok y s (releaseAll (Pr ep E) rho.hash k nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact ⟨NoOwn.nil, hB⟩
  | cons c cs ih =>
    have hcs' : ∀ c ∈ cs, ∀ z ∈ c.carried, AllParts ok z := fun c hc =>
      hcs c (List.mem_cons_of_mem _ hc)
    unfold releaseAll at hrel ⊢
    unfold releaseAllCalls
    by_cases hb : (releasable nd.seen c && (Pr ep E).dependencies.ready (closure nd.seen) c) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at hrel ⊢
      rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      have hc : AllParts ok c := by
        obtain ⟨a, m, zs⟩ := c
        exact AllParts.mk (hrel _ List.mem_cons_self) (hcs _ List.mem_cons_self)
      obtain ⟨h1, h2⟩ := ih hcs' ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c),
        nd.seen ++ [c]⟩ (held_recordOwn h c _ hc) (hB.of (seen_recordOwn _ _ _))
        (fun x hx => hrel x (List.mem_cons_of_mem _ hx))
      exact ⟨(noOwn_recordOwn hn h hB c _ hc).append h1, h2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at hrel ⊢
      rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      exact ih hcs' nd h hB hrel

theorem blocked_dutyStep (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : Held ok nd.st) (hB : Blocked ok y s nd.st) (hrel : ∀ c ∈ (rho.dutyStep v nd d).2, ok c) :
    NoOwn (y : Fin (clock ep (pubOf E) hn).toParams.n) s (dutyStepCalls rho hn v nd d) ∧
      Blocked ok y s (rho.dutyStep v nd d).1.st := by
  rw [Run.dutyStep_eq] at hrel ⊢
  unfold dutyStepCalls
  by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at hrel ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    obtain ⟨hA, hout⟩ := held_act h d
    obtain ⟨h1, h2⟩ := blocked_releaseAll rho hn _ _ (fun c hc z hz => by
        obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate.mp hc
        exact hout _ hm z hz) ⟨_, nd.seen⟩ hA (hB.of (seen_act _ _)) hrel
    exact ⟨(noOwn_act hn h hB d).append h1, h2⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at hrel ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact ⟨NoOwn.nil, hB⟩

theorem blocked_runDuties (v : V) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : Held ok nd.st) (hB : Blocked ok y s nd.st)
    (hrel : ∀ c ∈ (rho.runDuties v nd ds).2, ok c) :
    NoOwn (y : Fin (clock ep (pubOf E) hn).toParams.n) s (runDutiesCalls rho hn v nd ds) ∧
      Blocked ok y s (rho.runDuties v nd ds).1.st := by
  induction ds generalizing nd with
  | nil => exact ⟨NoOwn.nil, hB⟩
  | cons d ds ih =>
    rw [Run.runDuties_cons] at hrel ⊢
    unfold runDutiesCalls
    have hr1 : ∀ c ∈ (rho.dutyStep v nd d).2, ok c := fun c hc =>
      hrel c (List.mem_append_left _ hc)
    obtain ⟨h1, h2⟩ := blocked_dutyStep rho hn v d nd h hB hr1
    obtain ⟨h3, h4⟩ := ih _ (held_dutyStep rho v d nd h hr1).1 h2
      (fun c hc => hrel c (List.mem_append_right _ hc))
    exact ⟨h1.append h3, h4⟩

theorem blocked_gossip (k : Key (pubOf E)) (nd : Model.Node (Pr ep E)) (t : Time)
    (h : Held ok nd.st) (hB : Blocked ok y s nd.st)
    (hrel : ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).2,
      ok c) :
    NoOwn (y : Fin (clock ep (pubOf E) hn).toParams.n) s
        (releaseAllCalls rho hn nd (gossipCandidates (Pr ep E) nd.st t)) ∧
      Blocked ok y s
        (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).1.st := by
  refine blocked_releaseAll rho hn k _ (fun c hc z hz => ?_) nd h hB hrel
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp hc
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    exact (held_iff.mp h).2.1 z hz

/-- A delivery to a node with `Blocked` makes no own-proposal call and keeps `Blocked`. -/
theorem blocked_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time)
    (h : Held ok nd.st) (hB : Blocked ok y s nd.st) (ho : AllParts ok o)
    (hrel : ∀ c ∈ (rho.deliver nd v o t).2, ok c) :
    NoOwn (y : Fin (clock ep (pubOf E) hn).toParams.n) s (deliverCalls rho hn nd v o t) ∧
      Blocked ok y s (rho.deliver nd v o t).1.st := by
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
  have hB₁ : Blocked ok y s ((Pr ep E).process nd.st o (digests rho.hash o)) :=
    hB.of fun _ h => h
  rw [Run.deliver_eq] at hrel ⊢
  unfold deliverCalls
  have hr1 := fun c hc => hrel c (List.mem_append_left _ hc)
  obtain ⟨h1, h2⟩ := blocked_runDuties rho hn v _ ⟨_, nd.seen ++ [o]⟩ h₁ hB₁ hr1
  obtain ⟨h3, h4⟩ := blocked_gossip rho hn (rho.ownKey v) _ t
    (held_runDuties rho v _ ⟨_, nd.seen ++ [o]⟩ h₁ hr1).1 h2
    (fun c hc => hrel c (List.mem_append_right _ hc))
  exact ⟨h1.append h3, h4⟩

end BlockedSteps

/-! ## The own proposal of a tick

At a tick the `.tick` duty makes no FG call; `.propose` makes at most one (the admission of the
own item) and leaves the item seen; no other duty or gossip releases an item. So, if every
`ok` item signed by the node as proposer of `s` is released by the tick, every call after the
proposal step is `NoOwn` (`tickCalls_own`). -/

section TickOwn

variable {ok : Wire.Object (pubOf E).n → Prop} {y : Fin (pubOf E).n} {s : Nat}

theorem releaseAllCalls_nil_of (cs : List (Pr ep E).Object)
    (hcs : ∀ c ∈ cs, (∀ a, c.msg ≠ .data (.fg a)) ∧ ∀ i, c.msg ≠ .item i)
    (nd : Model.Node (Pr ep E)) (hat : nd.st.atTick = true) :
    releaseAllCalls rho hn nd cs = [] := by
  induction cs generalizing nd with
  | nil => rfl
  | cons c cs ih =>
    have hcs' := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    unfold releaseAllCalls
    split
    · rw [ih hcs' _ ((keeps_iff.mp (keeps_recordOwn nd.st c _)).1.trans hat), List.append_nil]
      erw [recordOwnCalls_atTick hn hat]
      refine List.eq_nil_iff_forall_not_mem.mpr fun ℓ hℓ => ?_
      obtain ⟨B, acc, -, i, -, hm, -⟩ :=
        ingestCalls_block _ c _ (hcs c List.mem_cons_self).1 ℓ hℓ
      exact (hcs c List.mem_cons_self).2 i hm
    · exact ih hcs' nd hat

/-- What a duty other than `.propose` releases is not an item. -/
theorem dutyStep_items (v : V) (d : (Pr ep E).Duty) (hd : ∀ s, d ≠ .propose s)
    (nd : Model.Node (Pr ep E)) (hO : OutAc nd.st) :
    ∀ c ∈ (rho.dutyStep v nd d).2, ∀ i, c.msg ≠ .item i := by
  intro c hc i hi
  rw [Run.dutyStep_eq] at hc
  split at hc
  · obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate.mp (releaseAll_subset _ _ _ _ c hc)
    obtain ⟨s', rfl, -⟩ := act_items nd.st hO d _ hm i hi
    exact hd s' rfl
  · cases hc

theorem runDuties_items (v : V) (ds : List (Pr ep E).Duty) (hds : ∀ d ∈ ds, ∀ s, d ≠ .propose s)
    (nd : Model.Node (Pr ep E)) (hO : OutAc nd.st) :
    ∀ c ∈ (rho.runDuties v nd ds).2, ∀ i, c.msg ≠ .item i := by
  induction ds generalizing nd with
  | nil => intro c hc; cases hc
  | cons d ds ih =>
    rw [Run.runDuties_cons]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact dutyStep_items rho v d (hds d List.mem_cons_self) nd hO c hc
    · exact ih (fun d hd => hds d (List.mem_cons_of_mem _ hd)) _
        (dutyStep_queues rho v d nd hO).1 c hc

theorem gossip_items (k : Key (pubOf E)) (nd : Model.Node (Pr ep E)) (t : Time) :
    ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).2,
      ∀ i, c.msg ≠ .item i := by
  intro c hc i hi
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp (releaseAll_subset _ _ _ _ c hc)
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    cases hi

theorem dutyStepCalls_tick (v : V) (t : Time) (nd : Model.Node (Pr ep E))
    (hat : nd.st.atTick = true) (hO : OutAc nd.st) : dutyStepCalls rho hn v nd (.tick t) = [] := by
  unfold dutyStepCalls
  split
  · erw [actCalls_eq_nil hn _ (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h),
      List.nil_append]
    refine releaseAllCalls_nil_of rho hn _ (fun c hc => ?_) _
      ((keeps_iff.mp (keeps_act nd.st (fun _ h => by cases h))).1.trans hat)
    obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate.mp hc
    obtain ⟨h1, h2⟩ := act_candidates nd.st hO (fun h => by cases h) _ hm
    refine ⟨h1, fun i hi => ?_⟩
    obtain ⟨s', h, -⟩ := h2 i hi
    cases h
  · rfl

/-- The proposal step: at most one call, and every released item is seen afterwards. -/
theorem dutyStep_propose (v : V) (s₁ : Nat) (d : (Pr ep E).Duty) (hd : d = .propose s₁)
    (nd : Model.Node (Pr ep E))
    (hat : nd.st.atTick = true) (hF : nd.st.node.fg.F ∈ nd.st.node.fg.tree)
    (hslot : ¬ (params nd.st).toParams.slotOf nd.st.time < s₁) :
    (dutyStepCalls rho hn v nd d).length ≤ 1 ∧
      ∀ c ∈ (rho.dutyStep v nd d).2, c ∈ (rho.dutyStep v nd d).1.st.seen := by
  rw [Run.dutyStep_eq]
  unfold dutyStepCalls
  subst hd
  split
  · erw [actCalls_eq_nil hn _ (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h),
      List.nil_append]
    have hat' : ((Pr ep E).act nd.st (.propose s₁)).1.atTick = true :=
      (keeps_iff.mp (keeps_act nd.st (fun _ h => by cases h))).1.trans hat
    have hlen : (rho.signedCandidate v (.propose s₁)
        ((Pr ep E).act nd.st (.propose s₁)).2).length ≤ 1 := by
      unfold Run.signedCandidate
      split <;> exact (List.length_filterMap_le _ _).trans (act_propose_length nd.st s₁)
    have hcand : ∀ c ∈ rho.signedCandidate v (.propose s₁) ((Pr ep E).act nd.st (.propose s₁)).2,
        ∀ ds, c ∈ ((Pr ep E).recordOwn ((Pr ep E).act nd.st (.propose s₁)).1 c ds).seen := by
      intro c hc ds
      obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate.mp hc
      obtain ⟨i, hi, hsl⟩ := act_propose_mem nd.st s₁ _ hm
      dsimp only at hi
      subst hi
      refine mem_seen_recordOwn _ _ ds ?_ (own_item_ready nd.st hF s₁ _ hm i rfl _ rfl ds)
      rintro (⟨v', hv', -⟩ | ⟨v', hv', -⟩ | ⟨i', hi', hlt⟩)
      · cases hv'
      · cases hv'
      · cases hi'
        apply hslot
        have ht : ((Pr ep E).act nd.st (.propose s₁)).1.time = nd.st.time :=
          congrArg Prod.snd (act_key_time nd.st (.propose s₁))
        rw [← hsl]
        change (params nd.st).toParams.slotOf ((Pr ep E).act nd.st (.propose s₁)).1.time < i.slot
          at hlt
        rw [ht] at hlt
        exact hlt
    generalize hC : rho.signedCandidate v (.propose s₁) ((Pr ep E).act nd.st (.propose s₁)).2 = C
      at hlen hcand ⊢
    match C, hlen, hcand with
    | [], _, _ => exact ⟨by simp [releaseAllCalls], fun c hc => by cases hc⟩
    | [c₀], _, hc₀ =>
      unfold releaseAll releaseAllCalls
      split
      · refine ⟨?_, fun c' hc' => ?_⟩
        · erw [recordOwnCalls_atTick hn hat']
          simpa [releaseAllCalls] using ingestCalls_length _ c₀ _
        · rw [List.mem_singleton.mp hc']
          exact hc₀ c₀ List.mem_cons_self _
      · exact ⟨by simp [releaseAllCalls], fun c hc => by cases hc⟩
  · exact ⟨by simp, fun c hc => by cases hc⟩

/-- The duties of a tick: `.tick`, possibly the proposal of the tick's slot, then duties that
propose nothing. -/
theorem duties_shape (t : Time) : ∃ P R : List (Pr ep E).Duty,
    (Pr ep E).duties t = .tick t :: (P ++ R) ∧
      (P = [] ∨ ∃ s₁, P = [.propose s₁] ∧ (clock ep (pubOf E) hn).toParams.slotTime s₁ = t) ∧
      ∀ d ∈ R, ∀ s, d ≠ .propose s := by
  refine ⟨if t > 0 ∧ t % (4 * E.ΔAC) = 0 then [Duty.propose (t / (4 * E.ΔAC)).toNat] else [],
    (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [Duty.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
      [.receive t, .release, .attest, .retry], ?_, ?_, ?_⟩
  · change _ ++ [Duty.receive t, .release, .attest, .retry] = _
    split <;> split <;> rfl
  · by_cases h1 : t > 0 ∧ t % (4 * E.ΔAC) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      exact Or.inr ⟨_, rfl, slotTime_of_dvd hn h1⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      exact Or.inl rfl
  · intro d hd s' hs'
    subst hs'
    rcases List.mem_append.mp hd with hd | hd
    · split at hd
      · cases List.mem_singleton.mp hd
      · cases hd
    · rcases List.mem_cons.mp hd with h | hd
      · cases h
      rcases List.mem_cons.mp hd with h | hd
      · cases h
      rcases List.mem_cons.mp hd with h | hd
      · cases h
      rcases List.mem_cons.mp hd with h | hd
      · cases h
      · cases hd

theorem slotOf_ge {s₁ : Nat} {t : Time} (h : (clock ep (pubOf E) hn).toParams.slotTime s₁ = t) :
    ¬ (clock ep (pubOf E) hn).toParams.slotOf t < s₁ := by
  have hΔ : (0 : Int) < E.ΔAC := E.ΔAC_pos
  have ht : (s₁ : Int) ≤ t := by
    rw [← h]
    change (s₁ : Int) ≤ 4 * E.ΔAC * s₁
    have h1 : (1 : Int) ≤ 4 * E.ΔAC := by omega
    exact le_mul_of_one_le_left (Int.natCast_nonneg s₁) h1
  have hs : s₁ ≤ t.toNat := by omega
  exact Nat.not_lt.mpr (Nat.le_findGreatest hs (le_of_eq h))

/-- **The calls of a tick, around its own proposal.** If every `ok` item signed by `y` as proposer
of `s` is released by the tick, the tick's calls are at most one call (the admission of the own
item), then calls that are `NoOwn`. -/
theorem tickCalls_own (nd : Model.Node (Pr ep E)) (u : V) (t : Time) (hO : OutAc nd.st)
    (hF : nd.st.node.fg.F ∈ nd.st.node.fg.tree) (h : Held ok nd.st)
    (hrel : ∀ c ∈ (rho.tick nd u t).2, ok c)
    (hown : ∀ w, ok w → ∀ i, w.msg = .item i → w.auth = .signed y (.proposer s) →
      w ∈ (rho.tick nd u t).2) :
    (∃ X W, tickCalls rho hn nd u t = X ++ W ∧ X.length ≤ 1 ∧
      NoOwn (y : Fin (clock ep (pubOf E) hn).toParams.n) s W) ∧
      Blocked ok y s (rho.tick nd u t).1.st := by
  unfold tickCalls
  split
  · rename_i hw
    rw [Run.tick_of_awake rho nd u t hw] at hrel hown ⊢
    obtain ⟨P, R, hdu, hP, hR⟩ := duties_shape hn (E := E) (ep := ep) t
    set nd₁ : Model.Node (Pr ep E) := ⟨(Pr ep E).clock nd.st t (mempool rho.inbox u t), nd.seen⟩
      with hnd₁
    have hsplit : rho.runDuties u nd₁ ((Pr ep E).duties t) =
        ((rho.runDuties u (rho.runDuties u (rho.dutyStep u nd₁ (.tick t)).1 P).1 R).1,
          (rho.dutyStep u nd₁ (.tick t)).2 ++
            ((rho.runDuties u (rho.dutyStep u nd₁ (.tick t)).1 P).2 ++
              (rho.runDuties u (rho.runDuties u (rho.dutyStep u nd₁ (.tick t)).1 P).1 R).2)) := by
      rw [hdu]
      erw [Run.runDuties_cons]
      rw [Run.runDuties_append]
    have hcsplit : runDutiesCalls rho hn u nd₁ ((Pr ep E).duties t) =
        dutyStepCalls rho hn u nd₁ (.tick t) ++
          (runDutiesCalls rho hn u (rho.dutyStep u nd₁ (.tick t)).1 P ++
            runDutiesCalls rho hn u (rho.runDuties u (rho.dutyStep u nd₁ (.tick t)).1 P).1 R) := by
      rw [hdu, ← runDutiesCalls_append]
      rfl
    rw [hsplit] at hrel hown
    dsimp only
    rw [hcsplit, hsplit]
    dsimp only
    have h₁ : Held ok nd₁.st := by
      obtain ⟨h1, -, h3, h4⟩ := held_iff.mp h
      exact held_iff.mpr ⟨h1, fun z hz => (by
        change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz), h3, h4⟩
    have hO₁ : OutAc nd₁.st := outAc_iff.mpr fun c hc => outAc_iff.mp hO c hc
    have hat₁ : nd₁.st.atTick = true := rfl
    obtain ⟨-, hat₂, hO₂, -, -⟩ := dutyStep_ownBlocks rho hn u (t := t) (.tick t)
      (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h) nd₁ hat₁ hO₁
      (fun _ h => by cases h)
    rw [dutyStepCalls_tick rho hn u t nd₁ hat₁ hO₁, List.nil_append]
    set nd₂ := (rho.dutyStep u nd₁ (.tick t)).1 with hnd₂
    have hrT : ∀ c ∈ (rho.dutyStep u nd₁ (.tick t)).2, ok c := fun c hc =>
      hrel c (List.mem_append_left _ (List.mem_append_left _ hc))
    have hrP : ∀ c ∈ (rho.runDuties u nd₂ P).2, ok c := fun c hc =>
      hrel c (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hc)))
    have hrR : ∀ c ∈ (rho.runDuties u (rho.runDuties u nd₂ P).1 R).2, ok c := fun c hc =>
      hrel c (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hc)))
    have hrG := fun c hc => hrel c (List.mem_append_right _ hc)
    have h₂ : Held ok nd₂.st := (held_dutyStep rho u _ nd₁ h₁ hrT).1
    have hfg : fgState hn nd₂.st = fgState hn nd.st := by
      have := (dutyStep_fgChain rho hn u nd₁ (.tick t)).eq_fold
      rw [dutyStepCalls_tick rho hn u t nd₁ hat₁ hO₁, fgFold_nil] at this
      exact this
    have hF₂ : nd₂.st.node.fg.F ∈ nd₂.st.node.fg.tree := by
      have h1 := congrArg Prod.fst hfg
      change nd₂.st.node.fg = nd.st.node.fg at h1
      rw [h1]; exact hF
    have hnoT := dutyStep_items rho u (.tick t) (fun _ h => by cases h) nd₁ hO₁
    -- the final part: duties `R` and gossip, from a node with `Blocked`
    have rest : ∀ nd₃ : Model.Node (Pr ep E), nd₃ = (rho.runDuties u nd₂ P).1 →
        Held ok nd₃.st → Blocked ok y s nd₃.st →
        NoOwn (y : Fin (clock ep (pubOf E) hn).toParams.n) s
          (runDutiesCalls rho hn u nd₃ R ++ releaseAllCalls rho hn
            (rho.runDuties u nd₃ R).1
            (gossipCandidates (Pr ep E) (rho.runDuties u nd₃ R).1.st t)) ∧
        Blocked ok y s (releaseAll (Pr ep E) rho.hash (rho.ownKey u) (rho.runDuties u nd₃ R).1
          (gossipCandidates (Pr ep E) (rho.runDuties u nd₃ R).1.st t)).1.st := by
      rintro nd₃ rfl h₃ hB₃
      obtain ⟨n1, b1⟩ := blocked_runDuties rho hn u R _ h₃ hB₃ hrR
      obtain ⟨n2, b2⟩ := blocked_gossip rho hn (rho.ownKey u) _ t
        (held_runDuties rho u R _ h₃ hrR).1 b1 (by
          rw [← Run.runDuties_append_fst] at hrG ⊢
          exact hrG)
      exact ⟨n1.append n2, b2⟩
    rcases hP with rfl | ⟨s₁, rfl, hs₁⟩
    · have hB₂ : Blocked ok y s nd₂.st := blocked_iff.mpr fun w hw i hi ha => by
        exfalso
        have hm := hown w hw i hi ha
        simp only [Run.runDuties_nil] at hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact hnoT w hm i hi
          · exact runDuties_items rho u R hR _ hO₂ w hm i hi
        · exact gossip_items rho _ _ t w hm i hi
      obtain ⟨n, b⟩ := rest _ rfl (by rw [Run.runDuties_nil]; exact h₂)
        (by rw [Run.runDuties_nil]; exact hB₂)
      refine ⟨⟨[], _, rfl, by simp, ?_⟩, b⟩
      simp only [runDutiesCalls, List.nil_append]
      exact n
    · have hsl : ¬ (params nd₂.st).toParams.slotOf nd₂.st.time < s₁ := by
        have ht₂ : nd₂.st.time = t :=
          time_dutyStep rho u nd₁ (.tick t) rfl (fun _ h => by cases h)
        rw [ht₂]
        exact slotOf_ge hn hs₁
      obtain ⟨hX, hseen⟩ := dutyStep_propose rho hn u s₁ _ rfl nd₂ hat₂ hF₂ hsl
      have hc := Run.runDuties_cons rho u nd₂ (Duty.propose s₁ : (Pr ep E).Duty) []
      rw [Run.runDuties_nil] at hc
      have hP₁ : (rho.runDuties u nd₂ [.propose s₁]).1 = (rho.dutyStep u nd₂ (.propose s₁)).1 := by
        have := congrArg Prod.fst hc; exact this
      have hP₂ : (rho.runDuties u nd₂ [.propose s₁]).2 = (rho.dutyStep u nd₂ (.propose s₁)).2 := by
        have := congrArg Prod.snd hc; exact this.trans (List.append_nil _)
      have hO₃ := (dutyStep_queues rho u (.propose s₁) nd₂ hO₂).1
      have hB₃ : Blocked ok y s (rho.runDuties u nd₂ [.propose s₁]).1.st :=
        blocked_iff.mpr fun w hw i hi ha => by
          have hm := hown w hw i hi ha
          rw [hP₂] at hm
          rcases List.mem_append.mp hm with hm | hm
          · rcases List.mem_append.mp hm with hm | hm
            · exact absurd hi (hnoT w hm i)
            · rcases List.mem_append.mp hm with hm | hm
              · rw [hP₁]; exact hseen w hm
              · rw [hP₁] at hm
                exact absurd hi (runDuties_items rho u R hR _ hO₃ w hm i)
          · exact absurd hi (gossip_items rho _ _ t w hm i)
      have h₃ : Held ok (rho.runDuties u nd₂ [.propose s₁]).1.st := by
        rw [hP₁]
        exact (held_dutyStep rho u _ nd₂ h₂ (hP₂ ▸ hrP)).1
      obtain ⟨n, b⟩ := rest _ rfl h₃ hB₃
      refine ⟨⟨dutyStepCalls rho hn u nd₂ (.propose s₁), _, ?_, hX, n⟩, b⟩
      simp only [runDutiesCalls, List.append_nil, List.append_assoc]
  · rename_i hw
    have hw' : E.awake u t = false := by simpa using hw
    rw [Run.tick_of_asleep rho nd u t hw'] at hown ⊢
    refine ⟨⟨[], [], rfl, by simp, NoOwn.nil⟩, blocked_iff.mpr fun w hw i hi ha => ?_⟩
    exact absurd (hown w hw i hi ha) (List.not_mem_nil)

end TickOwn

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
