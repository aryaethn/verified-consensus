module
public import ConsensusLeanTest.Valset.FIFO
public import ConsensusLean.Dynamic.Spec.Correctness

@[expose] public section

/-! # Whole-suffix non-supersession does not split

`Policy.Serves.superseded` has only `superseded_sound`. This file builds a supported-shape
policy whose service satisfies every `Serves` and `ServiceBinding` field, on the shared FIFO
queue, in which supersession of the pending interval before a capture does not imply
supersession of the whole suffix after the request. On it the Adoption clause fails for the
previous-role governing log `C`, the exact capture itself:

* entrant `1` and departure `2` share owner `0` and conflict;
* a fresh request of `2` while `1` is queued dooms `1`; when both pop in one batch, `1` has
  no effect (`1` is reflected only through the sticky flag on validator `1`);
* `superseded ctx x L` holds when a fresh conflicting request occurs in `L` and `x` has not
  popped within `L`.

For `C = [request 1 0, request 2 0, handoff 0 0]`, the pending interval `[request 2 0]` is
superseded but the whole suffix `[request 2 0, handoff 0 0]` is not, `C` is the exact capture of
`1` and the previous installed role after two more markers, and `1` is not reflected at `C`:
`adoption_clause_fails`. -/

namespace Consensus.Valset.Cancel
noncomputable section
local instance cancelDecidable : DecidablePred (fun p : Prop => p) := Classical.propDecidable

open FIFO

/-- The FIFO queue, the sticky reflection flag of entrant `1`, and whether a fresh request of
`2` arrived while `1` was queued. -/
abbrev State := FIFO.State × Bool × Bool

/-- The popped batch of a handoff. -/
def batch (s : FIFO.State) (h : Nat) : List Tx := s.queue.takeWhile (itemEligible s h)

def handoffState (s : State) (h : Nat) : State :=
  (pop s.1 h, s.2.1 || (decide (1 ∈ batch s.1 h) && !(s.2.2 && decide (2 ∈ batch s.1 h))),
    s.2.2)

def policy : Policy (Fin 2) where
  State := State
  init := (⟨[], []⟩, false, false)
  request s x t := (⟨s.1.pending ++ [(x, t)], s.1.done⟩, s.2.1,
    s.2.2 || (decide (x = 2) && decide (1 ∈ s.1.queue)))
  handoff s h _ := handoffState s h
  departure x := x = 2
  captured s v := if v = 1 ∧ s.2.1 = true then 2 else 1
  authorized x := x = 1 ∨ x = 2
  owner x := if x = 1 ∨ x = 2 then some 0 else none
  nonce := id
  ownerConsent x := x = 1 ∨ x = 2
  depositBacked x := x = 1
  debit x := x = 2
  deposit x := x = 1
  inert x := ¬ (x = 1 ∨ x = 2)
  conflicts x y := (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  installedPair := FIFO.policy.installedPair

/-! ### The queue is the shared FIFO queue -/

theorem replay_snoc (L : CommittedLog) (e : Entry) :
    policy.replay (L ++ [e]) = policy.step (policy.replay L) e := by
  simp [Policy.replay]

theorem fifo_replay_snoc (L : CommittedLog) (e : Entry) :
    FIFO.policy.replay (L ++ [e]) = FIFO.policy.step (FIFO.policy.replay L) e := by
  simp [Policy.replay]

theorem fifo_key (x : Tx) : FIFO.policy.replayKey x = (none, x) := by
  simp [Policy.replayKey, FIFO.policy]

theorem cancel_key (x : Tx) (hx : x = 1 ∨ x = 2) : policy.replayKey x = (some 0, x) := by
  simp [Policy.replayKey, policy, hx]

theorem replay_fresh (L : CommittedLog) (x t : Nat) (h : Fresh policy L x) :
    policy.replay (L ++ [.request x t]) =
      (policy.request (policy.replay L).1 x t, (policy.replay L).2 ++ [policy.replayKey x]) := by
  rw [replay_snoc]
  simp only [Policy.step]
  split
  · rfl
  · contradiction

theorem replay_stale (L : CommittedLog) (x t : Nat) (h : ¬ Fresh policy L x) :
    policy.replay (L ++ [.request x t]) = policy.replay L := by
  rw [replay_snoc]
  simp only [Policy.step]
  split
  · contradiction
  · rfl

theorem replay_handoff (L : CommittedLog) (h f : Nat) :
    policy.replay (L ++ [.handoff h f]) =
      (handoffState (policy.replay L).1 h, (policy.replay L).2) := by
  rw [replay_snoc]; rfl

theorem fifo_fresh (L : CommittedLog) (x t : Nat) (h : Fresh FIFO.policy L x) :
    FIFO.policy.replay (L ++ [.request x t]) =
      (FIFO.policy.request (FIFO.policy.replay L).1 x t,
        (FIFO.policy.replay L).2 ++ [FIFO.policy.replayKey x]) := by
  rw [fifo_replay_snoc]
  simp only [Policy.step]
  split
  · rfl
  · contradiction

theorem fifo_stale (L : CommittedLog) (x t : Nat) (h : ¬ Fresh FIFO.policy L x) :
    FIFO.policy.replay (L ++ [.request x t]) = FIFO.policy.replay L := by
  rw [fifo_replay_snoc]
  simp only [Policy.step]
  split
  · contradiction
  · rfl

theorem request_queue (s : policy.State) (x t : Nat) :
    (policy.request s x t).1 = FIFO.policy.request s.1 x t := rfl

/-- The queue component and the replay keys track the shared FIFO policy. -/
theorem simulation (L : CommittedLog) :
    (policy.replay L).1.1 = (FIFO.policy.replay L).1 ∧
      (policy.replay L).2 = (FIFO.policy.replay L).2.map (fun p => (some 0, p.2)) ∧
      ∀ p ∈ (FIFO.policy.replay L).2, p.1 = none ∧ (p.2 = 1 ∨ p.2 = 2) := by
  induction L using List.reverseRecOn with
  | nil => simp [Policy.replay, policy, FIFO.policy]
  | append_singleton L e ih =>
    obtain ⟨hq, hk, hf⟩ := ih
    cases e with
    | request x t =>
      by_cases hc : (x = 1 ∨ x = 2) ∧ (none, x) ∉ (FIFO.policy.replay L).2
      · have hC : Fresh policy L x := by
          refine ⟨hc.1, ?_⟩
          rw [cancel_key x hc.1, hk]
          intro hm
          obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
          apply hc.2
          have : p = (none, x) := Prod.ext (hf p hp).1 (Prod.mk.inj he).2
          exact this ▸ hp
        have hF : Fresh FIFO.policy L x := ⟨hc.1, by rw [fifo_key]; exact hc.2⟩
        rw [replay_fresh _ _ _ hC, fifo_fresh _ _ _ hF]
        refine ⟨?_, ?_, ?_⟩
        · change (policy.request (policy.replay L).1 x t).1 =
            FIFO.policy.request (FIFO.policy.replay L).1 x t
          rw [request_queue, hq]
        · change (policy.replay L).2 ++ [policy.replayKey x] =
            List.map _ ((FIFO.policy.replay L).2 ++ [FIFO.policy.replayKey x])
          rw [hk, cancel_key x hc.1, fifo_key, List.map_append]
          rfl
        · intro p hp
          rw [fifo_key] at hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hf p hp
          · rw [List.mem_singleton.mp hp]
            exact ⟨rfl, hc.1⟩
      · have hF : ¬ Fresh FIFO.policy L x := by
          rintro ⟨ha, hn⟩
          exact hc ⟨ha, by rw [fifo_key] at hn; exact hn⟩
        have hC : ¬ Fresh policy L x := by
          rintro ⟨ha, hn⟩
          refine hc ⟨ha, fun hm => hn ?_⟩
          rw [cancel_key x ha, hk]
          exact List.mem_map.mpr ⟨_, hm, rfl⟩
        rw [replay_stale _ _ _ hC, fifo_stale _ _ _ hF]
        exact ⟨hq, hk, hf⟩
    | handoff h f =>
      rw [replay_handoff, fifo_replay_snoc]
      refine ⟨?_, hk, hf⟩
      change pop (policy.replay L).1.1 h = pop (FIFO.policy.replay L).1 h
      rw [hq]

theorem fresh_iff (pre : CommittedLog) (x : Tx) :
    Fresh policy pre x ↔ Fresh FIFO.policy pre x := by
  obtain ⟨-, hk, hf⟩ := simulation pre
  constructor
  · rintro ⟨ha, hn⟩
    refine ⟨ha, fun hm => hn ?_⟩
    rw [cancel_key x ha, hk]
    rw [fifo_key] at hm
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  · rintro ⟨ha, hn⟩
    refine ⟨ha, fun hm => hn ?_⟩
    rw [fifo_key]
    rw [cancel_key x ha, hk] at hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    have : p = (none, x) := Prod.ext (hf p hp).1 (Prod.mk.inj he).2
    exact this ▸ hp

/-! ### Flags -/

theorem flag_mono (s : policy.State × List (Option (Fin 2) × Nat)) (L : CommittedLog)
    (hs : s.1.2.1 = true) : (L.foldl policy.step s).1.2.1 = true := by
  induction L generalizing s with
  | nil => exact hs
  | cons e L ih =>
    apply ih
    cases e with
    | request x t =>
      simp only [Policy.step]
      split
      · exact hs
      · exact hs
    | handoff h f => simp [Policy.step, policy, handoffState, hs]

theorem request_doomed (s : policy.State) (x t : Nat) :
    (policy.request s x t).2.2 = (s.2.2 || (decide (x = 2) && decide (1 ∈ s.1.queue))) := rfl

/-- A doomed entrant was queued, so its key is used. -/
theorem doomed_seen (L : CommittedLog) (hd : (policy.replay L).1.2.2 = true) :
    policy.replayKey 1 ∈ (policy.replay L).2 := by
  induction L using List.reverseRecOn with
  | nil => simp [Policy.replay, policy] at hd
  | append_singleton L e ih =>
    cases e with
    | request x t =>
      by_cases hfr : Fresh policy L x
      · rw [replay_fresh _ _ _ hfr] at hd ⊢
        rw [request_doomed] at hd
        apply List.mem_append_left
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with hd | ⟨-, hq⟩
        · exact ih hd
        · obtain ⟨hq', hk, -⟩ := simulation L
          have hs := (FIFO.queue_seen L).2 1 (by rw [← hq']; exact hq)
          rw [cancel_key 1 (Or.inl rfl), hk]
          rw [fifo_key] at hs
          exact List.mem_map.mpr ⟨_, hs, rfl⟩
      · rw [replay_stale _ _ _ hfr] at hd ⊢
        exact ih hd
    | handoff h f =>
      rw [replay_handoff] at hd ⊢
      exact ih hd

/-- A doom arising after a point comes from a fresh request of `2` after it. -/
theorem doomed_source (P M : CommittedLog) (hd : (policy.replay (P ++ M)).1.2.2 = true) :
    (policy.replay P).1.2.2 = true ∨
      ∃ before t after, M = before ++ .request 2 t :: after ∧ Fresh policy (P ++ before) 2 := by
  induction M using List.reverseRecOn with
  | nil => exact Or.inl (by simpa using hd)
  | append_singleton M e ih =>
    rw [← List.append_assoc] at hd
    have lift : ∀ e', ((policy.replay P).1.2.2 = true ∨ ∃ before t after,
        M = before ++ .request 2 t :: after ∧ Fresh policy (P ++ before) 2) →
        ((policy.replay P).1.2.2 = true ∨ ∃ before t after,
          M ++ [e'] = before ++ .request 2 t :: after ∧ Fresh policy (P ++ before) 2) := by
      rintro e' (h | ⟨before, t', after, he, hf⟩)
      · exact Or.inl h
      · exact Or.inr ⟨before, t', after ++ [e'], by simp [he], hf⟩
    cases e with
    | request x t =>
      by_cases hfr : Fresh policy (P ++ M) x
      · rw [replay_fresh _ _ _ hfr, request_doomed] at hd
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with hd | ⟨rfl, -⟩
        · exact lift _ (ih hd)
        · exact Or.inr ⟨M, t, [], rfl, hfr⟩
      · rw [replay_stale _ _ _ hfr] at hd
        exact lift _ (ih hd)
    | handoff h f =>
      rw [replay_handoff] at hd
      exact lift _ (ih hd)

/-! ### The service -/

def reflects (x : Tx) (w : Weight (Fin 2)) : Prop := x = 1 → w 1 = 2

/-- A fresh conflicting request occurs in `L`, and `x` has not popped within `L`. -/
def superseded (context : CommittedLog) (x : Tx) (L : CommittedLog) : Prop :=
  (∃ before y t after, L = before ++ .request y t :: after ∧
    Fresh policy (context ++ before) y ∧ policy.conflicts x y ∧
    (∃ v, policy.owner x = some v) ∧ policy.owner y = policy.owner x ∧
    policy.nonce y ≠ policy.nonce x) ∧
  ¬ ∃ before h f after, L = before ++ .handoff h f :: after ∧
    x ∈ FIFO.popped (policy.replay (context ++ before)).1.1 h

theorem reflects_snapshot (L : CommittedLog) :
    reflects 1 (policy.snapshot L).2 ↔ (policy.replay L).1.2.1 = true := by
  simp [reflects, Policy.snapshot, policy]

def serves : policy.Serves where
  due _ _ t := t
  baseDelay := 0
  reflects := reflects
  conflictsFixed := rfl
  finalizedGate _ _ := 0
  assigned pre x h _ := x ∈ FIFO.popped (policy.replay pre).1.1 h
  installation := FIFO.installation
  superseded := superseded
  superseded_sound := fun _ _ _ h => h.1
  fair := by intros; omega
  gate_le_due := by intros; exact Nat.zero_le _
  entrantEffect := by
    intro pre x t pending hc fc mid h f entrant fresh _ _ assigned first notSup _ _ _ hx
    subst hx
    refine (reflects_snapshot (pre ++ [.request 1 t] ++ pending ++ [.handoff hc fc])).mpr ?_ rfl
    rw [replay_handoff]
    have hb : 1 ∈ batch (policy.replay (pre ++ [.request 1 t] ++ pending)).1.1 hc := by
      simpa [batch, FIFO.popped] using assigned
    have hd : (policy.replay (pre ++ [.request 1 t] ++ pending)).1.2.2 = false := by
      by_contra hd
      simp only [Bool.not_eq_false] at hd
      rcases doomed_source (pre ++ [.request 1 t]) pending hd with h0 |
          ⟨before, t', after, he, hf⟩
      · -- the entrant was not doomed before its own request
        rw [replay_fresh _ _ _ fresh, request_doomed] at h0
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h0
        rcases h0 with h0 | ⟨h12, -⟩
        · exact fresh.2 (doomed_seen pre h0)
        · exact absurd h12 (by decide)
      · apply notSup
        refine ⟨⟨before, 2, t', after, he, hf, Or.inl ⟨rfl, rfl⟩, ⟨0, by simp [policy]⟩,
          by simp [policy], by simp [policy]⟩, ?_⟩
        rintro ⟨b, h', f', a, hb', hpop⟩
        exact first b h' f' a hb' hpop
    simp only [handoffState, decide_eq_true hb, hd, Bool.false_and, Bool.not_false,
      Bool.and_true, Bool.or_true]
  effect := by
    intro pre x t mid h f dep _ _ _ _ _ _ hx
    have dep' : x = 2 := dep
    exact absurd (hx.symm.trans dep') (by decide)
  persists := by
    intro L x suffix hx _ h1
    subst h1
    have hL := (reflects_snapshot L).mp hx
    refine (reflects_snapshot (L ++ suffix)).mpr ?_ rfl
    simpa [Policy.replay, List.foldl_append] using flag_mono (policy.replay L) suffix hL
  nonconstant := by
    refine ⟨[], 1, 0, [], 0, 0, ?_, le_rfl, ?_⟩
    · simp [Fresh, Policy.replay, policy]
    · intro he
      have hv := congrFun he 1
      simp [Policy.snapshot, Policy.replay, Policy.step, Policy.replayKey, policy,
        handoffState, batch, pop, State.queue, itemEligible] at hv

theorem admissible : policy.Admissible := by
  refine ⟨?_, ?_⟩
  · intro L _
    have h0 : 1 ≤ (policy.snapshot L).2 0 := by
      simp [Policy.snapshot, policy]
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 2)))
      (f := (policy.snapshot L).2) (fun v _ => Nat.zero_le _) (Finset.mem_univ 0)
    change 0 < ∑ v ∈ (Finset.univ : Finset (Fin 2)), (policy.snapshot L).2 v
    omega
  · intros; rfl

theorem integrity : policy.Integrity where
  authorization := by
    intro x hx
    exact ⟨fun _ => hx, fun h => Or.inl h⟩
  classification := by
    intro x
    by_cases h1 : x = 1
    · subst h1; right; left; simp [policy]
    · by_cases h2 : x = 2
      · subst h2; left; simp [policy]
      · right; right; simp [policy, h1, h2]
  inertUnauthorized := fun _ h => h
  requestKind := by
    intro x _
    exact ⟨id, fun h hd => by
      have h1 : x = 1 := h
      have h2 : x = 2 := hd
      exact absurd (h1.symm.trans h2) (by decide)⟩
  nonceScope := by
    intro x y _ _ _
    rfl
  invalidNoop := by
    intro s x t hx
    simp [Policy.step, hx]

/-! ### The binding -/

/-- The concrete queue facts at the shared FIFO queue. -/
theorem queue_eq (pre : CommittedLog) : (policy.replay pre).1.1 = (FIFO.policy.replay pre).1 :=
  (simulation pre).1

def binding {Idx : Type} (D : Service Idx) : ServiceBinding policy serves D where
  installedPairExact := FIFO.installed_pair_exact
  operationEffect := reflects
  operationConflict := policy.conflicts
  queue s := s.1.queue
  eligible s h _ x := itemEligible s.1 h x
  popped s h _ := FIFO.popped s.1 h
  installedCapture := FIFO.installation
  installationExact := by intros; rfl
  installationSource := (FIFO.binding D).installationSource
  selectedAfterInstall := (FIFO.binding D).selectedAfterInstall
  installNext := (FIFO.binding D).installNext
  retire := (FIFO.binding D).retire
  noGenesisAfterThree := (FIFO.binding D).noGenesisAfterThree
  rotationCaptured := by intros; rfl
  activationCaptured := by intros; rfl
  rotationQueue := by intros; rfl
  activationQueue := by intros; rfl
  assignment := by intros; rfl
  queueInit := rfl
  queueAfterRequest := by intros; simp [policy, State.queue]
  reflection := by intros; rfl
  conflict := by intros; rfl
  queuedFresh := by
    intro pre
    rw [queue_eq]
    refine ⟨(FIFO.queue_seen pre).1, ?_⟩
    intro x hx
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hx
    obtain ⟨ha, before, after, hl, hf⟩ := FIFO.queue_occurrence pre p.1 p.2 hp
    rw [he] at ha hf hl
    exact ⟨ha, before, p.2, after, hl, (fresh_iff before x).mpr hf⟩
  assignedGate := by
    intro pre x t mid h f fresh assigned
    refine ⟨FIFO.assigned_gate pre mid x t h ((fresh_iff pre x).mp fresh) ?_, Nat.zero_le _⟩
    simpa [serves, queue_eq] using assigned
  workConserving := by
    intro pre h f
    rw [queue_eq]
    exact FIFO.work_conserving pre h
  gateReady := by
    intro pre x t mid h f fresh due _ mem
    rw [queue_eq] at mem ⊢
    exact FIFO.gate_ready pre mid x t h ((fresh_iff pre x).mp fresh) due mem
  queueAfterPop := by
    intro pre h f
    change (pop (policy.replay pre).1.1 h).queue = _
    rw [queue_eq]
    exact FIFO.pop_queue _ _ (FIFO.queue_seen _).1
  newlyReflectedOnlyPopped := by
    intro pre h f x dep hn _
    have dep' : x = 2 := dep
    exact absurd (fun h1 : x = 1 => absurd (h1.symm.trans dep') (by decide)) hn
  batchUnopposed pre h f x := ∀ before tx rest y ty after,
      pre = before ++ .request x tx :: rest ++ .request y ty :: after →
      y ∈ FIFO.popped (policy.replay pre).1.1 h →
      Fresh policy (before ++ [.request x tx] ++ rest) y →
      policy.owner y = policy.owner x → ¬ serves.conflicts x y
  batchUnopposedExact := by intros; rfl
  popEffect := by
    intro pre h f x dep _ _ h1
    have dep' : x = 2 := dep
    exact absurd (h1.symm.trans dep') (by decide)
  departureWeight := by
    intro pre h f x v _ hv _ _
    have hv0 : v = 0 := by
      simp only [policy] at hv
      split_ifs at hv
      exact (Option.some.inj hv).symm
    subst hv0
    simp [policy]
  popOrder := by
    intro pre h f
    rw [queue_eq]
    exact FIFO.pop_order _ _ (FIFO.queue_seen _).1

/-! ### Adoption fails for the previous-role log -/

/-- The exact capture of entrant `1` with a conflicting request of `2` in its batch. -/
def C : CommittedLog := [.request 1 0, .request 2 0, .handoff 0 0]

theorem fresh_entrant : Fresh policy [] 1 := by
  simp [Fresh, Policy.replay, policy]

theorem exact_capture : ExactCapture policy serves [] 1 0 C := by
  refine ⟨[.request 2 0], 0, 0, rfl, le_rfl, le_rfl, ?_, ?_⟩
  · change 1 ∈ FIFO.popped (policy.replay [.request 1 0, .request 2 0]).1.1 0
    simp [FIFO.popped, Policy.replay, Policy.step, Policy.replayKey, policy,
      State.queue, itemEligible]
  · intro before h' f' after he
    cases before with
    | nil => simp at he
    | cons e before =>
      cases before with
      | nil => simp at he
      | cons _ _ => simp at he

/-- After two more markers, `C` is the previous installed role. -/
theorem previous_role :
    (policy.installedPair (C ++ [.handoff 1 0, .handoff 2 0])).previous = C := by
  simp [policy, FIFO.policy, captures, C, List.range_succ]

/-- The pending interval is superseded, but the whole suffix after the request is not. -/
theorem split_fails :
    serves.superseded [.request 1 0] 1 [.request 2 0] ∧
      ¬ serves.superseded [.request 1 0] 1 [.request 2 0, .handoff 0 0] := by
  refine ⟨⟨⟨[], 2, 0, [], rfl, ?_, Or.inl ⟨rfl, rfl⟩, ⟨0, by simp [policy]⟩,
    by simp [policy], by simp [policy]⟩, ?_⟩, ?_⟩
  · simp [Fresh, Policy.replay, Policy.step, Policy.replayKey, policy]
  · rintro ⟨before, h, f, after, he, -⟩
    cases before with
    | nil => simp at he
    | cons _ before => cases before <;> simp at he
  · rintro ⟨-, hn⟩
    apply hn
    refine ⟨[.request 2 0], 0, 0, [], rfl, ?_⟩
    simp [FIFO.popped, Policy.replay, Policy.step, Policy.replayKey, policy,
      State.queue, itemEligible]

theorem not_reflected : ¬ serves.reflects 1 (policy.snapshot C).2 := by
  intro h
  have := (reflects_snapshot C).mp h
  simp [C, Policy.replay, Policy.step, Policy.replayKey, policy, handoffState, batch, pop,
    State.queue, itemEligible] at this

/-- **The Adoption clause fails at the previous-role log `C`**, for every governing chain:
the whole suffix after the request is not superseded, and `C` is not processed since the
entrant is not reflected at `C`, although `C` is its exact capture. -/
theorem adoption_clause_fails (G : CommittedLog) :
    ¬ (serves.superseded ([] ++ [.request 1 0]) 1 (C.drop (([] : CommittedLog).length + 1)) ∨
      Processed policy serves [] 1 0 C G) := by
  rintro (hs | hp)
  · exact split_fails.2 hs
  · rw [Processed] at hp
    split at hp
    · next hd =>
      have h12 : (1 : Tx) = 2 := hd
      exact absurd h12 (by decide)
    · obtain ⟨_, _, _, _, _, hr⟩ := hp
      exact not_reflected (hr split_fails.2)

/-- **The Serves laws do not imply the Adoption clause.** The cancelling policy is admissible,
has integrity and a service binding at every public service, entrant `1` is fresh with exact
capture `C`, `C` is the previous installed role after two more markers, and the Adoption
clause fails at `C` for every governing chain. -/
theorem adoption_clause_not_implied {Idx : Type} (D : Service Idx) :
    Nonempty (ServiceBinding policy serves D) ∧ policy.Admissible ∧ policy.Integrity ∧
      Fresh policy [] 1 ∧ ExactCapture policy serves [] 1 0 C ∧
      (policy.installedPair (C ++ [.handoff 1 0, .handoff 2 0])).previous = C ∧
      ∀ G, ¬ (serves.superseded ([] ++ [.request 1 0]) 1
          (C.drop (([] : CommittedLog).length + 1)) ∨
        Processed policy serves [] 1 0 C G) :=
  ⟨⟨binding D⟩, admissible, integrity, fresh_entrant, exact_capture, previous_role,
    adoption_clause_fails⟩

end
end Consensus.Valset.Cancel
end
