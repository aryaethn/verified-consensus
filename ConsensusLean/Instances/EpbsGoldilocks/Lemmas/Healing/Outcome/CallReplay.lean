module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects

/-! # Exact replay of logged AC calls -/

public section

namespace Consensus.EpbsGoldilocks

open Family CallLog Model

/-- A logged AC entry is the step of its own call, on the state and frame it records. -/
private def Replays {sp : Goldilocks.AC.ACParams} (t : Time) (e : LogEntry sp) : Prop :=
  ∀ ℓ, e.cut = .ac ℓ → ∃ self,
    ((epbsAC sp).step self e.acPre ℓ.frame t ℓ.call) = (e.acPost, ℓ.emits)

section Local

variable {ep : EpbsParams} {p : Model.Public}

private theorem entries_replay (L : Local ep p) (o : Origin p.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (t : Time)
    (c : (epbsAC (params L)).Call) (pre : List (Goldilocks.Cut (epbsAC (params L))))
    (hpre : ∀ x ∈ pre, ∃ f, x = .fg f) :
    ∀ e ∈ entries L o ((Goldilocks.Node.acCall L.key nd t c).1,
      pre ++ [(Goldilocks.Node.acCall L.key nd t c).2]), Replays t e := by
  intro e he ℓ hℓ
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨f, rfl⟩ := hpre x hx
    cases hℓ
  · obtain rfl := List.mem_singleton.mp hx
    injection hℓ with hℓ
    subst ℓ
    refine ⟨L.key, ?_⟩
    dsimp only [Goldilocks.Node.acCall]
    rw [← hnd]
    rfl

private theorem ingestLog_replay (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (origin : Origin p.n) :
    ∀ e ∈ (ingestLog L o ds origin).2, Replays L.time e := by
  classical
  unfold ingestLog
  dsimp only
  split
  · intro e he; cases he
  split
  · intro e he; cases he
  split
  · intro e he; cases he
  split
  · intro e he; cases he
  split
  · split
    · rename_i m _ _
      exact entries_replay _ origin _ rfl _ (.message m) [] (fun _ h => by cases h)
    · intro e he; cases he
  · split
    · intro e he ℓ hℓ
      obtain ⟨_, hx, rfl⟩ := List.mem_map.mp he
      obtain rfl := List.mem_singleton.mp hx
      cases hℓ
    · intro e he; cases he
  · intro e he; cases he
  · split
    · split
      · have key : ∀ (L' : Local ep p) (B : Beacon p.n), L'.time = L.time →
            ∀ e : LogEntry (params L),
              e ∈ entries L' origin (Goldilocks.Node.onBlock L'.key L'.node L'.time B) →
              Replays L.time e := by
          intro L' B ht
          rw [← ht]
          unfold Goldilocks.Node.onBlock
          split
          · intro e he; cases he
          split
          · intro e he ℓ hℓ
            obtain ⟨_, hx, rfl⟩ := List.mem_map.mp he
            obtain rfl := List.mem_singleton.mp hx
            cases hℓ
          · rename_i fg' _
            exact entries_replay L' origin {L'.node with fg := fg'} rfl _ (.block B) [_]
              (fun x hx => ⟨_, List.mem_singleton.mp hx⟩)
        intro e he
        simp only [apply_ite Prod.snd, ite_self] at he
        refine key _ _ ?_ e he
        rfl
      · intro e he; cases he
    · intro e he; cases he

private theorem release_time (L : Local ep p) : (release L).time = L.time := by
  unfold Family.release
  dsimp only
  split <;> rfl

private theorem retryLog_replay (k : Nat) (L : Local ep p) :
    (retryLog k L).1.time = L.time ∧ ∀ e ∈ (retryLog k L).2, Replays L.time e := by
  classical
  induction k generalizing L with
  | zero => exact ⟨rfl, fun _ h => by cases h⟩
  | succ k ih =>
    rw [retryLog]
    split
    · exact ⟨rfl, fun _ h => by cases h⟩
    · rename_i x hx
      let S := {L with pending := L.pending.erase x}
      let U := release (ingestLog S x.1 x.2 (.retry x.1)).1
      have ht : U.time = L.time := by
        dsimp only [U]
        rw [release_time, ingestLog_state]
        exact congrArg Prod.snd (ingest_key_time _ _ _)
      obtain ⟨hu, hr⟩ := ih U
      refine ⟨hu.trans ht, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact ingestLog_replay S x.1 x.2 _ e he
      · exact ht ▸ hr e he

private theorem foldLog_replay {α β γ : Type} (f : β → α → β × List γ) (P : β → Prop)
    (Q : γ → Prop) (start : β) (h0 : P start) (xs : List α)
    (hf : ∀ b a, a ∈ xs → P b → P (f b a).1 ∧ ∀ g ∈ (f b a).2, Q g) :
    P (foldLog f start xs).1 ∧ ∀ g ∈ (foldLog f start xs).2, Q g := by
  unfold foldLog
  suffices ∀ (r : β × List γ), P r.1 → (∀ g ∈ r.2, Q g) →
      P (xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) r).1 ∧
      ∀ g ∈ (xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) r).2, Q g
    from this (start, []) h0 (fun _ h => by cases h)
  induction xs with
  | nil => exact fun r h1 h2 => ⟨h1, h2⟩
  | cons a xs ih =>
    intro r h1 h2
    rw [List.foldl_cons]
    obtain ⟨h3, h4⟩ := hf r.1 a List.mem_cons_self h1
    exact ih (fun b a ha => hf b a (List.mem_cons_of_mem _ ha)) _ h3
      fun g hg => (List.mem_append.mp hg).elim (h2 g) (h4 g)

private theorem processLog_replay (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (origin : Origin p.n) :
    (processLog L o ds origin).1.time = L.time ∧
      ∀ e ∈ (processLog L o ds origin).2, Replays L.time e := by
  unfold processLog
  refine foldLog_replay _ (fun u : Local ep p => u.time = L.time) (Replays L.time)
    (noteProposals L o.parts ds) rfl _ ?_
  intro u x _ hu
  let a := ingestLog u x ds origin
  let R := release a.1
  have ht : R.time = L.time := by
    dsimp only [R, a]
    rw [release_time, ingestLog_state]
    exact (congrArg Prod.snd (ingest_key_time _ _ _)).trans hu
  obtain ⟨hb, hr⟩ := retryLog_replay R.pending.length R
  refine ⟨hb.trans ht, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact hu ▸ ingestLog_replay u x ds origin e he
  · exact ht ▸ hr e he

private theorem recordOwnLog_replay (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (d : Option Duty) :
    ∀ e ∈ (recordOwnLog L o ds d).2, Replays L.time e := by
  classical
  let a := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := release a.1
  let b := retryLog (if L.atTick then 0 else R.pending.length) R
  have ht : R.time = L.time := by
    dsimp only [R, a]
    rw [release_time, ingestLog_state]
    exact congrArg Prod.snd (ingest_key_time _ _ _)
  obtain ⟨hbt, hb⟩ := retryLog_replay (if L.atTick then 0 else R.pending.length) R
  have hbase : ∀ e ∈ a.2 ++ b.2, Replays L.time e := by
    intro e he
    exact (List.mem_append.mp he).elim (ingestLog_replay _ o ds _ e) (fun h => ht ▸ hb e h)
  have htime : b.1.time = L.time := hbt.trans ht
  intro e he
  unfold recordOwnLog at he
  dsimp only at he
  generalize Model.Obj.msg o = msg at he
  rcases msg with i | b'
  · exact hbase e he
  rcases b' with m | a' | _
  · cases m <;> try exact hbase e he
    rename_i P
    have mem_ite : ∀ {c : Prop} [Decidable c] {X Y : List (LogEntry (params L))},
        e ∈ (if c then X else Y) → e ∈ X ∨ e ∈ Y := by
      intro c _ X Y h
      by_cases hc : c
      · simp only [hc, ↓reduceIte] at h; exact Or.inl h
      · simp only [hc, ↓reduceIte] at h; exact Or.inr h
    rw [apply_ite Prod.snd] at he
    rcases mem_ite he with he | he
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact hbase e he
        · exact htime ▸ entries_replay b.1 (.own d o false) b.1.node rfl b.1.time
            (.message (.observation ⟨P.slot, P.root, P.payload⟩)) [] (fun _ h => by cases h) e he
      · let U := publish b.1 none (Goldilocks.Node.onMessage b.1.key b.1.node b.1.time
          (.observation ⟨P.slot, P.root, P.payload⟩))
        have h := (retryLog_replay _ U).2 e he
        exact htime ▸ h
    · exact hbase e he
  all_goals exact hbase e he

private theorem actLog_replay (L : Local ep p) (d : Duty) {t : Time}
    (hd : ∀ u, d = .tick u ∨ d = .receive u → u = t)
    (ht : (∀ u, d ≠ .receive u) → L.time = t) :
    ∀ e ∈ (actLog L d).2, Replays t e := by
  classical
  intro e he
  cases d with
  | retry => exact ht nofun ▸ (retryLog_replay _ L).2 e he
  | receive u =>
    obtain rfl := hd u (Or.inr rfl)
    exact (foldLog_replay _ (fun w : Local ep p => w.time = u) (Replays u)
      {L with time := u, inbox := []} rfl _ (fun w x _ hw =>
        hw ▸ processLog_replay w x.1 x.2 _)).2 e he
  | tick u =>
    obtain rfl := hd u (Or.inl rfl)
    exact entries_replay L (.duty (.tick u)) L.node rfl u .tick [] (fun _ h => by cases h) e he
  | propose s =>
    simp only [actLog] at he
    split at he <;>
      (obtain ⟨_, hx, rfl⟩ := List.mem_map.mp he; obtain rfl := List.mem_singleton.mp hx;
       intro ℓ hℓ; injection hℓ with hℓ; subst ℓ; exact ⟨L.key, ht nofun ▸ rfl⟩)
  | attest =>
    have hlog : ∀ e ∈ entries L (.duty .attest) ((Goldilocks.Node.acToFG L.node L.time).1,
        [(Goldilocks.Node.acToFG L.node L.time).2.1]), Replays t e := by
      intro e he ℓ hℓ
      obtain ⟨_, hx, rfl⟩ := List.mem_map.mp he
      obtain rfl := List.mem_singleton.mp hx
      injection hℓ with hℓ
      subst ℓ
      exact ⟨L.key, ht nofun ▸ rfl⟩
    simp only [actLog] at he
    split at he
    · cases he
    · split at he
      · exact hlog e he
      · split at he <;>
          (rcases List.mem_append.mp he with he | he
           · exact hlog e he
           · obtain rfl := List.mem_singleton.mp he; intro ℓ hℓ; cases hℓ)
  | offer s => cases he
  | release => cases he

end Local

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

set_option linter.unusedSectionVars false in
private theorem releaseAllLog_replay (y : V) (d : Option Duty)
    (cs : List (Wire.Object (Fintype.card V))) (nd : EngineNode ep r.1)
    {t : Time} (ht : nd.st.time = t) :
    ∀ e ∈ (releaseAllLog r.2 y d nd cs).2, Replays t e := by
  induction cs generalizing nd with
  | nil => intro e he; cases he
  | cons c cs ih =>
    intro e he
    simp only [releaseAllLog] at he
    split at he
    · rcases List.mem_append.mp he with he | he
      · exact ht ▸ recordOwnLog_replay nd.st c _ d e he
      · have ht' : (recordOwnLog nd.st c (digests r.2.hash c) d).1.time = nd.st.time :=
          (congrArg Local.time (recordOwnLog_state nd.st c (digests r.2.hash c) d)).trans
            (congrArg Prod.snd (recordOwn_key_time nd.st c (digests r.2.hash c)))
        exact ih ⟨_, nd.seen ++ ([c] : List (protoOf (epbsFamily ep) r.1).Object)⟩
          (ht'.trans ht) e he
    · exact ih nd ht e he

private theorem dutyStepLog_replay (y : V) (nd : EngineNode ep r.1) (d : Duty) {t : Time}
    (hd : ∀ u, d = .tick u ∨ d = .receive u → u = t)
    (ht : nd.st.time = t ∨ (r.2.ownKey y ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d) ∧
      ∃ u, d = .receive u)) :
    (dutyStepLog r.2 y nd d).1.1.st.time = t ∧
      ∀ e ∈ (dutyStepLog r.2 y nd d).2, Replays t e := by
  have hact : (∀ u, d ≠ .receive u) → nd.st.time = t := by
    intro hne
    rcases ht with ht | ⟨-, u, rfl⟩
    · exact ht
    · exact absurd rfl (hne u)
  have ha : (Family.act nd.st d).1.time = t := by
    have h := congrArg Prod.snd (act_key_time nd.st d)
    simp only at h
    rw [h]
    cases d with
    | receive u => exact hd u (Or.inr rfl)
    | _ => exact hact nofun
  have htime : (actLog nd.st d).1.1.time = t :=
    (congrArg (fun x => x.1.time) (actLog_state nd.st d)).trans ha
  by_cases hk : r.2.ownKey y ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d)
  · simp only [dutyStepLog, hk, ↓reduceIte]
    refine ⟨?_, fun e he => ?_⟩
    · change (releaseAllLog r.2 y (some d) ⟨(actLog nd.st d).1.1, nd.seen⟩ _).1.1.st.time = t
      rw [releaseAllLog_state]
      exact releaseAll_invariant (P := protoOf (epbsFamily ep) r.1) (fun U => U.time = t) _ _ _ _
        (fun s o ds _ hs => (congrArg Prod.snd (recordOwn_key_time s o ds)).trans hs) htime
    · rcases List.mem_append.mp he with he | he
      · exact actLog_replay nd.st d hd hact e he
      · exact releaseAllLog_replay r y (some d) _ ⟨(actLog nd.st d).1.1, nd.seen⟩ htime e he
  · simp only [dutyStepLog, hk, ↓reduceIte]
    refine ⟨?_, fun e he => by cases he⟩
    rcases ht with ht | ⟨hs, -⟩
    · exact ht
    · exact absurd hs hk

private theorem runDutiesLog_replay (y : V) (nd : EngineNode ep r.1) (ds : List Duty) {t : Time}
    (hd : ∀ d ∈ ds, ∀ u, d = .tick u ∨ d = .receive u → u = t) (ht : nd.st.time = t) :
    (runDutiesLog r.2 y nd ds).1.1.st.time = t ∧
      ∀ e ∈ (runDutiesLog r.2 y nd ds).2, Replays t e := by
  unfold runDutiesLog
  exact foldLog_replay _ (fun b : EngineNode ep r.1 × List _ => b.1.st.time = t)
    (Replays t) (nd, []) ht ds
    (fun b d hdm hb => dutyStepLog_replay r y b.1 d (hd d hdm) (Or.inl hb))

private theorem tickLog_replay (nd : EngineNode ep r.1) (y : V) (t : Time) :
    ∀ e ∈ (tickLog r.2 nd y t).2, Replays t e := by
  have hd : ∀ d ∈ (protoOf (epbsFamily ep) r.1).duties t,
      ∀ u, d = .tick u ∨ d = .receive u → u = t := by
    intro d hd u hu
    have hd' : d ∈ (List.append ([.tick t] ++
      (if t > 0 ∧ t % (4*r.1.ΔAC) = 0 then [.propose (t / (4*r.1.ΔAC)).toNat] else []) ++
      (if t % (4*r.1.ΔAC) = 2*r.1.ΔAC then [.offer ((t / (4*r.1.ΔAC)).toNat+1)] else []))
      [.receive t, .release, .attest, .retry] : List Duty) := hd
    rcases hu with rfl | rfl <;> split_ifs at hd' <;>
      simp only [List.append_eq, List.cons_append, List.nil_append] at hd' <;>
      change @Membership.mem Duty (List Duty) List.instMembership _ _ at hd' <;>
      simpa only [List.mem_cons, List.not_mem_nil, or_false, Duty.receive.injEq, Duty.tick.injEq,
        reduceCtorEq, false_or] using hd'
  intro e he
  unfold tickLog at he
  dsimp only at he
  split at he
  · have hr := runDutiesLog_replay r y ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t
      (mempool r.2.inbox y t), nd.seen⟩ ((protoOf (epbsFamily ep) r.1).duties t) hd rfl
    rcases List.mem_append.mp he with he | he
    · exact hr.2 e he
    · exact releaseAllLog_replay r y none _ _ hr.1 e he
  · cases he

private theorem deliverLog_replay (hv : (epbsSystem ep V).Valid r) (nd : EngineNode ep r.1) (y : V)
    (o : (protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    ∀ e ∈ (deliverLog r.2 nd y o t).2, Replays t e := by
  have hv' : r.2.ExecutionValid := hv
  intro e he
  let start : EngineNode ep r.1 := ⟨(protoOf (epbsFamily ep) r.1).process nd.st o
    (digests r.2.hash o), nd.seen ++ ([o] : List (protoOf (epbsFamily ep) r.1).Object)⟩
  have hsel : r.2.ownKey y ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.receive t)) := by
    change r.2.ownKey y ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv'.selValid .localDuty]
    exact Finset.mem_univ _
  have h1 := dutyStepLog_replay r y start (.receive t)
    (fun u hu => by rcases hu with hu | hu <;> cases hu; rfl) (Or.inr ⟨hsel, t, rfl⟩)
  have h2 := dutyStepLog_replay r y (dutyStepLog r.2 y start (.receive t)).1.1 .release
    (fun u hu => by rcases hu with hu | hu <;> cases hu) (Or.inl h1.1)
  unfold deliverLog at he
  simp only [runDutiesLog, foldLog] at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · cases he
      · exact h1.2 e he
    · exact h2.2 e he
  · exact releaseAllLog_replay r y none _ _ h2.1 e he

/-- Replay the actual AC step of a logged entry at its enclosing event's time. -/
theorem eventLog_ac_step (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : e ∈ eventLog r y j)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ) :
    ∃ self, (epbsAC (params (Reads.atCut r y j))).step self e.acPre ℓ.frame (evtTime r j) ℓ.call =
      (e.acPost, ℓ.emits) := by
  suffices h : ∀ e ∈ eventLog r y j, Replays (evtTime r j) e from h e he ℓ hℓ
  unfold eventLog evtTime
  cases hev : r.2.events[j]? with
  | none => intro e he; cases he
  | some ev =>
    have ht : r.2.cutTime (j + 1) = ev.time := by simp only [Model.Run.cutTime, hev]
    rw [ht]
    cases ev with
    | tick v t =>
      dsimp only
      split
      · exact tickLog_replay r _ y t
      · intro e he; cases he
    | deliver v o t =>
      dsimp only
      split
      · exact deliverLog_replay r hv _ y o t
      · intro e he; cases he
    | restart v t =>
      dsimp only
      split
      · let nd := r.2.stateBefore j y
        exact entries_replay nd.st .restart nd.st.node rfl t .restart [] (fun _ h => by cases h)
      · intro e he; cases he

end Engine

/-- The successful optimistic selection in the pre-cast replay names the actual
tally at the head of the new state, with the input view rather than the view
after inserting the emitted HEAD. -/
theorem optimistic_select_tally {sp : Goldilocks.AC.ACParams} {S : State sp.n}
    {Φ : Frame sp.n} {t : Time} {x : Node}
    (hselect : Confirmation.optimisticSelect sp Φ t (AC.joined sp S t)
      (AC.veto sp S Φ t) (S.headView Φ (sp.slot t) ⊤) = some x) :
    let q : Tally sp.n := ⟨.optimistic, Φ, t, sp.slot t, S.headView Φ (sp.slot t) ⊤,
      none, none, none⟩
    (AC.optimistic sp S Φ t).tallies = q :: S.tallies := by
  classical
  intro q
  have hc : AC.joined sp S t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ := by
    unfold Confirmation.optimisticSelect at hselect
    dsimp only at hselect
    split at hselect
    · assumption
    · cases hselect
  unfold AC.optimistic AC.record
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  split <;> (try split_ifs) <;> rfl

/-- Receipt and admission can introduce a current-slot optimistic lock before the
HEAD attempt. Every other lock in that input is inherited, possibly clipped. -/
private theorem optimistic_locks_before_head {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {ls : List Lock} (hls : A.locks = ls) {l : Lock}
    (hl : l ∈ (AC.optimistic sp A Φ t).locks) :
    (∃ k ∈ ls, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
      (l.slot = sp.slot t ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) = some l.target) := by
  rcases AC.optimistic_locks hl with h | h | h
  · exact Or.inl ⟨l, hls ▸ h, rfl, .refl⟩
  · obtain ⟨k, hk, _, _, hs, _, _, _, he⟩ := AC.mem_live h
    exact Or.inl ⟨k, hls ▸ hk, hs.symm, he⟩
  · exact Or.inr h

/-- The emitted HEAD itself carries the tally of its actual pre-cast walk. -/
private theorem head_tally_of_tryHead {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp} {v : HeadVote sp.n}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) (hv : em.msg = .head v) :
    ∃ q, em.readPoint.tallies = q :: A.tallies ∧ q.emittedHead = some v ∧ q.frame = Φ ∧
      q.time = t ∧ WalkInput sp q false A ∧ A.voted ≠ (sp.slot t : Int) := by
  classical
  unfold AC.tryHead at hem
  dsimp only at hem
  split at hem
  · cases hem
  rename_i hguard
  generalize hw : AC.walk sp A Φ t false = w at hem
  obtain ⟨U, H, d⟩ := w
  dsimp only at hem
  split at hem
  · cases hem
  split at hem
  · cases hem
  obtain rfl := List.mem_singleton.mp hem
  cases hv
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.frame = Φ ∧ q.time = t ∧
      q.emittedHead = none := by
    rw [← hT]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨q, hU, hframe, ht, hno⟩ := hshape
  refine ⟨{q with emittedHead := some _}, ?_, rfl, hframe, ht, ?_, ?_⟩
  · change U.tallies.modifyHead _ = _
    rw [hU]
    rfl
  · have hq : {q with emittedHead := none} = q := by cases q; simp_all
    unfold WalkInput
    dsimp only
    rw [hq, hframe, ht]
    exact hT.trans hU
  · exact fun h => hguard (Or.inr (Or.inl h))

/-- Replay a stepped AC call to locate the exact HEAD input and tally. For receipt
and admission this includes the optimistic update before the walk. -/
theorem head_tally_of_step {sp : Goldilocks.AC.ACParams} {pre : State sp.n}
    {Ψ : Frame sp.n} {t : Time} {self : Fin sp.n} {c : (epbsAC sp).Call}
    {em : AC.Em sp} {v : HeadVote sp.n}
    (hem : em ∈ ((epbsAC sp).step self pre Ψ t c).2) (hv : em.msg = .head v) :
    ∃ A q, (epbsAC sp).step self pre Ψ t c = AC.tryHead sp A (eraseFrame Ψ) t self ∧
      em.readPoint.tallies = q :: A.tallies ∧ q.emittedHead = some v ∧ q.frame = eraseFrame Ψ ∧
      q.time = t ∧ WalkInput sp q false A ∧ A.voted ≠ (sp.slot t : Int) ∧
      (∀ l ∈ A.locks,
        (∃ k ∈ pre.locks, k.slot = l.slot ∧ Extends (eraseFrame Ψ) l.target k.target) ∨
        (∃ S : State sp.n, A = AC.optimistic sp S (eraseFrame Ψ) t ∧
          S.tallies = pre.tallies ∧ l.slot = sp.slot t ∧
          Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp S t)
            (AC.veto sp S (eraseFrame Ψ) t) (S.headView (eraseFrame Ψ) (sp.slot t) ⊤) =
            some l.target)) := by
  let Φ := eraseFrame Ψ
  suffices h : ∃ A, (epbsAC sp).step self pre Ψ t c = AC.tryHead sp A Φ t self ∧
      (∀ l ∈ A.locks, (∃ k ∈ pre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
        (∃ S : State sp.n, A = AC.optimistic sp S Φ t ∧ S.tallies = pre.tallies ∧
          l.slot = sp.slot t ∧
          Confirmation.optimisticSelect sp Φ t (AC.joined sp S t) (AC.veto sp S Φ t)
            (S.headView Φ (sp.slot t) ⊤) = some l.target)) by
    obtain ⟨A, hA, hl⟩ := h
    rw [hA] at hem
    obtain ⟨q, hq⟩ := head_tally_of_tryHead hem hv
    obtain ⟨hts, he, hf, ht, hw, hguard⟩ := hq
    exact ⟨A, q, hA, hts, he, hf, ht, hw, hguard, hl⟩
  have opt (S : State sp.n) (hS : S.locks = pre.locks) (hT : S.tallies = pre.tallies)
      (hstep : (epbsAC sp).step self pre Ψ t c = AC.tryHead sp (AC.optimistic sp S Φ t) Φ t self) :
      ∃ A, (epbsAC sp).step self pre Ψ t c = AC.tryHead sp A Φ t self ∧
        (∀ l ∈ A.locks, (∃ k ∈ pre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
          (∃ W : State sp.n, A = AC.optimistic sp W Φ t ∧ W.tallies = pre.tallies ∧
            l.slot = sp.slot t ∧
            Confirmation.optimisticSelect sp Φ t (AC.joined sp W t) (AC.veto sp W Φ t)
              (W.headView Φ (sp.slot t) ⊤) = some l.target)) :=
    ⟨AC.optimistic sp S Φ t, hstep, fun _ hl =>
      (optimistic_locks_before_head hS hl).imp id (fun h => ⟨S, rfl, hT, h⟩)⟩
  cases c with
  | message m =>
    refine opt (AC.receive sp (eraseState pre) t m) (AC.receive_locks m).1 ?_ rfl
    cases m <;> dsimp only [AC.receive] <;> (try split) <;> rfl
  | block B =>
    classical
    let S := eraseState pre
    let B' := eraseBlock B
    let U := if ∃ C u, (C,u) ∈ S.blocks ∧ C.root = B'.root then S else
        {S with blocks := (B',t) :: S.blocks}
    have hU : U.locks = pre.locks := by unfold U; split <;> rfl
    have hT : U.tallies = pre.tallies := by unfold U; split <;> rfl
    exact opt U hU hT rfl
  | proposal | toFG | restart => cases hem
  | tick =>
    classical
    change em ∈ (AC.tick sp (eraseState pre) (eraseFrame Ψ) t self).2 at hem
    change ∃ A, AC.tick sp (eraseState pre) (eraseFrame Ψ) t self = AC.tryHead sp A Φ t self ∧ _
    unfold AC.tick at hem ⊢
    dsimp only at hem ⊢
    by_cases hj : ¬AC.joined sp (eraseState pre) t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)] at hem
      cases hem
    by_cases hd : t = sp.ts (sp.slot t) + sp.Δ
    · refine ⟨eraseState pre, ?_, fun l hl => Or.inl ⟨l, hl, rfl, .refl⟩⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_left_of_eq_true _ _ (eq_true hd)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj),
      ite_eq_right_of_eq_false _ _ (eq_false hd)] at hem
    split at hem
    · generalize (if sp.slot t = 0 then eraseState pre else
        AC.regular sp (eraseState pre) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hem
      split at hem
      · obtain rfl := List.mem_singleton.mp hem
        cases hv
      · cases hem
    · cases hem

/-- A logged HEAD supplies the tally and walk input of that exact emission. -/
theorem eventLog_head_tally {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : e ∈ eventLog r y j) (hcut : e.cut = .ac ℓ)
    {em : AC.Em (Family.params (Reads.atCut r y j))} {v : HeadVote (Fintype.card V)}
    (hem : em ∈ ℓ.emits) (hm : em.msg = .head v) :
    let sp := Family.params (Reads.atCut r y j)
    let Φ := eraseFrame ℓ.frame
    let t := evtTime r j
    ∃ self A q, em ∈ (AC.tryHead sp A Φ t self).2 ∧
      e.acPost = (AC.tryHead sp A Φ t self).1 ∧
      em.readPoint.tallies = q :: A.tallies ∧ q.emittedHead = some v ∧ q.frame = Φ ∧
      q.time = t ∧ WalkInput sp q false A ∧ A.voted ≠ (sp.slot t : Int) ∧
      (∀ l ∈ A.locks, (∃ k ∈ e.acPre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
        (∃ S : State sp.n, A = AC.optimistic sp S Φ t ∧ S.tallies = e.acPre.tallies ∧
          l.slot = sp.slot t ∧
          Confirmation.optimisticSelect sp Φ t (AC.joined sp S t) (AC.veto sp S Φ t)
            (S.headView Φ (sp.slot t) ⊤) = some l.target)) := by
  obtain ⟨self, hs⟩ := eventLog_ac_step r hv he hcut
  have h : em ∈ ((epbsAC (Family.params (Reads.atCut r y j))).step self e.acPre ℓ.frame
      (evtTime r j) ℓ.call).2 := by rw [hs]; exact hem
  obtain ⟨A, q, hstep, ht⟩ := head_tally_of_step h hm
  rw [hstep] at h hs
  exact ⟨self, A, q, h, (congrArg Prod.fst hs).symm, ht⟩

/-- A successful HEAD attempt keeps its read point's tallies in the post-state.
The post-emission optimistic update can prepend another tally but cannot
replace the pre-cast one. -/
theorem tryHead_tallies_append {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) :
    ∃ qs, (AC.tryHead sp A Φ t self).1.tallies = qs ++ em.readPoint.tallies := by
  classical
  have opt (S : State sp.n) : ∃ qs, (AC.optimistic sp S Φ t).tallies = qs ++ S.tallies := by
    unfold AC.optimistic AC.record
    dsimp only
    split_ifs <;> split <;> (try split_ifs) <;> first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩
  unfold AC.tryHead at hem ⊢
  dsimp only at hem ⊢
  by_cases hg : ¬AC.joined sp A t ∨ A.voted = (sp.slot t : Int) ∨ sp.ts (sp.slot t) + sp.Δ < t
  · simp only [hg, ↓reduceIte] at hem
    cases hem
  simp only [hg, ↓reduceIte] at hem ⊢
  generalize AC.walk sp A Φ t false = w at hem ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hem ⊢
  split_ifs at hem ⊢ <;> first
    | (obtain rfl := List.mem_singleton.mp hem; exact opt _)
    | exact (List.not_mem_nil hem).elim

end Consensus.EpbsGoldilocks

end
