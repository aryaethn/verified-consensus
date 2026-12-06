module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineSteps
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.CommitteeSelection
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule
public import Mathlib.Tactic.LinearCombination

public section

/-! # Goldilocks Simulation: the engine's outbox

The bookkeeping of the bodies (votes and attestations) an honest node queues for release.

* **One vote between ticks.** Only `try_vote` emits: at most one vote per call, from a state with
  `voted_slot ≠ slot(t)`, after which `voted_slot = slot(t)`; a restart emits nothing (it is not
  joined at its own time). So the deliveries of one time queue at most one vote
  (`process_oneVote`).
* **The engine's duty steps** (`dutyStep_poll_rel`, `dutyStep_poll_sub`,
  `dutyStep_propose_shape`, `gossip_unsigned`, `dutyStep_carried`): a poll step releases at most
  the head of its outbox, the proposal at most the own block, the gossip only unsigned objects.
* **The outbox across a tick** (`outbox_after_tick`): the node's tick and the own block queue at
  most one vote between them (the AC votes on its tick at `t_s + Δ`, on its own block only at
  `t_s`), so the two trailing polls leave the outbox empty.
* **At most one vote queued at every cut** (`outbox_inv`), and the queued bodies go out at the
  next tick (`pending_released`). Delivery polls also drain votes; the outbox is empty between
  engine events (`outbox_empty`), discharging `releasedFrom_of_pending`.
* **Poll roles** (`pollObj`, `pollOrdinary`, `signedCandidate_poll`): a poll signs each body in
  its effective role (`pollRole`), keeping it only when that role selects the node. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node
open Consensus.Model (pubOf)
open AC (ACParams Vote Payload ACState)

variable {binding : VoteBinding}

/-! ## One vote per slot -/

section OneVote

variable {sp : ACParams} {FGP : Type}

open AC (admitVote_keeps optimistic_keeps updateConfirmation_keeps blockReceipt_keeps)

/-- A call from `A` at `t` that is not a restart, to `A'` with the emissions `es`: it keeps
`restart_time`, keeps `voted_slot` or sets it to `slot(t)`, and emits at most one vote, only from a
joined `A` with `voted_slot ≠ slot(t)`, after which `voted_slot = slot(t)`. -/
def VoteStep (A A' : ACState sp.n) (es : List (AC.Em sp FGP)) (t : Time) : Prop :=
  A'.restartTime = A.restartTime ∧
    (A'.votedSlot = A.votedSlot ∨ A'.votedSlot = sp.slot t) ∧ es.length ≤ 1 ∧
    ∀ e ∈ es, AC.joined sp A t ∧ A.votedSlot ≠ sp.slot t ∧ A'.votedSlot = sp.slot t

/-- Read back the shared AC call contract without exposing its definition. -/
theorem voteStep_iff (A A' : ACState sp.n) (es : List (AC.Em sp FGP)) (t : Time) :
    VoteStep A A' es t ↔ A'.restartTime = A.restartTime ∧
      (A'.votedSlot = A.votedSlot ∨ A'.votedSlot = sp.slot t) ∧ es.length ≤ 1 ∧
      ∀ e ∈ es, AC.joined sp A t ∧ A.votedSlot ≠ sp.slot t ∧ A'.votedSlot = sp.slot t := by
  rfl

private theorem VoteStep.refl (A : ACState sp.n) (t : Time) :
    VoteStep (FGP := FGP) A A [] t :=
  ⟨rfl, Or.inl rfl, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩

private theorem VoteStep.pre {A B A' : ACState sp.n} {es : List (AC.Em sp FGP)} {t : Time}
    (h : VoteStep B A' es t) (hv : B.votedSlot = A.votedSlot)
    (hr : B.restartTime = A.restartTime) : VoteStep A A' es t := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁.trans hr, hv ▸ h₂, h₃, fun e he => ?_⟩
  obtain ⟨e₂, e₃, e₄⟩ := h₄ e he
  exact ⟨by unfold AC.joined at e₂ ⊢; rwa [← hr], hv ▸ e₃, e₄⟩

private theorem VoteStep.post {A A' A'' : ACState sp.n} {es : List (AC.Em sp FGP)} {t : Time}
    (h : VoteStep A A' es t) (hv : A''.votedSlot = A'.votedSlot)
    (hr : A''.restartTime = A'.restartTime) : VoteStep A A'' es t := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨hr.trans h₁, hv ▸ h₂, h₃, fun e he => hv ▸ h₄ e he⟩

private theorem tryVote_voteStep (self : Fin sp.n) (A : ACState sp.n) (Φ : AC.Frm sp.n FGP)
    (t : Time) : VoteStep A (AC.tryVote sp self A Φ t).1 (AC.tryVote sp self A Φ t).2 t := by
  unfold AC.tryVote
  dsimp only
  split_ifs with h₁ h₂
  · exact VoteStep.refl A t
  all_goals try exact VoteStep.refl A t
  all_goals
    try exact ⟨rfl, Or.inr rfl, by simp, fun _ h => absurd h List.not_mem_nil⟩
  all_goals
    simp only [not_or, not_not, not_lt] at h₁
    obtain ⟨hj, hv, -⟩ := h₁
    have k₁ := fun A₁ v => ((optimistic_keeps (AC.admitVote sp A₁ t v) Φ t).1.trans
      (admitVote_keeps A₁ t v).1)
    have k₂ := fun A₁ v => ((optimistic_keeps (AC.admitVote sp A₁ t v) Φ t).2.trans
      (admitVote_keeps A₁ t v).2)
    refine ⟨k₂ _ _, Or.inr (k₁ _ _), by simp, fun e he => ?_⟩
    rw [List.mem_singleton] at he
    subst he
    exact ⟨hj, hv, k₁ _ _⟩

private theorem acOnBlock_voteStep (self : Fin sp.n) (A : ACState sp.n) (Φ : AC.Frm sp.n FGP)
    (t : Time) (B : AC.Blk sp.n FGP) :
    VoteStep A (AC.acOnBlock sp self A Φ t B).1 (AC.acOnBlock sp self A Φ t B).2 t :=
  (tryVote_voteStep _ _ _ _).pre
    ((optimistic_keeps _ _ _).1.trans (blockReceipt_keeps _ _ _).1)
    ((optimistic_keeps _ _ _).2.trans (blockReceipt_keeps _ _ _).2)

private theorem acRestart_emits_nil (self : Fin sp.n)
    (A : ACState sp.n) (Φ : AC.Frm sp.n FGP) (t : Time) (_ht : 0 ≤ t) :
    (AC.acRestart sp self A Φ t).2 = [] :=
  AC.acRestart_emissions_eq self A Φ t

/-- **One vote per call.** A call of the node's AC at `t ≥ 0` other than a restart is a
`VoteStep`; a restart emits nothing. -/
theorem step_voteStep (self : Fin sp.n)
    (A : ACState sp.n) (Φ : (goldilocksNode sp).Frm) (t : Time) (ht : 0 ≤ t)
    (c : (goldilocksNode sp).Call) :
    (c = .restart ∧ ((goldilocksNode sp).step self A Φ t c).2 = []) ∨
      VoteStep A ((goldilocksNode sp).step self A Φ t c).1
        ((goldilocksNode sp).step self A Φ t c).2 t := by
  cases c with
  | tick =>
    right
    change VoteStep A (AC.acOnTick sp self A Φ t).1 (AC.acOnTick sp self A Φ t).2 t
    unfold AC.acOnTick
    dsimp only
    have hr : VoteStep A
        (if t = sp.ts (sp.slot t) + sp.Δ then AC.tryVote sp self A Φ t else (A, [])).1
        (if t = sp.ts (sp.slot t) + sp.Δ then AC.tryVote sp self A Φ t else (A, [])).2 t := by
      split_ifs
      · exact tryVote_voteStep _ _ _ _
      · exact VoteStep.refl A t
    generalize (if t = sp.ts (sp.slot t) + sp.Δ then AC.tryVote sp self A Φ t else (A, [])) = r
      at hr ⊢
    split_ifs
    · exact hr.post (updateConfirmation_keeps _ _ _ _).1 (updateConfirmation_keeps _ _ _ _).2
    · exact hr
    · exact VoteStep.refl A t
  | proposal =>
    right
    change VoteStep A (AC.acProposal sp A Φ t).1 [] t
    rw [AC.acProposal_state]
    exact VoteStep.refl A t
  | toFG =>
    right
    change VoteStep A (AC.acToFG sp A Φ t).1 [] t
    rw [AC.acToFG_state]
    exact VoteStep.refl A t
  | message m =>
    right
    exact (tryVote_voteStep _ _ _ _).pre
      ((optimistic_keeps _ _ _).1.trans (admitVote_keeps _ _ _).1)
      ((optimistic_keeps _ _ _).2.trans (admitVote_keeps _ _ _).2)
  | block B => exact Or.inr (acOnBlock_voteStep _ _ _ _ _)
  | restart => exact Or.inl ⟨rfl, acRestart_emits_nil self A Φ t ht⟩

/-- A restart at `t ≥ 0` emits nothing (it is not joined at its own time). -/
theorem restart_emits_nil (self : Fin sp.n)
    (A : ACState sp.n) (Φ : (goldilocksNode sp).Frm) (t : Time) (ht : 0 ≤ t) :
    ((goldilocksNode sp).step self A Φ t .restart).2 = [] :=
  acRestart_emits_nil self A Φ t ht

/-- The AC's tick emits only at `t_s + Δ`. -/
theorem acOnTick_emits (self : Fin sp.n)
    (A : ACState sp.n) (Φ : (goldilocksNode sp).Frm) (t : Time)
    (h : ((goldilocksNode sp).step self A Φ t .tick).2 ≠ []) :
    t = sp.ts (sp.slot t) + sp.Δ := by
  change (AC.acOnTick sp self A Φ t).2 ≠ [] at h
  exact (AC.acOnTick_vote_phase h).2

end OneVote

/-! ## The outbox at a delivery -/

section Deliver

variable {sp : ACParams}

/-- The votes a handler's cuts queue: its AC cut's emissions. -/
private theorem handler_voteStep (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n))
    (io : VoteAuth sp.n binding)
    (self : Fin sp.n) (st : NodeState (goldilocksNode sp)) (t : Time) (ht : 0 ≤ t)
    (e : Event (goldilocksNode sp)) (hne : ∀ x fgDue, e ≠ .tick x fgDue) (hnr : e ≠ .restart) :
    ∃ (A' : ACState sp.n) (es : List (AC.Em sp (List (FG.Att sp.n)))),
      VoteStep st.ac A' es t ∧ (exec proposer dg self st t e).1.ac = A' ∧
        emitted io (exec proposer dg self st t e).2 = es.filterMap fun e =>
          (ownToken (binding := binding) io e.msg).map fun z => .vote (encodeVote e.msg) z := by
  have hstep : ∀ (st' : NodeState (goldilocksNode sp)) (c : (goldilocksNode sp).Call),
      st'.ac = st.ac → c ≠ .restart →
      VoteStep st.ac ((goldilocksNode sp).step self st'.ac (frame st') t c).1
        ((goldilocksNode sp).step self st'.ac (frame st') t c).2 t := by
    intro st' c hac hc
    rw [hac]
    rcases step_voteStep self st.ac (frame st') t ht c with ⟨h, -⟩ | h
    · exact absurd h hc
    · exact h
  cases e with
  | tick x fgDue => exact absurd rfl (hne x fgDue)
  | restart => exact absurd rfl hnr
  | attestation a => exact ⟨st.ac, [], VoteStep.refl _ _, rfl, rfl⟩
  | message m =>
    refine ⟨_, _, hstep st (.message m) rfl (by simp), rfl, ?_⟩
    simp [exec, onMessage, acCall, emitted]
  | block B =>
    by_cases hf : sp.toParams.slotOf t < B.slot
    · exact ⟨st.ac, [], VoteStep.refl _ _, by simp [exec, onBlock, hf], by
        simp [exec, onBlock, hf, emitted]⟩
    · cases hfg : st.fg.onBlock B with
      | none =>
        exact ⟨st.ac, [], VoteStep.refl _ _, by simp [exec, onBlock, hf, hfg], by
          simp [exec, onBlock, hf, hfg, emitted]⟩
      | some fg' =>
        refine ⟨_, _, hstep { st with fg := fg' } (.block B) rfl (by simp), ?_, ?_⟩
        · simp [exec, onBlock, hf, hfg, acCall]
        · simp [exec, onBlock, hf, hfg, acCall, emitted]

/-- At most one queued vote, of a state that has voted in the slot of `t`. -/
def OneVote (t : Time) (σ : State sp binding) : Prop :=
  (∀ b ∈ σ.outbox, ∃ w z, b = .vote w z) ∧
    (σ.outbox = [] ∨ ∃ b, σ.outbox = [b] ∧ σ.node.ac.votedSlot = sp.slot t)

/-- `OneVote` unfolded. -/
theorem oneVote_iff (t : Time) (σ : State sp binding) : OneVote t σ ↔
    (∀ b ∈ σ.outbox, ∃ w z, b = .vote w z) ∧
      (σ.outbox = [] ∨ ∃ b, σ.outbox = [b] ∧ σ.node.ac.votedSlot = sp.slot t) := Iff.rfl

/-- At most one vote queued, all votes. -/
def AtMostOneVote (σ : State sp binding) : Prop :=
  (∀ b ∈ σ.outbox, ∃ w z, b = .vote w z) ∧ σ.outbox.length ≤ 1

/-- `AtMostOneVote` unfolded. -/
theorem atMostOneVote_iff (σ : State sp binding) :
    AtMostOneVote σ ↔ (∀ b ∈ σ.outbox, ∃ w z, b = .vote w z) ∧ σ.outbox.length ≤ 1 := Iff.rfl

theorem OneVote.atMost {t : Time} {σ : State sp binding} (h : OneVote t σ) : AtMostOneVote σ
    := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | ⟨b, h, -⟩ <;> simp [h]

/-- Processing one received object at clock `t ≥ 0` keeps `OneVote t`. -/
private theorem processOne_oneVote (dg : Digest (List (FG.Att sp.n)) (Payload sp.n))
    (hs : List (Header Info × Nat)) {t : Time} (ht : 0 ≤ t) (σ : State sp binding)
        (o : Wire sp.n binding)
    (hnow : σ.now = t) (h : OneVote t σ) : OneVote t (processOne σ.voteIO hs σ o) := by
  obtain ⟨-, -, -, -, -, hnode⟩ := processOne_eq (fun _ => σ.self) dg σ.voteIO hs σ o
  have hout := processOne_outbox_eq (fun _ => σ.self) dg σ.voteIO hs σ o
  cases he : canonEvent sp σ.voteIO hs o with
  | none =>
    rw [he] at hnode hout
    simp only [Option.elim_none, List.append_nil] at hnode hout
    unfold OneVote
    rw [hout, hnode]
    exact h
  | some e =>
    rw [he] at hnode hout
    simp only [Option.elim_some] at hnode hout
    obtain ⟨A', es, hvs, hac, hem⟩ := handler_voteStep (fun _ => σ.self)
      dg σ.voteIO σ.self σ.node σ.now (hnow ▸ ht) e
      (canonEvent_ne_tick he) (by
        rintro rfl
        rcases canonEvent_eq_some he with ⟨_, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h, -⟩ <;> cases h)
    rw [hnow] at hvs
    obtain ⟨-, hv₁, hlen, hv₂⟩ := hvs
    unfold OneVote
    rw [hout, hnode, hac, hem]
    refine ⟨fun b hb => ?_, ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact h.1 b hb
      · obtain ⟨e, -, he⟩ := List.mem_filterMap.mp hb
        obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.mp he
        exact ⟨_, _, rfl⟩
    rcases h.2 with h0 | ⟨b, hb, hvs⟩
    · rw [h0, List.nil_append]
      cases es with
      | nil => exact Or.inl rfl
      | cons e es =>
        cases es with
        | nil =>
          cases hz : ownToken (binding := binding) σ.voteIO e.msg with
          | none => exact Or.inl (by simp [hz])
          | some z => exact Or.inr ⟨Body.vote (encodeVote e.msg) z, by simp [hz],
              (hv₂ e List.mem_cons_self).2.2⟩
        | cons => simp at hlen
    · have hnil : es = [] := by
        cases es with
        | nil => rfl
        | cons e _ => exact absurd hvs (hv₂ e List.mem_cons_self).2.1
      subst hnil
      refine Or.inr ⟨b, by simp [hb], ?_⟩
      rcases hv₁ with h' | h'
      · exact h'.trans hvs
      · exact h'

/-- A delivery at clock `t ≥ 0` keeps `OneVote t`. -/
theorem process_oneVote (dg : Digest (List (FG.Att sp.n)) (Payload sp.n))
    (hs : List (Header Info × Nat)) {t : Time} (ht : 0 ≤ t) :
    ∀ (os : List (Wire sp.n binding)) (σ : State sp binding), σ.now = t → OneVote t σ →
      OneVote t (os.foldl (processOne σ.voteIO hs) σ)
  | [], _, _, h => h
  | o :: os, σ, hnow, h => by
    rw [List.foldl_cons]
    obtain ⟨-, -, -, hnow₁, -, -⟩ := processOne_eq (fun _ => σ.self) dg σ.voteIO hs σ o
    have h₁ := process_oneVote dg hs ht os _ (hnow₁.trans hnow)
      (processOne_oneVote dg hs ht σ o hnow h)
    rwa [processOne_voteIO] at h₁

end Deliver

/-! ## The engine's duty steps, release by release -/

section Duties

variable {sp : ACParams}

/-- The state a poll step pops from at the release schedule `release`: after the FG update
when it is due. -/
noncomputable def pollPre (st : State sp binding) (release : Fin sp.n → Time → Bool) :
    State sp binding :=
  if st.fgDue then fgUpdate st release else st

/-- `pollPre` unfolded. -/
theorem pollPre_eq (st : State sp binding) (release : Fin sp.n → Time → Bool) :
    pollPre st release = if st.fgDue then fgUpdate st release else st := by
  rfl

/-- A recorded unsigned object keeps the outbox. -/
theorem recordOwn_none_outbox (st : State sp binding) (m : Model.Msg (Header Info) Body)
    (cs : List (Wire sp.n binding)) hs : (recordOwn st (.mk .none m cs) hs).outbox = st.outbox := by
  cases m with
  | data b => cases b <;> rfl
  | item h => rfl

/-- The FG update queues at most the attestation it signs. -/
theorem fgUpdate_outbox_cases {release : Fin sp.n → Time → Bool} (st : State sp binding) :
    (fgUpdate st release).outbox = st.outbox ∨
      ∃ a, (fgUpdate st release).outbox = st.outbox ++ [.att a] := by
  rw [fgUpdate_outbox]
  split
  · cases fgSigned st <;> simp
  · exact Or.inl (List.append_nil _)

/-- The flush of held attestations does not change the outbox `pollPre` pops from. -/
theorem pollPre_heldDrain_outbox (st : State sp binding)
    (release : Fin sp.n → Time → Bool) :
    (pollPre (heldDrain st) release).outbox = (pollPre st release).outbox := by
  unfold pollPre
  rw [heldDrain_fgDue]
  split
  · exact fgUpdate_outbox_heldDrain st
  · exact heldDrain_outbox st

/-- A poll step pops the head of `pollPre`'s outbox. -/
theorem poll_outbox {release : Fin sp.n → Time → Bool} (st : State sp binding) (t : Time) :
    (poll st t release).1.outbox = (pollPre st release).outbox.tail ∧
      (poll st t release).2 = (pollPre st release).outbox.head?.map fun b => (b, []) := by
  unfold poll pollPre
  dsimp only
  split <;> rename_i h <;> rw [h] <;> exact ⟨rfl, rfl⟩

/-- A batch poll pops the head of `pollPre`'s outbox; the flush of held attestations does not
touch the outbox. -/
theorem pollBatch_outbox {release : Fin sp.n → Time → Bool} (st : State sp binding)
    (t : Time) : (pollBatch st t release).1.outbox = (pollPre st release).outbox.tail := by
  rw [pollBatch_fst]
  split
  · rw [(poll_outbox _ _).1, pollPre_heldDrain_outbox]
  · exact (poll_outbox _ _).1

/-- A batch poll's ordinary body is the head of `pollPre`'s outbox. -/
private theorem pollBatch_ordinary {release : Fin sp.n → Time → Bool} (st : State sp binding)
    (t : Time) : (poll st t release).2 = (pollPre st release).outbox.head?.map fun b => (b, []) :=
  (poll_outbox _ _).2

/-- Two batch polls empty an outbox of at most one body. -/
theorem poll_poll_nil {release : Fin sp.n → Time → Bool} (st : State sp binding)
    (t t' : Time) (h : st.outbox.length ≤ 1) :
    (pollBatch (pollBatch st t release).1 t' release).1.outbox = [] := by
  have h₁ : (pollPre st release).outbox.length ≤ 2 := by
    unfold pollPre
    split
    · rcases fgUpdate_outbox_cases (release := release) st with h' | ⟨a, h'⟩
      · rw [h']; omega
      · rw [h', List.length_append, List.length_singleton]; omega
    · omega
  have h₂ : pollPre (pollBatch st t release).1 release = (pollBatch st t release).1 := by
    unfold pollPre; rw [pollBatch_fgDue]; rfl
  rw [pollBatch_outbox _ t', h₂, pollBatch_outbox st t]
  match hq : (pollPre st release).outbox with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => rw [hq] at h₁; simp at h₁

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- Polling clears only pending forwarding candidates, not the durable wrapper map. -/
theorem poll_forwards {release : Fin sp.n → Time → Bool} (st : State sp binding) (t : Time) :
    (poll st t release).1.forwards = [] := by
  unfold poll
  dsimp only
  split <;> rfl

/-- Polling drains pending vote envelopes irrespective of release-guard success. -/
theorem poll_voteForwards {release : Fin sp.n → Time → Bool} (st : State sp binding)
    (t : Time) : (poll st t release).1.voteForwards = [] := by
  unfold poll
  dsimp only
  split <;> rfl

/-- A batch poll clears the pending forwarding candidates. -/
theorem pollBatch_forwards {release : Fin sp.n → Time → Bool} (st : State sp binding)
    (t : Time) : (pollBatch st t release).1.forwards = [] := by
  rw [pollBatch_fst]; exact poll_forwards _ _

/-- A batch poll drains the pending vote envelopes. -/
theorem pollBatch_voteForwards {release : Fin sp.n → Time → Bool} (st : State sp binding)
    (t : Time) : (pollBatch st t release).1.voteForwards = [] := by
  rw [pollBatch_fst]; exact poll_voteForwards _ _

/-- The object a poll step of `v` releases for the body `b`: signed in the body's poll role. -/
noncomputable abbrev pollObj (v : V) (b : Body) :
    (Model.protoOf (compiled (goldilocks S)) E).Object :=
  .mk (.signed (rho.ownKey v) (pollRole S.vote (pubOf E).n b)) (.data b) []

omit [DecidableEq V] in
/-- A poll candidate's effective role is its body's poll role. -/
theorem effRole_poll (t : Nat) (b : Body) :
    (Model.protoOf (compiled (goldilocks S)) E).candidateRole (.poll t) (.data b)
        = pollRole S.vote (pubOf E).n b := by
  rw [pollRole_eq]
  rfl

omit [DecidableEq V] in
/-- A poll signs every non-vote body in the poll role. -/
private theorem poll_candidateRole_of_not_vote (t : Nat) {b : Body} (hb : ∀ w z, b ≠ .vote w z) :
    (Model.protoOf (compiled (goldilocks S)) E).candidateRole (.poll t) (.data b) = .poll :=
  (effRole_poll S t b).trans (pollRole_of_not_vote _ _ hb)

/-- The ordinary candidate a poll releases from popping `q`: kept when its poll role selects the
node, and signed in that role. -/
noncomputable def pollOrdinary (v : V) (q : Option (Body × List (Model.protoOf (compiled
    (goldilocks S)) E).Object)) :
    List (Model.protoOf (compiled (goldilocks S)) E).Object :=
  q.toList.filterMap fun bc =>
    if rho.ownKey v ∈ rho.sel (pollRole S.vote (pubOf E).n bc.1) then
      some (.mk (.signed (rho.ownKey v) (pollRole S.vote (pubOf E).n bc.1)) (.data bc.1) bc.2)
    else none

omit [DecidableEq V] in
/-- The ordinary candidates of popping `q`: each popped candidate whose poll role selects the
node, signed in that role. -/
theorem pollOrdinary_eq (v : V) (q : Option (Body × List (Model.protoOf (compiled
    (goldilocks S)) E).Object)) :
    pollOrdinary S rho v q = q.toList.filterMap fun bc =>
      if rho.ownKey v ∈ rho.sel (pollRole S.vote (pubOf E).n bc.1) then
        some (.mk (.signed (rho.ownKey v) (pollRole S.vote (pubOf E).n bc.1)) (.data bc.1) bc.2)
      else none := by
  rfl

omit [DecidableEq V] in
/-- Popping a body whose poll role selects the node yields its poll object as the single
candidate. -/
theorem pollOrdinary_some_pos {v : V} {b : Body}
    (hk : rho.ownKey v ∈ rho.sel (pollRole S.vote (pubOf E).n b)) :
    pollOrdinary S rho v (some (b, [])) = [pollObj S rho v b] := by
  simp [pollOrdinary, hk]

omit [DecidableEq V] in
/-- Popping a body whose poll role does not select the node yields no candidate. -/
theorem pollOrdinary_some_neg {v : V} {b : Body}
    (hk : rho.ownKey v ∉ rho.sel (pollRole S.vote (pubOf E).n b)) :
    pollOrdinary S rho v (some (b, [])) = [] := by
  simp [pollOrdinary, hk]

omit [DecidableEq V] in
/-- An own canonical vote is the poll object of its body. -/
theorem voteObj_eq_pollObj {v : V} {m : Vote (Fintype.card V)} (z : Nat)
    (hm : m.val = rho.ownKey v) :
    (voteObj m z : (Model.protoOf (compiled (goldilocks S)) E).Object) = pollObj S rho v (.vote
        (encodeVote m) z) := by
  unfold voteObj pollObj
  rw [hm, pollRole_vote]
  rfl

omit [DecidableEq V] in
/-- An own canonical attestation is the poll object of its body. -/
theorem attObj_eq_pollObj_of_val {v : V} {a : FG.Att (Fintype.card V)}
    (ha : a.val = rho.ownKey v) :
    (attObj a : (Model.protoOf (compiled (goldilocks S)) E).Object) = pollObj S rho v (.att
        (encodeAtt a)) := by
  unfold attObj pollObj
  rw [ha, pollRole_of_not_vote _ _ (fun w z h => by cases h)]
  rfl

omit [DecidableEq V] in
/-- A node selected in the poll role is selected in the poll role of every non-vote body. -/
theorem pollRole_selected_of_not_vote {v : V} {b : Body} (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hb : ∀ w z, b ≠ .vote w z) : rho.ownKey v ∈ rho.sel (pollRole S.vote (pubOf E).n b) := by
  rw [pollRole_of_not_vote _ _ hb]
  exact hsel

omit [DecidableEq V] in
/-- A poll object has no release dependency. -/
theorem pollObj_ready (v : V) (held : List (Model.protoOf (compiled (goldilocks S)) E).Object)
    (b : Body) :
    (Model.protoOf (compiled (goldilocks S)) E).dependencies.ready held (pollObj S rho v b)
        = true := by
  change (dependencies _).ready _ (.mk (.signed _ (pollRole S.vote (pubOf E).n b)) (.data b) []) =
    true
  generalize pollRole S.vote (pubOf E).n b = r
  cases r <;> cases b <;> rfl

omit [DecidableEq V] in
/-- The poll candidates are its ordinary body (the head of `pollPre`'s outbox), fresh wrappers
and vote envelopes in queue order, then the held attestations it flushes. -/
theorem act_poll_snd (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Nat) :
    ((Model.protoOf (compiled (goldilocks S)) E).act nd.st (.poll t)).2 =
      (((pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head?.map
          fun b => (b, [])).map (fun bc => (.data bc.1, bc.2))).toList ++
        (shapeOf S hn nd).forwards.map (fun p => (.data (.forward p.1), p.2)) ++
        (shapeOf S hn nd).voteForwards.map
          (fun p => (.data (.voteForward p.1 (encodeVote p.2.1)), [p.2.2])) ++
        (pollFlush (shapeOf S hn nd) (S.release (pubOf E))).map
          (fun a => (.data (.att (encodeAtt a)), [])) := by
  change (((goldilocks S (pubOf E)).pollBatch nd.st.1 t).2.map _) = _
  rw [goldilocks_pollBatch_eq S _ nd.st.1 t, dite_eq_left hn]
  change List.map _ (pollBatch (nd.st.1 hn) t (S.release (pubOf E))).2 = _
  rw [pollBatch_snd_flush, pollBatch_ordinary]
  erw [List.map_append, List.map_append, List.map_append, List.map_map, List.map_map,
    List.map_map, Option.toList_map]
  refine congrArg (· ++ _) (congrArg (· ++ _) (congrArg (· ++ _) ?_))
  change _ = (Option.map _ (Option.map _
    (pollPre (nd.st.1 hn) (S.release (pubOf E))).outbox.head?)).toList
  cases (pollPre (nd.st.1 hn) (S.release (pubOf E))).outbox.head? <;> rfl

omit [DecidableEq V] in
/-- A kind step of the vote binding is a no-op: it changes nothing and releases nothing. -/
theorem dutyStep_act (v : V) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (s : Nat) (k : S.vote.Kind) :
    rho.dutyStep v nd (.act s k) = (nd, []) := by
  unfold Model.Run.dutyStep
  split
  · have h0 : rho.signedCandidate v (.act s k) ((Model.protoOf (compiled
      (goldilocks S)) E).act nd.st (.act s k)).2 = [] := by
      unfold Model.Run.signedCandidate
      split <;> rfl
    dsimp only
    rw [h0]
    rfl
  · rfl

omit [DecidableEq V] in
/-- A proposal signs its block item in the slot's proposer role. -/
theorem propose_candidateRole_item (s : Nat) (hs : 0 < s) (h : Header Info) :
    (Model.protoOf (compiled (goldilocks S)) E).candidateRole (.propose s hs) (.item h)
        = .proposer s :=
  congrArg (Option.getD · _) (candidateRole_item _ _ (.propose s hs) h)

omit [DecidableEq V] in
/-- A proposal signs every non-vote body in the slot's proposer role. -/
theorem propose_candidateRole_of_not_vote (s : Nat) (hs : 0 < s) {b : Body}
    (hb : ∀ w z, b ≠ .vote w z) :
    (Model.protoOf (compiled (goldilocks S)) E).candidateRole (.propose s hs) (.data b)
        = .proposer s :=
  congrArg (Option.getD · _) (candidateRole_of_not_vote _ _ (.propose s hs) b hb)

private theorem filterMap_eq_map_of {α β : Type} (l : List α) (f : α → Option β) (g : α → β)
    (h : ∀ a ∈ l, f a = some (g a)) : l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, h a List.mem_cons_self,
      ih fun a ha => h a (List.mem_cons_of_mem _ ha), List.map_cons]

omit [DecidableEq V] in
/-- Candidates whose effective role is the duty's own role are signed in that role. -/
theorem signedCandidate_of_default_mem (v : V) (d : (Model.protoOf (compiled
    (goldilocks S)) E).Duty)
    (a : List (Model.Msg (Model.protoOf (compiled (goldilocks S)) E).Item (Model.protoOf
        (compiled (goldilocks S)) E).Body × List (Model.protoOf (compiled
            (goldilocks S)) E).Object))
    (h : ∀ mc ∈ a, (Model.protoOf (compiled (goldilocks S)) E).candidateRole d mc.1 =
        (Model.protoOf (compiled (goldilocks S)) E).role d) :
    rho.signedCandidate v d a =
      if rho.ownKey v ∈ rho.sel ((Model.protoOf (compiled (goldilocks S)) E).role d) then
        a.map (fun (m, cs) => .mk (.signed (rho.ownKey v) ((Model.protoOf (compiled
            (goldilocks S)) E).role d)) m cs)
      else [] := by
  unfold Model.Run.signedCandidate
  by_cases hk : rho.ownKey v ∈ rho.sel ((Model.protoOf (compiled (goldilocks S)) E).role d)
  · rw [ite_eq_left hk, ite_eq_left hk]
    apply filterMap_eq_map_of
    rintro ⟨m, cs⟩ hm
    dsimp only
    rw [h _ hm, ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right hk]

omit [DecidableEq V] in
/-- The signed poll candidates: the filtered ordinary head, then the `.poll` wrappers and vote
envelopes in queue order, then the flushed held attestations in the `.poll` role. -/
theorem signedCandidate_poll (v : V) (nd : Model.Node (Model.protoOf (compiled
    (goldilocks S)) E)) (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    rho.signedCandidate v (.poll t) ((Model.protoOf (compiled (goldilocks S)) E).act nd.st
        (.poll t)).2 =
      pollOrdinary S rho v
          ((pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head?.map fun b => (b, [])) ++
        (shapeOf S hn nd).forwards.map
          (fun p => .mk (.signed (rho.ownKey v) .poll) (.data (.forward p.1)) p.2) ++
        (shapeOf S hn nd).voteForwards.map (fun p => .mk (.signed (rho.ownKey v) .poll)
          (.data (.voteForward p.1 (encodeVote p.2.1))) [p.2.2]) ++
        (pollFlush (shapeOf S hn nd) (S.release (pubOf E))).map (fun a =>
          .mk (.signed (rho.ownKey v) .poll) (.data (.att (encodeAtt a))) []) := by
  rw [act_poll_snd S hn]
  unfold Model.Run.signedCandidate
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((Model.protoOf (compiled (goldilocks S)) E).role (.poll t)) from hsel)]
  erw [List.filterMap_append, List.filterMap_append, List.filterMap_append, Option.toList_map,
    List.filterMap_map, List.filterMap_map, List.filterMap_map, List.filterMap_map]
  congr 3
  · rw [pollOrdinary_eq S rho v
      ((pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head?.map fun b => (b, []))]
    apply List.filterMap_congr
    rintro ⟨b, cs⟩ -
    dsimp only [Function.comp]
    rw [effRole_poll S (E := E) t b]
  · apply filterMap_eq_map_of
    rintro ⟨τ, cs⟩ -
    have hf := poll_candidateRole_of_not_vote S (E := E) t (b := .forward τ) fun _ _ h => by cases h
    dsimp only [Function.comp]
    rw [hf, ite_eq_left hsel]
  · apply filterMap_eq_map_of
    rintro ⟨τ, m, w⟩ -
    have hf := poll_candidateRole_of_not_vote S (E := E) t
      (b := .voteForward τ (encodeVote m))
      fun _ _ h => by cases h
    dsimp only [Function.comp]
    rw [hf, ite_eq_left hsel]
    rfl
  · apply filterMap_eq_map_of
    rintro a -
    have hf := poll_candidateRole_of_not_vote S (E := E) t
      (b := .att (encodeAtt a)) fun _ _ h => by cases h
    dsimp only [Function.comp]
    rw [hf, ite_eq_left hsel]
    rfl

omit [DecidableEq V] in
/-- Non-poll duties still emit at most one candidate. -/
theorem act_candidates_length (st : (Model.protoOf (compiled (goldilocks S)) E).State)
    (d : (Model.protoOf (compiled (goldilocks S)) E).Duty) (hd : ∀ t, d ≠ .poll t) :
    (((Model.protoOf (compiled (goldilocks S)) E).act st d).2).length ≤ 1 := by
  cases d with
  | propose s hs => exact Option.length_toList_le
  | act s k =>
    change List.length [] ≤ 1
    exact Nat.zero_le _
  | pollPropose t => exact Option.length_toList_le
  | poll t => exact False.elim (hd t rfl)

omit [DecidableEq V] in
/-- A duty step appends what it releases to `seen`. -/
theorem dutyStep_seen (v : V) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (d : (Model.protoOf (compiled (goldilocks S)) E).Duty) :
    (rho.dutyStep v nd d).1.seen = nd.seen ++ (rho.dutyStep v nd d).2 := by
  unfold Model.Run.dutyStep
  split
  · exact Model.releaseAll_seen _ _ _ _
  · exact (List.append_nil _).symm

omit [DecidableEq V] in
/-- A non-poll duty's sole candidate carries only pre-duty holdings. Poll batches instead
check each candidate against prefix holdings. -/
theorem dutyStep_carried (v : V) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (d : (Model.protoOf (compiled (goldilocks S)) E).Duty) (hd : ∀ t, d ≠ .poll t) :
    ∀ c ∈ (rho.dutyStep v nd d).2, ∀ x ∈ c.carried, x ∈ Model.closure nd.seen := by
  intro c hc x hx
  unfold Model.Run.dutyStep at hc
  split at hc <;> (try simp at hc)
  generalize hl : rho.signedCandidate v d
      ((Model.protoOf (compiled (goldilocks S)) E).act nd.st d).2
    = l at hc
  have hlen : l.length ≤ 1 := by
    rw [← hl]
    by_cases hsel : rho.ownKey v ∈ rho.sel ((Model.protoOf (compiled (goldilocks S)) E).role d)
    · simp only [Model.Run.signedCandidate, hsel, ↓reduceIte]
      exact (List.length_filterMap_le _ _).trans (act_candidates_length S nd.st d hd)
    · simp only [Model.Run.signedCandidate, hsel, ↓reduceIte, List.length_nil, Nat.zero_le]
  match l, hlen with
  | [], _ => simp [Model.releaseAll] at hc
  | [c'], _ =>
    unfold Model.releaseAll at hc
    split at hc
    · rename_i h
      simp only [Model.releaseAll, List.mem_singleton] at hc
      subst hc
      have h1 := (Bool.and_eq_true_iff.1 h).1
      unfold Model.releasable at h1
      exact of_decide_eq_true (List.all_eq_true.1 h1 x hx)
    · simp [Model.releaseAll] at hc

omit [DecidableEq V] in
/-- A poll releases its ordinary head, one of its forwarding candidates, or a held attestation
it flushes. -/
theorem dutyStep_poll_sub (v : V) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (t : Nat) : ∀ o ∈ (rho.dutyStep v nd (.poll t)).2,
      (∃ b, (pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head? = some b ∧
        o = pollObj S rho v b) ∨
      (∃ τ cs, o = .mk (.signed (rho.ownKey v) .poll) (.data (.forward τ)) cs) ∨
      (∃ τ m w, (τ, m, w) ∈ (shapeOf S hn nd).voteForwards ∧ o = .mk (.signed (rho.ownKey v) .poll)
        (.data (.voteForward τ (encodeVote m))) [w]) ∨
      ∃ a ∈ pollFlush (shapeOf S hn nd) (S.release (pubOf E)),
        o = .mk (.signed (rho.ownKey v) .poll) (.data (.att (encodeAtt a))) [] := by
  intro o ho
  unfold Model.Run.dutyStep at ho
  split at ho
  · rename_i hsel
    have ho := Model.releaseAll_subset _ _ _ _ o ho
    rw [signedCandidate_poll S rho hn v nd t hsel] at ho
    rcases List.mem_append.mp ho with ho | ho
    swap
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
      exact Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩))
    rcases List.mem_append.mp ho with ho | ho
    · rcases List.mem_append.mp ho with ho | ho
      · apply Or.inl
        cases hh : (pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head? with
        | none =>
          rw [hh] at ho
          exact absurd ho List.not_mem_nil
        | some b =>
          rw [hh, Option.map_some] at ho
          by_cases hk : rho.ownKey v ∈ rho.sel (pollRole S.vote (pubOf E).n b)
          · erw [pollOrdinary_some_pos S rho hk, List.mem_singleton] at ho
            exact ⟨b, rfl, ho⟩
          · erw [pollOrdinary_some_neg S rho hk] at ho
            exact absurd ho List.not_mem_nil
      · obtain ⟨⟨τ, cs'⟩, _, rfl⟩ := List.mem_map.mp ho
        exact Or.inr (Or.inl ⟨τ, cs', rfl⟩)
    · obtain ⟨⟨τ, m, w⟩, hq, rfl⟩ := List.mem_map.mp ho
      exact Or.inr (Or.inr (Or.inl ⟨τ, m, w, hq, rfl⟩))
  · simp at ho

omit [DecidableEq V] in
/-- A poll step releases the head `b` of `pollPre`'s outbox when the poll duty selects the node
and the effective role of `b` also selects it. -/
theorem dutyStep_poll_rel (v : V) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (t : Nat) (hsel : rho.ownKey v ∈ rho.sel .poll) {b : Body}
    (hb : (pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head? = some b)
    (hrole : rho.ownKey v ∈ rho.sel (pollRole S.vote (pubOf E).n b)) :
    pollObj S rho v b ∈ (rho.dutyStep v nd (.poll t)).2 := by
  unfold Model.Run.dutyStep
  simp only [show (Model.protoOf (compiled (goldilocks S)) E).role (.poll t) = .poll from rfl,
    hsel, ↓reduceIte]
  rw [signedCandidate_poll S rho hn v nd t hsel, hb, Option.map_some]
  erw [pollOrdinary_some_pos S rho hrole]
  simp only [List.append_assoc, List.cons_append]
  have hc : Model.releasable nd.seen (pollObj S rho v b) = true := by
    simp [Model.releasable, Model.Obj.carried]
  unfold Model.releaseAll
  split
  · exact List.mem_cons_self
  · rename_i h
    exact absurd (Bool.and_eq_true_iff.2 ⟨hc, pollObj_ready S rho v _ b⟩) h

omit [DecidableEq V] in
include hn in
/-- The node's tick step releases nothing. -/
theorem dutyStep_pollPropose_snd (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Nat) :
    (rho.dutyStep v nd (.pollPropose t)).2 = [] := by
  unfold Model.Run.dutyStep
  have h2 : ((Model.protoOf (compiled (goldilocks S)) E).act nd.st (.pollPropose t)).2 = []
      := by
    change (Option.map _ ((goldilocks S (pubOf E)).pollPropose nd.st.1 t).2).toList = []
    rw [goldilocks_pollPropose_eq S _ nd.st.1 t, dite_eq_left hn]
    rfl
  dsimp only
  rw [h2]
  simp [Model.Run.signedCandidate, Model.releaseAll]
  split <;> rfl

omit [DecidableEq V] in
/-- The gossip releases only unsigned objects. -/
theorem gossip_unsigned (k : Fin (Fintype.card V))
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Time) :
    ∀ o ∈ (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash k nd
      (Model.gossipCandidates (Model.protoOf (compiled (goldilocks S)) E) nd.st t)).2,
      o.auth = .none := by
  intro o ho
  obtain ⟨mc, -, rfl⟩ := Model.mem_gossipCandidates.mp (Model.releaseAll_subset _ _ _ _ o ho)
  rfl

omit [DecidableEq V] in
/-- The gossip keeps the outbox: its candidates are unsigned. -/
private theorem gossip_outbox (k : Fin (Fintype.card V))
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Time) :
    (shapeOf S hn (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash k nd
      (Model.gossipCandidates (Model.protoOf (compiled (goldilocks S)) E) nd.st t)).1).outbox =
      (shapeOf S hn nd).outbox := by
  suffices h : ∀ (nd' : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
      (cs : List (Model.protoOf (compiled (goldilocks S)) E).Object), (∀ c ∈ cs, c.auth = .none)
          →
      (shapeOf S hn (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash k nd'
        cs).1).outbox = (shapeOf S hn nd').outbox from
    h _ _ fun c hc => by
      obtain ⟨mc, -, rfl⟩ := Model.mem_gossipCandidates.mp hc
      rfl
  intro nd' cs
  induction cs generalizing nd' with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro hc
    unfold Model.releaseAll
    split
    · rw [ih _ fun c' h => hc c' (List.mem_cons_of_mem _ h)]
      obtain ⟨a, m, cs'⟩ := c
      have : a = .none := hc _ List.mem_cons_self
      subst this
      exact recordOwn_none_outbox _ _ _ _
    · exact ih _ fun c' h => hc c' (List.mem_cons_of_mem _ h)

omit [DecidableEq V] in
/-- The shape after the proposal duty: the proposal's, possibly with the own block recorded. -/
private theorem dutyStep_propose_shape (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (s : Slot) (hs : 0 < s)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s)) :
    shapeOf S hn (rho.dutyStep v nd (.propose s hs)).1 = (propose (shapeOf S hn nd) s).1 ∨
      ∃ c hs', shapeOf S hn (rho.dutyStep v nd (.propose s hs)).1 =
        recordOwn (propose (shapeOf S hn nd) s).1 c hs' := by
  have hact1 := shapeOf_act_propose S hn nd.st s hs
  have hlen := act_candidates_length S nd.st (.propose s hs) (fun _ h => by cases h)
  unfold Model.Run.dutyStep
  simp only [show (Model.protoOf (compiled (goldilocks S)) E).role (.propose s hs) =
    .proposer s from rfl, hsel, ↓reduceIte]
  generalize (Model.protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)
      = a at hact1 hlen
  cases hc : rho.signedCandidate v (.propose s hs) a.2 with
  | nil => exact Or.inl hact1
  | cons c cs =>
    have hcs : cs = [] := by
      have hrole : (Model.protoOf (compiled (goldilocks S)) E).role (.propose s hs) =
          .proposer s := rfl
      simp only [Model.Run.signedCandidate, hrole, hsel, ↓reduceIte] at hc
      have hle := List.length_filterMap_le (f := fun x =>
          if rho.ownKey v ∈ rho.sel
              ((Model.protoOf (compiled (goldilocks S)) E).candidateRole (.propose s hs) x.1)
          then some (Model.Obj.mk (.signed (rho.ownKey v)
            ((Model.protoOf (compiled (goldilocks S)) E).candidateRole
              (.propose s hs) x.1)) x.1 x.2)
          else none) (l := a.2)
      rw [hc, List.length_cons] at hle
      exact List.length_eq_zero_iff.mp (by omega)
    subst hcs
    unfold Model.releaseAll
    split
    · exact Or.inr ⟨c, Model.digests rho.hash c, by
        change recordOwn (a.1.1 hn) _ _ = _; rw [hact1]⟩
    · exact Or.inl hact1

/-- Recording an own object queues at most the emissions of the own block's handler. -/
private theorem recordOwn_outbox (st : State sp binding) (o : Wire sp.n binding) (hs : List
    (Header Info × Nat)) :
    (recordOwn st o hs).outbox = st.outbox ∨ ∃ B,
      (recordOwn st o hs).outbox =
        st.outbox ++ emitted st.voteIO (Node.onBlock st.self st.node st.now B).2 := by
  rw [AsChainShape.recordOwn_eq]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- The slot proposal keeps the outbox, the own index and the clock. -/
theorem propose_keeps' (st : State sp binding) (s : Slot) :
    (propose st s).1.outbox = st.outbox ∧ (propose st s).1.self = st.self ∧
      (propose st s).1.now = st.now := by
  refine ⟨?_, propose_self _ _, propose_now _ _⟩
  rw [propose_eq]
  dsimp only
  split <;> rfl

end Duties

/-! ## The outbox across a tick -/

section TickOutbox

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- The AC does not vote on its tick at a slot start: it votes on its tick only at `t_s + Δ`. -/
private theorem slotStart_ne_tickVote (t : Time) (s : Nat)
    (hts : t = (skeleton (pubOf E) S.vote).grid.slotTime s) :
    t ≠ (S.params (pubOf E) hn).ts ((S.params (pubOf E) hn).slot t) +
      (S.params (pubOf E) hn).Δ := by
  intro h
  rw [← slotTime_eq S hn s, (S.params (pubOf E) hn).slotTime_eq] at hts
  have hΔ : 0 < (S.params (pubOf E) hn).Δ := (S.params (pubOf E) hn).toParams.hΔ
  set k : Int := ((S.params (pubOf E) hn).slot t : Int)
  have h' : (S.params (pubOf E) hn).Δ * (4 * (s : Int) - 4 * k - 1) = 0 := by
    have e1 := hts
    have e2 := h
    simp only [AC.ACParams.ts] at e2
    change t = 4 * (S.params (pubOf E) hn).Δ * (s : Int) at e1
    linear_combination e1.symm.trans e2
  clear_value k
  rcases mul_eq_zero.mp h' with h'' | h''
  · exact absurd h'' hΔ.ne'
  · have h3 : (4 * (s : ℤ) - 4 * k - 1 : ℤ) = 0 := h''
    omega

omit [DecidableEq V] in
/-- The shape after the tick's first three duties: the node's tick after two poll steps of the
clocked state. -/
theorem pre_shape (v : V) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (t : Time)
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    shapeOf S hn (rho.runDuties v ⟨(Model.protoOf (compiled (goldilocks S)) E).clock nd.st t
      (Model.mempool rho.inbox v t), nd.seen⟩
      ([.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] :
        List (Model.protoOf (compiled (goldilocks S)) E).Duty)).1 =
      { nodeTick (pollBatch (pollBatch { nd.st.1 hn with now := t, ticked := false } t.toNat
        (S.release (pubOf E))).1 t.toNat (S.release (pubOf E))).1 (S.sign (pubOf E)) with
        ticked := true } := by
  erw [runDuties_fst_cons, runDuties_fst_cons, runDuties_fst_cons, runDuties_fst_nil]
  rw [dutyStep_pollPropose _ _ _ _ _ _ hsel, dutyStep_poll _ _ _ _ _ _ hsel,
    dutyStep_poll _ _ _ _ _ _ hsel]
  rfl

omit [DecidableEq V] in
/-- After the proposal duty of a tick at `t ≥ 0` (from the node `N3` after the first three duties,
with at most one body queued before the tick and no FG update due) at most one body is queued. -/
theorem outbox_after_pre (v : V) (σ : State (S.params (pubOf E) hn) S.vote) (t : Time)
    (ht : 0 ≤ t) (_hf : σ.fgDue = false) (hb : σ.outbox.length ≤ 1)
    (N3 : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (hN3 : shapeOf S hn N3 = { nodeTick (pollBatch (pollBatch { σ with now := t, ticked := false }
      t.toNat (S.release (pubOf E))).1 t.toNat (S.release (pubOf E))).1 (S.sign (pubOf E)) with
      ticked := true }) :
    (shapeOf S hn (rho.runDuties v N3
      ((skeleton (pubOf E) S.vote).proposeAt t)).1).outbox.length ≤ 1 := by
  set σc : State (S.params (pubOf E) hn) S.vote := { σ with now := t, ticked := false }
  have h2 : (pollBatch (pollBatch σc t.toNat (S.release (pubOf E))).1 t.toNat
      (S.release (pubOf E))).1.outbox = [] := poll_poll_nil σc _ _ hb
  have h2s : (pollBatch (pollBatch σc t.toNat (S.release (pubOf E))).1 t.toNat
      (S.release (pubOf E))).1.now = t := by rw [pollBatch_now, pollBatch_now]
  have h3 : (shapeOf S hn N3).outbox.length ≤ 1 ∧
      ((shapeOf S hn N3).outbox ≠ [] →
        t = (S.params (pubOf E) hn).ts ((S.params (pubOf E) hn).slot t) +
          (S.params (pubOf E) hn).Δ) := by
    rw [hN3]
    dsimp only
    rw [nodeTick_eq (sign := _)]
    split_ifs
    · simp only [apply, h2, List.nil_append, emitted, acCall, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [h2s]
      constructor
      · refine (List.length_filterMap_le _ _).trans ?_
        rcases step_voteStep (sp := S.params (pubOf E) hn) _ _ _ t ht .tick with
          ⟨h, -⟩ | ⟨-, -, h, -⟩
        · cases h
        · exact h
      · intro hne
        exact acOnTick_emits _ _ _ t (fun h => hne (by rw [h]; simp))
    · rw [h2]; simp
  have hnow : (shapeOf S hn N3).now = t := by rw [hN3, nodeTick_now, h2s]
  rcases Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with
    ⟨hnil, _⟩ | ⟨s, hs, hone, hts⟩
  · rw [hnil]; erw [runDuties_fst_nil]; exact h3.1
  · rw [hone]; erw [runDuties_fst_cons, runDuties_fst_nil]
    change (shapeOf S hn (rho.dutyStep v N3 (.propose s hs)).1).outbox.length ≤ 1
    by_cases hsel : rho.ownKey v ∉ rho.sel (.proposer s)
    · unfold Model.Run.dutyStep
      rw [ite_eq_right (show rho.ownKey v ∉ rho.sel
        ((Model.protoOf (compiled (goldilocks S)) E).role (.propose s hs)) from hsel)]
      exact h3.1
    have hsel := Classical.not_not.mp hsel
    have h30 : (shapeOf S hn N3).outbox = [] := by
      by_contra hne
      exact slotStart_ne_tickVote S hn t s hts (h3.2 hne)
    rcases dutyStep_propose_shape S rho hn v N3 s hs hsel with h | ⟨c, hs', h⟩
    · refine (congrArg (fun st : State _ _ => st.outbox.length) h).trans_le ?_
      rw [(propose_keeps' _ _).1, h30]; simp
    · refine (congrArg (fun st : State _ _ => st.outbox.length) h).trans_le ?_
      rcases recordOwn_outbox (propose (shapeOf S hn N3) s).1 c hs' with h' | ⟨B, h'⟩
      · rw [h', (propose_keeps' _ _).1, h30]; simp
      · rw [h', (propose_keeps' _ _).1, h30, List.nil_append, (propose_keeps' _ _).2.2, hnow]
        obtain ⟨A', es, hvs, -, hem⟩ := handler_voteStep (runProposer S rho hn)
          (digestOf S rho) (propose (shapeOf S hn N3) s).1.voteIO _ _ t ht (.block B)
          (fun _ _ h => by cases h) (fun h => by cases h)
        change (emitted (propose (shapeOf S hn N3) s).1.voteIO
          (exec (runProposer S rho hn) (digestOf S rho) _ _ t (.block B)).2).length ≤ 1
        rw [hem]
        exact (List.length_filterMap_le _ _).trans hvs.2.2.1

omit [DecidableEq V] in
/-- The outbox after an awake tick at `t ≥ 0` from a state with no FG update due and at most one
body queued is empty. -/
private theorem outbox_after_tick (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (t : Time) (ht : 0 ≤ t) (hw : E.awake v t = true) (hf : (shapeOf S hn nd).fgDue = false)
    (hb : (shapeOf S hn nd).outbox.length ≤ 1) (hsel : rho.ownKey v ∈ rho.sel .poll) :
    (shapeOf S hn (rho.tick nd v t).1).outbox = [] := by
  rw [tick_of_awake S rho v nd t hw, gossip_outbox, duties_eq S t ht, runDuties_fst_append]
  erw [runDuties_fst_cons, runDuties_fst_nil, dutyStep_poll _ _ _ _ _ _ hsel]
  unfold dutiesInit
  erw [runDuties_fst_append, runDuties_fst_append, runDuties_fst_cons, runDuties_fst_nil,
    dutyStep_poll _ _ _ _ _ _ hsel]
  exact poll_poll_nil _ _ _
    (outbox_after_pre S rho hn v (shapeOf S hn nd) t ht hf hb _ (pre_shape S rho hn v nd t hsel))

end TickOutbox

/-! ## At most one vote queued at every cut -/

section Invariant

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- The last event of `v` before cut `i` is a restart. -/
def LastRestart (v : V) (i : Nat) : Prop :=
  NodeAsChainShape.CanonicalTrace.LastRestart rho v i

omit [DecidableEq V] in
/-- The concrete restart predicate is the compiled schedule predicate. -/
theorem lastRestart_eq (v : V) (i : Nat) :
    LastRestart S rho v i = NodeAsChainShape.CanonicalTrace.LastRestart rho v i := by rfl

/-- A delivery never directly follows a restart of its node: the node's tick at the restart's time
comes in between. -/
theorem not_lastRestart_deliver (hv : rho.ExecutionValid) {i : Nat} {v : V}
    {o : (Model.protoOf (compiled (goldilocks S)) E).Object} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t)) : ¬ LastRestart S rho v i :=
  NodeAsChainShape.CanonicalTrace.not_lastRestart_deliver rho hv he

/-- **At most one vote queued.** At every cut an honest node's outbox holds at most one body, a
vote; unless its last event was a restart, a queued vote is one of the slot of its clock, cast by
the node (`voted_slot`). -/
theorem outbox_inv (hv : rho.ExecutionValid) (v : V) :
    ∀ i, AtMostOneVote (stateAt S rho hn v i) ∧
      (LastRestart S rho v i ∨ OneVote (stateAt S rho hn v i).now (stateAt S rho hn v i))
  | 0 => by
    rw [stateAt_zero]
    exact ⟨⟨fun b hb => absurd hb List.not_mem_nil, Nat.zero_le _⟩,
      Or.inr ⟨fun b hb => absurd hb List.not_mem_nil, Or.inl rfl⟩⟩
  | i + 1 => by
    obtain ⟨ih₁, ih₂⟩ := outbox_inv hv v i
    have hext : LastRestart S rho v i → (∀ e, rho.events[i]? = some e → e.node ≠ v) →
        LastRestart S rho v (i + 1) := by
      simp only [lastRestart_eq]
      exact fun h hi => NodeAsChainShape.CanonicalTrace.lastRestart_other rho hi h
    match he : rho.events[i]? with
    | none =>
      rw [stateAt_succ_none S rho hn v he]
      exact ⟨ih₁, ih₂.imp_left fun h => hext h fun e he' => by rw [he] at he'; cases he'⟩
    | some e =>
      by_cases hne : e.node = v
      · cases e with
        | tick w t =>
          simp only [Model.Event.node] at hne
          subst hne
          have hm := List.mem_of_getElem? he
          rw [stateAt_tick S rho hn w he]
          have h0 := outbox_after_tick S rho hn w (rho.stateBefore i w) t
            (hv.in_horizon _ hm).1 (hv.tick_awake w t hm)
            (by simpa only [stateAt_eq] using fgDue_eq_false S rho hn w i)
            (by simpa only [stateAt_eq] using ih₁.2)
            (poll_selected S rho hv w)
          refine ⟨⟨fun b hb => ?_, by rw [h0]; exact Nat.zero_le _⟩,
            Or.inr ⟨fun b hb => ?_, Or.inl h0⟩⟩ <;>
            (rw [h0] at hb; exact absurd hb List.not_mem_nil)
        | deliver w o t =>
          simp only [Model.Event.node] at hne
          subst hne
          have hm := List.mem_of_getElem? he
          have ht : 0 ≤ t := (hv.in_horizon _ hm).1
          have hnow : (stateAt S rho hn w i).now = t :=
            (now_eq_lastClock S rho hn hv w i).trans (lastClock_of_deliver S rho hv w he)
          have h1 : OneVote t (stateAt S rho hn w i) := by
            rcases ih₂ with h | h
            · exact absurd h (not_lastRestart_deliver S rho hv he)
            · rwa [hnow] at h
          rw [stateAt_deliver S rho hn w he]
          have h2 := process_oneVote (digestOf S rho) (Model.digests rho.hash o) ht
            (delivered (stateAt S rho hn w i).voteIO (Model.digests rho.hash o)
              (stateAt S rho hn w i) o) (stateAt S rho hn w i) hnow h1
          have hnow' : (process (stateAt S rho hn w i) o (Model.digests rho.hash o)).now = t :=
            (process_now _ _ _).trans hnow
          have hd := deliver_pres S rho hn
            (fun st => st.fgDue = false ∧ st.now = t ∧ OneVote t st)
            (by
              intro st τ h
              rcases h with ⟨hf, hn', hq⟩
              have hpre : pollPre st (S.release (pubOf E)) = st := by
                rw [pollPre_eq, hf]; rfl
              have hout : (pollBatch st τ (S.release (pubOf E))).1.outbox = st.outbox.tail := by
                rw [pollBatch_outbox, hpre]
              refine ⟨pollBatch_fgDue _ _, (pollBatch_now _ _).trans hn', ?_, Or.inl ?_⟩
              · rw [hout]; exact fun b hb => hq.1 b (List.mem_of_mem_tail hb)
              · rw [hout]; rcases hq.2 with h | ⟨b, h, -⟩ <;> rw [h] <;> rfl)
            (by
              intro st m cs hs h
              cases m with
              | item => exact h
              | data b => cases b <;> exact h)
            w (rho.stateBefore i w) o t
            ⟨(process_fgDue _ _ _).trans
                (by simpa only [stateAt_eq] using fgDue_eq_false S rho hn w i),
              by simpa only [stateAt_eq] using hnow', by rw [stateAt_eq] at h2; exact h2⟩
          refine ⟨hd.2.2.atMost, Or.inr ?_⟩
          rw [hd.2.1]
          exact hd.2.2
        | restart w t =>
          simp only [Model.Event.node] at hne
          subst hne
          have hm := List.mem_of_getElem? he
          have ht : 0 ≤ t := (hv.in_horizon _ hm).1
          rw [stateAt_restart S rho hn w he]
          have hout : (restore (rho.ownKey w) (stateAt S rho hn w i) t).outbox =
              (stateAt S rho hn w i).outbox := by
            change (stateAt S rho hn w i).outbox ++ emitted _ [Cut.ac ⟨.restart, _,
              ((goldilocksNode _).step _ _ _ t .restart).2⟩] = _
            have h0 : ((goldilocksNode (S.params (pubOf E) hn)).step (rho.ownKey w)
                (stateAt S rho hn w i).node.ac (frame (stateAt S rho hn w i).node) t .restart).2 =
                [] := restart_emits_nil _ _ _ t ht
            simp only [nodeAdapter, h0]
            simp [emitted]
          refine ⟨by unfold AtMostOneVote; rw [hout]; exact ih₁, Or.inl ?_⟩
          rw [lastRestart_eq, NodeAsChainShape.CanonicalTrace.lastRestart_iff]
          exact ⟨i, by omega, t, he, fun l h1 h2 => absurd h2 (by omega)⟩
      · rw [state_of_other S rho hn v i e he hne]
        exact ⟨ih₁, ih₂.imp_left fun h => hext h fun e' he' => by
          rw [he] at he'; cases he'; exact hne⟩

end Invariant


/-! ## Pending bodies go out at the next tick -/

section Pending

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- In an admitted run the poll role selects every key. -/
theorem selValid_poll (hsel : rho.SelValid) : rho.sel .poll = Finset.univ :=
  NodeAsChainShape.CanonicalTrace.selValid_poll rho hsel rfl

/-- A delivery's poll drains its at-most-one queued vote. -/
private theorem outbox_after_deliver (hv : rho.ExecutionValid) {i : Nat} {v : V} {t : Time}
    {o : (Model.protoOf (compiled (goldilocks S)) E).Object}
    (he : rho.events[i]? = some (.deliver v o t)) :
    (stateAt S rho hn v (i + 1)).outbox = [] := by
  have hm := List.mem_of_getElem? he
  have ht := (hv.in_horizon _ hm).1
  have hnow : (stateAt S rho hn v i).now = t :=
    (now_eq_lastClock S rho hn hv v i).trans (lastClock_of_deliver S rho hv v he)
  have hpre : OneVote t (stateAt S rho hn v i) := by
    rcases (outbox_inv S rho hn hv v i).2 with h | h
    · exact absurd h (not_lastRestart_deliver S rho hv he)
    · rwa [hnow] at h
  have hproc := process_oneVote (digestOf S rho) (Model.digests rho.hash o) ht
    (delivered (stateAt S rho hn v i).voteIO (Model.digests rho.hash o) (stateAt S rho hn v i) o)
    (stateAt S rho hn v i) hnow hpre
  have hf : (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).fgDue = false :=
    (process_fgDue _ _ _).trans (fgDue_eq_false S rho hn v i)
  rw [stateAt_deliver S rho hn v he]
  unfold Model.Run.deliver
  rw [gossip_outbox, deliverDuties_eq S t ht]
  erw [runDuties_fst_cons, runDuties_fst_nil, dutyStep_poll _ _ _ _ _ _ (poll_selected S rho hv v)]
  change (pollBatch (process ((rho.stateBefore i v).st.1 hn) o
    (Model.digests rho.hash o)) t.toNat (S.release (pubOf E))).1.outbox = []
  rw [← stateAt_eq S rho hn v i]
  rw [pollBatch_outbox, pollPre_eq, hf]
  simp only [Bool.false_eq_true, ite_false]
  change OneVote t (process (stateAt S rho hn v i) o (Model.digests rho.hash o)) at hproc
  rcases hproc.2 with h | ⟨b, h, -⟩ <;> rw [h] <;> rfl

/-- Honest nodes have no pending bodies between engine events: ticks and deliveries drain
their queues, and restarts emit nothing. -/
theorem outbox_empty (hv : rho.ExecutionValid) (v : V) :
    ∀ i, (stateAt S rho hn v i).outbox = []
  | 0 => by rw [stateAt_zero]; rfl
  | i + 1 => by
    have ih := outbox_empty hv v i
    cases he : rho.events[i]? with
    | none => rw [stateAt_succ_none S rho hn v he]; exact ih
    | some ev =>
      by_cases hnode : ev.node = v
      · cases ev with
        | tick w t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_tick S rho hn v he]
          exact outbox_after_tick S rho hn v _ t
            (hv.in_horizon _ (List.mem_of_getElem? he)).1
            (hv.tick_awake v t (List.mem_of_getElem? he))
            (by simpa only [stateAt_eq] using fgDue_eq_false S rho hn v i)
            (by dsimp only [shapeOf]; rw [← stateAt_eq S rho hn v i, ih]; simp)
            (poll_selected S rho hv v)
        | deliver w o t =>
          simp only [Model.Event.node] at hnode
          subst w
          exact outbox_after_deliver S rho hn hv he
        | restart w t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_restart S rho hn v he]
          have hnil := restart_emits_nil (rho.ownKey v)
            (stateAt S rho hn v i).node.ac (frame (stateAt S rho hn v i).node) t
            (hv.in_horizon _ (List.mem_of_getElem? he)).1
          change (stateAt S rho hn v i).outbox ++ emitted _ [Cut.ac ⟨.restart, _, _⟩] = []
          simp only [nodeAdapter, hnil, ih]
          simp [emitted]
      · rw [state_of_other S rho hn v i ev he hnode]; exact ih

/-- At a slot start the leading polls drain the queue and the AC tick emits no vote. -/
theorem atProposal_outbox_nil (hv : rho.ExecutionValid) (i : Nat) {v : V} {t : Time}
    (s : Nat)
    (hts : t = (S.params (pubOf E) hn).toParams.slotTime s) :
    (shapeOf S hn (atProposal S rho v (rho.stateBefore i v) t)).outbox = [] := by
  rw [atProposal_shape S rho hn v _ t (poll_selected S rho hv v)]
  rw [← stateAt_eq S rho hn v i]
  set σ : State (S.params (pubOf E) hn) S.vote :=
    { stateAt S rho hn v i with now := t, ticked := false }
  have hout : σ.outbox = [] := outbox_empty S rho hn hv v i
  have hf : σ.fgDue = false := fgDue_eq_false S rho hn v i
  have hout2 : (pollBatch (pollBatch σ t.toNat (S.release (pubOf E))).1 t.toNat
      (S.release (pubOf E))).1.outbox = [] := poll_poll_nil σ _ _ (by rw [hout]; simp)
  have hnow2 : (pollBatch (pollBatch σ t.toNat (S.release (pubOf E))).1 t.toNat
      (S.release (pubOf E))).1.now = t := by
    rw [pollBatch_now, pollBatch_now]
  dsimp only
  change (nodeTick (pollBatch (pollBatch σ t.toNat (S.release (pubOf E))).1 t.toNat
    (S.release (pubOf E))).1 (S.sign (pubOf E))).outbox = []
  rw [nodeTick_eq (sign := _)]
  split_ifs
  · simp only [apply, hout2, List.nil_append, emitted, acCall, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    by_contra hne
    rw [hnow2] at hne
    exact slotStart_ne_tickVote S hn t s (hts.trans (slotTime_eq S hn s))
      (acOnTick_emits _ _ _ t fun h => hne (by rw [h]; simp))
  · exact hout2

/-- **A body pending after an event was released at that event's time.** In this engine
there is no pending body after an honest event. -/
theorem releasedFrom_of_pending (hv : rho.ExecutionValid) {i : Nat}
    {ev : Model.Event V (Model.protoOf (compiled (goldilocks S)) E).Object}
    (_he : rho.events[i]? = some ev) {b : Body}
    (hb : b ∈ (stateAt S rho hn ev.node (i + 1)).outbox) :
    ReleasedFrom S rho ev.node (pollObj S rho ev.node b) ev.time := by
  rw [outbox_empty S rho hn hv ev.node] at hb
  exact absurd hb List.not_mem_nil


end Pending

section ForwardingQueue

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- Unsigned gossip does not alter pending signed publications. -/
private theorem gossip_forwards (k : Fin (Fintype.card V))
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Time) :
    (shapeOf S hn (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash k nd
      (Model.gossipCandidates (Model.protoOf (compiled (goldilocks S)) E) nd.st t)).1).forwards
          =
      (shapeOf S hn nd).forwards := by
  suffices h : ∀ (nd' : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
      (cs : List (Model.protoOf (compiled (goldilocks S)) E).Object), (∀ c ∈ cs, c.auth = .none)
          →
      (shapeOf S hn (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash k nd'
        cs).1).forwards = (shapeOf S hn nd').forwards from
    h _ _ fun c hc => by
      obtain ⟨mc, -, rfl⟩ := Model.mem_gossipCandidates.mp hc
      rfl
  intro nd' cs
  induction cs generalizing nd' with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro hc
    unfold Model.releaseAll
    split
    · rw [ih _ fun c' h => hc c' (List.mem_cons_of_mem _ h)]
      obtain ⟨a, m, cs'⟩ := c
      have : a = .none := hc _ List.mem_cons_self
      subst this
      change (recordOwn (shapeOf S hn nd') (.mk .none m cs') _).forwards = _
      cases m with
      | item h => rfl
      | data b => cases b <;> rfl
    · exact ih _ fun c' h => hc c' (List.mem_cons_of_mem _ h)

/-- Every honest event drains the forwarding queue; restarts retain an already empty queue.
This is a queue fact, not a claim that every candidate passed its release guard. -/
theorem forwards_empty (hv : rho.ExecutionValid) (v : V) :
    ∀ i, (stateAt S rho hn v i).forwards = []
  | 0 => by rw [stateAt_zero]; rfl
  | i + 1 => by
    have ih := forwards_empty hv v i
    cases he : rho.events[i]? with
    | none => rw [stateAt_succ_none S rho hn v he]; exact ih
    | some ev =>
      by_cases hnode : ev.node = v
      · have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
        cases ev with
        | tick w t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_tick S rho hn v he]
          rw [tick_of_awake S rho v _ t (hv.tick_awake v t (List.mem_of_getElem? he)),
            gossip_forwards, duties_eq S t ht, runDuties_fst_append]
          change (shapeOf S hn (rho.dutyStep v _ (.poll t.toNat)).1).forwards = []
          rw [dutyStep_poll S rho hn _ _ _ (poll_selected S rho hv v)]
          exact poll_forwards _ _
        | deliver w o t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_deliver S rho hn v he]
          unfold Model.Run.deliver
          rw [gossip_forwards, deliverDuties_eq S t ht]
          erw [runDuties_fst_cons, runDuties_fst_nil,
            dutyStep_poll S rho hn _ _ _ (poll_selected S rho hv v)]
          exact poll_forwards _ _
        | restart w t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_restart S rho hn v he]
          exact ih
      · rw [state_of_other S rho hn v i ev he hnode]; exact ih

omit [DecidableEq V] in
/-- Unsigned gossip preserves the vote publication queue. -/
private theorem gossip_voteForwards (k : Fin (Fintype.card V))
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Time) :
    (shapeOf S hn (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash k nd
      (Model.gossipCandidates (Model.protoOf (compiled (goldilocks S)) E) nd.st
          t)).1).voteForwards =
      (shapeOf S hn nd).voteForwards := by
  suffices h : ∀ (nd' : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
      (cs : List (Model.protoOf (compiled (goldilocks S)) E).Object), (∀ c ∈ cs, c.auth = .none)
          →
      (shapeOf S hn (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash k nd'
        cs).1).voteForwards = (shapeOf S hn nd').voteForwards from
    h _ _ fun c hc => by
      obtain ⟨mc, -, rfl⟩ := Model.mem_gossipCandidates.mp hc
      rfl
  intro nd' cs
  induction cs generalizing nd' with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro hc
    unfold Model.releaseAll
    split
    · rw [ih _ fun c' h => hc c' (List.mem_cons_of_mem _ h)]
      obtain ⟨a, m, cs'⟩ := c
      have : a = .none := hc _ List.mem_cons_self
      subst this
      change (recordOwn (shapeOf S hn nd') (.mk .none m cs') _).voteForwards = _
      cases m with
      | item h => rfl
      | data b => cases b <;> rfl
    · exact ih _ fun c' h => hc c' (List.mem_cons_of_mem _ h)

/-- Every event drains pending vote publications; a restart produces no vote at its clock.
Queue emptiness does not assert successful release. -/
theorem voteForwards_empty (hv : rho.ExecutionValid) (v : V) :
    ∀ i, (stateAt S rho hn v i).voteForwards = []
  | 0 => by rw [stateAt_zero]; rfl
  | i + 1 => by
    have ih := voteForwards_empty hv v i
    cases he : rho.events[i]? with
    | none => rw [stateAt_succ_none S rho hn v he]; exact ih
    | some ev =>
      by_cases hnode : ev.node = v
      · have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
        cases ev with
        | tick w t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_tick S rho hn v he]
          rw [tick_of_awake S rho v _ t (hv.tick_awake v t (List.mem_of_getElem? he)),
            gossip_voteForwards, duties_eq S t ht, runDuties_fst_append]
          change (shapeOf S hn (rho.dutyStep v _ (.poll t.toNat)).1).voteForwards = []
          rw [dutyStep_poll S rho hn _ _ _ (poll_selected S rho hv v)]
          exact poll_voteForwards _ _
        | deliver w o t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_deliver S rho hn v he]
          unfold Model.Run.deliver
          rw [gossip_voteForwards, deliverDuties_eq S t ht]
          erw [runDuties_fst_cons, runDuties_fst_nil,
            dutyStep_poll S rho hn _ _ _ (poll_selected S rho hv v)]
          exact poll_voteForwards _ _
        | restart w t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_restart S rho hn v he]
          have hnil := restart_emits_nil (rho.ownKey v)
            (stateAt S rho hn v i).node.ac (frame (stateAt S rho hn v i).node) t ht
          rw [restore_eq]
          simp only [apply, Node.restart, acCall, hnil, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.dedup_nil, List.filter_nil, ih, List.filterMap_nil]
      · rw [state_of_other S rho hn v i ev he hnode]; exact ih

end ForwardingQueue

end Consensus.Goldilocks.Simulation

end
