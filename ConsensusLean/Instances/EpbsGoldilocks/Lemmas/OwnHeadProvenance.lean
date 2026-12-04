module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Protection

public section

/-! # Own HEAD provenance

An emitted HEAD is accounted for by the durable `voted` field before the wire
engine sees it. The field only advances when a handler takes a voting branch. -/

namespace Consensus.EpbsGoldilocks

namespace AC

/-- The voting guard remains within the current slot, never moves backwards,
and accounts for every HEAD emitted by the call. A call emits at most one HEAD, and only for a
slot strictly above the guard before the call. -/
def VotedStep (sp : Goldilocks.AC.ACParams) (self : Fin sp.n) (s : Nat)
    (A : State sp.n) (out : State sp.n × List (Em sp)) : Prop :=
  A.voted ≤ out.1.voted ∧ out.1.voted ≤ s ∧
    (∀ e ∈ out.2, ∀ a, e.msg = .head a →
      a.signer = self ∧ a.slot = s ∧ out.1.voted = a.slot) ∧
    ∀ e ∈ out.2, ∀ a, e.msg = .head a → A.voted < a.slot ∧
      ∀ e' ∈ out.2, ∀ a', e'.msg = .head a' → a' = a

private theorem optimistic_voted (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (optimistic sp A Φ t).voted = A.voted := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_voted (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (t : Time) (m : Message sp.n) : (receive sp A t m).voted = A.voted := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

private theorem noEmission_votedStep (sp : Goldilocks.AC.ACParams) (self : Fin sp.n)
    {s : Nat} {A U : State sp.n} (h : A.voted ≤ s) (hv : U.voted = A.voted) :
    VotedStep sp self s A (U, []) :=
  ⟨hv.ge, hv ▸ h, fun _ he => (List.not_mem_nil he).elim, fun _ he => (List.not_mem_nil he).elim⟩

theorem tryHead_votedStep (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (h : A.voted ≤ sp.slot t) :
    VotedStep sp self (sp.slot t) A (tryHead sp A Φ t self) := by
  unfold tryHead
  dsimp only
  split
  · exact noEmission_votedStep sp self h rfl
  rename_i hguard
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  split
  · exact noEmission_votedStep sp self h rfl
  have hv : (walk sp A Φ t false).1.voted = A.voted := rfl
  rw [hw] at hv
  split
  · exact ⟨h, le_rfl, fun _ he => (List.not_mem_nil he).elim,
      fun _ he => (List.not_mem_nil he).elim⟩
  unfold VotedStep
  dsimp only
  rw [optimistic_voted, receive_voted]
  refine ⟨h, le_refl _, ?_, ?_⟩
  · intro e he a ha
    obtain rfl := List.mem_singleton.mp he
    cases ha
    exact ⟨rfl, rfl, rfl⟩
  · intro e he a ha
    obtain rfl := List.mem_singleton.mp he
    cases ha
    refine ⟨lt_of_le_of_ne h (fun he => hguard (Or.inr (Or.inl he))), ?_⟩
    intro e' he' a' ha'
    obtain rfl := List.mem_singleton.mp he'
    cases ha'
    rfl

theorem tick_votedStep (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (h : A.voted ≤ sp.slot t) :
    VotedStep sp self (sp.slot t) A (tick sp A Φ t self) := by
  classical
  unfold tick
  dsimp only
  split
  · exact noEmission_votedStep sp self h rfl
  split
  · exact tryHead_votedStep sp A Φ t self h
  split
  · have hv : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)).voted = A.voted := by
      split
      · rfl
      · unfold regular record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hv
    split
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change A.voted ≤ U.voted
        exact hv.ge
      · change U.voted ≤ sp.slot t
        exact hv.symm ▸ h
      · intro e he a ha
        obtain rfl := List.mem_singleton.mp he
        cases ha
      · intro e he a ha
        obtain rfl := List.mem_singleton.mp he
        cases ha
    · exact noEmission_votedStep sp self h hv
  · exact noEmission_votedStep sp self h rfl

theorem message_votedStep (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (m : Message sp.n)
    (h : A.voted ≤ sp.slot t) :
    VotedStep sp self (sp.slot t) A ((epbsAC sp).onMessage self A Φ t m) := by
  let U := optimistic sp (receive sp (eraseState A) t m) (eraseFrame Φ) t
  have hv : U.voted = A.voted := (optimistic_voted ..).trans (receive_voted ..)
  have hs := tryHead_votedStep sp U (eraseFrame Φ) t self (hv.symm ▸ h)
  obtain ⟨h1, h2, h3, h4⟩ := hs
  exact ⟨hv.symm ▸ h1, h2, h3, fun e he a ha => hv ▸ h4 e he a ha⟩

theorem block_votedStep (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (B : Beacon sp.n)
    (h : A.voted ≤ sp.slot t) :
    VotedStep sp self (sp.slot t) A ((epbsAC sp).onBlock self A Φ t B) := by
  classical
  let C := eraseBlock B
  let W := if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = C.root then eraseState A else
    {eraseState A with blocks := (C, t) :: (eraseState A).blocks}
  let U := optimistic sp W (eraseFrame Φ) t
  have hv : U.voted = A.voted := (optimistic_voted ..).trans (by
    dsimp only [W]
    split <;> rfl)
  have hs := tryHead_votedStep sp U (eraseFrame Φ) t self (hv.symm ▸ h)
  obtain ⟨h1, h2, h3, h4⟩ := hs
  exact ⟨hv.symm ▸ h1, h2, h3, fun e he a ha => hv ▸ h4 e he a ha⟩

end AC

namespace Family

open Wire Model

variable {ep : EpbsParams} {p : Public}

/-- A HEAD already prepared for signing does not name a slot beyond the
validator's durable vote guard. This form allows the clock to advance while
the outbox still contains a candidate. -/
def QueuedHeads (L : Local ep p) : Prop :=
  ∀ c ∈ L.outbox, ∀ a : HeadVote p.n, c.1 = .data (.ac (.head a)) →
    a.signer = L.key ∧ (a.slot : Int) ≤ L.node.ac.voted

theorem queuedHeads_iff (L : Local ep p) : QueuedHeads L ↔
    ∀ c ∈ L.outbox, ∀ a : HeadVote p.n, c.1 = .data (.ac (.head a)) →
      a.signer = L.key ∧ (a.slot : Int) ≤ L.node.ac.voted := Iff.rfl

private theorem queuedHeads_append {L U : Local ep p} {cs : List (Candidate p.n)}
    (h : QueuedHeads L) (hk : U.key = L.key) (hv : L.node.ac.voted ≤ U.node.ac.voted)
    (hq : U.outbox = L.outbox ++ cs)
    (hnew : ∀ c ∈ cs, ∀ a : HeadVote p.n, c.1 = .data (.ac (.head a)) →
      a.signer = U.key ∧ (a.slot : Int) ≤ U.node.ac.voted) : QueuedHeads U := by
  intro c hc a ha
  rw [hq] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨hs, hl⟩ := h c hc a ha
    exact ⟨hs.trans hk.symm, hl.trans hv⟩
  · exact hnew c hc a ha

private theorem transition_queue {L : Local ep p}
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (h : QueuedHeads L) (hv : L.node.ac.voted ≤ r.1.ac.voted)
    (hnew : ∀ l, .ac l ∈ r.2 → ∀ e ∈ l.emits, ∀ a : HeadVote p.n, e.msg = .head a →
      a.signer = L.key ∧ (a.slot : Int) ≤ r.1.ac.voted) : QueuedHeads (transition L r) := by
  refine queuedHeads_append h rfl hv rfl ?_
  intro c hc a ha
  obtain ⟨cut, hcut, hc⟩ := List.mem_flatMap.mp hc
  cases cut with
  | fg _ => cases hc
  | ac l =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    have hm : e.msg = .head a := by injection ha with ha; injection ha
    exact hnew l hcut e he a hm

private theorem onMessage_queue {L : Local ep p} (m : Message p.n)
    (h : QueuedHeads L) (hv : L.node.ac.voted ≤ (params L).slot L.time) :
    let r := Goldilocks.Node.onMessage L.key L.node L.time m
    (L.node.ac.voted ≤ r.1.ac.voted ∧ r.1.ac.voted ≤ (params L).slot L.time) ∧
      QueuedHeads (transition L r) := by
  let r := Goldilocks.Node.onMessage L.key L.node L.time m
  have hs := AC.message_votedStep (params L) L.node.ac (Goldilocks.Node.frame L.node)
    L.time L.key m hv
  refine ⟨⟨hs.1, hs.2.1⟩, transition_queue r h hs.1 ?_⟩
  intro l hl e he a hm
  have hl' := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
  subst l
  obtain ⟨hk, _, ha⟩ := hs.2.2.1 e he a hm
  exact ⟨hk, ha.ge⟩

private theorem onBlock_queue {L : Local ep p} (B : Beacon p.n)
    (h : QueuedHeads L) (hv : L.node.ac.voted ≤ (params L).slot L.time) :
    let r := Goldilocks.Node.onBlock L.key L.node L.time B
    (L.node.ac.voted ≤ r.1.ac.voted ∧ r.1.ac.voted ≤ (params L).slot L.time) ∧
      QueuedHeads (transition L r) := by
  dsimp only
  unfold Goldilocks.Node.onBlock
  split
  · exact ⟨⟨le_rfl, hv⟩, by simpa only [transition, List.flatMap_nil, List.append_nil] using h⟩
  split
  · exact ⟨⟨le_rfl, hv⟩, by simpa only [transition, List.flatMap_cons, List.flatMap_nil,
      List.nil_append, List.append_nil] using h⟩
  · rename_i fg hfg
    let Φ := Goldilocks.Node.frame {L.node with fg := fg}
    let r := Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)
    have hs := AC.block_votedStep (params L) L.node.ac Φ L.time L.key B hv
    refine ⟨⟨hs.1, hs.2.1⟩, transition_queue (r.1, [.fg (.block B true), r.2]) h hs.1 ?_⟩
    intro l hl e he a hm
    rcases List.mem_cons.mp hl with hbad | hl
    · cases hbad
    have hl' := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
    subst l
    obtain ⟨hk, _, ha⟩ := hs.2.2.1 e he a hm
    exact ⟨hk, ha.ge⟩

/-- A preparation guard bounded above by the current slot and below by a slot or
an earlier guard, together with the authenticated HEAD queue invariant. -/
def VotedAt (L : Local ep p) (lower : Int) : Prop :=
  lower ≤ L.node.ac.voted ∧ L.node.ac.voted ≤ (params L).slot L.time ∧ QueuedHeads L

/-- The components of the local preparation invariant. -/
theorem votedAt_iff (L : Local ep p) (lo : Int) : VotedAt L lo ↔
    lo ≤ L.node.ac.voted ∧ L.node.ac.voted ≤ (params L).slot L.time ∧ QueuedHeads L := Iff.rfl

/-- Pending inputs do not change the durable guard or the output queue. -/
theorem VotedAt.pending {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (pending : List (Object p.n × List (Item p.n × Nat))) : VotedAt {L with pending} lo := h

theorem VotedAt.noteProposals {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (os : List (Object p.n)) (ds : List (Item p.n × Nat)) :
    VotedAt (Family.noteProposals L os ds) lo := h

private def anchor (L : Local ep p) := (L.key, L.time)

/-- Wire ingestion does not change the local clock or key. -/
theorem ingest_key_time (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    ((ingest L o ds).key, (ingest L o ds).time) = (L.key, L.time) := by
  change anchor (ingest L o ds) = anchor L
  classical
  unfold ingest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · split <;> rfl
  split
  · split <;> rfl
  · split <;> rfl
  · rfl
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        change anchor (if W.node.fg.blocks B.root = some B then _ else W) = anchor L
        split <;> rfl
      · rfl
    · rfl

private theorem release_anchor (L : Local ep p) : anchor (release L) = anchor L := by
  unfold release
  dsimp only
  split <;> rfl

private theorem retry_anchor (k : Nat) (L : Local ep p) : anchor (retry k L) = anchor L := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [retry]
    split
    · rfl
    · rw [ih, release_anchor]
      exact ingest_key_time _ _ _

private theorem process_anchor (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    anchor (process L o ds) = anchor L := by
  unfold process
  have hR : anchor (noteProposals L o.parts ds) = anchor L := rfl
  refine List.foldlRecOn (motive := fun U => anchor U = anchor L) _ _ hR ?_
  intro U hU _ _
  rw [retry_anchor, release_anchor, ← hU]
  exact ingest_key_time _ _ _

/-- Own-object recording, including the sample retry, uses the current key and clock. -/
theorem recordOwn_key_time (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    ((recordOwn L o ds).key, (recordOwn L o ds).time) = (L.key, L.time) := by
  change anchor (recordOwn L o ds) = anchor L
  unfold recordOwn
  dsimp only
  let R := noteProposals L [o] ds
  let U := release (ingest R o ds)
  have hp : anchor (retry (if L.atTick then 0 else U.pending.length) U) = anchor L := by
    dsimp only [U]
    rw [retry_anchor, release_anchor]
    exact ingest_key_time _ _ _
  split
  · generalize hW : retry (if L.atTick then 0 else U.pending.length) U = W at hp ⊢
    split
    · rw [retry_anchor]
      exact hp
    · exact hp
  · exact hp

/-- Only the receive duty updates the clock; no duty changes the key. -/
theorem act_key_time (L : Local ep p) (d : Duty) :
    ((act L d).1.key, (act L d).1.time) =
      (L.key, match d with | .receive t => t | _ => L.time) := by
  change anchor (act L d).1 = _
  classical
  cases d with
  | receive t =>
    let S : Local ep p := {L with time := t, inbox := []}
    change anchor (L.inbox.foldl (fun u e => process u e.1 e.2) S) = anchor S
    apply List.foldlRecOn (motive := fun U => anchor U = anchor S) _ _ rfl
    intro U hU e _
    exact (process_anchor U e.1 e.2).trans hU
  | tick => rfl
  | release => exact release_anchor L
  | retry => exact retry_anchor _ _
  | propose | offer => unfold act; dsimp only; split <;> rfl
  | attest => unfold act; dsimp only; split; · rfl
              split; · rfl
              split <;> rfl

/-- Admission may prepare a vote, but cannot undo preparation. -/
theorem VotedAt.ingest {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (o : Object p.n) (ds : List (Item p.n × Nat)) : VotedAt (ingest L o ds) lo := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · rename_i m hm
    split
    · let U : Local ep p := {L with
        seen := o :: L.seen, relay := if o.auth = .none then L.relay else o :: L.relay}
      have hu := onMessage_queue (L := U) m h.2.2 h.2.1
      exact ⟨h.1.trans hu.1.1, hu.1.2, hu.2⟩
    · exact h
  · split
    · refine ⟨h.1, h.2.1, ?_⟩
      intro c hc a ha
      exact h.2.2 c (by simpa only [transition, Goldilocks.Node.onAttestation,
        List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil] using hc) a ha
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hu := onBlock_queue (L := U) B h.2.2 h.2.1
        have hw : VotedAt W lo := ⟨h.1.trans hu.1.1, hu.1.2, hu.2⟩
        change VotedAt (if W.node.fg.blocks B.root = some B then _ else W) lo
        split <;> exact hw
      · exact h
    · exact h

/-- Builder release queues no HEAD and preserves the preparation guard. -/
theorem VotedAt.release {L : Local ep p} {lo : Int} (h : VotedAt L lo) :
    VotedAt (release L) lo := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · exact ⟨h.1, h.2.1, queuedHeads_append h.2.2 rfl le_rfl rfl (by
      intro c hc a ha
      obtain rfl := List.mem_singleton.mp hc
      cases ha)⟩

/-- Observing a local sample cannot roll back preparation. -/
theorem VotedAt.observation {L : Local ep p} {lo : Int} (h : VotedAt L lo) (sample : SampleObs) :
    VotedAt (publish L none (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample)))
      lo := by
  obtain ⟨⟨hl, hh⟩, hq⟩ := onMessage_queue (.observation sample) h.2.2 h.2.1
  exact ⟨h.1.trans hl, hh, hq⟩

private theorem VotedAt.retry (k : Nat) {L : Local ep p} {lo : Int} (h : VotedAt L lo) :
    VotedAt (retry k L) lo := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    rw [Family.retry]
    split
    · exact h
    · rename_i e he
      have hu : VotedAt {L with pending := L.pending.erase e} lo := h
      exact ih ((hu.ingest _ _).release)

private theorem VotedAt.process {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (o : Object p.n) (ds : List (Item p.n × Nat)) : VotedAt (process L o ds) lo := by
  unfold Family.process
  have hR := h.noteProposals o.parts ds
  apply List.foldlRecOn (motive := fun U => VotedAt U lo) _ _ hR
  intro U hu x hx
  exact ((hu.ingest x ds).release).retry _

private theorem VotedAt.recordOwn {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (o : Object p.n) (ds : List (Item p.n × Nat)) : VotedAt (recordOwn L o ds) lo := by
  let R := Family.noteProposals L [o] ds
  let W := Family.release (Family.ingest R o ds)
  have hR := h.noteProposals [o] ds
  have hu : VotedAt (Family.retry (if L.atTick then 0 else W.pending.length) W) lo :=
    ((hR.ingest o ds).release).retry _
  unfold Family.recordOwn
  dsimp only
  split
  · generalize hU : Family.retry (if L.atTick then 0 else W.pending.length) W = U at hu ⊢
    split
    · rename_i e hm ha
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      let S := publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hs := onMessage_queue (L := U) m hu.2.2 hu.2.1
      exact VotedAt.retry (if L.atTick then 0 else S.pending.length) (L := S)
        ⟨hu.1.trans hs.1.1, hs.1.2, hs.2⟩
    · exact hu
  · exact hu

/-- Recording an actual wire object preserves the queue invariant and can only
advance the vote guard within the current slot, including on an own sample's retry. -/
theorem recordOwn_queuedHeads {L : Local ep p} (h : QueuedHeads L)
    (hv : L.node.ac.voted ≤ (params L).slot L.time) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    let U := recordOwn L o ds
    L.node.ac.voted ≤ U.node.ac.voted ∧ U.node.ac.voted ≤ (params U).slot U.time ∧ QueuedHeads U :=
  VotedAt.recordOwn ⟨le_rfl, hv, h⟩ o ds

private theorem forwarded_noHead (fs : List (Forward p.n)) :
    ∀ c ∈ fs.map forwardCandidate, ∀ a : HeadVote p.n, c.1 ≠ .data (.ac (.head a)) := by
  intro c hc a ha
  obtain ⟨⟨t, _ | m, cs⟩, -, rfl⟩ := List.mem_map.mp hc <;> cases ha

private theorem emitted_from_queue {L : Local ep p} {lo : Int} (h : VotedAt L lo) :
    VotedAt {L with outbox := [], forwards := []} lo ∧
      ∀ c ∈ L.outbox ++ L.forwards.map forwardCandidate, ∀ a : HeadVote p.n,
      c.1 = .data (.ac (.head a)) → (a.slot : Int) ≤ L.node.ac.voted :=
  ⟨⟨h.1, h.2.1, fun _ hc => (List.not_mem_nil hc).elim⟩, fun c hc a ha =>
    (List.mem_append.mp hc).elim (fun hc => (h.2.2 c hc a ha).2)
      (fun hc => (forwarded_noHead _ c hc a ha).elim)⟩

/-- A clock-aligned duty preserves preparation and accounts for its HEAD candidates. -/
theorem VotedAt.act {L : Local ep p} {lo : Int} (h : VotedAt L lo) (d : Duty)
    (ht : ∀ t, d = .receive t → (params L).slot L.time ≤ (params L).slot t)
    (htick : ∀ t, d = .tick t → t = L.time) :
    let U := Family.act L d
    VotedAt U.1 lo ∧ ∀ c ∈ U.2, ∀ a : HeadVote p.n,
      c.1 = .data (.ac (.head a)) → (a.slot : Int) ≤ U.1.node.ac.voted := by
  classical
  cases d with
  | receive t =>
    let S : Local ep p := {L with time := t, inbox := []}
    have hs : VotedAt S lo := ⟨h.1, h.2.1.trans (Int.ofNat_le.mpr (ht t rfl)), h.2.2⟩
    let U := L.inbox.foldl (fun u (o, ds) => Family.process u o ds) S
    have hu : VotedAt U lo := List.foldlRecOn (motive := fun U => VotedAt U lo) _ _ hs
      (fun _ hw e _ => hw.process e.1 e.2)
    exact emitted_from_queue hu
  | tick t =>
    obtain rfl := htick t rfl
    let r := Goldilocks.Node.acCall L.key L.node L.time .tick
    let U := publish L none (r.1, [r.2])
    have hstep := AC.tick_votedStep (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) L.time L.key h.2.1
    have hq : QueuedHeads U := transition_queue (r.1, [r.2]) h.2.2 hstep.1 (by
      intro l hl e he a hm
      have hl' := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
      subst l
      obtain ⟨hk, _, ha⟩ := hstep.2.2.1 e he a hm
      exact ⟨hk, ha.ge⟩)
    exact emitted_from_queue (L := U) ⟨h.1.trans hstep.1, hstep.2.1, hq⟩
  | propose s =>
    have hproposal : (Goldilocks.Node.acProposal L.node L.time).1.ac.voted = L.node.ac.voted := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.voted = _
      unfold AC.proposal
      dsimp only
      split <;> rfl
    unfold Family.act
    dsimp only
    split <;> refine ⟨⟨h.1.trans hproposal.ge, hproposal.le.trans h.2.1, ?_⟩, ?_⟩
    · intro c hc a ha; exact ⟨(h.2.2 c hc a ha).1, hproposal.symm ▸ (h.2.2 c hc a ha).2⟩
    · intro c hc; cases hc
    · intro c hc a ha; exact ⟨(h.2.2 c hc a ha).1, hproposal.symm ▸ (h.2.2 c hc a ha).2⟩
    · intro c hc a ha; obtain rfl := List.mem_singleton.mp hc; cases ha
  | offer s =>
    unfold Family.act
    dsimp only
    split
    · exact ⟨h, by intro c hc a ha; obtain rfl := List.mem_singleton.mp hc; cases ha⟩
    · exact ⟨h, by intro c hc; cases hc⟩
  | release => exact emitted_from_queue h.release
  | retry => exact emitted_from_queue (h.retry _)
  | attest =>
    unfold Family.act
    dsimp only
    split
    · exact ⟨h, by intro c hc; cases hc⟩
    split
    · exact ⟨h, by intro c hc; cases hc⟩
    · split
      · exact ⟨h, by intro c hc; cases hc⟩
      · exact ⟨h, by intro c hc a ha; obtain rfl := List.mem_singleton.mp hc; cases ha⟩

/-! ## Fresh HEADs

From one local state to a later one, the queued HEADs are the earlier ones or new ones; the new
ballots are slot-distinct, with slots strictly above the earlier guard and at most the later one.
So no two HEADs a node ever queues name the same slot unless they are the same ballot. -/

/-- `a` is the ballot of a HEAD candidate in `cs`. -/
def headIn (cs : List (Candidate p.n)) (a : HeadVote p.n) : Prop :=
  ∃ c ∈ cs, c.1 = .data (.ac (.head a))

theorem headIn_append {cs ds : List (Candidate p.n)} {a : HeadVote p.n} :
    headIn (cs ++ ds) a ↔ headIn cs a ∨ headIn ds a := by
  constructor
  · rintro ⟨c, hc, h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, List.mem_append_left _ hc, h⟩
    · exact ⟨c, List.mem_append_right _ hc, h⟩

private def Fresh (L U : Local ep p) : Prop :=
  ∃ N : HeadVote p.n → Prop, L.node.ac.voted ≤ U.node.ac.voted ∧
    (∀ a, headIn U.outbox a → headIn L.outbox a ∨ N a) ∧
    (∀ a, N a → L.node.ac.voted < a.slot ∧ (a.slot : Int) ≤ U.node.ac.voted) ∧
    ∀ a b, N a → N b → a.slot = b.slot → a = b

private theorem Fresh.of_eq {L U : Local ep p} (hv : U.node.ac.voted = L.node.ac.voted)
    (ho : ∀ a, headIn U.outbox a → headIn L.outbox a) : Fresh L U :=
  ⟨fun _ => False, hv.ge, fun a h => Or.inl (ho a h), fun _ h => h.elim, fun _ _ h => h.elim⟩

private theorem Fresh.refl (L : Local ep p) : Fresh L L := Fresh.of_eq rfl fun _ h => h

private theorem Fresh.trans {L M U : Local ep p} (h₁ : Fresh L M) (h₂ : Fresh M U) :
    Fresh L U := by
  obtain ⟨N₁, hv₁, ho₁, hb₁, hd₁⟩ := h₁
  obtain ⟨N₂, hv₂, ho₂, hb₂, hd₂⟩ := h₂
  refine ⟨fun a => N₁ a ∨ N₂ a, hv₁.trans hv₂, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rcases ho₂ a ha with ha | ha
    · rcases ho₁ a ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)
  · rcases ha with ha | ha
    · exact ⟨(hb₁ a ha).1, (hb₁ a ha).2.trans hv₂⟩
    · exact ⟨lt_of_le_of_lt hv₁ (hb₂ a ha).1, (hb₂ a ha).2⟩
  · rintro a b (ha | ha) (hb | hb) hs
    · exact hd₁ a b ha hb hs
    · have := (hb₁ a ha).2; have := (hb₂ b hb).1; omega
    · have := (hb₂ a ha).1; have := (hb₁ b hb).2; omega
    · exact hd₂ a b ha hb hs

private theorem Fresh.flush (U : Local ep p) :
    Fresh U {({U with outbox := [], forwards := []} : Local ep p) with
      outbox := [] ++ (U.outbox ++ U.forwards.map forwardCandidate)} :=
  Fresh.of_eq rfl fun a ha => by
    change headIn ([] ++ (U.outbox ++ U.forwards.map forwardCandidate)) a at ha
    rw [List.nil_append] at ha
    exact (headIn_append.mp ha).resolve_right fun ⟨c, hc, hca⟩ =>
      forwarded_noHead _ c hc a hca

private theorem Fresh.append_noHead {L U : Local ep p} (hv : U.node.ac.voted = L.node.ac.voted)
    {cs : List (Candidate p.n)} (ho : U.outbox = L.outbox ++ cs) (hc : ∀ a, ¬ headIn cs a) :
    Fresh L U :=
  Fresh.of_eq hv fun a ha => by
    rw [ho] at ha
    exact (headIn_append.mp ha).resolve_right (hc a)

private theorem fresh_of_votedStep {L : Local ep p} {s : Nat} {A : State p.n}
    {out : State p.n × List (AC.Em (params L))}
    (hs : AC.VotedStep (params L) L.key s A out) (hA : A.voted = L.node.ac.voted)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : r.1.ac.voted = out.1.voted)
    (hcuts : ∀ l, .ac l ∈ r.2 → l.emits = out.2) : Fresh L (transition L r) := by
  obtain ⟨h1, -, h3, h4⟩ := hs
  refine ⟨fun a => ∃ e ∈ out.2, e.msg = .head a, ?_, fun a ha => ?_, ?_, ?_⟩
  · change L.node.ac.voted ≤ r.1.ac.voted
    rw [hr, ← hA]; exact h1
  · change headIn (L.outbox ++ _) a at ha
    rcases headIn_append.mp ha with ha | ⟨c, hc, ha⟩
    · exact Or.inl ha
    · right
      obtain ⟨cut, hcut, hc⟩ := List.mem_flatMap.mp hc
      cases cut with
      | fg _ => cases hc
      | ac l =>
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        have hm : e.msg = .head a := by injection ha with ha; injection ha
        exact ⟨e, hcuts l hcut ▸ he, hm⟩
  · rintro a ⟨e, he, hm⟩
    refine ⟨hA ▸ (h4 e he a hm).1, ?_⟩
    change (a.slot : Int) ≤ r.1.ac.voted
    rw [hr]; exact (h3 e he a hm).2.2.ge
  · rintro a b ⟨e, he, hm⟩ ⟨e', he', hm'⟩ -
    exact ((h4 e he a hm).2 e' he' b hm').symm

private theorem onMessage_fresh {L : Local ep p} (m : Message p.n)
    (hv : L.node.ac.voted ≤ (params L).slot L.time) :
    Fresh L (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  fresh_of_votedStep (AC.message_votedStep (params L) L.node.ac (Goldilocks.Node.frame L.node)
    L.time L.key m hv) rfl _ rfl (by
      intro l hl
      have hl' := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
      subst l
      rfl)

private theorem onBlock_fresh {L : Local ep p} (B : Beacon p.n)
    (hv : L.node.ac.voted ≤ (params L).slot L.time) :
    Fresh L (transition L (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  unfold Goldilocks.Node.onBlock
  split
  · exact Fresh.append_noHead rfl (cs := []) (by simp [transition])
      (fun _ h => by cases h; simp_all)
  split
  · exact Fresh.append_noHead rfl (cs := []) (by simp [transition]) (fun _ ⟨_, h, _⟩ => by cases h)
  · rename_i fg hfg
    let Φ := Goldilocks.Node.frame {L.node with fg := fg}
    exact fresh_of_votedStep (AC.block_votedStep (params L) L.node.ac Φ L.time L.key B hv) rfl _
      rfl (by
        intro l hl
        rcases List.mem_cons.mp hl with hbad | hl
        · cases hbad
        have hl' := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
        subst l
        rfl)

private theorem fresh_ingest {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (o : Object p.n) (ds : List (Item p.n × Nat)) : Fresh L (ingest L o ds) := by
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
  · exact .of_eq rfl fun _ h => h
  split
  · rename_i m hm
    split
    · let U : Local ep p := {L with
        seen := o :: L.seen, relay := if o.auth = .none then L.relay else o :: L.relay}
      exact onMessage_fresh (L := U) m h.2.1
    · exact .of_eq rfl fun _ h => h
  · split
    · refine .of_eq rfl fun a ⟨c, hc, hca⟩ => ⟨c, ?_, hca⟩
      simpa only [transition, Goldilocks.Node.onAttestation, List.flatMap_cons, List.flatMap_nil,
        List.nil_append, List.append_nil] using hc
    · exact .of_eq rfl fun _ h => h
  · exact .of_eq rfl fun _ h => h
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : Fresh L W := onBlock_fresh (L := U) B h.2.1
        change Fresh L (if W.node.fg.blocks B.root = some B then _ else W)
        split
        · exact hw.trans (.of_eq rfl fun _ h => h)
        · exact hw
      · exact .of_eq rfl fun _ h => h
    · exact .of_eq rfl fun _ h => h

private theorem fresh_release (L : Local ep p) : Fresh L (release L) := by
  unfold Family.release
  dsimp only
  split
  · exact .of_eq rfl fun _ h => h
  · exact Fresh.append_noHead rfl rfl (fun a ⟨c, hc, hca⟩ => by
      obtain rfl := List.mem_singleton.mp hc
      cases hca)

private theorem fresh_retry (k : Nat) {L : Local ep p} {lo : Int} (h : VotedAt L lo) :
    Fresh L (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact .refl _
  | succ k ih =>
    rw [Family.retry]
    split
    · exact .refl _
    · rename_i e he
      have hu : VotedAt {L with pending := L.pending.erase e} lo := h
      exact ((Fresh.of_eq (U := {L with pending := L.pending.erase e}) rfl fun _ h => h).trans
        (fresh_ingest hu _ _)).trans ((fresh_release _).trans (ih ((hu.ingest _ _).release)))

private theorem fresh_process {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (o : Object p.n) (ds : List (Item p.n × Nat)) : Fresh L (process L o ds) := by
  unfold Family.process
  have hR := h.noteProposals o.parts ds
  refine (List.foldlRecOn (motive := fun U => VotedAt U lo ∧ Fresh L U) _ _
    ⟨hR, .of_eq rfl fun _ h => h⟩ ?_).2
  intro U hu x _
  exact ⟨((hu.1.ingest x ds).release).retry _, hu.2.trans ((fresh_ingest hu.1 x ds).trans
    ((fresh_release _).trans (fresh_retry _ ((hu.1.ingest x ds).release))))⟩

private theorem fresh_recordOwn {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (o : Object p.n) (ds : List (Item p.n × Nat)) : Fresh L (recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let W := Family.release (Family.ingest R o ds)
  have hR := h.noteProposals [o] ds
  have hW : VotedAt W lo := (hR.ingest o ds).release
  have hu : VotedAt (Family.retry (if L.atTick then 0 else W.pending.length) W) lo := hW.retry _
  have hf : Fresh L (Family.retry (if L.atTick then 0 else W.pending.length) W) :=
    ((Fresh.of_eq (U := R) rfl fun _ h => h).trans (fresh_ingest hR o ds)).trans
      ((fresh_release _).trans (fresh_retry _ hW))
  unfold Family.recordOwn
  dsimp only
  split
  · generalize hU : Family.retry (if L.atTick then 0 else W.pending.length) W = U at hu hf ⊢
    split
    · rename_i e hm ha
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      let S := publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hs := onMessage_queue (L := U) m hu.2.2 hu.2.1
      exact (hf.trans (onMessage_fresh (L := U) m hu.2.1)).trans
        (fresh_retry (if L.atTick then 0 else S.pending.length) (L := S)
          ⟨hu.1.trans hs.1.1, hs.1.2, hs.2⟩)
    · exact hf
  · exact hf

/-- A duty: the HEADs it leaves queued or hands to the engine are earlier queued ones or fresh. -/
private theorem fresh_act {L : Local ep p} {lo : Int} (h : VotedAt L lo) (d : Duty)
    (ht : ∀ t, d = .receive t → (params L).slot L.time ≤ (params L).slot t)
    (htick : ∀ t, d = .tick t → t = L.time) :
    Fresh L {(Family.act L d).1 with
      outbox := (Family.act L d).1.outbox ++ (Family.act L d).2} := by
  classical
  cases d with
  | receive t =>
    let S : Local ep p := {L with time := t, inbox := []}
    have hs : VotedAt S lo := ⟨h.1, h.2.1.trans (Int.ofNat_le.mpr (ht t rfl)), h.2.2⟩
    let U := L.inbox.foldl (fun u (o, ds) => Family.process u o ds) S
    have hu : VotedAt U lo ∧ Fresh S U := List.foldlRecOn
      (motive := fun U => VotedAt U lo ∧ Fresh S U) _ _ ⟨hs, .refl _⟩
      (fun _ hw e _ => ⟨hw.1.process e.1 e.2, hw.2.trans (fresh_process hw.1 e.1 e.2)⟩)
    exact ((Fresh.of_eq (U := S) rfl fun _ h => h).trans hu.2).trans (Fresh.flush U)
  | tick t =>
    obtain rfl := htick t rfl
    let r := Goldilocks.Node.acCall L.key L.node L.time .tick
    let U := publish L none (r.1, [r.2])
    have hstep := AC.tick_votedStep (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) L.time L.key h.2.1
    have hU : Fresh L U := fresh_of_votedStep hstep rfl (r.1, [r.2]) rfl (by
      intro l hl
      have hl' := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
      subst l
      rfl)
    exact hU.trans (Fresh.flush U)
  | propose s =>
    have hproposal : (Goldilocks.Node.acProposal L.node L.time).1.ac.voted = L.node.ac.voted := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.voted = _
      unfold AC.proposal
      dsimp only
      split <;> rfl
    unfold Family.act
    dsimp only
    split
    · exact Fresh.append_noHead hproposal rfl (fun _ ⟨_, hc, _⟩ => by cases hc)
    · exact Fresh.append_noHead hproposal rfl (fun a ⟨c, hc, hca⟩ => by
        obtain rfl := List.mem_singleton.mp hc
        cases hca)
  | offer s =>
    generalize hX : Family.act L (.offer s) = X
    unfold Family.act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · exact Fresh.append_noHead rfl rfl (fun a ⟨c, hc, hca⟩ => by
        obtain rfl := List.mem_singleton.mp hc
        cases hca)
    · exact Fresh.append_noHead rfl rfl (fun _ ⟨_, hc, _⟩ => by cases hc)
  | release => exact (fresh_release L).trans (Fresh.flush _)
  | retry => exact (fresh_retry _ h).trans (Fresh.flush _)
  | attest =>
    generalize hX : Family.act L .attest = X
    unfold Family.act at hX
    dsimp only at hX
    split at hX
    · subst hX; exact Fresh.append_noHead rfl rfl (fun _ ⟨_, hc, _⟩ => by cases hc)
    split at hX
    · subst hX; exact Fresh.append_noHead rfl rfl (fun _ ⟨_, hc, _⟩ => by cases hc)
    · split at hX <;> subst hX
      · exact Fresh.append_noHead rfl rfl (fun _ ⟨_, hc, _⟩ => by cases hc)
      · exact Fresh.append_noHead rfl rfl (fun a ⟨c, hc, hca⟩ => by
          obtain rfl := List.mem_singleton.mp hc
          cases hca)

/-- `a` is the ballot of a HEAD object among `os`. -/
private def RelHead (os : List (Object p.n)) (a : HeadVote p.n) : Prop :=
  ∃ o ∈ os, o.msg = .data (.ac (.head a))

/-- From `L` to `U`, releasing `os`: every HEAD queued at `U` or released in `os` was queued at
`L` or is fresh. -/
private def FreshOut (L U : Local ep p) (os : List (Object p.n)) : Prop :=
  ∃ N : HeadVote p.n → Prop, L.node.ac.voted ≤ U.node.ac.voted ∧
    (∀ a, headIn U.outbox a ∨ RelHead os a → headIn L.outbox a ∨ N a) ∧
    (∀ a, N a → L.node.ac.voted < a.slot ∧ (a.slot : Int) ≤ U.node.ac.voted) ∧
    ∀ a b, N a → N b → a.slot = b.slot → a = b

private theorem Fresh.toOut {L U : Local ep p} (h : Fresh L U) : FreshOut L U [] := by
  obtain ⟨N, hv, ho, hb, hd⟩ := h
  exact ⟨N, hv, fun a ha => ha.elim (ho a) (fun ⟨_, h, _⟩ => by cases h), hb, hd⟩

private theorem FreshOut.trans {L M U : Local ep p} {os os' : List (Object p.n)}
    (h₁ : FreshOut L M os) (h₂ : FreshOut M U os') : FreshOut L U (os ++ os') := by
  obtain ⟨N₁, hv₁, ho₁, hb₁, hd₁⟩ := h₁
  obtain ⟨N₂, hv₂, ho₂, hb₂, hd₂⟩ := h₂
  refine ⟨fun a => N₁ a ∨ N₂ a, hv₁.trans hv₂, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have hM : ∀ {a}, headIn M.outbox a ∨ N₂ a → headIn L.outbox a ∨ N₁ a ∨ N₂ a := by
      rintro a (ha | ha)
      · rcases ho₁ a (Or.inl ha) with ha | ha
        · exact Or.inl ha
        · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ha)
    rcases ha with ha | ⟨o, ho, hm⟩
    · exact hM (ho₂ a (Or.inl ha))
    · rcases List.mem_append.mp ho with ho | ho
      · rcases ho₁ a (Or.inr ⟨o, ho, hm⟩) with ha | ha
        · exact Or.inl ha
        · exact Or.inr (Or.inl ha)
      · exact hM (ho₂ a (Or.inr ⟨o, ho, hm⟩))
  · rcases ha with ha | ha
    · exact ⟨(hb₁ a ha).1, (hb₁ a ha).2.trans hv₂⟩
    · exact ⟨lt_of_le_of_lt hv₁ (hb₂ a ha).1, (hb₂ a ha).2⟩
  · rintro a b (ha | ha) (hb | hb) hs
    · exact hd₁ a b ha hb hs
    · have := (hb₁ a ha).2; have := (hb₂ b hb).1; omega
    · have := (hb₂ a ha).1; have := (hb₁ b hb).2; omega
    · exact hd₂ a b ha hb hs

private theorem Fresh.trans_out {L M U : Local ep p} {os : List (Object p.n)}
    (h₁ : Fresh L M) (h₂ : FreshOut M U os) : FreshOut L U os :=
  List.nil_append os ▸ h₁.toOut.trans h₂

section Engine

variable {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

private noncomputable abbrev Proto := protoOf (epbsFamily ep) r.1

private def ReleasedHeads (os : List (Object p.n)) (bound : Int) : Prop :=
  ∀ o ∈ os, ∀ a : HeadVote p.n, o.msg = .data (.ac (.head a)) →
    authentic o (.head a) → (a.slot : Int) ≤ bound

private theorem releaseAll_voted (v : V) (nd : Model.Node (Proto r))
    (cs : List (Object (Fintype.card V))) {lo : Int} (h : VotedAt nd.st lo) :
    VotedAt (releaseAll (Proto r) r.2.hash (r.2.ownKey v) nd cs).1.st lo :=
  releaseAll_invariant (P := Proto r) (VotedAt · lo) _ _ _ _
    (fun s o ds _ hs => VotedAt.recordOwn (L := s) hs o ds) h

private theorem releaseAll_anchor (v : V) (nd : Model.Node (Proto r))
    (cs : List (Object (Fintype.card V))) :
    anchor (releaseAll (Proto r) r.2.hash (r.2.ownKey v) nd cs).1.st = anchor nd.st :=
  releaseAll_invariant (P := Proto r) (fun U => anchor U = anchor nd.st) _ _ _ _
    (fun s o ds _ hs => (recordOwn_key_time s o ds).trans hs) rfl

private theorem dutyStep_anchor (hv : (epbsSystem ep V).Valid r)
    (v : V) (nd : Model.Node (Proto r)) (d : Duty) :
    anchor (r.2.dutyStep v nd d).1.st = (nd.st.key, match d with
      | .receive t => t | _ => nd.st.time) := by
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  split
  · exact (releaseAll_anchor r v _ _).trans (act_key_time nd.st d)
  · rename_i hn
    cases d <;> try rfl
    exfalso
    apply hn
    have hs := hv.selValid (.localDuty : Role)
    change r.2.sel .localDuty = Finset.univ at hs
    exact hs.symm ▸ Finset.mem_univ _

private theorem dutyStep_voted (v : V) (nd : Model.Node (Proto r)) (d : Duty)
    {lo : Int} (h : VotedAt nd.st lo)
    (ht : ∀ t, d = .receive t → (params nd.st).slot nd.st.time ≤ (params nd.st).slot t)
    (htick : ∀ t, d = .tick t → t = nd.st.time) :
    let post := r.2.dutyStep v nd d
    VotedAt post.1.st lo ∧ ReleasedHeads post.2 post.1.st.node.ac.voted := by
  dsimp only
  by_cases hk : r.2.ownKey v ∈ r.2.sel ((Proto r).role d)
  · let U := Family.act nd.st d
    let start : Model.Node (Proto r) := ⟨U.1, nd.seen⟩
    let cs := r.2.signedCandidate v d U.2
    let post := releaseAll (Proto r) r.2.hash (r.2.ownKey v) start cs
    have heq : r.2.dutyStep v nd d = post := by
      rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hk]
      rfl
    suffices VotedAt post.1.st lo ∧ ReleasedHeads post.2 post.1.st.node.ac.voted from
      heq.symm ▸ this
    obtain ⟨hu, hc⟩ := h.act d ht htick
    have hv : VotedAt post.1.st U.1.node.ac.voted :=
      releaseAll_voted r v start cs ⟨le_rfl, hu.2.1, hu.2.2⟩
    refine ⟨⟨hu.1.trans hv.1, hv.2⟩, ?_⟩
    intro o ho a ha _
    obtain ⟨m, parts, hm, _, _, rfl⟩ := (r.2.mem_signedCandidate).mp
      (releaseAll_subset r.2.hash (r.2.ownKey v) start cs o ho)
    exact (hc (m, parts) hm a ha).trans hv.1
  · have heq : r.2.dutyStep v nd d = (nd, []) := by
      rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_right hk]
    exact heq.symm ▸ (show VotedAt nd.st lo ∧ ReleasedHeads [] nd.st.node.ac.voted from
      ⟨h, fun _ ho => (List.not_mem_nil ho).elim⟩)

private theorem runDuties_voted (hv : (epbsSystem ep V).Valid r) (v : V)
    (nd : Model.Node (Proto r)) (ds : List Duty) {lo : Int} {t : Time}
    (h : VotedAt nd.st lo) (ht : nd.st.time = t)
    (htick : ∀ u, .tick u ∈ ds → u = t) (hrecv : ∀ u, .receive u ∈ ds → u = t) :
    let post := r.2.runDuties v nd ds
    anchor post.1.st = anchor nd.st ∧ VotedAt post.1.st lo ∧
      ReleasedHeads post.2 post.1.st.node.ac.voted := by
  dsimp only
  induction ds generalizing nd lo with
  | nil => exact ⟨rfl, h, fun _ ho => (List.not_mem_nil ho).elim⟩
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    obtain ⟨hd, hout⟩ := dutyStep_voted r v nd d h
      (by rintro u rfl; rw [hrecv u List.mem_cons_self, ht])
      (by rintro u rfl; exact (htick u List.mem_cons_self).trans ht.symm)
    have ha : anchor (r.2.dutyStep v nd d).1.st = anchor nd.st := by
      rw [dutyStep_anchor r hv]
      cases d <;> try rfl
      rename_i u
      exact congrArg (fun x => (nd.st.key, x)) ((hrecv u List.mem_cons_self).trans ht.symm)
    have ht' := (congrArg Prod.snd ha).trans ht
    obtain ⟨hda, hvoted, hreleases⟩ := ih _ (lo := (r.2.dutyStep v nd d).1.st.node.ac.voted)
      ⟨le_rfl, hd.2⟩ ht' (fun u hu => htick u (List.mem_cons_of_mem _ hu))
      (fun u hu => hrecv u (List.mem_cons_of_mem _ hu))
    exact ⟨hda.trans ha, ⟨hd.1.trans hvoted.1, hvoted.2⟩, fun o ho a hm ha =>
      (List.mem_append.mp ho).elim (fun hl => (hout o hl a hm ha).trans hvoted.1)
        (fun hr => hreleases o hr a hm ha)⟩

private theorem gossip_voted (v : V) (nd : Model.Node (Proto r)) (t : Time)
    {lo : Int} {os : List (Proto r).Object} (h : VotedAt nd.st lo)
    (hout : ReleasedHeads os nd.st.node.ac.voted) :
    let g := releaseAll (Proto r) r.2.hash (r.2.ownKey v) nd (gossipCandidates (Proto r) nd.st t)
    anchor g.1.st = anchor nd.st ∧ VotedAt g.1.st lo ∧
      ReleasedHeads (os ++ g.2) g.1.st.node.ac.voted := by
  dsimp only
  have hg := releaseAll_voted r v nd (gossipCandidates (Proto r) nd.st t)
    (lo := nd.st.node.ac.voted) ⟨le_rfl, h.2⟩
  refine ⟨releaseAll_anchor r v _ _, ⟨h.1.trans hg.1, hg.2⟩, ?_⟩
  intro o ho a hm ha
  rcases List.mem_append.mp ho with ho | ho
  · exact (hout o ho a hm ha).trans hg.1
  · obtain ⟨_, _, rfl⟩ := mem_gossipCandidates.mp
      (releaseAll_subset (P := Proto r) r.2.hash (r.2.ownKey v) nd _ o ho)
    cases ha

private theorem tick_voted (hv : (epbsSystem ep V).Valid r) (v : V)
    (nd : Model.Node (Proto r)) (t : Time) {lo : Int} (h : VotedAt nd.st lo)
    (ht : (params nd.st).slot nd.st.time ≤ (params nd.st).slot t) :
    let post := r.2.tick nd v t
    anchor post.1.st = (nd.st.key, t) ∧ VotedAt post.1.st lo ∧
      ReleasedHeads post.2 post.1.st.node.ac.voted := by
  dsimp only
  let start : Model.Node (Proto r) := ⟨(Proto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  have hs : VotedAt start.st lo := ⟨h.1, h.2.1.trans (Int.ofNat_le.mpr ht), h.2.2⟩
  cases hw : r.1.awake v t
  · rw (config := {transparency := .default}) [r.2.tick_of_asleep _ _ _ hw]
    exact ⟨rfl, hs, fun _ ho => (List.not_mem_nil ho).elim⟩
  · rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ hw]
    have htimes : ∀ {d : Duty}, d ∈ (Proto r).duties t →
        (∀ u, d = .tick u → u = t) ∧ (∀ u, d = .receive u → u = t) := by
      intro d hd
      change d ∈ [.tick t] ++ (if _ then [.propose _] else []) ++
        (if _ then [.offer _] else []) ++ [.receive t, .release, .attest, .retry] at hd
      split at hd <;> split at hd <;> simp_all <;> grind
    obtain ⟨ha, hp, ho⟩ := runDuties_voted r hv v start ((Proto r).duties t) hs rfl
      (fun u hu => (htimes hu).1 u rfl) (fun u hu => (htimes hu).2 u rfl)
    obtain ⟨hg, hv', hr⟩ := gossip_voted r v _ t hp ho
    exact ⟨hg.trans ha, hv', hr⟩

private theorem deliver_voted (hv : (epbsSystem ep V).Valid r) (v : V)
    (nd : Model.Node (Proto r)) (o : (Proto r).Object) (t : Time)
    {lo : Int} (h : VotedAt nd.st lo)
    (ht : (params nd.st).slot nd.st.time ≤ (params nd.st).slot t) :
    let post := r.2.deliver nd v o t
    anchor post.1.st = (nd.st.key, t) ∧ VotedAt post.1.st lo ∧
      ReleasedHeads post.2 post.1.st.node.ac.voted := by
  dsimp only
  let start : Model.Node (Proto r) :=
    ⟨(Proto r).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
  let recv := r.2.dutyStep v start (.receive t)
  have ha : anchor recv.1.st = (nd.st.key, t) := dutyStep_anchor r hv v start (.receive t)
  obtain ⟨hp, ho⟩ := dutyStep_voted r v start (.receive t) h
    (by intro u hu; obtain rfl := Duty.receive.inj hu; exact ht) (by intro u hu; cases hu)
  obtain ⟨hb, hpost, hout⟩ := runDuties_voted r hv v recv.1 [.release]
    (lo := recv.1.st.node.ac.voted) ⟨le_rfl, hp.2⟩ (congrArg Prod.snd ha)
    (by simp) (by simp)
  have hab : ReleasedHeads (recv.2 ++ (r.2.runDuties v recv.1 [.release]).2)
      (r.2.runDuties v recv.1 [.release]).1.st.node.ac.voted := by
    intro x hx a hm hAuth
    exact (List.mem_append.mp hx).elim (fun h => (ho x h a hm hAuth).trans hpost.1)
      (fun h => hout x h a hm hAuth)
  obtain ⟨hg, hv', hrel⟩ := gossip_voted r v _ t ⟨hp.1.trans hpost.1, hpost.2⟩ hab
  have hr : r.2.runDuties v start ((Proto r).deliverDuties t) =
      ((r.2.runDuties v recv.1 [.release]).1, recv.2 ++ (r.2.runDuties v recv.1 [.release]).2) :=
    r.2.runDuties_cons v start (.receive t) [.release]
  unfold Run.deliver
  change (let post := r.2.runDuties v start ((Proto r).deliverDuties t); _)
  rw (config := {transparency := .default}) [hr]
  exact ⟨hg.trans (hb.trans ha), hv', hrel⟩

private theorem releaseAll_fresh (v : V) (nd : Model.Node (Proto r))
    (cs : List (Object (Fintype.card V))) {lo : Int} (h : VotedAt nd.st lo) :
    Fresh nd.st (releaseAll (Proto r) r.2.hash (r.2.ownKey v) nd cs).1.st :=
  (releaseAll_invariant (P := Proto r) (fun U => VotedAt U lo ∧ Fresh nd.st U) _ _ _ _
    (fun s o ds _ hs => ⟨VotedAt.recordOwn (L := s) hs.1 o ds,
      hs.2.trans (fresh_recordOwn hs.1 o ds)⟩) ⟨h, .refl _⟩).2

private theorem dutyStep_freshOut (v : V) (nd : Model.Node (Proto r)) (d : Duty)
    {lo : Int} (h : VotedAt nd.st lo)
    (ht : ∀ t, d = .receive t → (params nd.st).slot nd.st.time ≤ (params nd.st).slot t)
    (htick : ∀ t, d = .tick t → t = nd.st.time) :
    FreshOut nd.st (r.2.dutyStep v nd d).1.st (r.2.dutyStep v nd d).2 := by
  by_cases hk : r.2.ownKey v ∈ r.2.sel ((Proto r).role d)
  · let U := Family.act nd.st d
    let start : Model.Node (Proto r) := ⟨U.1, nd.seen⟩
    let cs := r.2.signedCandidate v d U.2
    let post := releaseAll (Proto r) r.2.hash (r.2.ownKey v) start cs
    have heq : r.2.dutyStep v nd d = post := by
      rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hk]
      rfl
    rw [heq]
    have hA := fresh_act h d ht htick
    have hB := releaseAll_fresh r v start cs (h.act d ht htick).1
    obtain ⟨N₂, hv₂, ho₂, hb₂, hd₂⟩ := hB
    have hM : FreshOut {U.1 with outbox := U.1.outbox ++ U.2} post.1.st post.2 := by
      refine ⟨N₂, hv₂, fun a ha => ?_, hb₂, hd₂⟩
      rcases ha with ha | ⟨o, ho, hm⟩
      · rcases ho₂ a ha with ha | ha
        · exact Or.inl (headIn_append.mpr (Or.inl ha))
        · exact Or.inr ha
      · obtain ⟨m, parts, hmem, _, _, rfl⟩ := (r.2.mem_signedCandidate).mp
          (releaseAll_subset r.2.hash (r.2.ownKey v) start cs o ho)
        exact Or.inl (headIn_append.mpr (Or.inr ⟨(m, parts), hmem, hm⟩))
    exact hA.trans_out hM
  · have heq : r.2.dutyStep v nd d = (nd, []) := by
      rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_right hk]
    rw [heq]
    exact (Fresh.refl _).toOut

private theorem runDuties_freshOut (hv : (epbsSystem ep V).Valid r) (v : V)
    (nd : Model.Node (Proto r)) (ds : List Duty) {lo : Int} {t : Time}
    (h : VotedAt nd.st lo) (ht : nd.st.time = t)
    (htick : ∀ u, .tick u ∈ ds → u = t) (hrecv : ∀ u, .receive u ∈ ds → u = t) :
    FreshOut nd.st (r.2.runDuties v nd ds).1.st (r.2.runDuties v nd ds).2 := by
  induction ds generalizing nd lo with
  | nil =>
    rw (config := {transparency := .default}) [r.2.runDuties_nil]
    exact (Fresh.refl _).toOut
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    have hrecv' : ∀ u, d = .receive u →
        (params nd.st).slot nd.st.time ≤ (params nd.st).slot u := by
      rintro u rfl; rw [hrecv u List.mem_cons_self, ht]
    have htick' : ∀ u, d = .tick u → u = nd.st.time := by
      rintro u rfl; exact (htick u List.mem_cons_self).trans ht.symm
    obtain ⟨hd, -⟩ := dutyStep_voted r v nd d h hrecv' htick'
    have hf := dutyStep_freshOut r v nd d h hrecv' htick'
    have ha : anchor (r.2.dutyStep v nd d).1.st = anchor nd.st := by
      rw [dutyStep_anchor r hv]
      cases d <;> try rfl
      rename_i u
      exact congrArg (fun x => (nd.st.key, x)) ((hrecv u List.mem_cons_self).trans ht.symm)
    have ht' := (congrArg Prod.snd ha).trans ht
    exact hf.trans (ih _ (lo := (r.2.dutyStep v nd d).1.st.node.ac.voted) ⟨le_rfl, hd.2⟩ ht'
      (fun u hu => htick u (List.mem_cons_of_mem _ hu))
      (fun u hu => hrecv u (List.mem_cons_of_mem _ hu)))

private theorem gossip_freshOut (v : V) (nd : Model.Node (Proto r)) (t : Time)
    {lo : Int} (h : VotedAt nd.st lo) :
    let g := releaseAll (Proto r) r.2.hash (r.2.ownKey v) nd (gossipCandidates (Proto r) nd.st t)
    FreshOut nd.st g.1.st g.2 := by
  obtain ⟨N, hv, ho, hb, hd⟩ := releaseAll_fresh r v nd (gossipCandidates (Proto r) nd.st t) h
  refine ⟨N, hv, fun a ha => ?_, hb, hd⟩
  rcases ha with ha | ⟨o, hor, hm⟩
  · exact ho a ha
  · exfalso
    have hc := releaseAll_subset (P := Proto r) r.2.hash (r.2.ownKey v) _ _ o hor
    obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp hc
    change mc ∈ (if nd.st.relay.isEmpty then [] else
      [(Model.Msg.data Wire.Body.forwarded, nd.st.relay)] :
        List (Family.Candidate (Fintype.card V))) at hmc
    split at hmc
    · cases hmc
    · obtain rfl := List.mem_singleton.mp hmc
      cases hm

private theorem tick_freshOut (hv : (epbsSystem ep V).Valid r) (v : V)
    (nd : Model.Node (Proto r)) (t : Time) {lo : Int} (h : VotedAt nd.st lo)
    (ht : (params nd.st).slot nd.st.time ≤ (params nd.st).slot t) :
    FreshOut nd.st (r.2.tick nd v t).1.st (r.2.tick nd v t).2 := by
  let start : Model.Node (Proto r) := ⟨(Proto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  have hs : VotedAt start.st lo := ⟨h.1, h.2.1.trans (Int.ofNat_le.mpr ht), h.2.2⟩
  have h0 : Fresh nd.st start.st := Fresh.of_eq rfl fun _ h => h
  cases hw : r.1.awake v t
  · rw (config := {transparency := .default}) [r.2.tick_of_asleep _ _ _ hw]
    exact h0.toOut
  · rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ hw]
    have htimes : ∀ {d : Duty}, d ∈ (Proto r).duties t →
        (∀ u, d = .tick u → u = t) ∧ (∀ u, d = .receive u → u = t) := by
      intro d hd
      change d ∈ [.tick t] ++ (if _ then [.propose _] else []) ++
        (if _ then [.offer _] else []) ++ [.receive t, .release, .attest, .retry] at hd
      split at hd <;> split at hd <;> simp_all <;> grind
    have hd := runDuties_freshOut r hv v start ((Proto r).duties t) hs rfl
      (fun u hu => (htimes hu).1 u rfl) (fun u hu => (htimes hu).2 u rfl)
    obtain ⟨-, hp, -⟩ := runDuties_voted r hv v start ((Proto r).duties t) hs rfl
      (fun u hu => (htimes hu).1 u rfl) (fun u hu => (htimes hu).2 u rfl)
    have hg := gossip_freshOut r v (r.2.runDuties v start ((Proto r).duties t)).1 t hp
    exact h0.trans_out (hd.trans hg)

private theorem deliver_freshOut (hv : (epbsSystem ep V).Valid r) (v : V)
    (nd : Model.Node (Proto r)) (o : (Proto r).Object) (t : Time)
    {lo : Int} (h : VotedAt nd.st lo)
    (ht : (params nd.st).slot nd.st.time ≤ (params nd.st).slot t) :
    FreshOut nd.st (r.2.deliver nd v o t).1.st (r.2.deliver nd v o t).2 := by
  let start : Model.Node (Proto r) :=
    ⟨(Proto r).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
  have h0 : Fresh nd.st start.st := Fresh.of_eq rfl fun _ h => h
  let recv := r.2.dutyStep v start (.receive t)
  have ha : anchor recv.1.st = (nd.st.key, t) := dutyStep_anchor r hv v start (.receive t)
  have hrecv' : ∀ u, Duty.receive t = .receive u →
      (params start.st).slot start.st.time ≤ (params start.st).slot u := by
    intro u hu; obtain rfl := Duty.receive.inj hu; exact ht
  obtain ⟨hp, -⟩ := dutyStep_voted r v start (.receive t) h hrecv' (by intro u hu; cases hu)
  have h1 := dutyStep_freshOut r v start (.receive t) h hrecv' (by intro u hu; cases hu)
  have h2 := runDuties_freshOut r hv v recv.1 [.release]
    (lo := recv.1.st.node.ac.voted) ⟨le_rfl, hp.2⟩ (congrArg Prod.snd ha) (by simp) (by simp)
  obtain ⟨-, hpost, -⟩ := runDuties_voted r hv v recv.1 [.release]
    (lo := recv.1.st.node.ac.voted) ⟨le_rfl, hp.2⟩ (congrArg Prod.snd ha) (by simp) (by simp)
  have hg := gossip_freshOut r v (r.2.runDuties v recv.1 [.release]).1 t hpost
  have hr : r.2.runDuties v start ((Proto r).deliverDuties t) =
      ((r.2.runDuties v recv.1 [.release]).1, recv.2 ++ (r.2.runDuties v recv.1 [.release]).2) :=
    r.2.runDuties_cons v start (.receive t) [.release]
  unfold Run.deliver
  change FreshOut nd.st (let post := r.2.runDuties v start ((Proto r).deliverDuties t);
    (releaseAll (Proto r) r.2.hash (r.2.ownKey v) post.1
      (gossipCandidates (Proto r) post.1.st t)).1.st)
    (let post := r.2.runDuties v start ((Proto r).deliverDuties t);
      post.2 ++ (releaseAll (Proto r) r.2.hash (r.2.ownKey v) post.1
        (gossipCandidates (Proto r) post.1.st t)).2)
  rw (config := {transparency := .default}) [hr]
  exact h0.trans_out ((h1.trans h2).trans hg)

/-- The HEADs a node has released before cut `i` or still queues. -/
private def HeadsSeen (v : V) (i : Nat) (L : Local ep (pubOf r.1)) (a : HeadVote (Fintype.card V)) :
    Prop :=
  (∃ j < i, ∃ t, r.2.SendsAt v j t ∧ RelHead (r.2.releasesAt j) a) ∨ headIn L.outbox a

/-- No two of the ballots `S` name the same slot, and all are bounded by `bound`. -/
private def HeadsOk (S : HeadVote (Fintype.card V) → Prop) (bound : Int) : Prop :=
  (∀ a, S a → (a.slot : Int) ≤ bound) ∧ ∀ a b, S a → S b → a.slot = b.slot → a = b

private theorem heads_step {v : V} {i : Nat} {L U : Local ep (pubOf r.1)}
    {R : List (Object (Fintype.card V))} (hold : HeadsOk (HeadsSeen r v i L) L.node.ac.voted)
    (hF : FreshOut L U R) (hR : ∀ t, r.2.SendsAt v i t → r.2.releasesAt i = R) :
    HeadsOk (HeadsSeen r v (i + 1) U) U.node.ac.voted := by
  obtain ⟨N, hv, ho, hbd, hd⟩ := hF
  have key : ∀ a, HeadsSeen r v (i + 1) U a → HeadsSeen r v i L a ∨ N a := by
    have fromL : ∀ a, headIn L.outbox a ∨ N a → HeadsSeen r v i L a ∨ N a := by
      rintro a (ha | ha)
      · exact Or.inl (Or.inr ha)
      · exact Or.inr ha
    rintro a (⟨j, hj, t, hs, hrel⟩ | hq)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact Or.inl (Or.inl ⟨j, hj, t, hs, hrel⟩)
      · rw [hR t hs] at hrel
        exact fromL a (ho a (Or.inr hrel))
    · exact fromL a (ho a (Or.inl hq))
  refine ⟨fun a ha => ?_, fun a b ha hb hs => ?_⟩
  · rcases key a ha with ha | ha
    · exact (hold.1 a ha).trans hv
    · exact (hbd a ha).2
  · rcases key a ha with ha | ha <;> rcases key b hb with hb | hb
    · exact hold.2 a b ha hb hs
    · have := hold.1 a ha; have := (hbd b hb).1; omega
    · have := (hbd a ha).1; have := hold.1 b hb; omega
    · exact hd a b ha hb hs

private theorem vote_state (hv : (epbsSystem ep V).Valid r) (v : V) {i : Nat}
    (hi : i ≤ r.2.events.length) :
    let L := (r.2.stateBefore i v).st
    L.key = r.2.ownKey v ∧ 0 ≤ L.time ∧ L.time ≤ r.2.cutTime i ∧ VotedAt L (-1) ∧
      (∀ j < i, ∀ t, r.2.SendsAt v j t → ReleasedHeads (r.2.releasesAt j) L.node.ac.voted) ∧
      HeadsOk (HeadsSeen r v i L) L.node.ac.voted := by
  dsimp only
  induction i with
  | zero =>
    have hS : ∀ a, ¬ HeadsSeen r v 0 (r.2.stateBefore 0 v).st a := by
      rintro a (⟨j, hj, -⟩ | ⟨c, hc, -⟩)
      · omega
      · cases hc
    refine ⟨rfl, le_rfl, le_rfl, ⟨le_rfl, ?_, ?_⟩, ?_, fun a ha => (hS a ha).elim,
      fun a _ ha => (hS a ha).elim⟩
    · exact (by omega : (-1 : Int) ≤ ↑((params (r.2.stateBefore 0 v).st).slot 0))
    · intro _ h; cases h
    · intro j hj; omega
  | succ i ih =>
    obtain ⟨hk, h0, htime, hguard, hold, hheads⟩ := ih (Nat.le_of_succ_le hi)
    have hlt : i < r.2.events.length := hi
    let e := r.2.events[i]
    have he : r.2.events[i]? = some e := List.getElem?_eq_getElem hlt
    clear_value e
    have hcut : r.2.cutTime (i + 1) = e.time := by simp only [Run.cutTime, he]
    have hle : r.2.cutTime i ≤ e.time := hcut ▸
      ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1) (by omega) hi
    let nd := r.2.stateBefore i v
    have hslot : (params nd.st).slot nd.st.time ≤ (params nd.st).slot e.time := by
      let sp := (params nd.st).toParams
      have h := htime.trans hle
      change sp.slotOf nd.st.time ≤ sp.slotOf e.time
      unfold Goldilocks.Params.slotOf
      exact Nat.findGreatest_mono (fun _ hs => hs.trans h) (Int.toNat_le_toNat h)
    have post (U : Local ep (pubOf r.1)) (hkey : U.key = r.2.ownKey v)
        (h0' : 0 ≤ U.time) (hclock : U.time ≤ e.time) (hg : VotedAt U nd.st.node.ac.voted)
        (hcurrent : ∀ t, r.2.SendsAt v i t → ReleasedHeads (r.2.releasesAt i) U.node.ac.voted)
        (R : List (Object (Fintype.card V))) (hF : FreshOut nd.st U R)
        (hR : ∀ t, r.2.SendsAt v i t → r.2.releasesAt i = R) :
        U.key = r.2.ownKey v ∧ 0 ≤ U.time ∧ U.time ≤ r.2.cutTime (i+1) ∧ VotedAt U (-1) ∧
          (∀ j < i+1, ∀ t, r.2.SendsAt v j t →
            ReleasedHeads (r.2.releasesAt j) U.node.ac.voted) ∧
          HeadsOk (HeadsSeen r v (i + 1) U) U.node.ac.voted := by
      refine ⟨hkey, h0', hclock.trans hcut.symm.le, ⟨hguard.1.trans hg.1, hg.2⟩, ?_,
        heads_step r hheads hF hR⟩
      intro j hj t hs
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact fun o ho a hm ha => (hold j hj t hs o ho a hm ha).trans hg.1
      · exact hcurrent t hs
    have hnone : e.node ≠ v → ∀ t, ¬ r.2.SendsAt v i t := by
      intro hv' t hs
      rcases hs with hs | ⟨o, hs⟩
      · exact hv' (congrArg Event.node (Option.some.inj (he.symm.trans hs)))
      · exact hv' (congrArg Event.node (Option.some.inj (he.symm.trans hs)))
    have hpos : 0 ≤ e.time := h0.trans (htime.trans hle)
    rw [r.2.stateBefore_succ he]
    generalize hstate : (r.2.step (r.2.stateBefore i) e v).st = U
    by_cases hw : e.node = v
    · cases e with
      | tick w t =>
        change w = v at hw; subst w
        rw [← hstate]
        have hh : r.2.step (r.2.stateBefore i) (.tick v t) v = (r.2.tick nd v t).1 := by
          unfold Run.step
          exact Function.update_self ..
        rw [hh]
        obtain ⟨ha, hg, hr⟩ := tick_voted r hv v nd t ⟨le_rfl, hguard.2⟩ hslot
        have ht : (r.2.tick nd v t).1.st.time = t := congrArg Prod.snd ha
        exact post _ ((congrArg Prod.fst ha).trans hk) (ht.symm ▸ hpos) ht.le hg
          (fun _ _ => by simpa only [Run.releasesAt, he] using hr) _
          (tick_freshOut r hv v nd t ⟨le_rfl, hguard.2⟩ hslot)
          (fun _ _ => by simp only [Run.releasesAt, he]; try rfl)
      | deliver w o t =>
        change w = v at hw; subst w
        rw [← hstate]
        have hh : r.2.step (r.2.stateBefore i) (.deliver v o t) v = (r.2.deliver nd v o t).1 := by
          unfold Run.step
          exact Function.update_self ..
        rw [hh]
        obtain ⟨ha, hg, hr⟩ := deliver_voted r hv v nd o t ⟨le_rfl, hguard.2⟩ hslot
        have ht : (r.2.deliver nd v o t).1.st.time = t := congrArg Prod.snd ha
        exact post _ ((congrArg Prod.fst ha).trans hk) (ht.symm ▸ hpos) ht.le hg
          (fun _ _ => by simpa only [Run.releasesAt, he] using hr) _
          (deliver_freshOut r hv v nd o t ⟨le_rfl, hguard.2⟩ hslot)
          (fun _ _ => by simp only [Run.releasesAt, he]; try rfl)
      | restart w t =>
        change w = v at hw; subst w
        let R : Local ep (pubOf r.1) := (Proto r).restore (r.2.ownKey v) ((Proto r).durable nd.st) t
        rw [← hstate]
        have hh : r.2.step (r.2.stateBefore i) (.restart v t) v = ⟨R, nd.seen⟩ := by
          unfold Run.step
          exact Function.update_self ..
        rw [hh]
        refine post R hk hpos le_rfl ⟨le_rfl, hguard.2.1.trans (Int.ofNat_le.mpr hslot), ?_⟩ ?_
          [] ?_ ?_
        · intro _ h; cases h
        · intro _ _ _ ho
          simp only [Run.releasesAt, he] at ho
          cases ho
        · refine (Fresh.of_eq (L := nd.st) (U := R) rfl fun a ha => ?_).toOut
          obtain ⟨c, hc, -⟩ := ha
          cases hc
        · intro _ _; simp only [Run.releasesAt, he]; try rfl
    · have hp := post nd.st hk h0 (htime.trans hle) ⟨le_rfl, hguard.2⟩
        (fun t h => (hnone hw t h).elim) [] (Fresh.refl _).toOut
        (fun t h => (hnone hw t h).elim)
      have hh : r.2.step (r.2.stateBefore i) e v = nd := by
        cases e <;> exact Function.update_of_ne (Ne.symm hw) ..
      rw [← hstate, hh]
      exact hp

/-- A released HEAD is accounted for by its sender's durable preparation guard at
every later cut, including after a restart. No converse about signing is needed. -/
theorem released_head_le_voted (hv : (epbsSystem ep V).Valid r) {v : V} {i j : Nat}
    (hi : i ≤ r.2.events.length) (hj : j < i) {t : Time} (hsend : r.2.SendsAt v j t)
    {o : Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt j) (a : HeadVote (Fintype.card V))
    (hm : o.msg = .data (.ac (.head a))) (ha : authentic o (.head a)) :
    (a.slot : Int) ≤ (r.2.stateBefore i v).st.node.ac.voted :=
  (vote_state r hv v hi).2.2.2.2.1 j hj t hsend o ho a hm ha

/-- The node's local clock never exceeds the cut time, and the preparation guard
and queued HEADs are consistent with that clock. -/
theorem key_time_queuedHeads (hv : (epbsSystem ep V).Valid r) (v : V) {i : Nat}
    (hi : i ≤ r.2.events.length) :
    let L := (r.2.stateBefore i v).st
    L.key = r.2.ownKey v ∧ 0 ≤ L.time ∧ L.time ≤ r.2.cutTime i ∧
      L.node.ac.voted ≤ (params L).slot L.time ∧ QueuedHeads L :=
  let ⟨hk, h0, ht, hg, _, _⟩ := vote_state r hv v hi
  ⟨hk, h0, ht, hg.2⟩

/-- **One HEAD per slot.** Two HEAD ballots that an honest node releases (at any of its ticks or
deliveries, across restarts) for the same slot are the same ballot: the node's preparation guard
only grows, and a HEAD is emitted only for a slot strictly above it, which it then reaches. -/
theorem released_heads_unique (hv : (epbsSystem ep V).Valid r) {v : V} {j j' : Nat}
    {t t' : Time} (hs : r.2.SendsAt v j t) (hs' : r.2.SendsAt v j' t')
    {o o' : Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt j) (ho' : o' ∈ r.2.releasesAt j')
    {a a' : HeadVote (Fintype.card V)} (hm : o.msg = .data (.ac (.head a)))
    (hm' : o'.msg = .data (.ac (.head a'))) (hslot : a.slot = a'.slot) : a = a' := by
  have hlt : ∀ {j t}, r.2.SendsAt v j t → j < r.2.events.length := by
    rintro j t (h | ⟨_, h⟩) <;> exact (List.getElem?_eq_some_iff.mp h).1
  exact (vote_state r hv v le_rfl).2.2.2.2.2.2 a a'
    (Or.inl ⟨j, hlt hs, t, hs, o, ho, hm⟩) (Or.inl ⟨j', hlt hs', t', hs', o', ho', hm'⟩) hslot

end Engine

end Family

end Consensus.EpbsGoldilocks
