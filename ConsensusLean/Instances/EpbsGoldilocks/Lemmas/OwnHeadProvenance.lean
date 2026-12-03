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
and accounts for every HEAD emitted by the call. -/
def VotedStep (sp : Goldilocks.AC.ACParams) (self : Fin sp.n) (s : Nat)
    (A : State sp.n) (out : State sp.n × List (Em sp)) : Prop :=
  A.voted ≤ out.1.voted ∧ out.1.voted ≤ s ∧
    ∀ e ∈ out.2, ∀ a, e.msg = .head a →
      a.signer = self ∧ a.slot = s ∧ out.1.voted = a.slot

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
  ⟨hv.ge, hv ▸ h, fun _ he => (List.not_mem_nil he).elim⟩

theorem tryHead_votedStep (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (h : A.voted ≤ sp.slot t) :
    VotedStep sp self (sp.slot t) A (tryHead sp A Φ t self) := by
  unfold tryHead
  dsimp only
  split
  · exact noEmission_votedStep sp self h rfl
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  split
  · exact noEmission_votedStep sp self h rfl
  have hv : (walk sp A Φ t false).1.voted = A.voted := rfl
  rw [hw] at hv
  split
  · exact ⟨h, le_rfl, fun _ he => (List.not_mem_nil he).elim⟩
  unfold VotedStep
  dsimp only
  rw [optimistic_voted, receive_voted]
  refine ⟨h, le_refl _, ?_⟩
  intro e he a ha
  obtain rfl := List.mem_singleton.mp he
  cases ha
  exact ⟨rfl, rfl, rfl⟩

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
    · refine ⟨?_, ?_, ?_⟩
      · change A.voted ≤ U.voted
        exact hv.ge
      · change U.voted ≤ sp.slot t
        exact hv.symm ▸ h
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
  exact ⟨hv.symm ▸ hs.1, hs.2⟩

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
  exact ⟨hv.symm ▸ hs.1, hs.2⟩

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
  obtain ⟨hk, _, ha⟩ := hs.2.2 e he a hm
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
    obtain ⟨hk, _, ha⟩ := hs.2.2 e he a hm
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
  · split <;> rfl
  split
  · split <;> rfl
  · split <;> rfl
  · rfl
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · let screened {α : Type} (keep : Ballot p.n α → Prop) (d : Declaration p.n α) :=
          let held := d.held.filter fun v => v.slot + 1 = s ∧ keep v
          (⟨held, d.support ∩ held⟩ : Declaration p.n α)
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          (screened (fun _ => True) i.header.heads,
            screened (fun v => backed o.parts (.ptc v)) i.header.payloads)
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := transition U (Goldilocks.Node.onBlock U.key U.node U.time B)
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
  have hp : anchor (retry U.pending.length U) = anchor L := by
    dsimp only [U]
    rw [retry_anchor, release_anchor]
    exact ingest_key_time _ _ _
  split
  · split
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
      · let screened {α : Type} (keep : Ballot p.n α → Prop) (d : Declaration p.n α) :=
          let held := d.held.filter fun v => v.slot + 1 = s ∧ keep v
          (⟨held, d.support ∩ held⟩ : Declaration p.n α)
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          (screened (fun _ => True) i.header.heads,
            screened (fun v => backed o.parts (.ptc v)) i.header.payloads)
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := transition U (Goldilocks.Node.onBlock U.key U.node U.time B)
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
    VotedAt (transition L (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample)))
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
  let U := Family.retry W.pending.length W
  have hR := h.noteProposals [o] ds
  have hu : VotedAt U lo := ((hR.ingest o ds).release).retry _
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · rename_i e hm ha
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      let S := transition U (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hs := onMessage_queue (L := U) m hu.2.2 hu.2.1
      exact VotedAt.retry S.pending.length (L := S) ⟨hu.1.trans hs.1.1, hs.1.2, hs.2⟩
    · exact hu
  · exact hu

/-- Recording an actual wire object preserves the queue invariant and can only
advance the vote guard within the current slot, including on an own sample's retry. -/
theorem recordOwn_queuedHeads {L : Local ep p} (h : QueuedHeads L)
    (hv : L.node.ac.voted ≤ (params L).slot L.time) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    let U := recordOwn L o ds
    L.node.ac.voted ≤ U.node.ac.voted ∧ U.node.ac.voted ≤ (params U).slot U.time ∧ QueuedHeads U :=
  VotedAt.recordOwn ⟨le_rfl, hv, h⟩ o ds

private theorem emitted_from_queue {L : Local ep p} {lo : Int} (h : VotedAt L lo) :
    VotedAt {L with outbox := []} lo ∧ ∀ c ∈ L.outbox, ∀ a : HeadVote p.n,
      c.1 = .data (.ac (.head a)) → (a.slot : Int) ≤ L.node.ac.voted :=
  ⟨⟨h.1, h.2.1, fun _ hc => (List.not_mem_nil hc).elim⟩,
    fun c hc a ha => (h.2.2 c hc a ha).2⟩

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
    let U := transition L (r.1, [r.2])
    have hstep := AC.tick_votedStep (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) L.time L.key h.2.1
    have hq : QueuedHeads U := transition_queue (r.1, [r.2]) h.2.2 hstep.1 (by
      intro l hl e he a hm
      have hl' := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
      subst l
      obtain ⟨hk, _, ha⟩ := hstep.2.2 e he a hm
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
        (if _ then [.offer _] else []) ++ [.receive t, .release, .attest] at hd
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

private theorem vote_state (hv : (epbsSystem ep V).Valid r) (v : V) {i : Nat}
    (hi : i ≤ r.2.events.length) :
    let L := (r.2.stateBefore i v).st
    L.key = r.2.ownKey v ∧ 0 ≤ L.time ∧ L.time ≤ r.2.cutTime i ∧ VotedAt L (-1) ∧
      ∀ j < i, ∀ t, r.2.SendsAt v j t → ReleasedHeads (r.2.releasesAt j) L.node.ac.voted := by
  dsimp only
  induction i with
  | zero =>
    refine ⟨rfl, le_rfl, le_rfl, ⟨le_rfl, ?_, ?_⟩, ?_⟩
    · exact (by omega : (-1 : Int) ≤ ↑((params (r.2.stateBefore 0 v).st).slot 0))
    · intro _ h; cases h
    · intro j hj; omega
  | succ i ih =>
    obtain ⟨hk, h0, htime, hguard, hold⟩ := ih (Nat.le_of_succ_le hi)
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
        (hcurrent : ∀ t, r.2.SendsAt v i t → ReleasedHeads (r.2.releasesAt i) U.node.ac.voted) :
        U.key = r.2.ownKey v ∧ 0 ≤ U.time ∧ U.time ≤ r.2.cutTime (i+1) ∧ VotedAt U (-1) ∧
          ∀ j < i+1, ∀ t, r.2.SendsAt v j t → ReleasedHeads (r.2.releasesAt j) U.node.ac.voted := by
      refine ⟨hkey, h0', hclock.trans hcut.symm.le, ⟨hguard.1.trans hg.1, hg.2⟩, ?_⟩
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
          (fun _ _ => by simpa only [Run.releasesAt, he] using hr)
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
          (fun _ _ => by simpa only [Run.releasesAt, he] using hr)
      | restart w t =>
        change w = v at hw; subst w
        let R : Local ep (pubOf r.1) := (Proto r).restore (r.2.ownKey v) ((Proto r).durable nd.st) t
        rw [← hstate]
        have hh : r.2.step (r.2.stateBefore i) (.restart v t) v = ⟨R, nd.seen⟩ := by
          unfold Run.step
          exact Function.update_self ..
        rw [hh]
        refine post R hk hpos le_rfl ⟨le_rfl, hguard.2.1.trans (Int.ofNat_le.mpr hslot), ?_⟩ ?_
        · intro _ h; cases h
        · intro _ _ _ ho
          simp only [Run.releasesAt, he] at ho
          cases ho
    · have hp := post nd.st hk h0 (htime.trans hle) ⟨le_rfl, hguard.2⟩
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
  (vote_state r hv v hi).2.2.2.2 j hj t hsend o ho a hm ha

/-- The node's local clock never exceeds the cut time, and the preparation guard
and queued HEADs are consistent with that clock. -/
theorem key_time_queuedHeads (hv : (epbsSystem ep V).Valid r) (v : V) {i : Nat}
    (hi : i ≤ r.2.events.length) :
    let L := (r.2.stateBefore i v).st
    L.key = r.2.ownKey v ∧ 0 ≤ L.time ∧ L.time ≤ r.2.cutTime i ∧
      L.node.ac.voted ≤ (params L).slot L.time ∧ QueuedHeads L :=
  let ⟨hk, h0, ht, hg, _⟩ := vote_state r hv v hi
  ⟨hk, h0, ht, hg.2⟩

end Engine

end Family

end Consensus.EpbsGoldilocks
