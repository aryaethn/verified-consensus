module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Lemmas.Model.Candidates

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
  have hs := AC.message_votedStep (params L) L.node.ac (Goldilocks.Node.frame L.node) L.time L.key m hv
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

private def VotedAt (L : Local ep p) (lower : Int) : Prop :=
  lower ≤ L.node.ac.voted ∧ L.node.ac.voted ≤ (params L).slot L.time ∧ QueuedHeads L

private theorem VotedAt.ingest {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (o : Object p.n) (ds : List (Item p.n × Nat)) : VotedAt (ingest L o ds) lo := by
  classical
  unfold Family.ingest
  dsimp only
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
      · let screened {α : Type} (msg : Ballot p.n α → Message p.n) (d : Declaration p.n α) :=
          let held := d.held.filter fun v => v.slot + 1 = s ∧ backed o.parts (msg v)
          (⟨held, d.support ∩ held⟩ : Declaration p.n α)
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          (screened .head i.header.heads, screened .ptc i.header.payloads)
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

private theorem VotedAt.release {L : Local ep p} {lo : Int} (h : VotedAt L lo) :
    VotedAt (release L) lo := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · exact ⟨h.1, h.2.1, queuedHeads_append h.2.2 rfl le_rfl rfl (by
      intro c hc a ha
      obtain rfl := List.mem_singleton.mp hc
      cases ha)⟩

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
  apply List.foldlRecOn (motive := fun U => VotedAt U lo) _ _ h
  intro U hu x hx
  exact ((hu.ingest x ds).release).retry _

private theorem VotedAt.recordOwn {L : Local ep p} {lo : Int} (h : VotedAt L lo)
    (o : Object p.n) (ds : List (Item p.n × Nat)) : VotedAt (recordOwn L o ds) lo := by
  have hu := h.process o ds
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · rename_i e hm ha
      let U := Family.process L o ds
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      let W := transition U (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hs := onMessage_queue (L := U) m hu.2.2 hu.2.1
      exact VotedAt.retry W.pending.length (L := W) ⟨hu.1.trans hs.1.1, hs.1.2, hs.2⟩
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

private theorem VotedAt.act {L : Local ep p} {lo : Int} (h : VotedAt L lo) (d : Duty)
    (ht : ∀ t, d = .receive t → (params L).slot L.time ≤ (params L).slot t)
    (htick : ∀ t, d = .tick t → t = L.time) :
    let U := Family.act L d
    VotedAt U.1 lo ∧ ∀ c ∈ U.2, ∀ a : HeadVote p.n,
      c.1 = .data (.ac (.head a)) → (a.slot : Int) ≤ U.1.node.ac.voted := by
  classical
  cases d with
  | receive t =>
    let S : Local ep p := {L with time := t, pending := []}
    have hs : VotedAt S lo := ⟨h.1, h.2.1.trans (Int.ofNat_le.mpr (ht t rfl)), h.2.2⟩
    let U := L.pending.foldl (fun u (o, ds) => Family.process u o ds) S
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
    · split
      · exact ⟨h, by intro c hc; cases hc⟩
      · exact ⟨h, by intro c hc a ha; obtain rfl := List.mem_singleton.mp hc; cases ha⟩

section Engine

variable {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

private noncomputable abbrev Proto := protoOf (epbsFamily ep) r.1

private def ReleasedHeads (os : List (Object p.n)) (bound : Int) : Prop :=
  ∀ o ∈ os, ∀ a : HeadVote p.n, o.msg = .data (.ac (.head a)) → (a.slot : Int) ≤ bound

private theorem releaseAll_voted (v : V) (nd : Model.Node (Proto r))
    (cs : List (Object (Fintype.card V))) {lo : Int} (h : VotedAt nd.st lo) :
    VotedAt (releaseAll (Proto r) r.2.hash (r.2.ownKey v) nd cs).1.st lo :=
  releaseAll_invariant (P := Proto r) (VotedAt · lo) _ _ _ _
    (fun s o ds _ hs => VotedAt.recordOwn (L := s) hs o ds) h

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
    suffices VotedAt post.1.st lo ∧ ReleasedHeads post.2 post.1.st.node.ac.voted from heq.symm ▸ this
    obtain ⟨hu, hc⟩ := h.act d ht htick
    have hv : VotedAt post.1.st U.1.node.ac.voted :=
      releaseAll_voted r v start cs ⟨le_rfl, hu.2.1, hu.2.2⟩
    refine ⟨⟨hu.1.trans hv.1, hv.2⟩, ?_⟩
    intro o ho a ha
    obtain ⟨m, parts, hm, _, _, rfl⟩ := (r.2.mem_signedCandidate).mp
      (releaseAll_subset r.2.hash (r.2.ownKey v) start cs o ho)
    exact (hc (m, parts) hm a ha).trans hv.1
  · have heq : r.2.dutyStep v nd d = (nd, []) := by
      rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_right hk]
    exact heq.symm ▸ (show VotedAt nd.st lo ∧ ReleasedHeads [] nd.st.node.ac.voted from
      ⟨h, fun _ ho => (List.not_mem_nil ho).elim⟩)

end Engine

end Family

end Consensus.EpbsGoldilocks
