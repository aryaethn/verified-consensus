module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReleaseCounts
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
public import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Waiting-builder release checks -/

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- Well-formed retained headers agree with their reservation slot, and a root has at
most one retained header. The latter is a property of the store, not of bid keys. -/
private def Headers (L : Local ep p) : Prop :=
  (∀ e ∈ L.node.ac.blocks, e.1.slot = e.1.acPayload.bid.slot ∧
    e.1.acPayload.paymentEvidence = []) ∧
  ∀ e ∈ L.node.ac.blocks, ∀ e' ∈ L.node.ac.blocks, e.1.root = e'.1.root → e.1 = e'.1

private theorem Headers.congr {L U : Local ep p} (h : Headers L)
    (he : U.node.ac.blocks = L.node.ac.blocks) : Headers U := by
  unfold Headers at h ⊢
  rwa [he]

private theorem Headers.init (k : Fin p.n) (own : Role → Bool) :
    Headers (Family.init ep p k own) := by
  simp [Headers, Family.init, Goldilocks.Node.initWith, epbsAC, Goldilocks.Params.genesisBlock]

private theorem eraseState_blocks_of_headers {A : State p.n}
    (h : ∀ e ∈ A.blocks, e.1.acPayload.paymentEvidence = []) :
    (eraseState A).blocks = A.blocks := by
  simp only [eraseState]
  conv_rhs => rw [← List.map_id A.blocks]
  apply List.map_congr_left
  rintro ⟨B, t⟩ hB
  have he := h (B, t) hB
  change (eraseBlock B, t) = (B, t)
  congr 1
  cases B
  simp [eraseBlock] at he ⊢
  cases ‹Header p.n›
  simp_all

private theorem Headers.erase {L : Local ep p} (h : Headers L) :
    (eraseState L.node.ac).blocks = L.node.ac.blocks :=
  eraseState_blocks_of_headers fun e he => (h.1 e he).2

private theorem optimistic_blocks (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).blocks = A.blocks := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_blocks (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (t : Time) (m : Message sp.n) : (AC.receive sp A t m).blocks = A.blocks := by
  cases m <;> dsimp only [AC.receive] <;> (try split_ifs) <;> rfl

private theorem tryHead_blocks (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tryHead sp A Φ t i).1.blocks = A.blocks := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.blocks = A.blocks := by
    rw [← show (AC.walk sp A Φ t false).1.blocks = A.blocks from rfl, hw]
  split
  · rfl
  split
  · rfl
  rw [optimistic_blocks, receive_blocks, hU]

private theorem tick_blocks (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) : (AC.tick sp A Φ t i).1.blocks = A.blocks := by
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_blocks ..
  split
  · have hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).blocks =
        A.blocks := by
      split
      · rfl
      · unfold AC.regular AC.record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · generalize AC.walk sp U Φ t false true = w
      obtain ⟨sc, H, d⟩ := w
      rw [receive_blocks, hU]
    · exact hU
  · rfl

private theorem Headers.onBlock {L : Local ep p} (h : Headers L) (B : Beacon p.n)
    (hslot : B.slot = B.acPayload.bid.slot) :
    Headers {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  · rename_i fg hf
    let Φ : Frame p.n := Goldilocks.Node.frame {L.node with fg := fg}
    let A : State p.n := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C, L.time) :: A.blocks}
    have hblocks :
        (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1.ac.blocks =
          U.blocks := by
      change (AC.tryHead (params L) (AC.optimistic (params L) U (eraseFrame Φ) L.time)
        (eraseFrame Φ) L.time L.key).1.blocks = U.blocks
      exact (tryHead_blocks ..).trans (optimistic_blocks ..)
    unfold Headers
    change (∀ e ∈ _, _) ∧ ∀ e ∈ _, ∀ e' ∈ _, _
    rw [hblocks]
    dsimp only [U]
    have he : A.blocks = L.node.ac.blocks := h.erase
    split
    · rw [he]
      exact h
    rename_i fresh
    simp only [he]
    refine ⟨?_, ?_⟩
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨hslot, rfl⟩
      · exact h.1 _ he'
    · intro e he' e' he'' hr
      rcases List.mem_cons.mp he' with rfl | h₁ <;>
        rcases List.mem_cons.mp he'' with rfl | h₂
      · rfl
      · exact (fresh ⟨e'.1, e'.2, he ▸ h₂, hr.symm⟩).elim
      · exact (fresh ⟨e.1, e.2, he ▸ h₁, hr⟩).elim
      · exact h.2 _ h₁ _ h₂ hr

private theorem onMessage_blocks (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.blocks =
      (eraseState L.node.ac).blocks := by
  let Φ : Frame p.n := Goldilocks.Node.frame L.node
  change (AC.tryHead (params L) (AC.optimistic (params L) (AC.receive (params L)
      (eraseState L.node.ac) L.time m) (eraseFrame Φ) L.time)
    (eraseFrame Φ) L.time L.key).1.blocks = _
  exact (tryHead_blocks ..).trans ((optimistic_blocks ..).trans (receive_blocks ..))

private theorem Headers.ingest {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Headers (Family.ingest L o ds) := by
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
    · exact h.congr ((onMessage_blocks _ m).trans h.erase)
    · exact h
  · split <;> exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · rename_i accepted
        have hslot : (i.beacon ep.genesisRoot dg k).slot =
            (i.beacon ep.genesisRoot dg k).acPayload.bid.slot :=
          accepted.2.1.trans accepted.2.2.1.symm
        let screened {α : Type} (msg : Ballot p.n α → Message p.n) (d : Declaration p.n α) :=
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
        have hw : Headers W := Headers.onBlock (L := U) h B hslot
        change Headers (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact hw
      · exact h
    · exact h

private theorem Headers.release {L : Local ep p} (h : Headers L) : Headers (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem Headers.retry (k : Nat) {L : Local ep p} (h : Headers L) :
    Headers (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : Headers {L with pending := L.pending.erase e} := h
      exact ih ((h'.ingest ..).release)

private theorem Headers.process {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Headers (Family.process L o ds) := by
  unfold Family.process
  apply List.foldlRecOn (motive := Headers) _ _ h
  intro U hu x _
  exact ((hu.ingest x ds).release).retry _

private theorem Headers.recordOwn {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Headers (Family.recordOwn L o ds) := by
  have hu := h.process o ds
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · exact hu.congr ((onMessage_blocks ..).trans hu.erase)
    · exact hu
  · exact hu

private theorem Headers.act {L : Local ep p} (h : Headers L) (d : Duty) :
    Headers (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    apply (show ∀ U, Headers U → Headers {U with outbox := []} from fun _ hu => hu)
    have h' : Headers {L with time := t, pending := []} := h
    apply List.foldlRecOn (motive := Headers) _ _ h'
    intro U hu e _
    exact hu.process e.1 e.2
  | release => exact h.release
  | tick t =>
    apply h.congr
    exact (tick_blocks ..).trans h.erase
  | propose s =>
    simp only [Family.act]
    split <;> apply h.congr <;> (
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)) L.time).1.blocks = _
      unfold AC.proposal
      dsimp only
      split
      · exact h.erase
      · generalize AC.walk (params L) (eraseState L.node.ac)
          (eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)) L.time true = w
        obtain ⟨_, _, _⟩ := w
        exact h.erase)
  | offer s =>
    simp only [Family.act]
    split <;> exact h
  | attest =>
    simp only [Family.act]
    split
    · exact h.congr h.erase
    · split
      · exact h.congr h.erase
      · exact h.congr h.erase

private theorem headers_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) : Headers (Reads.atCut r v i) := by
  induction i with
  | zero => exact Headers.init ..
  | succ i ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[i]? with
    | none =>
      simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
        using ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact r.2.tick_invariant Headers _ v t (fun s d _ hs => hs.act d)
            (fun s o ds _ hs => hs.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact r.2.deliver_invariant Headers _ v o t (fun s d _ hs => hs.act d)
            (fun s x ds _ hs => hs.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact ih.congr ih.erase
      · cases e <;> simp only [Event.node] at hw <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih

/-- Canonical debit attribution only needs one locally retained header per root and a
reservation slot matching its header. Both facts also hold across restarts. -/
theorem retained_headers {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    let blocks := (Reads.atCut r v i).node.ac.blocks.map Prod.fst
    (∀ B ∈ blocks, B.slot = B.acPayload.bid.slot) ∧
    ∀ B ∈ blocks, ∀ C ∈ blocks, B.root = C.root → B = C := by
  have h := headers_atCut r v i
  refine ⟨?_, ?_⟩
  · intro B hB
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
    exact (h.1 e he).1
  · intro B hB C hC
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hC
    exact h.2 e he e' he'

open Classical in
/-- Every envelope newly queued by `release` has a matching newly logged check for the
chosen header. The chosen header, not just its reservation, determines the check. -/
theorem queued_envelope_check {L : Local ep p} {P : Envelope p.n} {cs : List (Object p.n)}
    (hout : (.data (.ac (.envelope P)), cs) ∈ (Family.release L).outbox)
    (hnew : (.data (.ac (.envelope P)), cs) ∉ L.outbox) :
    ∃ B ∈ L.node.ac.blocks.map Prod.fst, B.acPayload.bid.builder = L.key ∧ B.slot = P.slot ∧
      B.root = P.root ∧ P.signer = L.key ∧
      ∃ q ∈ ((Family.release L).releaseChecks.take
        ((Family.release L).releaseChecks.length - L.releaseChecks.length)).reverse,
        q.root = B.root ∧ q.slot = B.slot ∧ q.time = L.time ∧
        (B.proposer ≠ L.key → ep.eager L.key.val = false →
          q.time ≤ (params L).ts q.slot + p.ΔAC + min p.ΔAC (ep.builderDelay : Time) ∧
          releaseCount (params L).committeeSize ≤ q.signers.card) := by
  simp only [Family.release] at hout ⊢
  split at hout
  · exact (hnew hout).elim
  rename_i B hchosen
  simp only [hchosen]
  rcases List.mem_append.mp hout with hout | hout
  · exact (hnew hout).elim
  have ho := List.mem_singleton.mp hout
  injection ho with hm hc
  injection hm with hb
  injection hb with hp
  injection hp with hp'
  subst P
  split at hchosen
  · contradiction
  have hB := List.mem_filter.mp (List.mem_of_find?_eq_some hchosen)
  have hfields := hB.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hfields
  have hk : B.acPayload.bid.builder = L.key := beq_iff_eq.mp hfields.1.1
  have hslot : B.slot = (params L).slot L.time := hfields.1.2
  refine ⟨B, hB.1, hk, hslot, rfl, rfl, ?_⟩
  simp only [List.length_append, Nat.add_sub_cancel, List.take_append_length,
    List.reverse_reverse]
  refine ⟨_, List.mem_map_of_mem (List.mem_filter.mpr hB), rfl, hslot.symm, rfl, ?_⟩
  intro hext hwait
  have he := List.find?_some hchosen
  simp only [decide_eq_true_eq, hwait, Bool.false_eq_true, ite_false] at he
  exact (he.resolve_left hext).2

open Classical in
/-- A release call checks every retained candidate of its slot, even if the slot has
already been used or the builder has not offered the bid. -/
theorem release_checks_retained {L : Local ep p} {B : Beacon p.n}
    (hB : B ∈ L.node.ac.blocks.map Prod.fst) (hb : B.acPayload.bid.builder = L.key)
    (hs : B.slot = (params L).slot L.time) (hp : B.parent.isSome = true) :
    ∃ q ∈ ((Family.release L).releaseChecks.take
        ((Family.release L).releaseChecks.length - L.releaseChecks.length)).reverse,
      q.root = B.root ∧ q.slot = B.slot ∧ q.time = L.time := by
  have hmatch : (B.acPayload.bid.builder == L.key &&
      B.slot == (params L).slot L.time && B.parent.isSome) = true := by
    simp [hb, hs, hp]
  unfold Family.release
  dsimp only
  split <;>
    simp only [List.length_append, Nat.add_sub_cancel, List.take_append_length,
      List.reverse_reverse] <;>
    exact ⟨_, List.mem_map_of_mem (List.mem_filter.mpr ⟨hB, hmatch⟩), rfl, hs.symm, rfl⟩

private theorem optimistic_envelopes (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).envelopes = A.envelopes := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem tryHead_envelopes (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tryHead sp A Φ t i).1.envelopes = A.envelopes := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.envelopes = A.envelopes := by
    rw [← show (AC.walk sp A Φ t false).1.envelopes = A.envelopes from rfl, hw]
  split
  · rfl
  split
  · rfl
  exact (optimistic_envelopes ..).trans hU

private theorem tick_envelopes (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tick sp A Φ t i).1.envelopes = A.envelopes := by
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_envelopes ..
  split
  · have hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).envelopes =
        A.envelopes := by
      split
      · rfl
      · unfold AC.regular AC.record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split <;> exact hU
  · rfl

private theorem onBlock_envelopes (L : Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.envelopes = L.node.ac.envelopes := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · rfl
  split
  · rfl
  · rename_i fg hf
    let Φ : Frame p.n := Goldilocks.Node.frame {L.node with fg := fg}
    let A : State p.n := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C, L.time) :: A.blocks}
    change (AC.tryHead (params L) (AC.optimistic (params L) U (eraseFrame Φ) L.time)
      (eraseFrame Φ) L.time L.key).1.envelopes = _
    refine (tryHead_envelopes ..).trans ((optimistic_envelopes ..).trans ?_)
    dsimp only [U]
    split <;> rfl

private theorem onMessage_envelopes (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.envelopes =
      (AC.receive (params L) (eraseState L.node.ac) L.time m).envelopes := by
  let Φ : Frame p.n := Goldilocks.Node.frame L.node
  change (AC.tryHead (params L) (AC.optimistic (params L) (AC.receive (params L)
      (eraseState L.node.ac) L.time m) (eraseFrame Φ) L.time)
    (eraseFrame Φ) L.time L.key).1.envelopes = _
  exact (tryHead_envelopes ..).trans (optimistic_envelopes ..)

private def SeenFrom (ok : Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ o ∈ L.seen, ok o) ∧ (∀ e ∈ L.pending, ∀ o ∈ e.1.parts, ok o) ∧
  ∀ P, L.node.ac.holds P → backed L.seen (.envelope P)

private theorem SeenFrom.ingest {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom ok L) (o : Object p.n) (ds : List (Item p.n × Nat)) (ho : ok o)
    (hp : ∀ x ∈ o.parts, ok x) : SeenFrom ok (Family.ingest L o ds) := by
  classical
  have seen : ∀ x ∈ o :: L.seen, ok x := fun x hx =>
    (List.mem_cons.mp hx).elim (· ▸ ho) (h.1 x)
  have old (P : Envelope p.n) (hP : L.node.ac.holds P) : backed (o :: L.seen) (.envelope P) := by
    obtain ⟨x, hx, hm, ha⟩ := h.2.2 P hP
    exact ⟨x, List.mem_cons_of_mem _ hx, hm, ha⟩
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · split
    · exact h
    · refine ⟨h.1, ?_, h.2.2⟩
      intro e he x hx
      rcases List.mem_append.mp he with he | he
      · exact h.2.1 e he x hx
      · obtain rfl := List.mem_singleton.mp he
        exact hp x hx
  split
  · rename_i m hm
    split
    · rename_i ha
      refine ⟨seen, h.2.1, ?_⟩
      intro P hP
      let U : Local ep p := {L with
        seen := o :: L.seen
        relay := if o.auth = .none then L.relay else o :: L.relay}
      obtain ⟨t, ht⟩ := hP
      have hP : ∃ t, (P, t) ∈ (AC.receive (params U) (eraseState U.node.ac) U.time m).envelopes :=
        ⟨t, onMessage_envelopes U m ▸ ht⟩
      cases m with
      | envelope e =>
        simp only [AC.receive] at hP
        split at hP
        · exact old P hP
        · obtain ⟨t, ht⟩ := hP
          rcases List.mem_cons.mp ht with ht | ht
          · have hp' : P = e := congrArg Prod.fst ht
            exact ⟨o, List.mem_cons_self, hp'.symm ▸ hm, hp'.symm ▸ ha⟩
          · exact old P ⟨t, ht⟩
      | head | ptc => exact old P hP
      | bid | observation =>
        simp only [AC.receive] at hP
        split at hP <;> exact old P hP
    · exact ⟨seen, h.2.1, old⟩
  · split <;> exact ⟨seen, h.2.1, old⟩
  · exact ⟨seen, h.2.1, old⟩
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
        have hs : SeenFrom ok W := by
          refine ⟨seen, h.2.1, fun P hP => old P ?_⟩
          obtain ⟨t, ht⟩ := hP
          exact ⟨t, onBlock_envelopes U B ▸ ht⟩
        change SeenFrom ok (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact hs
      · exact ⟨seen, h.2.1, old⟩
    · exact ⟨seen, h.2.1, old⟩

private theorem SeenFrom.release {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom ok L) : SeenFrom ok (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem SeenFrom.retry {ok : Object p.n → Prop} (k : Nat) {L : Local ep p}
    (h : SeenFrom ok L) : SeenFrom ok (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : SeenFrom ok {L with pending := L.pending.erase e} :=
        ⟨h.1, fun f hf => h.2.1 f (List.mem_of_mem_erase hf), h.2.2⟩
      have hp := h.2.1 e (List.mem_of_find?_eq_some he)
      exact ih ((h'.ingest e.1 e.2 (hp _ (Obj.Contains.refl _)) hp).release)

private theorem SeenFrom.process {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom ok L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, ok x) : SeenFrom ok (Family.process L o ds) := by
  unfold Family.process
  apply List.foldlRecOn (motive := SeenFrom ok) _ _ h
  intro U hu x hx
  have hx' := List.mem_reverse.mp hx
  exact ((hu.ingest x ds (ho x hx') fun y hy => ho y (Obj.Contains.trans hx' hy)).release).retry _

private theorem SeenFrom.recordOwn {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom ok L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, ok x) : SeenFrom ok (Family.recordOwn L o ds) := by
  have hu := h.process o ds ho
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · refine ⟨hu.1, hu.2.1, fun P hP => hu.2.2 P ?_⟩
      obtain ⟨t, ht⟩ := hP
      rename_i e hm ha
      let U := Family.process L o ds
      have ht : (P, t) ∈ (AC.receive (params U) (eraseState U.node.ac) U.time
          (.observation ⟨e.slot, e.root, e.payload⟩)).envelopes :=
        onMessage_envelopes U (.observation ⟨e.slot, e.root, e.payload⟩) ▸ ht
      simp only [AC.receive] at ht
      split at ht <;> exact ⟨t, ht⟩
    · exact hu
  · exact hu

private theorem SeenFrom.act {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom ok L) (d : Duty) : SeenFrom ok (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    apply (show ∀ U, SeenFrom ok U → SeenFrom ok {U with outbox := []} from fun _ hu => hu)
    have h' : SeenFrom ok {L with time := t, pending := []} := ⟨h.1, by simp, h.2.2⟩
    apply List.foldlRecOn (motive := SeenFrom ok) _ _ h'
    intro U hu e he
    exact hu.process e.1 e.2 (h.2.1 e he)
  | release => exact h.release
  | tick t =>
    refine ⟨h.1, h.2.1, fun P hP => h.2.2 P ?_⟩
    obtain ⟨τ, hτ⟩ := hP
    change (P, τ) ∈ (AC.tick (params L) (eraseState L.node.ac) _ t L.key).1.envelopes at hτ
    exact ⟨τ, tick_envelopes (params L) (eraseState L.node.ac) _ t L.key ▸ hτ⟩
  | propose =>
    simp only [Family.act]
    split <;> refine ⟨h.1, h.2.1, fun P hP => h.2.2 P ?_⟩ <;>
      obtain ⟨τ, hτ⟩ := hP <;>
      change (P, τ) ∈ (AC.proposal (params L) (eraseState L.node.ac) _ L.time).1.envelopes at hτ <;>
      unfold AC.proposal at hτ <;> dsimp only at hτ <;>
      split at hτ <;> exact ⟨τ, hτ⟩
  | offer => simp only [Family.act]; split <;> exact h
  | attest =>
    simp only [Family.act]
    split
    · exact h
    · split <;> exact h

/-- Protocol-local signature backing only uses parts from actual network objects. -/
private theorem seenFrom_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    SeenFrom (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      (Reads.atCut r v i) := by
  let ok : Object (Fintype.card V) → Prop := fun x =>
    ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts
  have h : ∀ i, SeenFrom ok (Reads.atCut r v i) := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro _ hm; cases hm
      · intro _ hm; cases hm
      · rintro P ⟨_, hm⟩; cases hm
    | succ i ih =>
      unfold Reads.atCut at ih ⊢
      cases he : r.2.events[i]? with
      | none =>
        simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
          using ih
      | some e =>
        rw [r.2.stateBefore_succ he]
        by_cases hw : e.node = v
        · cases e with
          | tick w t =>
            change w = v at hw
            subst w
            simp only [Run.step, Function.update_self]
            refine r.2.tick_invariant (SeenFrom ok) _ v t (fun s d _ hs => hs.act d) ?_ ih
            intro L o ds ho hL
            apply hL.recordOwn o ds
            intro x hx
            exact ⟨v,t,o, Or.inl ⟨i, Or.inl he, by simpa [Run.releasesAt, he] using ho⟩, hx⟩
          | deliver w o t =>
            change w = v at hw
            subst w
            simp only [Run.step, Function.update_self]
            refine r.2.deliver_invariant (SeenFrom ok) _ v o t (fun s d _ hs => hs.act d) ?_ ?_
            · intro L x ds hx hL
              apply hL.recordOwn x ds
              intro y hy
              exact ⟨v,t,x, Or.inl ⟨i, Or.inr ⟨o,he⟩, by simpa [Run.releasesAt, he] using hx⟩, hy⟩
            · refine ⟨ih.1, ?_, ih.2.2⟩
              intro e he' x hx
              let entry : Object (Fintype.card V) × List (Item (Fintype.card V) × Nat) :=
                (o, digests r.2.hash o)
              change e ∈ (r.2.stateBefore i v).st.pending ++ [entry] at he'
              rcases List.mem_append.mp he' with he' | he'
              · exact ih.2.1 e he' x hx
              · obtain rfl := List.mem_singleton.mp he'
                exact ⟨v, t, o, Or.inr ⟨i, he⟩, hx⟩
          | restart w t =>
            change w = v at hw
            subst w
            simp only [Run.step, Function.update_self]
            refine ⟨ih.1, ?_, ih.2.2⟩
            intro _ he'
            cases he'
        · cases e <;> simp only [Event.node] at hw <;>
            simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih
  exact h i

/-- Protocol-local signature backing only uses parts from actual network objects. -/
theorem seen_disclosed {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {m : Message (Fintype.card V)}
    (hm : backed (Reads.atCut r v i).seen m) : Disclosed ep r m := by
  obtain ⟨x, hx, hmsg, hauth⟩ := hm
  obtain ⟨w, t, o, ho, hp⟩ := (seenFrom_atCut r v i).1 x hx
  exact ⟨w, t, o, ho, x, hp, hmsg, hauth⟩

/-- Envelopes in the AC store entered through authenticated wire ingestion. -/
theorem held_envelope_disclosed {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {P : Envelope (Fintype.card V)}
    (hP : (Reads.atCut r v i).node.ac.holds P) : Disclosed ep r (.envelope P) :=
  seen_disclosed r v i ((seenFrom_atCut r v i).2.2 P hP)

end Consensus.EpbsGoldilocks.Family

end
