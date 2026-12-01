module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReleaseCounts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
public import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLean.Lemmas.Model.Credentials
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
  split
  · exact hU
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

private theorem onBlock_blocks (L : Local ep p) (B : Beacon p.n) :
    ∀ e ∈ (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.blocks,
      e.1 = eraseBlock B ∨ e ∈ (eraseState L.node.ac).blocks ∨ e ∈ L.node.ac.blocks := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact fun _ h => Or.inr (Or.inr h)
  split
  · exact fun _ h => Or.inr (Or.inr h)
  · rename_i fg hf
    let Φ : Frame p.n := Goldilocks.Node.frame {L.node with fg := fg}
    let A : State p.n := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C, L.time) :: A.blocks}
    intro e he
    change e ∈ (AC.tryHead (params L) (AC.optimistic (params L) U (eraseFrame Φ) L.time)
      (eraseFrame Φ) L.time L.key).1.blocks at he
    rw (config := {transparency := .default}) [tryHead_blocks, optimistic_blocks] at he
    dsimp only [U] at he
    split at he
    · exact Or.inr (Or.inl he)
    · rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (Or.inl he)

private theorem onBlock_retains (L : Local ep p) (h : Headers L) (B : Beacon p.n) :
    L.node.ac.blocks ⊆ (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.blocks := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact fun _ he => he
  split
  · exact fun _ he => he
  · rename_i fg hf
    let Φ : Frame p.n := Goldilocks.Node.frame {L.node with fg := fg}
    let A : State p.n := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C, L.time) :: A.blocks}
    intro e he
    change e ∈ (AC.tryHead (params L) (AC.optimistic (params L) U (eraseFrame Φ) L.time)
      (eraseFrame Φ) L.time L.key).1.blocks
    rw (config := {transparency := .default}) [tryHead_blocks, optimistic_blocks]
    have he' : e ∈ A.blocks := h.erase.symm ▸ he
    dsimp only [U]
    split
    · exact he'
    · exact List.mem_cons_of_mem _ he'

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

private def Retains (L U : Local ep p) : Prop := L.node.ac.blocks ⊆ U.node.ac.blocks

private theorem ingest_retains {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Retains L (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact fun _ he => he
  split
  · exact fun _ he => he
  split
  · rename_i m hm
    split
    · intro e he
      exact ((onMessage_blocks _ m).trans h.erase).symm ▸ he
    · exact fun _ he => he
  · split <;> exact fun _ he => he
  · exact fun _ he => he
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
        change Retains L (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact onBlock_retains U h B
      · exact fun _ he => he
    · exact fun _ he => he

private theorem Headers.release {L : Local ep p} (h : Headers L) : Headers (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem release_retains (L : Local ep p) : Retains L (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact fun _ he => he

private theorem Retains.trans {L U W : Local ep p} (h : Retains L U) (hu : Retains U W) :
    Retains L W := fun _ he => hu (h he)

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

private theorem retry_retains (k : Nat) {L : Local ep p} (h : Headers L) : Retains L (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact fun _ he => he
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact fun _ he => he
    · rename_i e he
      let S : Local ep p := {L with pending := L.pending.erase e}
      let U := Family.ingest S e.1 e.2
      have h' : Headers S := h
      have hstep : Retains L U := ingest_retains h' e.1 e.2
      exact hstep.trans ((release_retains U).trans (ih ((h'.ingest ..).release)))

private theorem Headers.process {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Headers (Family.process L o ds) := by
  unfold Family.process
  apply List.foldlRecOn (motive := Headers) _ _ h
  intro U hu x _
  exact ((hu.ingest x ds).release).retry _

private theorem process_retains {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Retains L (Family.process L o ds) := by
  unfold Family.process
  refine (List.foldlRecOn (motive := fun U => Headers U ∧ Retains L U) _ _ ⟨h, fun _ he => he⟩ ?_).2
  intro U ⟨hu, hr⟩ x _
  have hw := (hu.ingest x ds).release
  exact ⟨hw.retry _, hr.trans ((ingest_retains hu x ds).trans
    ((release_retains _).trans (retry_retains _ hw)))⟩

private theorem Headers.recordOwn {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Headers (Family.recordOwn L o ds) := by
  have hu := h.process o ds
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · exact (hu.congr ((onMessage_blocks ..).trans hu.erase)).retry _
    · exact hu
  · exact hu

private theorem recordOwn_retains {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Retains L (Family.recordOwn L o ds) := by
  have hu := h.process o ds
  have hr := process_retains h o ds
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · rename_i e hm ha
      let U := Family.process L o ds
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      let W := transition U (Goldilocks.Node.onMessage U.key U.node U.time m)
      have he := (onMessage_blocks U m).trans hu.erase
      exact hr.trans (fun x hx => retry_retains W.pending.length (L := W) (hu.congr he) (he.symm ▸ hx))
    · exact hr
  · exact hr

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

private theorem act_retains {L : Local ep p} (h : Headers L) (d : Duty) :
    Retains L (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    let U : Local ep p := {L with time := t, pending := []}
    change Retains L (L.pending.foldl (fun u (o, ds) => process u o ds) U)
    have hU : Headers U ∧ Retains L U := ⟨h, fun _ he => he⟩
    refine (List.foldlRecOn (motive := fun U => Headers U ∧ Retains L U)
      _ _ hU ?_).2
    rintro W ⟨hw, hr⟩ ⟨o, ds⟩ _
    exact ⟨hw.process o ds, hr.trans (process_retains hw o ds)⟩
  | release => exact release_retains L
  | tick t =>
    intro e he
    exact ((tick_blocks ..).trans h.erase).symm ▸ he
  | propose s =>
    simp only [Family.act]
    split <;> (
      intro e he
      change e ∈ (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)) L.time).1.blocks
      unfold AC.proposal
      dsimp only
      have he' : e ∈ (eraseState L.node.ac).blocks := h.erase.symm ▸ he
      split
      · exact he'
      · generalize AC.walk (params L) (eraseState L.node.ac)
          (eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)) L.time true = w
        obtain ⟨_, _, _⟩ := w
        exact he')
  | offer s => simp only [Family.act]; split <;> exact fun _ he => he
  | attest =>
    simp only [Family.act]
    have hr : ∀ e ∈ L.node.ac.blocks, e ∈ (eraseState L.node.ac).blocks := fun _ he => h.erase.symm ▸ he
    split
    · exact hr
    · split <;> exact hr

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
      B.root = P.root ∧ P.signer = L.key ∧ B.parent.isSome = true ∧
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
  refine ⟨B, hB.1, hk, hslot, rfl, rfl, hfields.2, ?_⟩
  simp only [List.length_append, Nat.add_sub_cancel, List.take_append_length,
    List.reverse_reverse]
  refine ⟨_, List.mem_map_of_mem (List.mem_filter.mpr hB), rfl, hslot.symm, rfl, ?_⟩
  intro hext hwait
  have he := List.find?_some hchosen
  have hchosen' : if B.proposer = L.key then _ else _ := of_decide_eq_true he
  rw (config := {transparency := .default}) [ite_eq_right hext] at hchosen'
  rw (config := {transparency := .default}) [hwait] at hchosen'
  exact hchosen'.2

private theorem tryHead_no_envelope (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) (P : Envelope sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t i).2, e.msg ≠ .envelope P := by
  unfold AC.tryHead
  dsimp only
  generalize AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  split
  · simp
  split
  · simp
  split <;> simp

private theorem tick_no_envelope (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) (P : Envelope sp.n) :
    ∀ e ∈ (AC.tick sp A Φ t i).2, e.msg ≠ .envelope P := by
  unfold AC.tick
  dsimp only
  split
  · simp
  split
  · exact tryHead_no_envelope sp A Φ t i P
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    split
    · generalize AC.walk sp _ Φ t false true = w
      obtain ⟨W, H, d⟩ := w
      simp
    · simp
  · simp

private theorem transition_envelope_old (L : Local ep p)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (P : Envelope p.n) (cs : List (Object p.n))
    (h : ∀ a, .ac a ∈ r.2 → ∀ e ∈ a.emits, e.msg ≠ .envelope P) :
    (.data (.ac (.envelope P)), cs) ∈ (transition L r).outbox →
      (.data (.ac (.envelope P)), cs) ∈ L.outbox := by
  intro hm
  change _ ∈ L.outbox ++ _ at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hm
  obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
  cases c with
  | fg => cases hm
  | ac l =>
    obtain ⟨e, he, hm⟩ := List.mem_map.mp hm
    have heq : e.msg = .envelope P := by
      injection hm with hmsg
      injection hmsg with hbody
      injection hbody
    exact (h l hc e he heq).elim

private theorem onMessage_envelope_old (L : Local ep p) (m : Message p.n)
    (P : Envelope p.n) (cs : List (Object p.n)) :
    (.data (.ac (.envelope P)), cs) ∈
      (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)).outbox →
      (.data (.ac (.envelope P)), cs) ∈ L.outbox := by
  apply transition_envelope_old
  intro a ha
  change Goldilocks.Cut.ac a ∈ [Goldilocks.Cut.ac _] at ha
  have he := Goldilocks.Cut.ac.inj (List.mem_singleton.mp ha)
  subst a
  exact tryHead_no_envelope (params L) _ _ L.time L.key P

private theorem onBlock_envelope_old (L : Local ep p) (B : Beacon p.n)
    (P : Envelope p.n) (cs : List (Object p.n)) :
    (.data (.ac (.envelope P)), cs) ∈
      (transition L (Goldilocks.Node.onBlock L.key L.node L.time B)).outbox →
      (.data (.ac (.envelope P)), cs) ∈ L.outbox := by
  classical
  apply transition_envelope_old
  unfold Goldilocks.Node.onBlock
  split
  · simp
  split
  · simp
  · intro a ha
    change Goldilocks.Cut.ac a ∈ [Goldilocks.Cut.fg _, Goldilocks.Cut.ac _] at ha
    rcases List.mem_cons.mp ha with h | h
    · cases h
    · have he := Goldilocks.Cut.ac.inj (List.mem_singleton.mp h)
      subst a
      exact tryHead_no_envelope (params L) _ _ L.time L.key P

private theorem ingest_checks (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    (Family.ingest L o ds).releaseChecks = L.releaseChecks ∧
    ∀ P cs, (.data (.ac (.envelope P)), cs) ∈ (Family.ingest L o ds).outbox →
      (.data (.ac (.envelope P)), cs) ∈ L.outbox := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact ⟨rfl, fun _ _ h => h⟩
  split
  · split <;> exact ⟨rfl, fun _ _ h => h⟩
  split
  · split
    · exact ⟨rfl, fun P cs => onMessage_envelope_old _ _ P cs⟩
    · exact ⟨rfl, fun _ _ h => h⟩
  · split
    · refine ⟨rfl, fun P cs => ?_⟩
      apply transition_envelope_old
      simp [Goldilocks.Node.onAttestation]
    · exact ⟨rfl, fun _ _ h => h⟩
  · exact ⟨rfl, fun _ _ h => h⟩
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
        suffices ∀ X : Local ep p, X = (if W.node.fg.blocks B.root = some B then _ else W) →
            X.releaseChecks = L.releaseChecks ∧
            ∀ P cs, (.data (.ac (.envelope P)), cs) ∈ X.outbox →
              (.data (.ac (.envelope P)), cs) ∈ L.outbox from this _ rfl
        intro X hX
        subst X
        split <;> exact ⟨rfl, fun P cs => onBlock_envelope_old U B P cs⟩
      · exact ⟨rfl, fun _ _ h => h⟩
    · exact ⟨rfl, fun _ _ h => h⟩

private theorem release_checks_suffix (L : Local ep p) :
    L.releaseChecks <:+ (Family.release L).releaseChecks := by
  unfold Family.release
  dsimp only
  split <;> exact ⟨_, rfl⟩

private theorem retry_checks_suffix (k : Nat) (L : Local ep p) :
    L.releaseChecks <:+ (Family.retry k L).releaseChecks := by
  classical
  induction k generalizing L with
  | zero => exact List.suffix_refl _
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact List.suffix_refl _
    · rename_i e he
      let U := Family.ingest {L with pending := L.pending.erase e} e.1 e.2
      have h : U.releaseChecks = L.releaseChecks :=
        (ingest_checks {L with pending := L.pending.erase e} e.1 e.2).1
      have hs : L.releaseChecks <:+ U.releaseChecks := h ▸ List.suffix_refl U.releaseChecks
      exact hs.trans ((release_checks_suffix U).trans (ih (release U)))

private theorem process_checks_suffix (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : L.releaseChecks <:+ (Family.process L o ds).releaseChecks := by
  unfold Family.process
  apply List.foldlRecOn (motive := fun U : Local ep p => L.releaseChecks <:+ U.releaseChecks)
    _ _ (List.suffix_refl _)
  · intro U hU x _
    let W := Family.ingest U x ds
    have h : W.releaseChecks = U.releaseChecks := (ingest_checks U x ds).1
    have hw : L.releaseChecks <:+ W.releaseChecks := h.symm ▸ hU
    exact hw.trans ((release_checks_suffix W).trans
      (retry_checks_suffix (release W).pending.length (release W)))

private theorem recordOwn_checks_suffix (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : L.releaseChecks <:+ (Family.recordOwn L o ds).releaseChecks := by
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · rename_i e hm ha
      let U := Family.process L o ds
      let W := transition U (Goldilocks.Node.onMessage U.key U.node U.time
        (.observation ⟨e.slot, e.root, e.payload⟩))
      exact (process_checks_suffix L o ds).trans (retry_checks_suffix W.pending.length W)
    · exact process_checks_suffix ..
  · exact process_checks_suffix ..

private theorem act_checks_suffix (L : Local ep p) (d : Duty) :
    L.releaseChecks <:+ (Family.act L d).1.releaseChecks := by
  classical
  cases d with
  | receive t =>
    let U : Local ep p := {L with time := t, pending := []}
    change L.releaseChecks <:+ (L.pending.foldl (fun u (o, ds) => process u o ds) U).releaseChecks
    apply List.foldlRecOn (motive := fun U : Local ep p => L.releaseChecks <:+ U.releaseChecks)
      _ _ (List.suffix_refl U.releaseChecks)
    · rintro W hw ⟨o, ds⟩ _
      exact hw.trans (process_checks_suffix W o ds)
  | release => exact release_checks_suffix L
  | tick => exact List.suffix_refl _
  | propose | offer => simp only [Family.act]; split <;> exact List.suffix_refl _
  | attest =>
    simp only [Family.act]
    split
    · exact List.suffix_refl _
    · split <;> exact List.suffix_refl _

private theorem checks_atCut_suffix {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    (Reads.atCut r v i).releaseChecks <:+ (Reads.atCut r v (i + 1)).releaseChecks := by
  unfold Reads.atCut
  cases he : r.2.events[i]? with
  | none =>
    simp only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
    exact List.suffix_refl _
  | some e =>
    rw [r.2.stateBefore_succ he]
    by_cases hw : e.node = v
    · let Q : Local ep (pubOf r.1) → Prop := fun L =>
        (r.2.stateBefore i v).st.releaseChecks <:+ L.releaseChecks
      cases e with
      | tick w t =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        exact r.2.tick_invariant Q _ v t (fun s d _ hs => hs.trans (act_checks_suffix s d))
          (fun s o ds _ hs => hs.trans (recordOwn_checks_suffix s o ds)) (List.suffix_refl _)
      | deliver w o t =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        exact r.2.deliver_invariant Q _ v o t (fun s d _ hs => hs.trans (act_checks_suffix s d))
          (fun s x ds _ hs => hs.trans (recordOwn_checks_suffix s x ds)) (List.suffix_refl _)
      | restart w t =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        exact List.suffix_refl _
    · cases e <;> simp only [Event.node] at hw <;>
        simp only [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact List.suffix_refl _

/-- Durable release checks at a cut each belong to an actual event's check list. -/
theorem release_check_source {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    {q : ReleaseCheck (Fintype.card V)} (hq : q ∈ (Reads.atCut r v i).releaseChecks) :
    ∃ j < i, q ∈ Reads.releaseChecksAt r v j := by
  induction i with
  | zero => cases hq
  | succ i ih =>
    let pre := (Reads.atCut r v i).releaseChecks
    let post := (Reads.atCut r v (i + 1)).releaseChecks
    have hs : post.take (post.length - pre.length) ++ pre = post :=
      List.suffix_iff_eq_append.mp (checks_atCut_suffix r v i)
    change q ∈ post at hq
    rw [← hs] at hq
    rcases List.mem_append.mp hq with hnew | hold
    · exact ⟨i, Nat.lt_succ_self _, List.mem_reverse.mpr hnew⟩
    · obtain ⟨j, hj, hq⟩ := ih (by omega) hold
      exact ⟨j, hj.trans (Nat.lt_succ_self _), hq⟩

private def QueuedFromCheck (L : Local ep p) (P : Envelope p.n) : Prop :=
  ∃ B ∈ L.node.ac.blocks.map Prod.fst, B.parent.isSome = true ∧
    B.acPayload.bid.builder = P.signer ∧ B.slot = P.slot ∧ B.root = P.root ∧
    ∃ q ∈ L.releaseChecks, q.root = B.root ∧ q.slot = B.slot ∧
      (B.proposer ≠ P.signer → ep.eager P.signer.val = false →
        q.time ≤ 4 * p.ΔAC * q.slot + p.ΔAC + min p.ΔAC (ep.builderDelay : Time) ∧
        releaseCount (min p.n ep.headSeats) ≤ q.signers.card)

private def QueueChecked (L : Local ep p) : Prop :=
  ∀ P cs, (.data (.ac (.envelope P)), cs) ∈ L.outbox → QueuedFromCheck L P

private theorem QueuedFromCheck.mono {L U : Local ep p} {P : Envelope p.n}
    (h : QueuedFromCheck L P) (hs : L.releaseChecks <:+ U.releaseChecks) (hr : Retains L U) :
    QueuedFromCheck U P := by
  obtain ⟨B, hm, hp, hb, hs', hroot, q, hq, hqr, hqs, hqual⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact ⟨e.1, List.mem_map_of_mem (hr he), hp, hb, hs', hroot, q, hs.sublist.subset hq, hqr, hqs, hqual⟩

private theorem QueueChecked.release {L : Local ep p} (h : QueueChecked L) :
    QueueChecked (Family.release L) := by
  classical
  intro P cs hm
  by_cases ho : (.data (.ac (.envelope P)), cs) ∈ L.outbox
  · exact (h P cs ho).mono (release_checks_suffix L) (release_retains L)
  obtain ⟨B, hB, hb, hs, hr, hk, hp, q, hq, hqr, hqs, _, hqual⟩ := queued_envelope_check hm ho
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
  refine ⟨e.1, List.mem_map_of_mem (release_retains L he), hp, hb.trans hk.symm, hs, hr, q, ?_, hqr, hqs, ?_⟩
  · exact (List.mem_of_mem_take (List.mem_reverse.mp hq))
  · rw [hk]
    exact hqual

private theorem QueueChecked.ingest {L : Local ep p} (h : QueueChecked L)
    (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat)) : QueueChecked (Family.ingest L o ds) := by
  intro P cs hm
  obtain ⟨hc, ho⟩ := ingest_checks L o ds
  exact (h P cs (ho P cs hm)).mono (hc ▸ List.suffix_refl L.releaseChecks) (ingest_retains hh o ds)

private theorem QueueChecked.retry (k : Nat) {L : Local ep p} (h : QueueChecked L) (hh : Headers L) :
    QueueChecked (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : QueueChecked {L with pending := L.pending.erase e} := h
      have hh' : Headers {L with pending := L.pending.erase e} := hh
      exact ih (h'.ingest hh' e.1 e.2).release (hh'.ingest e.1 e.2).release

private theorem QueueChecked.process {L : Local ep p} (h : QueueChecked L)
    (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat)) : QueueChecked (Family.process L o ds) := by
  unfold Family.process
  refine (List.foldlRecOn (motive := fun U => QueueChecked U ∧ Headers U) _ _ ⟨h, hh⟩ ?_).1
  intro U ⟨hu, hU⟩ x _
  have hw := (hU.ingest x ds).release
  exact ⟨(hu.ingest hU x ds).release.retry _ hw, hw.retry _⟩

private theorem QueueChecked.recordOwn {L : Local ep p} (h : QueueChecked L)
    (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat)) : QueueChecked (Family.recordOwn L o ds) := by
  let U := Family.process L o ds
  have hU := hh.process o ds
  have hq := h.process hh o ds
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · rename_i e hm ha
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      have he := (onMessage_blocks U m).trans hU.erase
      refine QueueChecked.retry _ (fun P cs hmem => ?_) (hU.congr he)
      exact (hq P cs (onMessage_envelope_old U m P cs hmem)).mono (List.suffix_refl _) (fun _ hx => he.symm ▸ hx)
    · exact hq
  · exact hq

private theorem QueueChecked.act {L : Local ep p} (h : QueueChecked L) (hh : Headers L) (d : Duty) :
    QueueChecked (Family.act L d).1 := by
  classical
  cases d with
  | receive | release | tick => exact fun _ _ hm => nomatch hm
  | propose s =>
    intro P cs hm
    exact (h P cs (by simp only [Family.act] at hm; split at hm <;> exact hm)).mono
      (act_checks_suffix L _) (act_retains hh _)
  | offer s => simp only [Family.act]; split <;> exact h
  | attest =>
    intro P cs hm
    exact (h P cs (by simp only [Family.act] at hm; split at hm; exact hm; split at hm <;> exact hm)).mono
      (act_checks_suffix L _) (act_retains hh _)

private theorem queueChecked_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    QueueChecked (Reads.atCut r v i) ∧ Headers (Reads.atCut r v i) := by
  let Q : Local ep (pubOf r.1) → Prop := fun L => QueueChecked L ∧ Headers L
  change Q (Reads.atCut r v i)
  induction i with
  | zero =>
    refine And.intro ?_ (Headers.init ..)
    intro _ _ hm
    cases hm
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
          exact r.2.tick_invariant Q _ v t (fun s d _ hs => ⟨hs.1.act hs.2 d, hs.2.act d⟩)
            (fun s o ds _ hs => ⟨hs.1.recordOwn hs.2 o ds, hs.2.recordOwn o ds⟩) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact r.2.deliver_invariant Q _ v o t (fun s d _ hs => ⟨hs.1.act hs.2 d, hs.2.act d⟩)
            (fun s x ds _ hs => ⟨hs.1.recordOwn hs.2 x ds, hs.2.recordOwn x ds⟩) ih
        | restart w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          refine And.intro ?_ (ih.2.congr ih.2.erase)
          intro _ _ hm
          cases hm
      · cases e <;> simp only [Event.node] at hw <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih

private theorem QueueChecked.candidate {L : Local ep p} (h : QueueChecked L) (hh : Headers L) (d : Duty)
    (P : Envelope p.n) (cs : List (Object p.n))
    (hm : (.data (.ac (.envelope P)), cs) ∈ (Family.act L d).2) :
    QueuedFromCheck (Family.act L d).1 P := by
  classical
  cases d with
  | release => exact (h.release P cs hm).mono (List.suffix_refl _) (by intro _ he; exact he)
  | tick t =>
    let c := Goldilocks.Node.acCall L.key L.node t .tick
    have ho := transition_envelope_old L (c.1, [c.2]) P cs (by
      intro a ha
      have he := List.mem_singleton.mp ha
      injection he with he'
      subst a
      exact tick_no_envelope (params L) _ _ t L.key P) hm
    exact (h P cs ho).mono (act_checks_suffix L _) (act_retains hh _)
  | receive t =>
    let U : Local ep p := {L with time := t, pending := []}
    have hU : QueueChecked U ∧ Headers U := ⟨h, hh⟩
    have hR := List.foldlRecOn (motive := fun U => QueueChecked U ∧ Headers U)
      L.pending (fun u (o, ds) => Family.process u o ds) hU (by
        rintro W ⟨hW, hhW⟩ ⟨o, ds⟩ _
        exact ⟨hW.process hhW o ds, hhW.process o ds⟩)
    exact (hR.1 P cs hm).mono (List.suffix_refl _) (by intro _ he; exact he)
  | propose | offer => simp only [Family.act] at hm; split at hm <;> simp at hm
  | attest =>
    simp only [Family.act] at hm
    split at hm
    · simp at hm
    · split at hm <;> simp at hm

section Released

variable {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

private noncomputable abbrev RunProto := protoOf (epbsFamily ep) r.1

private theorem observed_of_communicated (hv : (epbsSystem ep V).Valid r)
    {o : Object (Fintype.card V)} (ho : ∃ v t outer,
      (r.2.releases v outer t ∨ r.2.receives v outer t) ∧ o ∈ outer.parts) :
    o ∈ r.2.Observed := by
  obtain ⟨v, t, outer, hcomm, hpart⟩ := ho
  have observe (i : Nat) (e : Event V (Object (Fintype.card V)))
      (he : r.2.events[i]? = some e) (hw : e.node = v)
      (hc : o ∈ r.2.ViewIdx v (i + 1)) : o ∈ r.2.Observed := by
    have ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
    refine ⟨v, i + 1, hlt, ?_, hc⟩
    change v ∉ r.2.faultyAt (r.2.cutTime (i + 1))
    have hh := hv.honest_only e (hget ▸ List.getElem_mem hlt)
    have ht : r.2.cutTime (i + 1) = e.time := by simp only [Run.cutTime, he]; rfl
    exact fun hf => hh (hw.symm ▸ (ht ▸ hf))
  rcases hcomm with ⟨i, hs, ho⟩ | ⟨i, hi⟩
  · have hc : o ∈ r.2.ViewIdx v (i + 1) :=
      r.2.mem_viewIdx_iff.mpr ⟨i, outer, Nat.lt_succ_self _, Or.inl ⟨t, hs, ho⟩, hpart⟩
    rcases hs with he | ⟨x, he⟩
    · exact observe i (.tick v t) he rfl hc
    · exact observe i (.deliver v x t) he rfl hc
  · exact observe i (.deliver v outer t) hi rfl
      (r.2.mem_viewIdx_iff.mpr ⟨i, outer, Nat.lt_succ_self _, Or.inr ⟨t, hi⟩, hpart⟩)

/-- Root identity determines the full admitted header among observed wire proposals. -/
theorem wire_proposal_unique (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {B C : Beacon (Fintype.card V)}
    (hB : WireProposal ep r B) (hC : WireProposal ep r C) (hroot : B.root = C.root) : B = C := by
  obtain ⟨v, t, o, hcomm, x, hx, i, hxi, hxa, hBi⟩ := hB
  obtain ⟨w, u, p, hcomm', y, hy, j, hyj, hya, hCj⟩ := hC
  have ho := observed_of_communicated r hv ⟨v, t, o, hcomm, hx⟩
  have hp := observed_of_communicated r hv ⟨w, u, p, hcomm', hy⟩
  have item_eq (z : Object (Fintype.card V)) (k : Item (Fintype.card V))
      (hm : z.msg = .item k) : z.item? = some k := by
    cases z
    change _ = _ at hm
    cases hm
    rfl
  have hi := item_eq x i hxi
  have hj := item_eq y j hyj
  have hh : r.2.hash i = r.2.hash j := by
    rw [hBi, hCj] at hroot
    change taggedRoot ep.genesisRoot (r.2.hash i) = taggedRoot ep.genesisRoot (r.2.hash j) at hroot
    unfold taggedRoot at hroot
    split_ifs at hroot <;> omega
  have he : i = j := by
    by_contra hne
    exact hnc ⟨i, j, hne, ⟨x, ho, hi⟩, ⟨y, hp, hj⟩, hh⟩
  subst j
  have hs : C.slot = B.slot := by rw [hBi, hCj]; rfl
  have hks := r.2.selected_of_observed hv ho (Obj.Contains.refl x)
    hxa (fun _ hd => nomatch hxi.symm.trans hd)
  have hks' := r.2.selected_of_observed hv hp (Obj.Contains.refl y)
    hya (fun _ hd => nomatch hyj.symm.trans hd)
  rw [hs] at hks'
  have hcard : (r.2.sel (.proposer B.slot)).card ≤ 1 := by
    have h := hv.selValid (.proposer B.slot)
    change (r.2.sel (.proposer B.slot)).card = min 1 (Fintype.card V) at h
    exact h.le.trans (min_le_left ..)
  have hk := Finset.card_le_one.mp hcard _ hks _ hks'
  rw [hBi, hCj, hk]

private theorem releaseAll_checks_suffix (v : V) (nd : Model.Node (RunProto r))
    (cs : List (Object (Fintype.card V))) (hh : Headers nd.st) :
    let post := (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1.st
    (nd.st.releaseChecks <:+ post.releaseChecks) ∧ Retains nd.st post := by
  exact (releaseAll_invariant (P := RunProto r)
    (fun L => (nd.st.releaseChecks <:+ L.releaseChecks) ∧ Retains nd.st L ∧ Headers L)
    r.2.hash (r.2.ownKey v) nd cs
    (fun s o ds _ hs => ⟨List.IsSuffix.trans hs.1 (recordOwn_checks_suffix s o ds),
      hs.2.1.trans (recordOwn_retains hs.2.2 o ds), hs.2.2.recordOwn o ds⟩)
    ⟨List.suffix_refl _, fun _ he => he, hh⟩).imp_right And.left

private theorem dutyStep_checks (v : V) (nd : Model.Node (RunProto r)) (d : Duty)
    (hq : QueueChecked nd.st ∧ Headers nd.st) :
    let result := r.2.dutyStep v nd d
    (QueueChecked result.1.st ∧ Headers result.1.st) ∧
      (nd.st.releaseChecks <:+ result.1.st.releaseChecks) ∧ Retains nd.st result.1.st ∧
      ∀ o ∈ result.2, ∀ P : Envelope (Fintype.card V), o.msg = .data (.ac (.envelope P)) →
        QueuedFromCheck result.1.st P := by
  dsimp only
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  split
  · rename_i hk
    have hs := releaseAll_checks_suffix r v
      ⟨(Family.act nd.st d).1, nd.seen⟩ (r.2.signedCandidate v d (Family.act nd.st d).2) (hq.2.act d)
    exact ⟨releaseAll_invariant (P := RunProto r) (fun L => QueueChecked L ∧ Headers L) _ _ _ _
      (fun s o ds _ h => ⟨QueueChecked.recordOwn (L := s) h.1 h.2 o ds, h.2.recordOwn o ds⟩)
      ⟨hq.1.act hq.2 d, hq.2.act d⟩, (act_checks_suffix nd.st d).trans hs.1,
      (act_retains hq.2 d).trans hs.2, fun o ho P hm => by
      obtain ⟨m, cs, hc, _, _, rfl⟩ := r.2.mem_signedCandidate.mp
        (releaseAll_subset _ _ _ _ _ ho)
      change m = _ at hm
      subst m
      exact (hq.1.candidate hq.2 d P cs hc).mono hs.1 hs.2⟩
  · exact ⟨hq, List.suffix_refl _, fun _ he => he, fun _ h => nomatch h⟩

private theorem runDuties_checks (v : V) (nd : Model.Node (RunProto r)) (ds : List Duty)
    (hq : QueueChecked nd.st ∧ Headers nd.st) :
    let result := r.2.runDuties v nd ds
    Headers result.1.st ∧ (nd.st.releaseChecks <:+ result.1.st.releaseChecks) ∧ Retains nd.st result.1.st ∧
      ∀ o ∈ result.2, ∀ P : Envelope (Fintype.card V), o.msg = .data (.ac (.envelope P)) →
        QueuedFromCheck result.1.st P := by
  induction ds generalizing nd with
  | nil => exact ⟨hq.2, List.suffix_refl _, fun _ he => he, fun _ h => nomatch h⟩
  | cons d ds ih =>
    dsimp only
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    have ⟨hstep, hs, hr, ho⟩ := dutyStep_checks r v nd d hq
    have ⟨hh, ht, hrt, htail⟩ := ih _ hstep
    refine ⟨hh, hs.trans ht, hr.trans hrt, fun o hm P hp => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact (ho o hm P hp).mono ht hrt
    · exact htail o hm P hp

private theorem runDuties_gossip_checks (v : V) (nd : Model.Node (RunProto r)) (ds : List Duty)
    (t : Time) (hq : QueueChecked nd.st ∧ Headers nd.st) (o : Object (Fintype.card V))
    (P : Envelope (Fintype.card V)) (hm : o.msg = .data (.ac (.envelope P)))
    (letResult : let result := r.2.runDuties v nd ds
      o ∈ result.2 ++ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) result.1
        (gossipCandidates (RunProto r) result.1.st t)).2) :
    let result := r.2.runDuties v nd ds
    QueuedFromCheck (releaseAll (RunProto r) r.2.hash (r.2.ownKey v)
      result.1 (gossipCandidates (RunProto r) result.1.st t)).1.st P := by
  let result := r.2.runDuties v nd ds
  let cs := gossipCandidates (RunProto r) result.1.st t
  change o ∈ result.2 ++ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) result.1 cs).2 at letResult
  rcases List.mem_append.mp letResult with ho | ho
  · obtain ⟨hh, _, _, hsource⟩ := runDuties_checks r v nd ds hq
    obtain ⟨hs, hr⟩ := releaseAll_checks_suffix r v result.1 cs hh
    exact (hsource o ho P hm).mono hs hr
  · obtain ⟨mc, hc, rfl⟩ := mem_gossipCandidates.mp (releaseAll_subset _ _ _ _ _ ho)
    change mc.1 = _ at hm
    change mc ∈ (if result.1.st.relay.isEmpty then [] else [(.data .forwarded, result.1.st.relay)]) at hc
    split at hc
    · cases hc
    · cases List.mem_singleton.mp hc
      cases hm

private theorem releasedEnvelope_check (v : V) (o : Object (Fintype.card V)) (t : Time)
    (P : Envelope (Fintype.card V)) (hm : o.msg = .data (.ac (.envelope P)))
    (ho : r.2.releases v o t) :
    ∃ i ≤ r.2.events.length, QueuedFromCheck (Reads.atCut r v i) P := by
  obtain ⟨i, he, ho⟩ := ho
  have hi : i < r.2.events.length := by
    rcases he with he | ⟨_, he⟩ <;> exact List.getElem?_eq_some_iff.mp he |>.choose
  refine ⟨i + 1, hi, ?_⟩
  have hq := queueChecked_atCut r v i
  unfold Reads.atCut
  rcases he with he | ⟨x, he⟩
  · rw (config := {transparency := .default}) [r.2.stateBefore_succ he]
    simp only [Run.step, Function.update_self]
    simp only [Run.releasesAt, he] at ho
    let nd := r.2.stateBefore i v
    let start : Model.Node (RunProto r) := ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
    cases hw : r.1.awake v t
    · rw (config := {transparency := .default}) [r.2.tick_of_asleep _ _ _ hw] at ho
      cases ho
    · rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ hw] at ho ⊢
      exact runDuties_gossip_checks r v start ((RunProto r).duties t) t hq o P hm ho
  · rw (config := {transparency := .default}) [r.2.stateBefore_succ he]
    simp only [Run.step, Function.update_self]
    simp only [Run.releasesAt, he] at ho
    let nd := r.2.stateBefore i v
    let start : Model.Node (RunProto r) := ⟨(RunProto r).process nd.st x (digests r.2.hash x), nd.seen ++ [x]⟩
    exact runDuties_gossip_checks r v start ((RunProto r).deliverDuties t) t hq o P hm ho

end Released

private theorem stamp_ne_top_source {α : Type} (entries : List (α × Time)) (ok : α → Prop)
    (h : State.stamp entries ok ≠ ⊤) : ∃ e ∈ entries, ok e.1 := by
  classical
  by_contra hn
  apply h
  unfold State.stamp
  refine List.foldlRecOn (motive := fun x => x = ⊤) _ _ rfl ?_
  intro u rfl e he
  exact ite_eq_right (fun ho => (hn ⟨e, he, ho⟩).elim)

private theorem mem_headView_support {n : Nat} (A : State n) (Φ : Frame n) (s : Nat)
    (a : HeadVote n) : a ∈ (A.headView Φ s ⊤).support ↔
      (∃ t, (a, t) ∈ A.heads ∧ a.slot = s ∧ Goldilocks.AC.ETime.of t < ⊤) ∧
      A.headStamp Φ a < ⊤ := by
  unfold State.headView Pool.read
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨⟨v,t⟩, ⟨hm, ht⟩, rfl⟩, hs⟩
    exact ⟨⟨t, hm, of_decide_eq_true ht⟩, hs⟩
  · rintro ⟨⟨t, hm, ht⟩, hs⟩
    exact ⟨⟨(a,t), ⟨hm, decide_eq_true ht⟩, rfl⟩, hs⟩

private theorem headView_source {n : Nat} (A : State n) (Φ : Frame n) (s : Nat)
    (a : HeadVote n) (ha : a ∈ (A.headView Φ s ⊤).support) :
    (∃ t, (a, t) ∈ A.heads) ∧ A.headStamp Φ a < ⊤ := by
  unfold State.headView Pool.read at ha
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter] at ha
  obtain ⟨⟨⟨w, t⟩, ⟨he, _⟩, hwa⟩, hstamp⟩ := ha
  exact ⟨⟨t, hwa ▸ he⟩, hstamp⟩

private theorem backed_view_retained {L : Local ep p} {B : Beacon p.n}
    (matchRoot : ∀ C ∈ L.node.ac.blocks.map Prod.fst, C.root = B.root → C = B)
    {seats : Finset (Fin p.n)}
    (hne : (exactSigners B seats (fun a => backed L.seen (.head a))
      (L.node.ac.headView (Goldilocks.Node.frame L.node) B.slot ⊤).support).Nonempty) :
    B ∈ L.node.ac.blocks.map Prod.fst ∧ ∃ e ∈ L.node.ac.heads, e.1.slot = B.slot := by
  classical
  obtain ⟨k, hk⟩ := hne
  simp only [exactSigners, Finset.mem_filter] at hk
  obtain ⟨_, a, ha, _, _, hslot, hroot⟩ := hk
  obtain ⟨⟨t, he⟩, hstamp⟩ := headView_source _ _ _ a ha
  unfold State.headStamp at hstamp
  split at hstamp
  swap
  · exact (lt_irrefl _ hstamp).elim
  have hb : State.stamp L.node.ac.blocks (fun C => C.root = a.target.root) < ⊤ := by
    unfold State.targetStamp at hstamp
    split at hstamp
    · exact lt_of_le_of_lt (le_max_left ..) hstamp
    · exact hstamp
  obtain ⟨b, hb, hr⟩ := stamp_ne_top_source _ _ hb.ne
  have hm := List.mem_map_of_mem (f := Prod.fst) hb
  exact ⟨matchRoot b.1 hm (hr.trans hroot) ▸ hm, (a, t), he, hslot⟩

open Classical in
/-- A release call checks every retained candidate of its slot, even if the slot has
already been used or the builder has not offered the bid. -/
theorem release_checks_retained {L : Local ep p} {B : Beacon p.n}
    (hB : B ∈ L.node.ac.blocks.map Prod.fst) (hb : B.acPayload.bid.builder = L.key)
    (hs : B.slot = (params L).slot L.time) (hp : B.parent.isSome = true) :
    ∃ q ∈ ((Family.release L).releaseChecks.take
        ((Family.release L).releaseChecks.length - L.releaseChecks.length)).reverse,
      q.root = B.root ∧ q.slot = B.slot ∧ q.time = L.time ∧
      ∀ seats : Finset (Fin p.n), exactSigners B seats (fun a => backed L.seen (.head a))
        (L.node.ac.headView (Goldilocks.Node.frame L.node) B.slot ⊤).support ⊆ q.signers := by
  have hmatch : (B.acPayload.bid.builder == L.key &&
      B.slot == (params L).slot L.time && B.parent.isSome) = true := by
    simp [hb, hs, hp]
  unfold Family.release
  dsimp only
  have hcount (i : Fin p.n) (seats : Finset (Fin p.n))
      (hi : i ∈ exactSigners B seats (fun a => backed L.seen (.head a))
        (L.node.ac.headView (Goldilocks.Node.frame L.node) B.slot ⊤).support) :
      i ∈ ({a ∈ (L.node.ac.headView (Goldilocks.Node.frame L.node) ((params L).slot L.time) ⊤).support |
        a.target.root = B.root}).image Ballot.signer := by
    simp only [exactSigners, Finset.mem_filter] at hi
    obtain ⟨_, a, ha, _, hk, _, hr⟩ := hi
    rw [← hs]
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hr⟩, hk⟩
  split <;>
    simp only [List.length_append, Nat.add_sub_cancel, List.take_append_length,
      List.reverse_reverse] <;>
    exact ⟨_, List.mem_map_of_mem (List.mem_filter.mpr ⟨hB, hmatch⟩), rfl, hs.symm, rfl,
      fun seats _ hi => hcount _ seats hi⟩

private noncomputable def heldSigners (B : Beacon p.n) (seats : Finset (Fin p.n))
    (L : Local ep p) : Finset (Fin p.n) :=
  exactSigners B seats (fun a => backed L.seen (.head a))
    (L.node.ac.headView (Goldilocks.Node.frame L.node) B.slot ⊤).support

private def Covered (B : Beacon p.n) (seats : Finset (Fin p.n)) (L : Local ep p) : Prop :=
  (heldSigners B seats L).Nonempty → ∃ q ∈ L.releaseChecks,
    q.root = B.root ∧ q.slot = B.slot ∧ q.time ≤ L.time ∧ heldSigners B seats L ⊆ q.signers

private theorem release_covers {L : Local ep p} {B : Beacon p.n} {seats : Finset (Fin p.n)}
    (hb : B.acPayload.bid.builder = L.key) (hp : B.parent.isSome = true)
    (hB : (heldSigners B seats L).Nonempty → B ∈ L.node.ac.blocks.map Prod.fst)
    (hs : B.slot = (params L).slot L.time) : Covered B seats (Family.release L) := by
  have he : heldSigners B seats (Family.release L) = heldSigners B seats L := by
    unfold Family.release
    dsimp only
    split <;> rfl
  intro hn
  obtain ⟨q, hq, hr, hslot, ht, hkeys⟩ := release_checks_retained (hB (he ▸ hn)) hb hs hp
  exact ⟨q, List.mem_of_mem_take (List.mem_reverse.mp hq), hr, hslot, by
    unfold Family.release
    dsimp only
    split <;> exact ht.le, he.symm ▸ hkeys seats⟩

private theorem release_covers_of_slot_le {L : Local ep p} {B : Beacon p.n} {seats : Finset (Fin p.n)}
    (hb : B.acPayload.bid.builder = L.key) (hp : B.parent.isSome = true)
    (hroot : ∀ C ∈ L.node.ac.blocks.map Prod.fst, C.root = B.root → C = B)
    (hheads : ∀ e ∈ L.node.ac.heads, e.1.slot ≤ (params L).slot L.time)
    (hs : (params L).slot L.time ≤ B.slot) : Covered B seats (Family.release L) := by
  have he : heldSigners B seats (Family.release L) = heldSigners B seats L := by
    unfold Family.release
    dsimp only
    split <;> rfl
  intro hn
  obtain ⟨hB, e, he', hslot⟩ := backed_view_retained hroot (he ▸ hn : (heldSigners B seats L).Nonempty)
  have hslot' : B.slot = (params L).slot L.time := (hslot ▸ hheads e he').antisymm hs
  exact release_covers hb hp (fun _ => hB) hslot' hn

open Classical in
private theorem retry_preserves_checked {Q C : Local ep p → Prop} (k : Nat) (L : Local ep p)
    (hstep : ∀ U e, e ∈ U.pending → Q U →
      Q (Family.ingest { U with pending := U.pending.erase e } e.1 e.2))
    (hcheck : ∀ U, Q U → Q (Family.release U) ∧ C (Family.release U))
    (hQ : Q L) (hC : C L) : Q (Family.retry k L) ∧ C (Family.retry k L) := by
  induction k generalizing L with
  | zero => exact ⟨hQ, hC⟩
  | succ k ih =>
    rw [Family.retry]
    split
    · exact ⟨hQ, hC⟩
    · rename_i e he
      obtain ⟨hQ', hC'⟩ := hcheck _ (hstep _ e (List.mem_of_find?_eq_some he) hQ)
      exact ih _ hQ' hC'

open Classical in
private theorem process_checks_after_last_part {Q C : Local ep p → Prop}
    (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (hretry : ∀ U e, e ∈ U.pending → Q U →
      Q (Family.ingest { U with pending := U.pending.erase e } e.1 e.2))
    (hingest : ∀ U x, x ∈ o.parts → Q U → Q (Family.ingest U x ds))
    (hcheck : ∀ U, Q U → Q (Family.release U) ∧ C (Family.release U))
    (hQ : Q L) : Q (Family.process L o ds) ∧ C (Family.process L o ds) := by
  have hpart : o.parts.reverse ≠ [] := by
    cases o
    simp [Obj.parts]
  have onPart (U : Local ep p) (x : Object p.n) (hx : x ∈ o.parts) (h : Q U) :
      let W := Family.release (Family.ingest U x ds)
      Q (Family.retry W.pending.length W) ∧ C (Family.retry W.pending.length W) := by
    obtain ⟨hQ', hC'⟩ := hcheck _ (hingest U x hx h)
    exact retry_preserves_checked _ _ hretry hcheck hQ' hC'
  unfold Family.process
  generalize he : o.parts.reverse = xs at hpart ⊢
  cases xs with
  | nil => exact (hpart rfl).elim
  | cons x xs =>
    rw [List.foldl_cons]
    apply List.foldlRecOn (motive := fun U => Q U ∧ C U)
    · exact onPart L x (List.mem_reverse.mp (he ▸ List.mem_cons_self)) hQ
    · exact fun U h y hy => onPart U y (List.mem_reverse.mp (he ▸ List.mem_cons_of_mem _ hy)) h.1

private theorem restart_covers (L : Local ep p) (k : Fin p.n) (t : Time)
    (B : Beacon p.n) (seats : Finset (Fin p.n)) :
    let U : Local ep p := { L with
      time := t, pending := [], outbox := [], node := (Goldilocks.Node.restart k L.node t).1 }
    Covered B seats U := by
  let U : Local ep p := { L with
    time := t, pending := [], outbox := [], node := (Goldilocks.Node.restart k L.node t).1 }
  change Covered B seats U
  rintro ⟨i, hi⟩
  change i ∈ exactSigners B seats (fun a => backed U.seen (.head a))
    (U.node.ac.headView (Goldilocks.Node.frame U.node) B.slot ⊤).support at hi
  simp only [exactSigners, Finset.mem_filter] at hi
  obtain ⟨_, a, ha, _⟩ := hi
  obtain ⟨⟨u, hu⟩, _⟩ := headView_source _ _ _ a ha
  exact (List.not_mem_nil hu).elim

private theorem Covered.mono {L U : Local ep p} {B : Beacon p.n} {seats : Finset (Fin p.n)}
    (h : Covered B seats L) (hs : heldSigners B seats U ⊆ heldSigners B seats L)
    (hc : L.releaseChecks <:+ U.releaseChecks) (ht : L.time ≤ U.time) : Covered B seats U := by
  intro hn
  obtain ⟨q, hq, hr, hslot, htime, hk⟩ := h (hn.mono hs)
  exact ⟨q, hc.sublist.subset hq, hr, hslot, htime.trans ht, hs.trans hk⟩

private theorem Covered.clock {L : Local ep p} {B : Beacon p.n} {seats : Finset (Fin p.n)}
    (h : Covered B seats L) (t : Time) (ht : L.time ≤ t) (tx : Nat) :
    Covered B seats {L with
      time := t, relay := [], node := {L.node with ac := {L.node.ac with input := tx}}} :=
  h.mono (Finset.Subset.rfl) (List.suffix_refl _) ht

private theorem Covered.attest {L : Local ep p} {B : Beacon p.n} {seats : Finset (Fin p.n)}
    (h : Covered B seats L) (hh : Headers L) : Covered B seats (Family.act L .attest).1 := by
  unfold Family.act
  dsimp only
  let U : Local ep p := {L with node := (Goldilocks.Node.acToFG L.node L.time).1}
  have hview : heldSigners B seats U = heldSigners B seats L := by
    have he : eraseState L.node.ac = L.node.ac := by
      cases hA : L.node.ac
      have hb := hh.erase
      simp only [hA, eraseState] at hb ⊢
      rw [hb]
    unfold heldSigners
    change (exactSigners B seats _ ((eraseState L.node.ac).headView
      (Goldilocks.Node.frame L.node) B.slot ⊤).support) = _
    rw [he]
  have hm : Covered B seats U := h.mono (fun _ hx => hview ▸ hx) (List.suffix_refl _) (le_refl L.time)
  split
  · exact hm
  · split <;> exact hm

section Boundary

variable {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- Separate the duties before the explicit release from the duties after it. The two
lists do not share an invariant: `Q` is established at release, not at every duty. -/
private theorem runDuties_release_boundary (v : V) (nd : Model.Node (RunProto r))
    (before after : List Duty) (Q : Local ep (pubOf r.1) → Prop)
    (hselected : r.2.ownKey v ∈ r.2.sel .builder)
    (hreleased : Q (Family.act (r.2.runDuties v nd before).1.st .release).1)
    (hown : ∀ L o ds, Q L → Q (Family.recordOwn L o ds))
    (hact : ∀ L d, d ∈ after → Q L → Q (Family.act L d).1) :
    Q (r.2.runDuties v nd (before ++ .release :: after)).1.st := by
  have happ (xs ys : List Duty) (start : Model.Node (RunProto r)) :
      (r.2.runDuties v start (xs ++ ys)).1 =
        (r.2.runDuties v (r.2.runDuties v start xs).1 ys).1 := by
    induction xs generalizing start with
    | nil => rfl
    | cons d xs ih =>
      simp only [List.cons_append]
      rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons]
      exact ih _
  rw [happ]
  rw (config := {transparency := .default}) [r.2.runDuties_cons]
  apply r.2.runDuties_invariant Q v after _ hact (fun s o ds _ h => hown s o ds h)
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  have hk : r.2.ownKey v ∈ r.2.sel ((RunProto r).role .release) := hselected
  split
  swap
  · contradiction
  exact releaseAll_invariant (P := RunProto r) Q _ _ _ _ (fun s o ds _ h => hown s o ds h) hreleased

private def beforeTickRelease (Δ t : Time) : List Duty :=
  let s := (t / (4 * Δ)).toNat
  [Duty.tick t] ++ (if t > 0 ∧ t % (4 * Δ) = 0 then [.propose s] else []) ++
    (if t % (4 * Δ) = 2 * Δ then [.offer (s + 1)] else []) ++ [.receive t]

private theorem tick_deliver_release_boundary (v : V) (nd : Model.Node (RunProto r)) (t : Time)
    (Q : Local ep (pubOf r.1) → Prop) (hv : (epbsSystem ep V).Valid r)
    (hown : ∀ L o ds, Q L → Q (Family.recordOwn L o ds))
    (hattest : ∀ L, Q L → Q (Family.act L .attest).1)
    (htick : let start : Model.Node (RunProto r) :=
      ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
      Q (Family.act (r.2.runDuties v start (beforeTickRelease r.1.ΔAC t)).1.st .release).1)
    (hdeliver : ∀ o, let start : Model.Node (RunProto r) :=
      ⟨(RunProto r).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
      Q (Family.act (r.2.runDuties v start [.receive t]).1.st .release).1)
    (hsleep : Q ((RunProto r).clock nd.st t (mempool r.2.inbox v t))) :
    Q (r.2.tick nd v t).1.st ∧ ∀ o, Q (r.2.deliver nd v o t).1.st := by
  have hsel := hv.selValid .builder
  change r.2.sel .builder = Finset.univ at hsel
  have hk : r.2.ownKey v ∈ r.2.sel .builder := hsel.symm ▸ Finset.mem_univ _
  have gossip (start : Model.Node (RunProto r)) (h : Q start.st) :
      Q (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) start
        (gossipCandidates (RunProto r) start.st t)).1.st :=
    releaseAll_invariant (P := RunProto r) Q _ _ _ _ (fun s o ds _ hs => hown s o ds hs) h
  constructor
  · cases hw : r.1.awake v t
    · rw (config := {transparency := .default}) [r.2.tick_of_asleep _ _ _ hw]
      exact hsleep
    · rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ hw]
      apply gossip
      let before := beforeTickRelease r.1.ΔAC t
      have hd : (RunProto r).duties t = before ++ .release :: [.attest] := by
        change _ ++ [Duty.receive t, Duty.release, Duty.attest] = _
        exact (List.append_assoc _ [Duty.receive t] [Duty.release, Duty.attest]).symm
      rw [hd]
      apply runDuties_release_boundary r v _ before [.attest] Q hk htick hown
      intro L d hd hL
      obtain rfl := List.mem_singleton.mp hd
      exact hattest L hL
  · intro o
    change Q (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) _ (gossipCandidates (RunProto r) _ t)).1.st
    apply gossip
    apply runDuties_release_boundary r v _ [.receive t] [] Q hk (hdeliver o) hown
    intro _ _ hd
    cases hd

end Boundary

private theorem optimistic_envelopes (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).envelopes = A.envelopes := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem optimistic_heads (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).heads = A.heads := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem optimistic_voted (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).voted = A.voted := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_head_source (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (t : Time) (a : HeadVote sp.n) {e : HeadVote sp.n × Time}
    (he : e ∈ (AC.receive sp A t (.head a)).heads) : e = (a, t) ∨ e ∈ A.heads := by
  simp only [AC.receive, Pool.receive] at he
  split at he
  · exact List.mem_cons.mp he
  · exact Or.inr he

private theorem tryHead_head_source (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t i).1.heads, e ∈ A.heads ∨
      (e.1.signer = i ∧ e.1.slot = sp.slot t ∧ e.2 = t ∧ A.voted ≠ sp.slot t) := by
  classical
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.heads = A.heads := by
    rw [← show (AC.walk sp A Φ t false).1.heads = A.heads from rfl, hw]
  split
  · exact fun _ he => Or.inl he
  rename_i hgate
  have hv : A.voted ≠ sp.slot t := fun hv => hgate (Or.inr (Or.inl hv))
  split
  · exact fun _ he => Or.inl he
  split
  · exact fun _ he => Or.inl (hU ▸ he)
  intro e he
  rw [optimistic_heads] at he
  rcases receive_head_source sp _ t _ he with rfl | he
  · exact Or.inr ⟨rfl, rfl, rfl, hv⟩
  · exact Or.inl (hU ▸ he)

private def HeadBound {n : Nat} (A : State n) (slot : Nat) : Prop :=
  ∀ e ∈ A.heads, e.1.slot ≤ slot

private theorem HeadBound.receive (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (t : Time) (m : Message sp.n) (h : HeadBound A (sp.slot t)) :
    HeadBound (AC.receive sp A t m) (sp.slot t) := by
  cases m with
  | head a =>
    intro e he
    simp only [AC.receive, Pool.receive] at he
    split at he
    · rename_i htest
      rcases List.mem_cons.mp he with rfl | he
      · exact htest.2.1
      · exact h e he
    · exact h e he
  | ptc _ => exact h
  | envelope _ => dsimp only [AC.receive]; split <;> exact h
  | observation _ => dsimp only [AC.receive]; split <;> exact h
  | bid _ => dsimp only [AC.receive]; split <;> exact h

private theorem HeadBound.tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) (h : HeadBound A (sp.slot t)) :
    HeadBound (AC.tryHead sp A Φ t i).1 (sp.slot t) := by
  intro e he
  rcases tryHead_head_source sp A Φ t i e he with he | ⟨_, hs, _⟩
  · exact h e he
  · exact hs.le

private theorem HeadBound.onMessage {L : Local ep p} (m : Message p.n)
    (h : HeadBound L.node.ac ((params L).slot L.time)) :
    HeadBound (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac ((params L).slot L.time) := by
  let A := AC.receive (params L) (eraseState L.node.ac) L.time m
  let Φ := eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)
  apply HeadBound.tryHead (params L) (AC.optimistic (params L) A Φ L.time) Φ L.time L.key
  intro e he
  exact HeadBound.receive (params L) (eraseState L.node.ac) L.time m h e
    ((optimistic_heads (params L) A Φ L.time) ▸ he)

private theorem HeadBound.onBlock {L : Local ep p} (B : Beacon p.n)
    (h : HeadBound L.node.ac ((params L).slot L.time)) :
    HeadBound (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac ((params L).slot L.time) := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  · rename_i fg hf
    let Φ := eraseFrame (show Frame p.n from Goldilocks.Node.frame {L.node with fg := fg})
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C, L.time) :: A.blocks}
    apply HeadBound.tryHead (params L) (AC.optimistic (params L) U Φ L.time) Φ L.time L.key
    intro e he
    have he := (optimistic_heads (params L) U Φ L.time) ▸ he
    dsimp only [U] at he
    split at he <;> exact h e he

private theorem HeadBound.tick (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) (h : HeadBound A (sp.slot t)) :
    HeadBound (AC.tick sp A Φ t i).1 (sp.slot t) := by
  unfold AC.tick
  dsimp only
  split
  · exact h
  split
  · exact h.tryHead sp A Φ t i
  split
  · have hU : HeadBound (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1))
        (sp.slot t) := by
      split
      · exact h
      · unfold AC.regular AC.record
        dsimp only
        split <;> (try split_ifs) <;> exact h
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split <;> exact hU
  · exact h

private def LocalHeadBound (L : Local ep p) : Prop := HeadBound L.node.ac ((params L).slot L.time)

private theorem LocalHeadBound.ingest {L : Local ep p} (o : Object p.n) (ds : List (Item p.n × Nat))
    (h : LocalHeadBound L) : LocalHeadBound (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · split <;> exact h
  split
  · rename_i m hm
    split
    · let U : Local ep p := {L with
        seen := o :: L.seen, relay := if o.auth = .none then L.relay else o :: L.relay}
      exact HeadBound.onMessage (L := U) m h
    · exact h
  · split <;> exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · rename_i accepted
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
        have hw : LocalHeadBound W := HeadBound.onBlock (L := U) B h
        change LocalHeadBound (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact hw
      · exact h
    · exact h

/-- Recording the local sample can only add the builder's own current-slot HEAD.
If every backed own vote in this slot is already accounted for by `voted`, the
sample cannot insert any new HEAD backed by the pre-observation wire view. -/
theorem observation_backed_heads {L : Local ep p} (sample : SampleObs)
    (hown : ∀ a : HeadVote p.n, a.signer = L.key → a.slot = (params L).slot L.time →
      backed L.seen (.head a) → L.node.ac.voted = a.slot) :
    ∀ e ∈ (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample)).1.ac.heads,
      backed L.seen (.head e.1) → e ∈ L.node.ac.heads := by
  let A := AC.receive (params L) (eraseState L.node.ac) L.time (.observation sample)
  let Φ := eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)
  let U := AC.optimistic (params L) A Φ L.time
  have ha : A.heads = L.node.ac.heads ∧ A.voted = L.node.ac.voted := by
    unfold A AC.receive
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  have hv : U.voted = A.voted := optimistic_voted (params L) A Φ L.time
  intro e he hb
  rcases tryHead_head_source (params L) U Φ L.time L.key e he with he | ⟨hk, hs, _, hn⟩
  · exact ((optimistic_heads ..).trans ha.1) ▸ he
  · exact (hn ((hv.trans ha.2).trans ((hown e.1 hk hs hb).trans (congrArg Int.ofNat hs)))).elim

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
  split
  · exact hU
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

private theorem Covered.observation {L : Local ep p} {B : Beacon p.n} {seats : Finset (Fin p.n)}
    (h : Covered B seats L) (hh : Headers L) (sample : SampleObs)
    (hown : ∀ a : HeadVote p.n, a.signer = L.key → a.slot = (params L).slot L.time →
      backed L.seen (.head a) → L.node.ac.voted = a.slot) :
    Covered B seats (transition L (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample))) := by
  classical
  let U := transition L (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample))
  have hb : U.node.ac.blocks = L.node.ac.blocks := (onMessage_blocks L _).trans hh.erase
  have he : U.node.ac.envelopes = L.node.ac.envelopes := by
    change (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample)).1.ac.envelopes = _
    rw (config := {transparency := .default}) [onMessage_envelopes L (.observation sample)]
    simp only [AC.receive]
    split <;> rfl
  have hf : Goldilocks.Node.frame U.node = Goldilocks.Node.frame L.node := rfl
  apply h.mono (L := L) (U := U) ?_ (List.suffix_refl _) (le_refl _)
  intro k hk
  simp only [heldSigners, exactSigners, Finset.mem_filter] at hk ⊢
  obtain ⟨hk, a, ha, hva, hr⟩ := hk
  refine ⟨hk, a, ?_, hva, hr⟩
  obtain ⟨⟨t, hv, hslot, htime⟩, hs⟩ := (mem_headView_support U.node.ac _ _ a).mp ha
  refine (mem_headView_support L.node.ac _ _ a).mpr ⟨⟨t,
    observation_backed_heads sample hown (a,t) hv hva, hslot, htime⟩, ?_⟩
  simpa only [State.headStamp, State.targetStamp, hf, hb, he] using hs

open Classical in
private theorem recordOwn_preserves_checked {Q : Local ep p → Prop}
    {B : Beacon p.n} {seats : Finset (Fin p.n)} {L : Local ep p}
    (o : Object p.n) (ds : List (Item p.n × Nat))
    (hretry : ∀ U e, e ∈ U.pending → Q U →
      Q (Family.ingest { U with pending := U.pending.erase e } e.1 e.2))
    (hingest : ∀ U x, x ∈ o.parts → Q U → Q (Family.ingest U x ds))
    (hcheck : ∀ U, Q U → Q (Family.release U) ∧ Covered B seats (Family.release U))
    (hobs : ∀ U sample, Q U → Q (transition U
      (Goldilocks.Node.onMessage U.key U.node U.time (.observation sample))))
    (hheaders : ∀ U, Q U → Headers U)
    (hown : ∀ U, Q U → ∀ a : HeadVote p.n, a.signer = U.key → a.slot = (params U).slot U.time →
      backed U.seen (.head a) → U.node.ac.voted = a.slot) (h : Q L) :
    Q (Family.recordOwn L o ds) ∧ Covered B seats (Family.recordOwn L o ds) := by
  have hu := process_checks_after_last_part L o ds hretry hingest hcheck h
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · exact retry_preserves_checked _ _ hretry hcheck (hobs _ _ hu.1)
        (hu.2.observation (hheaders _ hu.1) _ (hown _ hu.1))
    · exact hu
  · exact hu

private def SeenFrom (hash : Item p.n → Nat) (ok : Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ o ∈ L.seen, ok o) ∧
  (∀ e ∈ L.pending, (∀ o ∈ e.1.parts, ok o) ∧ ∀ x ∈ e.2, x.2 = hash x.1) ∧
  (∀ P, L.node.ac.holds P → backed L.seen (.envelope P)) ∧
  ∀ e ∈ L.node.ac.blocks, e.1.parent.isSome = true →
    ∃ o ∈ L.seen, ∃ i : Item p.n, o.msg = .item i ∧
      o.auth = .signed e.1.proposer (.proposer e.1.slot) ∧
      e.1 = i.beacon ep.genesisRoot (hash i) e.1.proposer

private theorem SeenFrom.ingest {hash : Item p.n → Nat} {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ok o) (hp : ∀ x ∈ o.parts, ok x) (hds : ∀ x ∈ ds, x.2 = hash x.1) :
    SeenFrom hash ok (Family.ingest L o ds) := by
  classical
  have seen : ∀ x ∈ o :: L.seen, ok x := fun x hx =>
    (List.mem_cons.mp hx).elim (· ▸ ho) (h.1 x)
  have old (P : Envelope p.n) (hP : L.node.ac.holds P) : backed (o :: L.seen) (.envelope P) := by
    obtain ⟨x, hx, hm, ha⟩ := h.2.2.1 P hP
    exact ⟨x, List.mem_cons_of_mem _ hx, hm, ha⟩
  have header (e : Beacon p.n × Time) (he : e ∈ L.node.ac.blocks) (hp' : e.1.parent.isSome = true) :
      ∃ x ∈ o :: L.seen, ∃ i : Item p.n, x.msg = .item i ∧
        x.auth = .signed e.1.proposer (.proposer e.1.slot) ∧
        e.1 = i.beacon ep.genesisRoot (hash i) e.1.proposer := by
    obtain ⟨x, hx, hi⟩ := h.2.2.2 e he hp'
    exact Exists.intro x (And.intro (List.mem_cons_of_mem o hx) hi)
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · split
    · exact h
    · refine ⟨h.1, ?_, h.2.2⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact h.2.1 e he
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨hp, hds⟩
  split
  · rename_i m hm
    split
    · rename_i ha
      let U : Local ep p := {L with
        seen := o :: L.seen
        relay := if o.auth = .none then L.relay else o :: L.relay}
      refine ⟨seen, h.2.1, ?_, ?_⟩
      swap
      · intro e he hp'
        exact header e (((onMessage_blocks U m).trans hh.erase) ▸ he) hp'
      intro P hP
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
    · exact ⟨seen, h.2.1, old, header⟩
  · split <;> exact ⟨seen, h.2.1, old, header⟩
  · exact ⟨seen, h.2.1, old, header⟩
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · rename_i accepted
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
        have hs : SeenFrom hash ok W := by
          refine ⟨seen, h.2.1, ?_, ?_⟩
          · intro P hP
            obtain ⟨t, ht⟩ := hP
            exact old P ⟨t, onBlock_envelopes U B ▸ ht⟩
          · intro e he hp'
            rcases onBlock_blocks U B e he with he | he | he
            · have hmem : (i, dg) ∈ ds := by
                obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hd
                rw [hEq]
                exact List.mem_append_right _ List.mem_cons_self
              have hdg : dg = hash i := hds _ hmem
              have he' : e.1 = i.beacon ep.genesisRoot (hash i) k := by
                rw [he]
                change i.beacon ep.genesisRoot dg k = _
                rw [hdg]
              refine ⟨o, List.mem_cons_self, i, hi, ?_, ?_⟩
              · simpa only [he', Wire.Item.beacon, accepted.2.1] using ha
              · rw [he']
                rfl
            · exact header e (hh.erase ▸ he) hp'
            · exact header e he hp'
        change SeenFrom hash ok (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact hs
      · exact ⟨seen, h.2.1, old, header⟩
    · exact ⟨seen, h.2.1, old, header⟩

section Seen
variable {hash : Item p.n → Nat}

private theorem SeenFrom.release {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) : SeenFrom hash ok (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem SeenFrom.retry {ok : Object p.n → Prop} (k : Nat) {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) : SeenFrom hash ok (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : SeenFrom hash ok {L with pending := L.pending.erase e} :=
        ⟨h.1, fun f hf => h.2.1 f (List.mem_of_mem_erase hf), h.2.2⟩
      have hp := h.2.1 e (List.mem_of_find?_eq_some he)
      have hh' : Headers {L with pending := L.pending.erase e} := hh
      exact ih ((h'.ingest hh' e.1 e.2 (hp.1 _ (Obj.Contains.refl _)) hp.1 hp.2).release)
        (hh'.ingest e.1 e.2).release

private theorem SeenFrom.process {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, ok x) (hds : ∀ x ∈ ds, x.2 = hash x.1) :
    SeenFrom hash ok (Family.process L o ds) := by
  unfold Family.process
  apply And.left (b := Headers _)
  apply List.foldlRecOn (motive := fun U => SeenFrom hash ok U ∧ Headers U) _ _ ⟨h, hh⟩
  intro U hu x hx
  have hx' := List.mem_reverse.mp hx
  have hh' := (hu.2.ingest x ds).release
  exact ⟨((hu.1.ingest hu.2 x ds (ho x hx') (fun y hy => ho y (Obj.Contains.trans hx' hy)) hds).release).retry _ hh',
    hh'.retry _⟩

private theorem SeenFrom.recordOwn {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, ok x) (hds : ∀ x ∈ ds, x.2 = hash x.1) :
    SeenFrom hash ok (Family.recordOwn L o ds) := by
  have hu := h.process hh o ds ho hds
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · rename_i e hm ha
      let U := Family.process L o ds
      have hb := (onMessage_blocks U (.observation ⟨e.slot, e.root, e.payload⟩)).trans
        (hh.process o ds).erase
      refine SeenFrom.retry _ ⟨hu.1, hu.2.1, fun P hP => hu.2.2.1 P ?_, ?_⟩ ((hh.process o ds).congr hb)
      swap
      · intro E hE hp
        exact hu.2.2.2 E (hb ▸ hE) hp
      obtain ⟨t, ht⟩ := hP
      have ht : (P, t) ∈ (AC.receive (params U) (eraseState U.node.ac) U.time
          (.observation ⟨e.slot, e.root, e.payload⟩)).envelopes :=
        onMessage_envelopes U (.observation ⟨e.slot, e.root, e.payload⟩) ▸ ht
      simp only [AC.receive] at ht
      split at ht <;> exact ⟨t, ht⟩
    · exact hu
  · exact hu

private theorem SeenFrom.act {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) (d : Duty) : SeenFrom hash ok (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    let U : Local ep p := {L with time := t, pending := []}
    have h' : SeenFrom hash ok U ∧ Headers U := ⟨⟨h.1, by simp [U], h.2.2⟩, hh⟩
    have hf := List.foldlRecOn (motive := fun W => SeenFrom hash ok W ∧ Headers W)
      L.pending (fun W (o, ds) => Family.process W o ds) h' (fun W hw e he =>
        ⟨hw.1.process hw.2 e.1 e.2 (h.2.1 e he).1 (h.2.1 e he).2, hw.2.process e.1 e.2⟩)
    exact hf.1
  | release => exact h.release
  | tick t =>
    refine ⟨h.1, h.2.1, fun P hP => h.2.2.1 P ?_, ?_⟩
    swap
    · intro e he hp
      exact h.2.2.2 e (((tick_blocks ..).trans hh.erase) ▸ he) hp
    obtain ⟨τ, hτ⟩ := hP
    change (P, τ) ∈ (AC.tick (params L) (eraseState L.node.ac) _ t L.key).1.envelopes at hτ
    exact ⟨τ, tick_envelopes (params L) (eraseState L.node.ac) _ t L.key ▸ hτ⟩
  | propose =>
    have hb : (Goldilocks.Node.acProposal L.node L.time).1.ac.blocks = L.node.ac.blocks := by
      change (AC.proposal (params L) (eraseState L.node.ac) _ L.time).1.blocks = _
      unfold AC.proposal
      dsimp only
      split <;> exact hh.erase
    have he : (Goldilocks.Node.acProposal L.node L.time).1.ac.envelopes = L.node.ac.envelopes := by
      change (AC.proposal (params L) (eraseState L.node.ac) _ L.time).1.envelopes = _
      unfold AC.proposal
      dsimp only
      split <;> rfl
    simp only [Family.act]
    split <;> exact ⟨h.1, h.2.1, fun P ⟨t, ht⟩ => h.2.2.1 P ⟨t, he ▸ ht⟩,
      fun e hm => h.2.2.2 e (hb ▸ hm)⟩
  | offer => simp only [Family.act]; split <;> exact h
  | attest =>
    simp only [Family.act]
    split
    · exact ⟨h.1, h.2.1, h.2.2.1, fun e he => h.2.2.2 e (hh.erase ▸ he)⟩
    · split <;> exact ⟨h.1, h.2.1, h.2.2.1, fun e he => h.2.2.2 e (hh.erase ▸ he)⟩

end Seen

private def OwnHeadBound (key : Fin p.n) (lo : Int) (x : Object p.n) : Prop :=
  ∀ a : HeadVote p.n, a.signer = key → x.msg = .data (.ac (.head a)) →
    authentic x (.head a) → (a.slot : Int) ≤ lo

private theorem OwnHeadBound.mono {key : Fin p.n} {lo hi : Int} {x : Object p.n}
    (h : OwnHeadBound key lo x) (hle : lo ≤ hi) : OwnHeadBound key hi x :=
  fun a hk hm ha => (h a hk hm ha).trans hle

private theorem SeenFrom.own_voted {L : Local ep p} {lo : Int}
    {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    (h : SeenFrom hash ok L) (hv : VotedAt L lo)
    (hbound : ∀ x, ok x → OwnHeadBound L.key lo x)
    (a : HeadVote p.n) (hk : a.signer = L.key) (hs : a.slot = (params L).slot L.time)
    (ha : backed L.seen (.head a)) : L.node.ac.voted = a.slot := by
  obtain ⟨x, hx, hm, ha⟩ := ha
  obtain ⟨hl, hh, _⟩ := (votedAt_iff L lo).mp hv
  exact (hs ▸ hh).antisymm ((hbound x (h.1 x hx) a hk hm ha).trans hl)

private theorem LocalHeadBound.release {L : Local ep p} (h : LocalHeadBound L) :
    LocalHeadBound (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private def CheckState (hash : Item p.n → Nat) (ok : Object p.n → Prop)
    (key : Fin p.n) (lo : Int) (t : Time) (L : Local ep p) : Prop :=
  (L.key, L.time) = (key, t) ∧ Headers L ∧ LocalHeadBound L ∧ VotedAt L lo ∧ SeenFrom hash ok L

private theorem CheckState.ingest {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t : Time} {L : Local ep p}
    (h : CheckState hash ok key lo t L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, ok x) (hds : ∀ x ∈ ds, x.2 = hash x.1) :
    CheckState hash ok key lo t (Family.ingest L o ds) :=
  ⟨(ingest_key_time L o ds).trans h.1, h.2.1.ingest o ds, h.2.2.1.ingest o ds,
    h.2.2.2.1.ingest o ds, h.2.2.2.2.ingest h.2.1 o ds (ho _ (Obj.Contains.refl _)) ho hds⟩

private theorem CheckState.release {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t : Time} {L : Local ep p} (h : CheckState hash ok key lo t L) :
    CheckState hash ok key lo t (Family.release L) := by
  refine ⟨?_, h.2.1.release, h.2.2.1.release, h.2.2.2.1.release, h.2.2.2.2.release⟩
  unfold Family.release
  dsimp only
  split <;> exact h.1

open Classical in
private theorem CheckState.retryStep {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t : Time} {L : Local ep p}
    (h : CheckState hash ok key lo t L) (e : Object p.n × List (Item p.n × Nat)) (he : e ∈ L.pending) :
    CheckState hash ok key lo t (Family.ingest {L with pending := L.pending.erase e} e.1 e.2) := by
  obtain ⟨hx, hd⟩ := h.2.2.2.2.2.1 e he
  have h' : CheckState hash ok key lo t {L with pending := L.pending.erase e} :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.pending _,
      h.2.2.2.2.1, fun f hf => h.2.2.2.2.2.1 f (List.mem_of_mem_erase hf), h.2.2.2.2.2.2⟩
  exact h'.ingest e.1 e.2 hx hd

private theorem CheckState.observation {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t : Time} {L : Local ep p}
    (h : CheckState hash ok key lo t L) (sample : SampleObs) :
    CheckState hash ok key lo t
      (transition L (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample))) := by
  let U := transition L (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample))
  have hb : U.node.ac.blocks = L.node.ac.blocks := (onMessage_blocks L _).trans h.2.1.erase
  have he : U.node.ac.envelopes = L.node.ac.envelopes := by
    change (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample)).1.ac.envelopes = _
    rw (config := {transparency := .default}) [onMessage_envelopes L (.observation sample)]
    simp only [AC.receive]
    split <;> rfl
  have hs := h.2.2.2.2
  exact ⟨h.1, h.2.1.congr hb, HeadBound.onMessage (.observation sample) h.2.2.1,
    h.2.2.2.1.observation sample, hs.1, hs.2.1, fun P ⟨u, hu⟩ => hs.2.2.1 P ⟨u, he ▸ hu⟩,
    fun e he' hp => hs.2.2.2 e (hb ▸ he') hp⟩

private theorem CheckState.recordOwn {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t : Time} {L : Local ep p} {B : Beacon p.n} {seats : Finset (Fin p.n)}
    (h : CheckState hash ok key lo t L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, ok x) (hds : ∀ x ∈ ds, x.2 = hash x.1)
    (hbound : ∀ x, ok x → OwnHeadBound key lo x)
    (hcheck : ∀ U : Local ep p, CheckState hash ok key lo t U → Covered B seats (Family.release U)) :
    CheckState hash ok key lo t (Family.recordOwn L o ds) ∧ Covered B seats (Family.recordOwn L o ds) :=
  recordOwn_preserves_checked o ds (fun _ e he hU => CheckState.retryStep hU e he)
    (fun _ x hx hU => CheckState.ingest hU x ds (fun y hy => ho y (Obj.Contains.trans hx hy)) hds)
    (fun U hU => ⟨CheckState.release hU, hcheck U hU⟩) (fun _ s hU => CheckState.observation hU s)
    (fun _ hU => hU.2.1) (fun U hU =>
      hU.2.2.2.2.own_voted hU.2.2.2.1 (fun x hx => by
        have hk : U.key = key := congrArg Prod.fst hU.1
        exact hk.symm ▸ hbound x hx)) h

private theorem releaseAll_invariant_digests {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (Q : Local ep (pubOf r.1) → Prop)
    (nd : Model.Node (RunProto r)) (cs : List (Object (Fintype.card V)))
    (hrec : ∀ s o, o ∈ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).2 →
      Q s → Q (Family.recordOwn s o (digests (P := RunProto r) r.2.hash o)))
    (h : Q nd.st) : Q (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact h
  | cons c cs ih =>
    simp only [releaseAll] at hrec ⊢
    split
    · rename_i hf
      simp only [hf, ↓reduceIte] at hrec
      exact ih _ (fun s o ho => hrec s o (List.mem_cons_of_mem _ ho)) (hrec _ c List.mem_cons_self h)
    · rename_i hf
      simp only [hf] at hrec
      exact ih _ hrec h

private theorem runDuties_invariant_digests {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (Q : Local ep (pubOf r.1) → Prop)
    (nd : Model.Node (RunProto r)) (ds : List Duty)
    (hact : ∀ s d, Q s → Q (Family.act s d).1)
    (hrec : ∀ s o, o ∈ (r.2.runDuties v nd ds).2 →
      Q s → Q (Family.recordOwn s o (digests (P := RunProto r) r.2.hash o)))
    (h : Q nd.st) : Q (r.2.runDuties v nd ds).1.st := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons] at hrec ⊢
    apply ih _ (fun s o ho => hrec s o (List.mem_append_right _ ho))
    rw (config := {transparency := .default}) [r.2.dutyStep_eq] at hrec ⊢
    split
    · rename_i hk
      simp only [hk, ↓reduceIte] at hrec
      exact releaseAll_invariant_digests r v Q _ _
        (fun s o ho => hrec s o (List.mem_append_left _ ho)) (hact _ d h)
    · exact h

/-- Protocol-local signature backing only uses parts from actual network objects. -/
private theorem seenFrom_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    SeenFrom r.2.hash (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      (Reads.atCut r v i) := by
  let ok : Object (Fintype.card V) → Prop := fun x =>
    ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts
  let Q : Local ep (pubOf r.1) → Prop := fun L => SeenFrom r.2.hash ok L ∧ Headers L
  have hd (o : Object (Fintype.card V)) (x : Item (Fintype.card V) × Nat)
      (hx : x ∈ digests (P := RunProto r) r.2.hash o) : x.2 = r.2.hash x.1 := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    rfl
  have h : ∀ i, Q (Reads.atCut r v i) := by
    intro i
    induction i with
    | zero =>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, Headers.init ..⟩
      · intro _ hm; cases hm
      · intro _ hm; cases hm
      · rintro P ⟨_, hm⟩; cases hm
      · intro e he hp
        change e ∈ [_] at he
        cases List.mem_singleton.mp he
        cases hp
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
            let nd := r.2.stateBefore i v
            let start : Model.Node (RunProto r) := ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
            have recOwn (L : Local ep (pubOf r.1)) (o : Object (Fintype.card V))
                (ho : o ∈ (r.2.tick nd v t).2) (hL : Q L) :
                Q (Family.recordOwn L o (digests (P := RunProto r) r.2.hash o)) :=
              ⟨hL.1.recordOwn hL.2 o _ (fun x hx =>
                ⟨v,t,o, Or.inl ⟨i, Or.inl he, by simp only [Run.releasesAt, he]; exact ho⟩, hx⟩)
                (hd o), hL.2.recordOwn o _⟩
            cases hw : r.1.awake v t
            · rw (config := {transparency := .default}) [r.2.tick_of_asleep _ _ _ hw]
              exact ih
            · rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ hw] at recOwn ⊢
              exact releaseAll_invariant_digests r v Q _ _ (fun s o ho => recOwn s o (List.mem_append_right _ ho))
                (runDuties_invariant_digests r v Q start ((RunProto r).duties t)
                  (fun _ d hs => ⟨hs.1.act hs.2 d, hs.2.act d⟩)
                  (fun s o ho => recOwn s o (List.mem_append_left _ ho)) ih)
          | deliver w o t =>
            change w = v at hw
            subst w
            simp only [Run.step, Function.update_self]
            let nd := r.2.stateBefore i v
            let start : Model.Node (RunProto r) := ⟨(RunProto r).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
            have startQ : Q start.st := by
              refine ⟨⟨ih.1.1, ?_, ih.1.2.2⟩, ih.2⟩
              intro e he'
              let entry : Object (Fintype.card V) × List (Item (Fintype.card V) × Nat) :=
                (o, digests r.2.hash o)
              change e ∈ (r.2.stateBefore i v).st.pending ++ [entry] at he'
              rcases List.mem_append.mp he' with he' | he'
              · exact ih.1.2.1 e he'
              · obtain rfl := List.mem_singleton.mp he'
                exact ⟨fun x hx => ⟨v, t, o, Or.inr ⟨i, he⟩, hx⟩, hd o⟩
            have recOwn (L : Local ep (pubOf r.1)) (x : Object (Fintype.card V))
                (hx : x ∈ (r.2.deliver nd v o t).2) (hL : Q L) :
                Q (Family.recordOwn L x (digests (P := RunProto r) r.2.hash x)) :=
              ⟨hL.1.recordOwn hL.2 x _ (fun y hy =>
                ⟨v,t,x, Or.inl ⟨i, Or.inr ⟨o,he⟩, by simp only [Run.releasesAt, he]; exact hx⟩, hy⟩)
                (hd x), hL.2.recordOwn x _⟩
            exact releaseAll_invariant_digests r v Q _ _ (fun s x hx => recOwn s x (List.mem_append_right _ hx))
              (runDuties_invariant_digests r v Q start ((RunProto r).deliverDuties t)
                (fun _ d hs => ⟨hs.1.act hs.2 d, hs.2.act d⟩)
                (fun s x hx => recOwn s x (List.mem_append_left _ hx)) startQ)
          | restart w t =>
            change w = v at hw
            subst w
            simp only [Run.step, Function.update_self]
            refine ⟨⟨ih.1.1, ?_, ih.1.2.2.1, fun e he' => ih.1.2.2.2 e (ih.2.erase ▸ he')⟩,
              ih.2.congr ih.2.erase⟩
            intro _ he'
            cases he'
        · cases e <;> simp only [Event.node] at hw <;>
            simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih
  exact (h i).1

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
  seen_disclosed r v i ((seenFrom_atCut r v i).2.2.1 P hP)

/-- A released envelope comes from a logged check for an actual wire proposal.
For an external waiting builder, that check is timely and reaches the release count. -/
theorem released_envelope_check {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (o : Object (Fintype.card V)) (t : Time)
    (P : Envelope (Fintype.card V)) (hm : o.msg = .data (.ac (.envelope P)))
    (ho : r.2.releases v o t) :
    ∃ B : Beacon (Fintype.card V), WireProposal ep r B ∧ B.acPayload.bid.builder = P.signer ∧
      B.slot = P.slot ∧ B.root = P.root ∧
      ∃ j < r.2.events.length, ∃ q ∈ Reads.releaseChecksAt r v j,
        q.root = B.root ∧ q.slot = B.slot ∧
        (B.proposer ≠ P.signer → ep.eager P.signer.val = false →
          q.time ≤ 4 * (pubOf r.1).ΔAC * q.slot + (pubOf r.1).ΔAC +
            min (pubOf r.1).ΔAC (ep.builderDelay : Time) ∧
          releaseCount (min (Fintype.card V) ep.headSeats) ≤ q.signers.card) := by
  obtain ⟨i, hi, B, hB, hp, hb, hs, hr, q, hq, hqr, hqs, hqual⟩ := releasedEnvelope_check r v o t P hm ho
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
  have seen := seenFrom_atCut r v i
  obtain ⟨x, hx, source⟩ := seen.2.2.2 e he hp
  obtain ⟨w, u, z, hz, hpart⟩ := seen.1 x hx
  obtain ⟨j, hj, hq'⟩ := release_check_source r v i hi hq
  exact ⟨e.1, ⟨w, u, z, hz, x, hpart, source⟩, hb, hs, hr, j, hj.trans_le hi, q, hq', hqr, hqs, hqual⟩

end Consensus.EpbsGoldilocks.Family

end
