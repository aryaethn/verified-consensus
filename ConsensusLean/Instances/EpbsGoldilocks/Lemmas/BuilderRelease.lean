module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReleaseCounts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
public import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLean.Lemmas.Model.Credentials
public import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.DutyFold

-- The release and held-view proofs share the private local-state invariants in this file.
set_option linter.style.longFile 3000

/-! # Waiting-builder release checks -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- Retained headers agree with their reservation slot and are the erased images of
the corresponding FG store entries. -/
def Headers (L : Local ep p) : Prop :=
  ∀ e ∈ L.node.ac.blocks, e.1.slot = e.1.acPayload.bid.slot ∧
    e.1.acPayload.paymentEvidence = [] ∧
    ∃ B, L.node.fg.blocks e.1.root = some B ∧ eraseBlock B = e.1

theorem headers_iff (L : Local ep p) : Headers L ↔
    ∀ e ∈ L.node.ac.blocks, e.1.slot = e.1.acPayload.bid.slot ∧
      e.1.acPayload.paymentEvidence = [] ∧
      ∃ B, L.node.fg.blocks e.1.root = some B ∧ eraseBlock B = e.1 := Iff.rfl

private theorem Headers.congr {L U : Local ep p} (h : Headers L)
    (he : U.node.ac.blocks = L.node.ac.blocks)
    (hf : U.node.fg.blocks = L.node.fg.blocks) : Headers U := by
  unfold Headers at h ⊢
  rwa [he, hf]

theorem Headers.init (k : Fin p.n) (own : Role → Bool) :
    Headers (Family.init ep p k own) := by
  intro e he
  have h := List.mem_singleton.mp he
  subst e
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt k.isLt))
  let G := (clock ep p (Nat.zero_lt_of_lt k.isLt)).toParams.genesisBlock a.genesisPayload
  refine ⟨rfl, rfl, G, ?_, rfl⟩
  change (if ep.genesisRoot = ep.genesisRoot then some G else none) = some G
  exact ite_eq_left rfl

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
  eraseState_blocks_of_headers fun e he => (h e he).2.1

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
    change ∀ e ∈ _, _
    rw [hblocks]
    obtain ⟨hn, hu⟩ := store_onBlock_blocks hf
    have old (e) (he : e ∈ L.node.ac.blocks) :
        e.1.slot = e.1.acPayload.bid.slot ∧ e.1.acPayload.paymentEvidence = [] ∧
        ∃ D, fg.blocks e.1.root = some D ∧ eraseBlock D = e.1 := by
      obtain ⟨hs, hp, D, hd, heq⟩ := h e he
      have hne : e.1.root ≠ B.root := by
        intro heq'
        rw [heq', hn] at hd
        cases hd
      exact ⟨hs, hp, D, by rw [hu, Function.update_of_ne hne]; exact hd, heq⟩
    dsimp only [U]
    have he : A.blocks = L.node.ac.blocks := h.erase
    split
    · rw [he]
      exact old
    simp only [he]
    intro e he'
    rcases List.mem_cons.mp he' with rfl | he'
    · refine ⟨hslot, rfl, B, ?_, rfl⟩
      change fg.blocks B.root = some B
      rw [hu]
      exact Function.update_self ..
    · exact old _ he'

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

theorem Headers.ingest {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Headers (Family.ingest L o ds) := by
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
    · exact h.congr ((onMessage_blocks _ m).trans h.erase) rfl
    · exact h
  · split
    · refine h.congr rfl ?_
      change (Goldilocks.Store.onAttestation L.node.fg _).blocks = _
      unfold Goldilocks.Store.onAttestation
      split <;> rfl
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · rename_i accepted
        have hslot : (i.beacon ep.genesisRoot dg k).slot =
            (i.beacon ep.genesisRoot dg k).acPayload.bid.slot :=
          accepted.2.1.trans accepted.2.2.1.symm
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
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
      · let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        change Retains L (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact onBlock_retains U h B
      · exact fun _ he => he
    · exact fun _ he => he

theorem Headers.release {L : Local ep p} (h : Headers L) : Headers (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem release_retains (L : Local ep p) : Retains L (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact fun _ he => he

private theorem Retains.trans {L U W : Local ep p} (h : Retains L U) (hu : Retains U W) :
    Retains L W := fun _ he => hu (h he)

theorem Headers.retry (k : Nat) {L : Local ep p} (h : Headers L) :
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
      exact ih ((h'.ingest e.1 e.2).release)

private theorem retry_retains (k : Nat) {L : Local ep p} (h : Headers L) :
    Retains L (Family.retry k L) := by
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
      exact hstep.trans ((release_retains U).trans (ih ((h'.ingest e.1 e.2).release)))

theorem Headers.process {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Headers (Family.process L o ds) := by
  unfold Family.process
  have hr : Headers (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := Headers) _ _ hr
  intro U hu x _
  exact ((hu.ingest x ds).release).retry _

private theorem process_retains {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Retains L (Family.process L o ds) := by
  unfold Family.process
  have hr : Headers (Family.noteProposals L o.parts ds) ∧
      Retains L (Family.noteProposals L o.parts ds) := ⟨h, fun _ he => he⟩
  refine (List.foldlRecOn (motive := fun U => Headers U ∧ Retains L U) _ _ hr ?_).2
  intro U ⟨hu, hr⟩ x _
  have hw := (hu.ingest x ds).release
  exact ⟨hw.retry _, hr.trans ((ingest_retains hu x ds).trans
    ((release_retains _).trans (retry_retains _ hw)))⟩

theorem Headers.recordOwn {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Headers (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let S := Family.release (Family.ingest R o ds)
  have hr : Headers R := h
  have hu : Headers (Family.retry (if L.atTick then 0 else S.pending.length) S) :=
    ((hr.ingest o ds).release).retry _
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · exact Headers.retry _ (hu.congr ((onMessage_blocks ..).trans hu.erase) rfl)
    · exact hu
  · exact hu

private theorem recordOwn_retains {L : Local ep p} (h : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Retains L (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let S := Family.release (Family.ingest R o ds)
  have hR : Headers R := h
  have hw := (hR.ingest o ds).release
  have hu : Headers (Family.retry (if L.atTick then 0 else S.pending.length) S) := hw.retry _
  have hr : Retains L (Family.retry (if L.atTick then 0 else S.pending.length) S) :=
    (ingest_retains hR o ds).trans ((release_retains _).trans (retry_retains _ hw))
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu hr ⊢
    split
    · rename_i e hm ha
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      let W := publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have he := (onMessage_blocks U m).trans hu.erase
      exact hr.trans (fun x hx =>
        retry_retains (if L.atTick then 0 else W.pending.length) (L := W)
          (hu.congr he rfl) (he.symm ▸ hx))
    · exact hr
  · exact hr

theorem Headers.act {L : Local ep p} (h : Headers L) (d : Duty) :
    Headers (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    apply (show ∀ U, Headers U → Headers {U with outbox := []} from fun _ hu => hu)
    have h' : Headers {L with time := t, inbox := []} := h
    apply List.foldlRecOn (motive := Headers) _ _ h'
    intro U hu e _
    exact hu.process e.1 e.2
  | release => exact h.release
  | retry => exact h.retry _
  | tick t =>
    exact h.congr ((tick_blocks ..).trans h.erase) rfl
  | propose s =>
    simp only [Family.act]
    split <;> refine h.congr ?_ rfl <;> (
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
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact h.congr h.erase rfl
      · split <;> exact h.congr h.erase rfl
    · rw [Family.act_attest_of_not_public L hp]
      exact h

private theorem act_retains {L : Local ep p} (h : Headers L) (d : Duty) :
    Retains L (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    let U : Local ep p := {L with time := t, inbox := []}
    change Retains L (L.inbox.foldl (fun u (o, ds) => process u o ds) U)
    have hU : Headers U ∧ Retains L U := ⟨h, fun _ he => he⟩
    refine (List.foldlRecOn (motive := fun U => Headers U ∧ Retains L U)
      _ _ hU ?_).2
    rintro W ⟨hw, hr⟩ ⟨o, ds⟩ _
    exact ⟨hw.process o ds, hr.trans (process_retains hw o ds)⟩
  | release => exact release_retains L
  | retry => exact retry_retains _ h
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
    have hr : ∀ e ∈ L.node.ac.blocks, e ∈ (eraseState L.node.ac).blocks :=
      fun _ he => h.erase.symm ▸ he
    split
    · exact fun _ he => he
    split
    · exact hr
    · split <;> exact hr

theorem headers_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) : Headers (Reads.atCut r v i) := by
  induction i with
  | zero => exact Headers.init _ _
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
          exact ih.congr ih.erase rfl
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
    exact (h e he).1
  · intro B hB C hC hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hC
    obtain ⟨D, hD, hDe⟩ := (h e he).2.2
    obtain ⟨D', hD', hDe'⟩ := (h e' he').2.2
    rw [hr] at hD
    obtain rfl := Option.some.inj (hD.symm.trans hD')
    exact hDe.symm.trans hDe'

/-- The retained AC path uses the same headers as the FG store, with payment evidence erased.
The correspondence holds even for headers pruned from the current frame. -/
theorem retained_header_in_store {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst) :
    ∃ D, (Reads.atCut r v i).node.fg.blocks B.root = some D ∧ eraseBlock D = B := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
  exact (headers_atCut r v i e he).2.2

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

private theorem onMessage_envelope_old (L : Local ep p) (origin : Option (Object p.n))
    (m : Message p.n) (P : Envelope p.n) (cs : List (Object p.n)) :
    (.data (.ac (.envelope P)), cs) ∈
      (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)).outbox →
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
  split
  · exact ⟨rfl, fun _ _ h => h⟩
  split
  · exact ⟨rfl, fun _ _ h => h⟩
  split
  · exact ⟨rfl, fun _ _ h => h⟩
  dsimp only
  split
  · split <;> exact ⟨rfl, fun _ _ h => h⟩
  split
  · split
    · exact ⟨rfl, fun P cs => onMessage_envelope_old _ _ _ P cs⟩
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
      · let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        suffices ∀ X : Local ep p, X = (if W.node.fg.blocks B.root = some B then _ else W) →
            X.releaseChecks = L.releaseChecks ∧
            ∀ P cs, (.data (.ac (.envelope P)), cs) ∈ X.outbox →
              (.data (.ac (.envelope P)), cs) ∈ L.outbox from this _ rfl
        intro X hX
        subst X
        have hW : W.releaseChecks = L.releaseChecks := rfl
        have hWo :
            W.outbox = (transition U (Goldilocks.Node.onBlock U.key U.node U.time B)).outbox :=
          rfl
        split
        · exact ⟨hW, fun P cs h => onBlock_envelope_old U B P cs (hWo ▸ h)⟩
        · exact ⟨hW, fun P cs h => onBlock_envelope_old U B P cs (hWo ▸ h)⟩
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
  have hr : L.releaseChecks <:+ (Family.noteProposals L o.parts ds).releaseChecks :=
    List.suffix_refl _
  apply List.foldlRecOn (motive := fun U : Local ep p => L.releaseChecks <:+ U.releaseChecks)
    _ _ hr
  · intro U hU x _
    let W := Family.ingest U x ds
    have h : W.releaseChecks = U.releaseChecks := (ingest_checks U x ds).1
    have hw : L.releaseChecks <:+ W.releaseChecks := h.symm ▸ hU
    exact hw.trans ((release_checks_suffix W).trans
      (retry_checks_suffix (release W).pending.length (release W)))

private theorem recordOwn_checks_suffix (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : L.releaseChecks <:+ (Family.recordOwn L o ds).releaseChecks := by
  let R := Family.noteProposals L [o] ds
  let S := Family.release (Family.ingest R o ds)
  have hs : L.releaseChecks <:+
      (Family.retry (if L.atTick then 0 else S.pending.length) S).releaseChecks := by
    have h : (Family.ingest R o ds).releaseChecks = L.releaseChecks := (ingest_checks R o ds).1
    have hw : L.releaseChecks <:+ (Family.ingest R o ds).releaseChecks :=
      h.symm ▸ List.suffix_refl _
    exact hw.trans ((release_checks_suffix _).trans (retry_checks_suffix _ _))
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hs ⊢
    split
    · rename_i e hm ha
      let W := publish U none (Goldilocks.Node.onMessage U.key U.node U.time
        (.observation ⟨e.slot, e.root, e.payload⟩))
      exact hs.trans (retry_checks_suffix (if L.atTick then 0 else W.pending.length) W)
    · exact hs
  · exact hs

private theorem act_checks_suffix (L : Local ep p) (d : Duty) :
    L.releaseChecks <:+ (Family.act L d).1.releaseChecks := by
  classical
  cases d with
  | receive t =>
    let U : Local ep p := {L with time := t, inbox := []}
    change L.releaseChecks <:+ (L.inbox.foldl (fun u (o, ds) => process u o ds) U).releaseChecks
    apply List.foldlRecOn (motive := fun U : Local ep p => L.releaseChecks <:+ U.releaseChecks)
      _ _ (List.suffix_refl U.releaseChecks)
    · rintro W hw ⟨o, ds⟩ _
      exact hw.trans (process_checks_suffix W o ds)
  | release => exact release_checks_suffix L
  | retry => exact retry_checks_suffix _ L
  | tick => exact List.suffix_refl _
  | propose | offer => simp only [Family.act]; split <;> exact List.suffix_refl _
  | attest =>
    simp only [Family.act]
    split
    · exact List.suffix_refl _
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
  exact ⟨e.1, List.mem_map_of_mem (hr he), hp, hb, hs', hroot, q,
    hs.sublist.subset hq, hqr, hqs, hqual⟩

private theorem QueueChecked.release {L : Local ep p} (h : QueueChecked L) :
    QueueChecked (Family.release L) := by
  classical
  intro P cs hm
  by_cases ho : (.data (.ac (.envelope P)), cs) ∈ L.outbox
  · exact (h P cs ho).mono (release_checks_suffix L) (release_retains L)
  obtain ⟨B, hB, hb, hs, hr, hk, hp, q, hq, hqr, hqs, _, hqual⟩ := queued_envelope_check hm ho
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
  refine ⟨e.1, List.mem_map_of_mem (release_retains L he), hp, hb.trans hk.symm, hs, hr, q,
    ?_, hqr, hqs, ?_⟩
  · exact (List.mem_of_mem_take (List.mem_reverse.mp hq))
  · rw [hk]
    exact hqual

private theorem QueueChecked.ingest {L : Local ep p} (h : QueueChecked L)
    (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    QueueChecked (Family.ingest L o ds) := by
  intro P cs hm
  obtain ⟨hc, ho⟩ := ingest_checks L o ds
  exact (h P cs (ho P cs hm)).mono (hc ▸ List.suffix_refl L.releaseChecks) (ingest_retains hh o ds)

private theorem QueueChecked.retry (k : Nat) {L : Local ep p} (h : QueueChecked L)
    (hh : Headers L) :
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
    (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    QueueChecked (Family.process L o ds) := by
  unfold Family.process
  have hr : QueueChecked (Family.noteProposals L o.parts ds) ∧
      Headers (Family.noteProposals L o.parts ds) := ⟨h, hh⟩
  refine (List.foldlRecOn (motive := fun U => QueueChecked U ∧ Headers U) _ _ hr ?_).1
  intro U ⟨hu, hU⟩ x _
  have hw := (hU.ingest x ds).release
  exact ⟨(hu.ingest hU x ds).release.retry _ hw, hw.retry _⟩

private theorem QueueChecked.recordOwn {L : Local ep p} (h : QueueChecked L)
    (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    QueueChecked (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let S := Family.release (Family.ingest R o ds)
  have hR : Headers R := hh
  have hqR : QueueChecked R := h
  have hw := (hR.ingest o ds).release
  have hq : QueueChecked (Family.retry (if L.atTick then 0 else S.pending.length) S) :=
    (hqR.ingest hR o ds).release.retry _ hw
  have hU : Headers (Family.retry (if L.atTick then 0 else S.pending.length) S) := hw.retry _
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hq hU ⊢
    split
    · rename_i e hm ha
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      have he := (onMessage_blocks U m).trans hU.erase
      refine QueueChecked.retry _ (fun P cs hmem => ?_) (hU.congr he rfl)
      exact (hq P cs (onMessage_envelope_old U _ m P cs hmem)).mono
        (List.suffix_refl _) (fun _ hx => he.symm ▸ hx)
    · exact hq
  · exact hq

private theorem QueueChecked.act {L : Local ep p} (h : QueueChecked L) (hh : Headers L) (d : Duty) :
    QueueChecked (Family.act L d).1 := by
  classical
  cases d with
  | receive | release | tick | retry => exact fun _ _ hm => nomatch hm
  | propose s =>
    intro P cs hm
    exact (h P cs (by simp only [Family.act] at hm; split at hm <;> exact hm)).mono
      (act_checks_suffix L _) (act_retains hh _)
  | offer s => simp only [Family.act]; split <;> exact h
  | attest =>
    intro P cs hm
    exact (h P cs
      (by
        simp only [Family.act] at hm
        split at hm <;> first | exact hm | (split at hm <;> first | exact hm |
          (split at hm <;> exact hm)))).mono
      (act_checks_suffix L _) (act_retains hh _)

private theorem queueChecked_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    QueueChecked (Reads.atCut r v i) ∧ Headers (Reads.atCut r v i) := by
  let Q : Local ep (pubOf r.1) → Prop := fun L => QueueChecked L ∧ Headers L
  change Q (Reads.atCut r v i)
  induction i with
  | zero =>
    refine And.intro ?_ (Headers.init _ _)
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
          refine And.intro ?_ (ih.2.congr ih.2.erase rfl)
          intro _ _ hm
          cases hm
      · cases e <;> simp only [Event.node] at hw <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih

private theorem QueueChecked.candidate {L : Local ep p} (h : QueueChecked L) (hh : Headers L)
    (d : Duty)
    (P : Envelope p.n) (cs : List (Object p.n))
    (hm : (.data (.ac (.envelope P)), cs) ∈ (Family.act L d).2) :
    QueuedFromCheck (Family.act L d).1 P := by
  classical
  cases d with
  | release =>
    exact (h.release P cs (mem_outbox_of_mem_drain hm)).mono (List.suffix_refl _)
      (by intro _ he; exact he)
  | retry =>
    exact (h.retry _ hh P cs (mem_outbox_of_mem_drain hm)).mono (List.suffix_refl _)
      (by intro _ he; exact he)
  | tick t =>
    let c := Goldilocks.Node.acCall L.key L.node t .tick
    have ho := transition_envelope_old L (c.1, [c.2]) P cs (by
      intro a ha
      have he := List.mem_singleton.mp ha
      injection he with he'
      subst a
      exact tick_no_envelope (params L) _ _ t L.key P) (mem_outbox_of_mem_drain hm)
    exact (h P cs ho).mono (act_checks_suffix L _) (act_retains hh _)
  | receive t =>
    let U : Local ep p := {L with time := t, inbox := []}
    have hU : QueueChecked U ∧ Headers U := ⟨h, hh⟩
    have hR := List.foldlRecOn (motive := fun U => QueueChecked U ∧ Headers U)
      L.inbox (fun u (o, ds) => Family.process u o ds) hU (by
        rintro W ⟨hW, hhW⟩ ⟨o, ds⟩ _
        exact ⟨hW.process hhW o ds, hhW.process o ds⟩)
    exact (hR.1 P cs (mem_outbox_of_mem_drain hm)).mono (List.suffix_refl _)
      (by intro _ he; exact he)
  | propose | offer => simp only [Family.act] at hm; split at hm <;> simp at hm
  | attest =>
    simp only [Family.act] at hm
    split at hm
    · simp at hm
    split at hm
    · simp at hm
    · split at hm <;> simp at hm

section Released

variable {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

private noncomputable abbrev RunProto := protoOf (epbsFamily ep) r.1

/-- Every part of an object communicated in a valid run (released or received by some node) is
observed: it is in the view, after that event, of a node honest then. -/
theorem observed_of_communicated (hv : (epbsSystem ep V).Valid r)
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
      ⟨(Family.act nd.st d).1, nd.seen⟩
      (r.2.signedCandidate v d (Family.act nd.st d).2) (hq.2.act d)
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
    Headers result.1.st ∧ (nd.st.releaseChecks <:+ result.1.st.releaseChecks) ∧
      Retains nd.st result.1.st ∧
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
  change o ∈ result.2 ++
    (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) result.1 cs).2 at letResult
  rcases List.mem_append.mp letResult with ho | ho
  · obtain ⟨hh, _, _, hsource⟩ := runDuties_checks r v nd ds hq
    obtain ⟨hs, hr⟩ := releaseAll_checks_suffix r v result.1 cs hh
    exact (hsource o ho P hm).mono hs hr
  · obtain ⟨mc, hc, rfl⟩ := mem_gossipCandidates.mp (releaseAll_subset _ _ _ _ _ ho)
    change mc.1 = _ at hm
    change mc ∈ (if result.1.st.relay.isEmpty then []
      else [(.data .forwarded, result.1.st.relay)]) at hc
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
    let start : Model.Node (RunProto r) :=
      ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
    cases hw : r.1.awake v t
    · rw (config := {transparency := .default}) [r.2.tick_of_asleep _ _ _ hw] at ho
      cases ho
    · rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ hw] at ho ⊢
      exact runDuties_gossip_checks r v start ((RunProto r).duties t) t hq o P hm ho
  · rw (config := {transparency := .default}) [r.2.stateBefore_succ he]
    simp only [Run.step, Function.update_self]
    simp only [Run.releasesAt, he] at ho
    let nd := r.2.stateBefore i v
    let start : Model.Node (RunProto r) :=
      ⟨(RunProto r).process nd.st x (digests r.2.hash x), nd.seen ++ [x]⟩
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
      i ∈ ({a ∈ (L.node.ac.headView (Goldilocks.Node.frame L.node)
        ((params L).slot L.time) ⊤).support |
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

private theorem release_covers_of_slot_le {L : Local ep p} {B : Beacon p.n}
    {seats : Finset (Fin p.n)}
    (hb : B.acPayload.bid.builder = L.key) (hp : B.parent.isSome = true)
    (hroot : ∀ C ∈ L.node.ac.blocks.map Prod.fst, C.root = B.root → C = B)
    (hheads : ∀ e ∈ L.node.ac.heads, e.1.slot ≤ (params L).slot L.time)
    (hs : (params L).slot L.time ≤ B.slot) : Covered B seats (Family.release L) := by
  have he : heldSigners B seats (Family.release L) = heldSigners B seats L := by
    unfold Family.release
    dsimp only
    split <;> rfl
  intro hn
  obtain ⟨hB, e, he', hslot⟩ := backed_view_retained hroot
    (he ▸ hn : (heldSigners B seats L).Nonempty)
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
    (hQ : Q (Family.noteProposals L o.parts ds)) :
    Q (Family.process L o ds) ∧ C (Family.process L o ds) := by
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
    · exact onPart (Family.noteProposals L o.parts ds) x
        (List.mem_reverse.mp (he ▸ List.mem_cons_self)) hQ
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
      time := t, relay := [], atTick := true
      node := {L.node with ac := {L.node.ac with input := tx}}} :=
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
  have hm : Covered B seats U :=
    h.mono (fun _ hx => hview ▸ hx) (List.suffix_refl _) (le_refl L.time)
  split
  · exact h
  split
  · exact hm
  · split <;> exact hm

private def beforeTickRelease (Δ t : Time) : List Duty :=
  let s := (t / (4 * Δ)).toNat
  [Duty.tick t] ++ (if t > 0 ∧ t % (4 * Δ) = 0 then [.propose s] else []) ++
    (if t % (4 * Δ) = 2 * Δ then [.offer (s + 1)] else []) ++ [.receive t]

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
  · exact h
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
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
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
    Covered B seats (publish L none
      (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample))) := by
  classical
  let U := publish L none (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample))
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
    (hobs : ∀ U sample, Q U → Q (publish U none
      (Goldilocks.Node.onMessage U.key U.node U.time (.observation sample))))
    (hheaders : ∀ U, Q U → Headers U)
    (hown : ∀ U, Q U → ∀ a : HeadVote p.n, a.signer = U.key → a.slot = (params U).slot U.time →
      backed U.seen (.head a) → U.node.ac.voted = a.slot)
    (h : Q (Family.noteProposals L [o] ds)) :
    Q (Family.recordOwn L o ds) ∧ Covered B seats (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let S := Family.release (Family.ingest R o ds)
  have hu : Q (Family.retry (if L.atTick then 0 else S.pending.length) S) ∧
      Covered B seats (Family.retry (if L.atTick then 0 else S.pending.length) S) := by
    obtain ⟨hQ', hC'⟩ := hcheck _ (hingest R o (Obj.Contains.refl o) h)
    exact retry_preserves_checked _ _ hretry hcheck hQ' hC'
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · exact retry_preserves_checked _ _ hretry hcheck (hobs _ _ hu.1)
        (hu.2.observation (hheaders _ hu.1) _ (hown _ hu.1))
    · exact hu
  · exact hu

def SeenFrom (hash : Item p.n → Nat) (ok : Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ o ∈ L.seen, ok o) ∧
  (∀ e ∈ L.pending ++ L.inbox, (∀ o ∈ e.1.parts, ok o) ∧ ∀ x ∈ e.2, x.2 = hash x.1) ∧
  (∀ P, L.node.ac.holds P → backed L.seen (.envelope P)) ∧
  ∀ e ∈ L.node.ac.blocks, e.1.parent.isSome = true ∨ e.1.root ≠ ep.genesisRoot →
    ∃ o ∈ L.seen, ∃ i : Item p.n, o.msg = .item i ∧
      o.auth = .signed e.1.proposer (.proposer e.1.slot) ∧
      e.1 = i.beacon ep.genesisRoot (hash i) e.1.proposer

/-- The components of `SeenFrom`: seen objects satisfy `ok`, queued entries have `ok` parts and
true digests, held envelopes are backed by seen objects, and every retained non-genesis header is
the beacon of a seen proposer-signed item at its hash. -/
theorem seenFrom_iff (hash : Item p.n → Nat) (ok : Object p.n → Prop) (L : Local ep p) :
    SeenFrom hash ok L ↔ (∀ o ∈ L.seen, ok o) ∧
  (∀ e ∈ L.pending ++ L.inbox, (∀ o ∈ e.1.parts, ok o) ∧ ∀ x ∈ e.2, x.2 = hash x.1) ∧
  (∀ P, L.node.ac.holds P → backed L.seen (.envelope P)) ∧
  ∀ e ∈ L.node.ac.blocks, e.1.parent.isSome = true ∨ e.1.root ≠ ep.genesisRoot →
    ∃ o ∈ L.seen, ∃ i : Item p.n, o.msg = .item i ∧
      o.auth = .signed e.1.proposer (.proposer e.1.slot) ∧
      e.1 = i.beacon ep.genesisRoot (hash i) e.1.proposer := Iff.rfl

/-- The initial state satisfies `SeenFrom`. -/
theorem SeenFrom.init (hash : Item p.n → Nat) (ok : Object p.n → Prop) (k : Fin p.n)
    (own : Role → Bool) : SeenFrom hash ok (Family.init ep p k own) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ hm; cases hm
  · intro _ hm; cases hm
  · rintro P ⟨_, hm⟩; cases hm
  · intro e he hp
    change e ∈ [_] at he
    cases List.mem_singleton.mp he
    exact hp.elim (fun h => by cases h) (fun h => h rfl) |>.elim

theorem SeenFrom.ingest {hash : Item p.n → Nat} {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ok o) (hp : ∀ x ∈ o.parts, ok x) (hds : ∀ x ∈ ds, x.2 = hash x.1) :
    SeenFrom hash ok (Family.ingest L o ds) := by
  classical
  have seen : ∀ x ∈ o :: L.seen, ok x := fun x hx =>
    (List.mem_cons.mp hx).elim (· ▸ ho) (h.1 x)
  have old (P : Envelope p.n) (hP : L.node.ac.holds P) : backed (o :: L.seen) (.envelope P) := by
    obtain ⟨x, hx, hm, ha⟩ := h.2.2.1 P hP
    exact ⟨x, List.mem_cons_of_mem _ hx, hm, ha⟩
  have header (e : Beacon p.n × Time) (he : e ∈ L.node.ac.blocks)
      (hp' : e.1.parent.isSome = true ∨ e.1.root ≠ ep.genesisRoot) :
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
  · exact h
  split
  · exact h
  split
  · split
    · exact h
    · refine ⟨h.1, ?_, h.2.2⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact h.2.1 e (List.mem_append_left _ he)
        · obtain rfl := List.mem_singleton.mp he
          exact ⟨hp, hds⟩
      · exact h.2.1 e (List.mem_append_right _ he)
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
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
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

theorem SeenFrom.release {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) : SeenFrom hash ok (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

theorem SeenFrom.retry {ok : Object p.n → Prop} (k : Nat) {L : Local ep p}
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
        ⟨h.1, fun f hf => h.2.1 f (by
          rcases List.mem_append.mp hf with hf | hf
          · exact List.mem_append_left _ (List.mem_of_mem_erase hf)
          · exact List.mem_append_right _ hf), h.2.2⟩
      have hp := h.2.1 e (List.mem_append_left _ (List.mem_of_find?_eq_some he))
      have hh' : Headers {L with pending := L.pending.erase e} := hh
      exact ih ((h'.ingest hh' e.1 e.2 (hp.1 _ (Obj.Contains.refl _)) hp.1 hp.2).release)
        (hh'.ingest e.1 e.2).release

theorem SeenFrom.process {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, ok x) (hds : ∀ x ∈ ds, x.2 = hash x.1) :
    SeenFrom hash ok (Family.process L o ds) := by
  unfold Family.process
  let R := Family.noteProposals L o.parts ds
  have hr : SeenFrom hash ok R ∧ Headers R := ⟨h, hh⟩
  refine (List.foldlRecOn (motive := fun U => SeenFrom hash ok U ∧ Headers U) _ _ hr ?_).1
  intro U hu x hx
  have hx' := List.mem_reverse.mp hx
  have hh' := (hu.2.ingest x ds).release
  exact ⟨((hu.1.ingest hu.2 x ds (ho x hx')
    (fun y hy => ho y (Obj.Contains.trans hx' hy)) hds).release).retry _ hh',
    hh'.retry _⟩

theorem SeenFrom.recordOwn {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, ok x) (hds : ∀ x ∈ ds, x.2 = hash x.1) :
    SeenFrom hash ok (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let S := Family.release (Family.ingest R o ds)
  have hR : SeenFrom hash ok R := h
  have hhR : Headers R := hh
  have hh' := (hhR.ingest o ds).release
  have hu : SeenFrom hash ok (Family.retry (if L.atTick then 0 else S.pending.length) S) :=
    ((hR.ingest hhR o ds (ho o (Obj.Contains.refl o)) ho hds).release).retry _ hh'
  have hhu : Headers (Family.retry (if L.atTick then 0 else S.pending.length) S) := hh'.retry _
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu hhu ⊢
    split
    · rename_i e hm ha
      have hb := (onMessage_blocks U (.observation ⟨e.slot, e.root, e.payload⟩)).trans hhu.erase
      refine SeenFrom.retry _ ⟨hu.1, hu.2.1, fun P hP => hu.2.2.1 P ?_, ?_⟩ (hhu.congr hb rfl)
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

theorem SeenFrom.act {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) (d : Duty) : SeenFrom hash ok (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    let U : Local ep p := {L with time := t, inbox := []}
    have h' : SeenFrom hash ok U ∧ Headers U :=
      ⟨⟨h.1, fun e he => h.2.1 e (List.mem_append_left _ (by simpa [U] using he)), h.2.2⟩, hh⟩
    have hf := List.foldlRecOn (motive := fun W => SeenFrom hash ok W ∧ Headers W)
      L.inbox (fun W (o, ds) => Family.process W o ds) h' (fun W hw e he =>
        ⟨hw.1.process hw.2 e.1 e.2 (h.2.1 e (List.mem_append_right _ he)).1
          (h.2.1 e (List.mem_append_right _ he)).2, hw.2.process e.1 e.2⟩)
    exact hf.1
  | release => exact h.release
  | retry => exact h.retry _ hh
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
    · exact h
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

private theorem LocalHeadBound.retry (k : Nat) {L : Local ep p} (h : LocalHeadBound L) :
    LocalHeadBound (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    rw [Family.retry]
    split
    · exact h
    · rename_i e _
      have h' : LocalHeadBound {L with pending := L.pending.erase e} := h
      exact ih (h'.ingest e.1 e.2).release

private def CheckState (hash : Item p.n → Nat) (ok : Object p.n → Prop)
    (key : Fin p.n) (lo : Int) (t : Time) (L : Local ep p) : Prop :=
  (L.key, L.time) = (key, t) ∧ Headers L ∧ LocalHeadBound L ∧ VotedAt L lo ∧ SeenFrom hash ok L

private theorem CheckState.note {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t : Time} {L : Local ep p}
    (h : CheckState hash ok key lo t L) (os : List (Object p.n)) (ds : List (Item p.n × Nat)) :
    CheckState hash ok key lo t (Family.noteProposals L os ds) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.noteProposals os ds, h.2.2.2.2⟩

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
    (h : CheckState hash ok key lo t L) (e : Object p.n × List (Item p.n × Nat))
    (he : e ∈ L.pending) :
    CheckState hash ok key lo t (Family.ingest {L with pending := L.pending.erase e} e.1 e.2) := by
  obtain ⟨hx, hd⟩ := h.2.2.2.2.2.1 e (List.mem_append_left _ he)
  have h' : CheckState hash ok key lo t {L with pending := L.pending.erase e} :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.pending _,
      h.2.2.2.2.1, fun f hf => h.2.2.2.2.2.1 f (by
        rcases List.mem_append.mp hf with hf | hf
        · exact List.mem_append_left _ (List.mem_of_mem_erase hf)
        · exact List.mem_append_right _ hf), h.2.2.2.2.2.2⟩
  exact h'.ingest e.1 e.2 hx hd

private theorem CheckState.observation {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t : Time} {L : Local ep p}
    (h : CheckState hash ok key lo t L) (sample : SampleObs) :
    CheckState hash ok key lo t
      (publish L none (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample))) := by
  let U := publish L none (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample))
  have hb : U.node.ac.blocks = L.node.ac.blocks := (onMessage_blocks L _).trans h.2.1.erase
  have he : U.node.ac.envelopes = L.node.ac.envelopes := by
    change (Goldilocks.Node.onMessage L.key L.node L.time (.observation sample)).1.ac.envelopes = _
    rw (config := {transparency := .default}) [onMessage_envelopes L (.observation sample)]
    simp only [AC.receive]
    split <;> rfl
  have hs := h.2.2.2.2
  exact ⟨h.1, h.2.1.congr hb rfl, HeadBound.onMessage (.observation sample) h.2.2.1,
    h.2.2.2.1.observation sample, hs.1, hs.2.1, fun P ⟨u, hu⟩ => hs.2.2.1 P ⟨u, he ▸ hu⟩,
    fun e he' hp => hs.2.2.2 e (hb ▸ he') hp⟩

private theorem CheckState.recordOwn {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t : Time} {L : Local ep p} {B : Beacon p.n}
    {seats : Finset (Fin p.n)}
    (h : CheckState hash ok key lo t L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, ok x) (hds : ∀ x ∈ ds, x.2 = hash x.1)
    (hbound : ∀ x, ok x → OwnHeadBound key lo x)
    (hcheck : ∀ U : Local ep p, CheckState hash ok key lo t U →
      Covered B seats (Family.release U)) :
    CheckState hash ok key lo t (Family.recordOwn L o ds) ∧
      Covered B seats (Family.recordOwn L o ds) :=
  recordOwn_preserves_checked o ds (fun _ e he hU => CheckState.retryStep hU e he)
    (fun _ x hx hU => CheckState.ingest hU x ds (fun y hy => ho y (Obj.Contains.trans hx hy)) hds)
    (fun U hU => ⟨CheckState.release hU, hcheck U hU⟩) (fun _ s hU => CheckState.observation hU s)
    (fun _ hU => hU.2.1) (fun U hU =>
      hU.2.2.2.2.own_voted hU.2.2.2.1 (fun x hx => by
        have hk : U.key = key := congrArg Prod.fst hU.1
        exact hk.symm ▸ hbound x hx)) (h.note [o] ds)

private theorem CheckState.process {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t : Time} {L : Local ep p} {B : Beacon p.n}
    {seats : Finset (Fin p.n)}
    (h : CheckState hash ok key lo t L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, ok x) (hds : ∀ x ∈ ds, x.2 = hash x.1)
    (hcheck : ∀ U : Local ep p, CheckState hash ok key lo t U →
      Covered B seats (Family.release U)) :
    CheckState hash ok key lo t (Family.process L o ds) ∧ Covered B seats (Family.process L o ds) :=
  process_checks_after_last_part L o ds (fun _ e he hU => CheckState.retryStep hU e he)
    (fun _ x hx hU => CheckState.ingest hU x ds (fun y hy => ho y (Obj.Contains.trans hx hy)) hds)
    (fun U hU => ⟨CheckState.release hU, hcheck U hU⟩) (h.note o.parts ds)

theorem SeenFrom.imp {hash : Item p.n → Nat} {L : Local ep p} {ok ok' : Object p.n → Prop}
    (h : SeenFrom hash ok L) (hp : ∀ x, ok x → ok' x) : SeenFrom hash ok' L :=
  ⟨fun x hx => hp x (h.1 x hx), fun e he =>
    ⟨fun x hx => hp x ((h.2.1 e he).1 x hx), (h.2.1 e he).2⟩, h.2.2⟩

private theorem OwnHeadBound.signed {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (L : Local ep (pubOf r.1)) (d : Duty)
    (h : VotedAt L L.node.ac.voted)
    (hr : ∀ u, d = .receive u → (params L).slot L.time ≤ (params L).slot u)
    (ht : ∀ u, d = .tick u → u = L.time) {x : Object (Fintype.card V)}
    (hx : x ∈ r.2.signedCandidate v d (Family.act L d).2) :
    OwnHeadBound (p := pubOf r.1) (r.2.ownKey v) (Family.act L d).1.node.ac.voted x := by
  obtain ⟨m, parts, hm, _, _, rfl⟩ := r.2.mem_signedCandidate.mp hx
  exact fun a _ ha _ => (h.act d hr ht).2 (m, parts) hm a ha

private theorem covered_release_act {L : Local ep p} {B : Beacon p.n} {seats : Finset (Fin p.n)}
    (h : Covered B seats (Family.release L)) : Covered B seats (Family.act L .release).1 := by
  intro hn
  exact h hn

private theorem clock_slot_mono {L : Local ep p} {t u : Time} (h : t ≤ u) :
    (params L).slot t ≤ (params L).slot u := by
  change (params L).toParams.slotOf t ≤ (params L).toParams.slotOf u
  unfold Goldilocks.Params.slotOf
  exact Nat.findGreatest_mono (fun _ hs => hs.trans h) (Int.toNat_le_toNat h)

private theorem HeadBound.act_no_receive {L : Local ep p} (d : Duty)
    (hr : ∀ t, d ≠ .receive t) (ht : ∀ t, d = .tick t → t = L.time)
    (h : LocalHeadBound L) : LocalHeadBound (Family.act L d).1 := by
  cases d with
  | receive t => exact (hr t rfl).elim
  | tick t =>
    obtain rfl := ht t rfl
    exact HeadBound.tick (params L) (eraseState L.node.ac) _ L.time L.key h
  | propose =>
    have he : (Goldilocks.Node.acProposal L.node L.time).1.ac.heads = L.node.ac.heads := by
      change (AC.proposal (params L) (eraseState L.node.ac) _ L.time).1.heads = _
      unfold AC.proposal
      dsimp only
      split <;> rfl
    unfold Family.act
    dsimp only
    split <;> exact fun e he' => h e (he ▸ he')
  | offer => unfold Family.act; dsimp only; split <;> exact h
  | release => exact h.release
  | retry => exact LocalHeadBound.retry _ h
  | attest => unfold Family.act; dsimp only; split; · exact h
              split; · exact h
              split <;> exact h

private theorem releaseAll_parts_invariant {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (Q : Local ep (pubOf r.1) → Prop)
    (ok : (RunProto r).Object → Prop) (nd : Model.Node (RunProto r)) (cs : List (RunProto r).Object)
    (hs : ∀ x ∈ closure nd.seen, ok x)
    (hc : ∀ x ∈ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).2, ok x)
    (hrec : ∀ s o, (∀ x ∈ o.parts, ok x) → Q s →
      Q (Family.recordOwn s o (digests (P := RunProto r) r.2.hash o)))
    (h : Q nd.st) : Q (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1.st ∧
      ∀ x ∈ closure (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1.seen, ok x := by
  induction cs generalizing nd with
  | nil => exact ⟨h, hs⟩
  | cons c cs ih =>
    simp only [releaseAll] at hc ⊢
    split
    · rename_i hf
      simp only [hf, ↓reduceIte] at hc
      have hpart : ∀ x ∈ c.parts, ok x := by
        intro x hx
        rcases (show c.Contains x from hx).cases with rfl | ⟨y, hy, hx⟩
        · exact hc _ List.mem_cons_self
        · have hy' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).1 y hy
          obtain ⟨o, ho, hp⟩ := (mem_closure_iff _ _).mp (of_decide_eq_true hy')
          exact hs x ((mem_closure_iff _ _).mpr ⟨o, ho, hp.trans hx⟩)
      apply ih _ _ (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (hrec _ c hpart h)
      intro x hx
      obtain ⟨o, ho, hp⟩ := (mem_closure_iff _ _).mp hx
      rcases List.mem_append.mp ho with ho | ho
      · exact hs x ((mem_closure_iff _ _).mpr ⟨o, ho, hp⟩)
      · obtain rfl := List.mem_singleton.mp ho
        exact hpart x hp
    · rename_i hf
      simp only [hf] at hc
      exact ih nd hs hc h

private theorem CheckState.receive {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t u : Time} {L : Local ep p} {B : Beacon p.n}
    {seats : Finset (Fin p.n)}
    (h : CheckState hash ok key lo t L) (htu : t ≤ u)
    (hcheck : ∀ U : Local ep p, CheckState hash ok key lo u U →
      Covered B seats (Family.release U)) :
    CheckState hash ok key lo u (Family.act L (.receive u)).1 := by
  let S : Local ep p := {L with time := u, inbox := []}
  have ht : L.time = t := congrArg Prod.snd h.1
  have hs : (params L).slot L.time ≤ (params L).slot u := clock_slot_mono (L := L) (ht ▸ htu)
  obtain ⟨hl, hh, hq⟩ := (votedAt_iff L lo).mp h.2.2.2.1
  have hS : CheckState hash ok key lo u S :=
    ⟨congrArg (fun k => (k,u)) (congrArg Prod.fst h.1), h.2.1, fun e he => (h.2.2.1 e he).trans hs,
      (votedAt_iff S lo).mpr ⟨hl, hh.trans (Int.ofNat_le.mpr hs),
        (queuedHeads_iff S).mpr ((queuedHeads_iff L).mp hq)⟩,
      h.2.2.2.2.1, fun e he => h.2.2.2.2.2.1 e (List.mem_append_left _ (by simpa [S] using he)),
      h.2.2.2.2.2.2⟩
  let U := L.inbox.foldl (fun w e => Family.process w e.1 e.2) S
  have hU : CheckState hash ok key lo u U := by
    apply List.foldlRecOn (motive := CheckState hash ok key lo u) _ _ hS
    intro W hW e he
    obtain ⟨hp, hd⟩ := h.2.2.2.2.2.1 e (List.mem_append_right _ he)
    exact (hW.process e.1 e.2 hp hd hcheck).1
  refine ⟨hU.1, hU.2.1, hU.2.2.1, ?_, hU.2.2.2.2⟩
  obtain ⟨hl, hh, _⟩ := (votedAt_iff U lo).mp hU.2.2.2.1
  exact (votedAt_iff {U with outbox := [], forwards := []} lo).mpr
    ⟨hl, hh, (queuedHeads_iff _).mpr (fun _ he => (List.not_mem_nil he).elim)⟩

private theorem CheckState.act {hash : Item p.n → Nat} {ok : Object p.n → Prop}
    {key : Fin p.n} {lo : Int} {t : Time} {L : Local ep p} {B : Beacon p.n}
    {seats : Finset (Fin p.n)}
    (h : CheckState hash ok key lo t L) (d : Duty)
    (ht : ∀ u, d = .tick u → u = t) (hr : ∀ u, d = .receive u → u = t)
    (hcheck : ∀ U : Local ep p, CheckState hash ok key lo t U →
      Covered B seats (Family.release U)) :
    CheckState hash ok key lo t (Family.act L d).1 := by
  by_cases hn : ∀ u, d ≠ .receive u
  · have htime := congrArg Prod.snd h.1
    refine ⟨(act_key_time L d).trans ?_, h.2.1.act d,
      HeadBound.act_no_receive d hn (fun u hu => (ht u hu).trans htime.symm) h.2.2.1,
      (h.2.2.2.1.act d (fun u hu => (hn u hu).elim) (fun u hu => (ht u hu).trans htime.symm)).1,
      h.2.2.2.2.act h.2.1 d⟩
    cases d <;> first | exact h.1 | exact (hn _ rfl).elim
  · push Not at hn
    obtain ⟨u, rfl⟩ := hn
    obtain rfl := hr u rfl
    exact h.receive le_rfl hcheck

private def BoundedState {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (ok : (RunProto r).Object → Prop) (t : Time)
    (nd : Model.Node (RunProto r)) : Prop :=
  let bound := OwnHeadBound (r.2.ownKey v) nd.st.node.ac.voted
  CheckState r.2.hash (fun x => ok x ∧ bound x) (r.2.ownKey v) nd.st.node.ac.voted t nd.st ∧
    ∀ x ∈ closure nd.seen, ok x ∧ bound x

set_option maxHeartbeats 600000 in
-- Elaborate the engine fold with the protocol-local state and coverage predicates.
private theorem releaseAll_bounded {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) {B : Beacon (Fintype.card V)}
    {seats : Finset (Fin (Fintype.card V))} (nd : Model.Node (RunProto r))
    (cs : List (RunProto r).Object)
    {ok : (RunProto r).Object → Prop} {t : Time}
    (check : ∀ (U : Local ep (pubOf r.1)), (U.key, U.time) = (r.2.ownKey v, t) →
      LocalHeadBound U → SeenFrom r.2.hash ok U → Covered B seats (Family.release U))
    {covered : Prop} (h : BoundedState r v ok t nd) (hc : covered → Covered B seats nd.st)
    (roots : ∀ x ∈ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).2,
      ok x ∧ OwnHeadBound (r.2.ownKey v) nd.st.node.ac.voted x) :
    let post := (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1
    BoundedState r v ok t post ∧ (covered → Covered B seats post.st) := by
  let lo := nd.st.node.ac.voted
  let good := fun x => ok x ∧ OwnHeadBound (r.2.ownKey v) lo x
  let Q := fun L : Local ep (pubOf r.1) =>
    CheckState r.2.hash good (r.2.ownKey v) lo t L ∧ (covered → Covered B seats L)
  have hr : ∀ L o, (∀ x ∈ o.parts, good x) → Q L →
      Q (Family.recordOwn L o (digests (P := RunProto r) r.2.hash o)) := by
    intro L o ho hL
    obtain ⟨hU, hc'⟩ := hL.1.recordOwn o (digests (P := RunProto r) r.2.hash o) ho
      (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl)
      (fun _ hx => hx.2) (fun U hU => check U hU.1 hU.2.2.1 (hU.2.2.2.2.imp fun _ hx => hx.1))
    exact ⟨hU, fun _ => hc'⟩
  have hQ : Q nd.st := ⟨h.1, hc⟩
  obtain ⟨hU, hs⟩ := releaseAll_parts_invariant r v Q good nd cs h.2 roots hr hQ
  let U := (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1
  have hS : CheckState r.2.hash good (r.2.ownKey v) lo t U.st := hU.1
  obtain ⟨hle, hhi, hq⟩ := (votedAt_iff U.st lo).mp hS.2.2.2.1
  exact ⟨⟨⟨hS.1, hS.2.1, hS.2.2.1, (votedAt_iff U.st _).mpr ⟨le_rfl, hhi, hq⟩,
    hS.2.2.2.2.imp (fun _ hx => ⟨hx.1, hx.2.mono hle⟩)⟩,
    fun x hx => ⟨(hs x hx).1, (hs x hx).2.mono hle⟩⟩, hU.2⟩

set_option maxHeartbeats 600000 in
-- Normalize each selected duty to its signed candidate fold.
private theorem dutyStep_bounded {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) {B : Beacon (Fintype.card V)}
    {seats : Finset (Fin (Fintype.card V))} (nd : Model.Node (RunProto r)) (d : Duty)
    {ok : (RunProto r).Object → Prop} {t u : Time} {covered : Prop}
    (check : ∀ (U : Local ep (pubOf r.1)), (U.key, U.time) = (r.2.ownKey v, u) →
      LocalHeadBound U → SeenFrom r.2.hash ok U → Covered B seats (Family.release U))
    (h : BoundedState r v ok t nd)
    (ht : ∀ z, d = .tick z → z = t) (hclock : t ≤ u)
    (hnext : (match d with | .receive z => z | _ => t) = u)
    (hsame : ¬ r.2.ownKey v ∈ r.2.sel ((RunProto r).role d) → t = u)
    (hc : ¬ r.2.ownKey v ∈ r.2.sel ((RunProto r).role d) → covered → Covered B seats nd.st)
    (hcover : r.2.ownKey v ∈ r.2.sel ((RunProto r).role d) →
      covered → Covered B seats (Family.act nd.st d).1)
    (roots : ∀ x ∈ (r.2.dutyStep v nd d).2, ok x) :
    let post := (r.2.dutyStep v nd d).1
    BoundedState r v ok u post ∧ (covered → Covered B seats post.st) := by
  by_cases hk : r.2.ownKey v ∈ r.2.sel ((RunProto r).role d)
  swap
  · rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_right hk]
    exact ⟨hsame hk ▸ h, hc hk⟩
  let L := nd.st
  let U := Family.act L d
  let start : Model.Node (RunProto r) := ⟨U.1, nd.seen⟩
  let cs := r.2.signedCandidate v d U.2
  have he : r.2.dutyStep v nd d = releaseAll (RunProto r) r.2.hash (r.2.ownKey v) start cs := by
    rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hk]
    rfl
  rw [he] at roots ⊢
  have hL : CheckState r.2.hash (fun x => ok x ∧ OwnHeadBound (r.2.ownKey v) L.node.ac.voted x)
      (r.2.ownKey v) L.node.ac.voted t L := h.1
  have hs : CheckState r.2.hash (fun x => ok x ∧ OwnHeadBound (r.2.ownKey v) L.node.ac.voted x)
      (r.2.ownKey v) L.node.ac.voted u U.1 := by
    by_cases hn : ∀ z, d ≠ .receive z
    · have htu : t = u := by cases d <;> first | exact hnext | exact (hn _ rfl).elim
      rw [← htu] at check ⊢
      exact hL.act d ht (fun z hz => (hn z hz).elim)
        (fun W hW => check W hW.1 hW.2.2.1 (hW.2.2.2.2.imp fun _ hx => hx.1))
    · push Not at hn
      obtain ⟨z, rfl⟩ := hn
      obtain rfl : z = u := hnext
      exact hL.receive hclock (fun W hW => check W hW.1 hW.2.2.1 (hW.2.2.2.2.imp fun _ hx => hx.1))
  obtain ⟨hm, hh, hq⟩ := (votedAt_iff U.1 L.node.ac.voted).mp hs.2.2.2.1
  have hstart : BoundedState r v ok u start :=
    ⟨⟨hs.1, hs.2.1, hs.2.2.1, (votedAt_iff U.1 _).mpr ⟨le_rfl, hh, hq⟩,
      hs.2.2.2.2.imp (fun _ hx => ⟨hx.1, hx.2.mono hm⟩)⟩,
      fun x hx => ⟨(h.2 x hx).1, (h.2 x hx).2.mono hm⟩⟩
  exact releaseAll_bounded r v start cs check hstart (hcover hk) (fun x hx =>
    ⟨roots x hx, OwnHeadBound.signed r v L d hL.2.2.2.1
      (by
        intro z hz
        subst d
        exact clock_slot_mono ((congrArg Prod.snd hL.1).trans_le (hclock.trans_eq hnext.symm)))
      (fun z hz => (ht z hz).trans (congrArg Prod.snd hL.1).symm)
      (releaseAll_subset r.2.hash (r.2.ownKey v) start cs x hx)⟩)

private theorem runDuties_before_release {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) {B : Beacon (Fintype.card V)}
    {seats : Finset (Fin (Fintype.card V))} (nd : Model.Node (RunProto r)) (ds : List Duty)
    {ok : (RunProto r).Object → Prop} {t : Time}
    (check : ∀ (U : Local ep (pubOf r.1)), (U.key, U.time) = (r.2.ownKey v, t) →
      LocalHeadBound U → SeenFrom r.2.hash ok U → Covered B seats (Family.release U))
    (h : BoundedState r v ok t nd) (ht : ∀ z, .tick z ∈ ds → z = t)
    (hr : ∀ z, .receive z ∈ ds → z = t) (roots : ∀ x ∈ (r.2.runDuties v nd ds).2, ok x) :
    BoundedState r v ok t (r.2.runDuties v nd ds).1 := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons] at roots ⊢
    have hs := dutyStep_bounded r v nd d (covered := False) check h
      (fun z hz => ht z (hz ▸ List.mem_cons_self)) le_rfl
      (by cases d <;> first | rfl | exact hr _ List.mem_cons_self)
      (fun _ => rfl) (fun _ h => h.elim) (fun _ h => h.elim)
      (fun x hx => roots x (List.mem_append_left _ hx))
    exact ih _ hs.1 (fun z hz => ht z (List.mem_cons_of_mem _ hz))
      (fun z hz => hr z (List.mem_cons_of_mem _ hz))
      (fun x hx => roots x (List.mem_append_right _ hx))

section Coverage

variable {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run) (v : V)

private def Communicated (x : (RunProto r).Object) : Prop :=
  ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts

private theorem bounded_clock (nd : Model.Node (RunProto r)) {t u : Time} (htu : t ≤ u)
    (h : BoundedState r v (Communicated r) t nd) (tx : Nat) :
    BoundedState r v (Communicated r) u
      {nd with st := {nd.st with
        time := u, relay := [], atTick := true
        node := {nd.st.node with ac := {nd.st.node.ac with input := tx}}}} := by
  have ht := congrArg Prod.snd h.1.1
  have hs := clock_slot_mono (L := nd.st) (ht.trans_le htu)
  obtain ⟨hl, hh, hq⟩ := (votedAt_iff nd.st _).mp h.1.2.2.2.1
  exact ⟨⟨congrArg (fun k => (k,u)) (congrArg Prod.fst h.1.1), h.1.2.1,
    fun e he => (h.1.2.2.1 e he).trans hs,
    (votedAt_iff _ _).mpr ⟨hl, hh.trans (Int.ofNat_le.mpr hs),
      (queuedHeads_iff _).mpr ((queuedHeads_iff nd.st).mp hq)⟩, h.1.2.2.2.2⟩, h.2⟩

private theorem checked_at_slot {B : Beacon (Fintype.card V)} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hB : WireProposal ep r B)
    (hkey : r.2.ownKey v = B.acPayload.bid.builder) {t : Time}
    (ht : Goldilocks.Params.slotOf (params (r.2.stateBefore 0 v).st).toParams t ≤ B.slot)
    (L : Local ep (pubOf r.1)) (h : (L.key, L.time) = (r.2.ownKey v, t))
    (heads : LocalHeadBound L) (seen : SeenFrom r.2.hash (Communicated r) L) :
    Covered B (r.2.sel (.c1 B.slot)) (Family.release L) := by
  have proposal := hB
  obtain ⟨_, _, _, _, _, _, i, _, _, hBi⟩ := proposal
  have hp : B.parent.isSome = true := by rw [hBi]; rfl
  have hg : B.root ≠ ep.genesisRoot := by
    rw [hBi]; change taggedRoot ep.genesisRoot (r.2.hash i) ≠ _
    unfold taggedRoot
    split <;> omega
  refine release_covers_of_slot_le (hkey.symm.trans (congrArg Prod.fst h).symm) hp ?_ heads ?_
  · intro C hC hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hC
    obtain ⟨x, hx, source⟩ := seen.2.2.2 e he (Or.inr (hr ▸ hg))
    obtain ⟨w, u, o, ho, hm⟩ := seen.1 x hx
    exact wire_proposal_unique r hv hnc ⟨w, u, o, ho, x, hm, source⟩ hB hr
  · rw [show L.time = t from congrArg Prod.snd h]
    exact ht

variable {B : Beacon (Fintype.card V)}

set_option maxHeartbeats 600000 in
-- Elaborate the specialized release and attest steps of the dependent duty fold.
private theorem bounded_release_tail (hv : (epbsSystem ep V).Valid r)
    (nd : Model.Node (RunProto r)) (t : Time) (attest : Bool)
    (check : ∀ (L : Local ep (pubOf r.1)), (L.key, L.time) = (r.2.ownKey v, t) →
      LocalHeadBound L → SeenFrom r.2.hash (Communicated r) L →
      Covered B (r.2.sel (.c1 B.slot)) (Family.release L))
    (h : BoundedState r v (Communicated r) t nd)
    (roots : ∀ x ∈ (r.2.runDuties v nd (.release :: if attest then [.attest, .retry] else [])).2,
      Communicated r x) :
    let post := (r.2.runDuties v nd (.release :: if attest then [.attest, .retry] else [])).1
    BoundedState r v (Communicated r) t post ∧ Covered B (r.2.sel (.c1 B.slot)) post.st := by
  rw (config := {transparency := .default}) [r.2.runDuties_cons] at roots ⊢
  have hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role .release) := by
    change r.2.ownKey v ∈ r.2.sel .builder
    rw [show r.2.sel .builder = Finset.univ from hv.selValid .builder]
    exact Finset.mem_univ _
  have hs := dutyStep_bounded r v nd .release (covered := True) check h
    (by intro _ he; cases he) le_rfl rfl (fun _ => rfl) (fun hn _ => (hn hsel).elim)
    (fun _ _ => covered_release_act
      (check nd.st h.1.1 h.1.2.2.1 (h.1.2.2.2.2.imp fun _ hx => hx.1)))
    (fun x hx => roots x (List.mem_append_left _ hx))
  let start := (r.2.dutyStep v nd .release).1
  cases attest
  · rw (config := {transparency := .default}) [r.2.runDuties_nil]
    exact ⟨hs.1, hs.2 trivial⟩
  · have hout : ∀ x ∈ (r.2.dutyStep v start .attest).2, Communicated r x := by
      intro x hx
      apply roots x (List.mem_append_right _ ?_)
      rw (config := {transparency := .default}) [r.2.runDuties_cons]
      exact List.mem_append_left _ hx
    have ha := dutyStep_bounded r v start .attest (covered := True) check hs.1
      (by intro _ he; cases he) le_rfl rfl (fun _ => rfl) (fun _ => hs.2)
      (fun _ ht => (hs.2 ht).attest hs.1.1.2.1)
      hout
    let afterAttest := (r.2.dutyStep v start .attest).1
    have hretry : ∀ x ∈ (r.2.dutyStep v afterAttest .retry).2, Communicated r x := by
      intro x hx
      apply roots x (List.mem_append_right _ ?_)
      rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons,
        r.2.runDuties_nil]
      exact List.mem_append_right _ (List.mem_append_left _ hx)
    have hr := dutyStep_bounded r v afterAttest .retry (covered := True) check ha.1
      (by intro _ he; cases he) le_rfl rfl (fun _ => rfl) (fun _ => ha.2)
      (fun _ ht => (retry_preserves_checked _ _ (fun U e he hU => hU.retryStep e he)
        (fun U hU => ⟨hU.release, check U hU.1 hU.2.2.1
          (hU.2.2.2.2.imp fun _ hx => hx.1)⟩) ha.1.1 (ha.2 ht)).2) hretry
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons,
      r.2.runDuties_nil]
    exact ⟨hr.1, hr.2 trivial⟩

private theorem bounded_gossip (nd : Model.Node (RunProto r)) (t : Time)
    (check : ∀ (L : Local ep (pubOf r.1)), (L.key, L.time) = (r.2.ownKey v, t) →
      LocalHeadBound L → SeenFrom r.2.hash (Communicated r) L →
      Covered B (r.2.sel (.c1 B.slot)) (Family.release L))
    (h : BoundedState r v (Communicated r) t nd) (hc : Covered B (r.2.sel (.c1 B.slot)) nd.st)
    (roots : ∀ x ∈ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (RunProto r) nd.st t)).2, Communicated r x) :
    let post := (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (RunProto r) nd.st t)).1
    BoundedState r v (Communicated r) t post ∧ Covered B (r.2.sel (.c1 B.slot)) post.st := by
  have hg := releaseAll_bounded r v nd (gossipCandidates (RunProto r) nd.st t)
    (covered := True) check h (fun _ => hc) (fun x hx => ⟨roots x hx, by
      obtain ⟨_, _, rfl⟩ := mem_gossipCandidates.mp
        (releaseAll_subset (P := RunProto r) r.2.hash (r.2.ownKey v) nd _ x hx)
      intro a _ _ ha
      cases ha⟩)
  exact ⟨hg.1, hg.2 trivial⟩

private theorem bounded_at_own_time (nd : Model.Node (RunProto r)) {t : Time}
    (h : BoundedState r v (Communicated r) t nd) :
    BoundedState r v (Communicated r) nd.st.time nd := by
  have ht : nd.st.time = t := congrArg Prod.snd h.1.1
  rwa [ht]

set_option maxHeartbeats 2500000 in
-- Each event case instantiates the specialized engine folds and their postconditions.
private theorem covered_atCut (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hB : WireProposal ep r B) (hkey : r.2.ownKey v = B.acPayload.bid.builder)
    (honest : r.2.point.HonestAt v r.2.horizon) {i : Nat} (hi : i ≤ r.2.events.length)
    (ht : (params (r.2.stateBefore 0 v).st).toParams.slotOf (r.2.cutTime i) ≤ B.slot) :
    BoundedState r v (Communicated r) (r.2.stateBefore i v).st.time (r.2.stateBefore i v) ∧
      Covered B (r.2.sel (.c1 B.slot)) (Reads.atCut r v i) := by
  induction i with
  | zero =>
    refine ⟨⟨⟨rfl, Headers.init _ _, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro _ h; cases h
    · exact (votedAt_iff _ _).mpr ⟨le_rfl, (key_time_queuedHeads r hv v (Nat.zero_le _)).2.2.2⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · rintro P ⟨_, h⟩; cases h
      · intro e he hp
        change e ∈ [_] at he
        cases List.mem_singleton.mp he
        exact (hp.elim (fun h => by cases h) (fun h => h rfl) : False).elim
    · intro x hx
      obtain ⟨_, ho, _⟩ := (mem_closure_iff _ _).mp hx
      cases ho
    · rintro ⟨k, hk⟩
      simp only [heldSigners, exactSigners, Finset.mem_filter] at hk
      obtain ⟨_, a, ha, _⟩ := hk
      obtain ⟨⟨_, h⟩, _⟩ := headView_source _ _ _ a ha
      cases h
  | succ i ih =>
    have hlen : i < r.2.events.length := hi
    let e := r.2.events[i]
    have he : r.2.events[i]? = some e := List.getElem?_eq_getElem hlen
    clear_value e
    have hcut : r.2.cutTime (i + 1) = e.time := by simp only [Run.cutTime, he]
    have hle : r.2.cutTime i ≤ e.time := hcut ▸
      ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1) (by omega) hi
    let nd := r.2.stateBefore i v
    have hm := clock_slot_mono (L := nd.st) hle
    have hslot : (params (r.2.stateBefore 0 v).st).toParams.slotOf e.time ≤ B.slot := hcut ▸ ht
    obtain ⟨h, hc⟩ := ih hlen.le (hm.trans hslot)
    have htime := (key_time_queuedHeads r hv v hlen.le).2.2.1.trans hle
    have check := checked_at_slot r v hv hnc hB hkey hslot
    have roots : ∀ x ∈ r.2.releasesAt i, r.2.SendsAt v i e.time → Communicated r x :=
      fun x hx hs => ⟨v, e.time, x, Or.inl ⟨i, hs, hx⟩, Obj.Contains.refl x⟩
    unfold Reads.atCut at hc ⊢
    rw [r.2.stateBefore_succ he]
    by_cases hw : e.node = v
    · cases e with
      | tick w t =>
        change w = v at hw; subst w
        simp only [Run.step, Function.update_self]
        let start : Model.Node (RunProto r) :=
          ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
        have hs : BoundedState r v (Communicated r) t start := bounded_clock r v nd htime h _
        cases ha : r.1.awake v t
        · rw (config := {transparency := .default}) [r.2.tick_of_asleep _ _ _ ha]
          exact ⟨hs, hc.clock t htime _⟩
        · have hroots : ∀ x ∈ (r.2.tick nd v t).2, Communicated r x := fun x hx =>
            roots x (by simpa only [Run.releasesAt, he] using hx) (Or.inl he)
          rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ ha] at hroots ⊢
          let before := beforeTickRelease r.1.ΔAC t
          have hd : (RunProto r).duties t = before ++ .release :: [.attest, .retry] := by
            change _ ++ [Duty.receive t, Duty.release, Duty.attest, Duty.retry] = _
            exact (List.append_assoc _ [Duty.receive t] [.release, .attest, .retry]).symm
          rw (config := {transparency := .default}) [hd, r.2.runDuties_append] at hroots ⊢
          have times : ∀ d ∈ before,
              (∀ u, d = .tick u → u = t) ∧ (∀ u, d = .receive u → u = t) := by
            intro d hd
            unfold before beforeTickRelease at hd
            split at hd <;> split at hd <;> simp_all <;> grind
          have hp := runDuties_before_release r v start before check hs
            (fun u hu => (times _ hu).1 u rfl) (fun u hu => (times _ hu).2 u rfl)
            (fun x hx => hroots x (List.mem_append_left _ (List.mem_append_left _ hx)))
          have htail := bounded_release_tail r v hv _ t true check hp
            (fun x hx => hroots x (List.mem_append_left _ (List.mem_append_right _ hx)))
          obtain ⟨hg, hc'⟩ := bounded_gossip r v _ t check htail.1 htail.2
            (fun x hx => hroots x (List.mem_append_right _ hx))
          exact ⟨bounded_at_own_time r v _ hg, hc'⟩
      | deliver w o t =>
        change w = v at hw; subst w
        simp only [Run.step, Function.update_self]
        let ds := digests (P := RunProto r) r.2.hash o
        let start : Model.Node (RunProto r) := ⟨(RunProto r).process nd.st o ds, nd.seen ++ [o]⟩
        have ho : ∀ x ∈ o.parts,
            Communicated r x ∧ OwnHeadBound (r.2.ownKey v) nd.st.node.ac.voted x := by
          intro x hx
          refine ⟨⟨v, t, o, Or.inr ⟨i, he⟩, hx⟩, ?_⟩
          intro a hk hm ha
          have hsign : r.2.signerOf x = some v := by
            change Option.map r.2.key x.signer? = some v
            unfold Obj.signer?
            change x.auth = .signed a.signer (.c1 a.slot) at ha
            rw [ha, hk]
            exact congrArg some (r.2.key.apply_symm_apply v)
          have hmem : Event.deliver v o t ∈ r.2.events :=
            (List.getElem?_eq_some_iff.mp he).2 ▸ List.getElem_mem hlen
          have hh : v ∉ r.2.faultyAt t := fun hf => honest (r.2.faultyAt_mono
            (hv.in_horizon (.deliver v o t) hmem).2 hf)
          obtain ⟨j, u, hj, hjv, hjx⟩ := hv.unforgeable i v o t he x hx v hsign hh
          exact released_head_le_voted r hv hlen.le hj hjv hjx a hm ha
        have hs : BoundedState r v (Communicated r) nd.st.time start := by
          have hvoted := (votedAt_iff nd.st _).mp h.1.2.2.2.1
          refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1,
            (votedAt_iff start.st _).mpr ⟨le_rfl, hvoted.2.1,
              (queuedHeads_iff start.st).mpr ((queuedHeads_iff nd.st).mp hvoted.2.2)⟩, ?_⟩, ?_⟩
          · refine ⟨h.1.2.2.2.2.1, ?_, h.1.2.2.2.2.2.2⟩
            intro e he'
            change e ∈ nd.st.pending ++ (nd.st.inbox ++ [_]) at he'
            rw [← List.append_assoc] at he'
            rcases List.mem_append.mp he' with he' | he'
            · exact h.1.2.2.2.2.2.1 e he'
            · obtain rfl := List.mem_singleton.mp he'
              exact ⟨ho, fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl⟩
          · intro x hx
            obtain ⟨y, hy, hxy⟩ := (mem_closure_iff _ _).mp hx
            rcases List.mem_append.mp hy with hy | hy
            · exact h.2 x ((mem_closure_iff _ _).mpr ⟨y, hy, hxy⟩)
            · exact ho x (List.mem_singleton.mp hy ▸ hxy)
        have hroots : ∀ x ∈ (r.2.deliver nd v o t).2, Communicated r x := fun x hx =>
          roots x (by simpa only [Run.releasesAt, he] using hx) (Or.inr ⟨o,he⟩)
        let recv := r.2.dutyStep v start (.receive t)
        let tail := r.2.runDuties v recv.1 [.release]
        let post := releaseAll (RunProto r) r.2.hash (r.2.ownKey v) tail.1
          (gossipCandidates (RunProto r) tail.1.st t)
        have heq : r.2.deliver nd v o t = (post.1, (recv.2 ++ tail.2) ++ post.2) := by
          unfold Run.deliver
          change (let duties := r.2.runDuties v start [.receive t, .release]; _) = _
          rw (config := {transparency := .default}) [r.2.runDuties_cons]
          rfl
        rw [heq] at hroots
        rw (config := {transparency := .default}) [heq]
        have hrecv := dutyStep_bounded r v start (.receive t) (covered := False) check hs
          (by intro _ he; cases he) htime rfl (fun hn => by
            apply (hn _).elim
            change r.2.ownKey v ∈ r.2.sel .localDuty
            rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
            exact Finset.mem_univ _)
          (fun _ h => h.elim) (fun _ h => h.elim)
          (fun x hx => hroots x (List.mem_append_left _ (List.mem_append_left _ hx)))
        have htail := bounded_release_tail r v hv _ t false check hrecv.1
          (fun x hx => hroots x (List.mem_append_left _ (List.mem_append_right _ hx)))
        obtain ⟨hg, hc'⟩ := bounded_gossip r v _ t check htail.1 htail.2
          (fun x hx => hroots x (List.mem_append_right _ hx))
        exact ⟨bounded_at_own_time r v post.1 hg, hc'⟩
      | restart w t =>
        change w = v at hw; subst w
        simp only [Run.step, Function.update_self]
        have hvoted := (votedAt_iff nd.st _).mp h.1.2.2.2.1
        refine ⟨⟨⟨congrArg (fun k => (k,t)) (congrArg Prod.fst h.1.1),
          h.1.2.1.congr h.1.2.1.erase rfl, ?_, (votedAt_iff _ _).mpr ⟨le_rfl,
            hvoted.2.1.trans (Int.ofNat_le.mpr (clock_slot_mono htime)),
            (queuedHeads_iff _).mpr (fun _ h => (List.not_mem_nil h).elim)⟩,
          h.1.2.2.2.2.1, ?_, h.1.2.2.2.2.2.2.1,
            fun e he' hp => h.1.2.2.2.2.2.2.2 e (h.1.2.1.erase ▸ he') hp⟩, h.2⟩,
          restart_covers nd.st (r.2.ownKey v) t B _⟩
        all_goals intro _ h; cases h
    · cases e <;> simp only [Event.node] at hw <;>
        simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using And.intro h hc

open Classical in
/-- At the waiting cutoff, a nonempty held view is covered by one actual check for
the wire proposal. Empty held views are below any positive release threshold. -/
theorem heldHeads_below_release (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hB : WireProposal ep r B) (hw : Waiting ep r B) :
    let cutoff := 4 * r.1.ΔAC * B.slot + r.1.ΔAC + min r.1.ΔAC (ep.builderDelay : Time)
    let v := r.2.key B.acPayload.bid.builder
    let n := (r.2.sel (.c1 B.slot)).card
    0 < n → (∀ i < r.2.events.length, ∀ q ∈ Reads.releaseChecksAt r v i,
      q.time ≤ cutoff → q.slot = B.slot → q.root = B.root → q.signers.card < releaseCount n) →
    (heldHeads ep r v cutoff B).card < releaseCount n := by
  intro cutoff v n hn checks
  let i := ((epbsSystem ep V).trace r).endCut cutoff
  have hi : i ≤ r.2.events.length := Nat.findGreatest_le _
  have h0 : 0 ≤ cutoff := by
    have hp : (0 : Int) ≤ r.1.ΔAC := r.1.ΔAC_pos.le
    have hm : 0 ≤ min r.1.ΔAC (ep.builderDelay : Time) := le_min hp (Int.natCast_nonneg _)
    exact add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by decide) hp) (Int.natCast_nonneg _)) hp) hm
  have ht : r.2.cutTime i ≤ cutoff := Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ cutoff)
    (Nat.zero_le r.2.events.length) h0
  have hs : (params (r.2.stateBefore 0 v).st).toParams.slotOf (r.2.cutTime i) ≤ B.slot := by
    let sp := (params (r.2.stateBefore 0 v).st).toParams
    let t := r.2.cutTime i
    change sp.slotOf t ≤ B.slot
    by_contra! hlt
    have hstart : sp.slotTime (sp.slotOf t) ≤ t := by
      apply Nat.findGreatest_spec (P := fun s => sp.slotTime s ≤ t) (Nat.zero_le t.toNat)
      change 4 * r.1.ΔAC * 0 ≤ t
      have hmono := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        0 i (Nat.zero_le _) hi
      change 0 ≤ t at hmono
      simpa only [mul_zero] using hmono
    change 4 * r.1.ΔAC * (sp.slotOf t : Int) ≤ t at hstart
    have hd : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
    have hle := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hlt)
      (show (0 : Int) ≤ 4 * r.1.ΔAC by omega)
    rw [Int.natCast_succ] at hle
    rw [mul_add, mul_one] at hle
    have hmin : min r.1.ΔAC (ep.builderDelay : Time) ≤ r.1.ΔAC := min_le_left _ _
    have htoo : 4 * r.1.ΔAC * (B.slot : Int) + 4 * r.1.ΔAC ≤ cutoff :=
      hle.trans (hstart.trans ht)
    have hsum : r.1.ΔAC + min r.1.ΔAC (ep.builderDelay : Time) ≤ r.1.ΔAC + r.1.ΔAC :=
      add_le_add_right hmin r.1.ΔAC
    have twice_lt_four (d : Int) (h : 0 < d) : d + d < 4 * d := by omega
    have hbudget := hsum.trans_lt (twice_lt_four _ hd)
    have hsmall : cutoff < 4 * r.1.ΔAC * (B.slot : Int) + 4 * r.1.ΔAC := by
      dsimp only [cutoff]
      rw [add_assoc]
      exact add_lt_add_right hbudget _
    exact hsmall.not_ge htoo
  let L := Reads.atCut r v i
  change (heldSigners B (r.2.sel (.c1 B.slot)) L).card < releaseCount n
  by_cases hne : (heldSigners B (r.2.sel (.c1 B.slot)) L).Nonempty
  · have hk : r.2.ownKey v = B.acPayload.bid.builder := r.2.key.symm_apply_apply _
    obtain ⟨q, hq, hr, hslot, htime, hkeys⟩ :=
      (covered_atCut r v hv hnc hB hk hw.2.2.2.2 hi hs).2 hne
    obtain ⟨j, hj, hjq⟩ := release_check_source r v i hi hq
    have hclock := (key_time_queuedHeads r hv v hi).2.2.1
    exact (Finset.card_le_card hkeys).trans_lt (checks j (hj.trans_le hi) q hjq
      (htime.trans (hclock.trans ht)) hslot hr)
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hz, Finset.card_empty]
    unfold releaseCount
    omega

end Coverage

theorem releaseAll_invariant_digests {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (Q : Local ep (pubOf r.1) → Prop)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (cs : List (Object (Fintype.card V)))
    (hrec : ∀ s o, o ∈ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).2 →
      Q s → Q (Family.recordOwn s o (digests (P := protoOf (epbsFamily ep) r.1) r.2.hash o)))
    (h : Q nd.st) : Q (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      cs).1.st := by
  induction cs generalizing nd with
  | nil => exact h
  | cons c cs ih =>
    simp only [releaseAll] at hrec ⊢
    split
    · rename_i hf
      simp only [hf, ↓reduceIte] at hrec
      exact ih _ (fun s o ho => hrec s o (List.mem_cons_of_mem _ ho))
        (hrec _ c List.mem_cons_self h)
    · rename_i hf
      simp only [hf] at hrec
      exact ih _ hrec h

theorem runDuties_invariant_digests {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (Q : Local ep (pubOf r.1) → Prop)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (ds : List Duty)
    (hact : ∀ s d, Q s → Q (Family.act s d).1)
    (hrec : ∀ s o, o ∈ (r.2.runDuties v nd ds).2 →
      Q s → Q (Family.recordOwn s o (digests (P := protoOf (epbsFamily ep) r.1) r.2.hash o)))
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
theorem seenFrom_atCut {V : Type} [Fintype V] [DecidableEq V]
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
      refine ⟨⟨?_, ?_, ?_, ?_⟩, Headers.init _ _⟩
      · intro _ hm; cases hm
      · intro _ hm; cases hm
      · rintro P ⟨_, hm⟩; cases hm
      · intro e he hp
        change e ∈ [_] at he
        cases List.mem_singleton.mp he
        exact hp.elim (fun h => by cases h) (fun h => h rfl) |>.elim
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
            let start : Model.Node (RunProto r) :=
              ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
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
              exact releaseAll_invariant_digests r v Q _ _
                (fun s o ho => recOwn s o (List.mem_append_right _ ho))
                (runDuties_invariant_digests r v Q start ((RunProto r).duties t)
                  (fun _ d hs => ⟨hs.1.act hs.2 d, hs.2.act d⟩)
                  (fun s o ho => recOwn s o (List.mem_append_left _ ho)) ih)
          | deliver w o t =>
            change w = v at hw
            subst w
            simp only [Run.step, Function.update_self]
            let nd := r.2.stateBefore i v
            let start : Model.Node (RunProto r) :=
              ⟨(RunProto r).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
            have startQ : Q start.st := by
              refine ⟨⟨ih.1.1, ?_, ih.1.2.2⟩, ih.2⟩
              intro e he'
              let entry : Object (Fintype.card V) × List (Item (Fintype.card V) × Nat) :=
                (o, digests r.2.hash o)
              change e ∈ (r.2.stateBefore i v).st.pending ++
                ((r.2.stateBefore i v).st.inbox ++ [entry]) at he'
              rw [← List.append_assoc] at he'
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
            exact releaseAll_invariant_digests r v Q _ _
              (fun s x hx => recOwn s x (List.mem_append_right _ hx))
              (runDuties_invariant_digests r v Q start ((RunProto r).deliverDuties t)
                (fun _ d hs => ⟨hs.1.act hs.2 d, hs.2.act d⟩)
                (fun s x hx => recOwn s x (List.mem_append_left _ hx)) startQ)
          | restart w t =>
            change w = v at hw
            subst w
            simp only [Run.step, Function.update_self]
            refine ⟨⟨ih.1.1, ?_, ih.1.2.2.1, fun e he' => ih.1.2.2.2 e (ih.2.erase ▸ he')⟩,
              ih.2.congr ih.2.erase rfl⟩
            intro _ he'
            cases he'
        · cases e <;> simp only [Event.node] at hw <;>
            simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih
  exact (h i).1

/-- Every object a node has seen is a part of an object communicated in the run. -/
theorem seen_communicated {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {x : Object (Fintype.card V)}
    (hx : x ∈ (Reads.atCut r v i).seen) :
    ∃ w t o, (r.2.releases w o t ∨ r.2.receives w o t) ∧ x ∈ o.parts :=
  (seenFrom_atCut r v i).1 x hx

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
  obtain ⟨i, hi, B, hB, hp, hb, hs, hr, q, hq, hqr, hqs, hqual⟩ :=
    releasedEnvelope_check r v o t P hm ho
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
  have seen := seenFrom_atCut r v i
  obtain ⟨x, hx, source⟩ := seen.2.2.2 e he (Or.inl hp)
  obtain ⟨w, u, z, hz, hpart⟩ := seen.1 x hx
  obtain ⟨j, hj, hq'⟩ := release_check_source r v i hi hq
  exact ⟨e.1, ⟨w, u, z, hz, x, hpart, source⟩, hb, hs, hr, j, hj.trans_le hi, q, hq',
    hqr, hqs, hqual⟩

end Consensus.EpbsGoldilocks.Family

end
