module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgAdmit
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapStep
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance

public section

/-! # Every honest send or admission is published in its event

Along a node's handlers, a logged AC call that emits, or newly holds, a networked message `m`
leaves `m` queued: an emission as the node's own outbox candidate, a received message as a
signed forward of the object it arrived in (`ingestLog_pub`). -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- A logged AC call that emits `m`, or newly holds it. -/
def EmitAdmit {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) (m : Message sp.n) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = m) ∨
    (ℓ.call ≠ .restart ∧ ¬ (epbsAC sp).holdsMsg e.acPre m ∧ (epbsAC sp).holdsMsg e.acPost m))

theorem emitAdmit_iff {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) (m : Message sp.n) :
    EmitAdmit e m ↔ ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = m) ∨
      (ℓ.call ≠ .restart ∧ ¬ (epbsAC sp).holdsMsg e.acPre m ∧
        (epbsAC sp).holdsMsg e.acPost m)) := Iff.rfl

/-- `m` is queued as the node's own outbox candidate, carrying parts of `S`, as a ballot of the
node's key it may cast. -/
def OutOK (S : List (Object p.n)) (m : Message p.n) (U : Local ep p) : Prop :=
  (∃ ps, ((.data (.ac m), ps) : Candidate p.n) ∈ U.outbox ∧ ∀ z ∈ ps, InCl S z) ∧
    ((∃ a, m = .head a ∧ a.signer = U.key ∧ U.node.ac.mayHead a.slot = true) ∨
      (∃ b, m = .ptc b ∧ b.signer = U.key ∧ U.node.ac.mayPtc b.slot = true))

theorem outOK_iff (S : List (Object p.n)) (m : Message p.n) (U : Local ep p) : OutOK S m U ↔
    (∃ ps, ((.data (.ac m), ps) : Candidate p.n) ∈ U.outbox ∧ ∀ z ∈ ps, InCl S z) ∧
      ((∃ a, m = .head a ∧ a.signer = U.key ∧ U.node.ac.mayHead a.slot = true) ∨
        (∃ b, m = .ptc b ∧ b.signer = U.key ∧ U.node.ac.mayPtc b.slot = true)) := Iff.rfl

/-- What only grows inside a node's handlers: the outbox and the forwards, with the key and the
role flags kept. -/
def Grows (L U : Local ep p) : Prop :=
  L.outbox ⊆ U.outbox ∧ L.forwards ⊆ U.forwards ∧ U.key = L.key ∧ roles U = roles L

theorem grows_iff (L U : Local ep p) : Grows L U ↔
    L.outbox ⊆ U.outbox ∧ L.forwards ⊆ U.forwards ∧ U.key = L.key ∧ roles U = roles L :=
  Iff.rfl

theorem Grows.refl (L : Local ep p) : Grows L L :=
  ⟨List.Subset.refl _, List.Subset.refl _, rfl, rfl⟩

theorem Grows.trans {L M U : Local ep p} (h₁ : Grows L M) (h₂ : Grows M U) : Grows L U :=
  ⟨fun _ hx => h₂.1 (h₁.1 hx), fun _ hx => h₂.2.1 (h₁.2.1 hx), h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.trans h₁.2.2.2⟩

theorem OutOK.grows {S : List (Object p.n)} {m : Message p.n} {L U : Local ep p}
    (h : OutOK S m L) (hg : Grows L U) : OutOK S m U := by
  obtain ⟨⟨ps, hps, hcl⟩, hr⟩ := h
  have hro := hg.2.2.2
  rw [roles_eq, roles_eq] at hro
  have hh : U.node.ac.mayHead = L.node.ac.mayHead := congrArg Prod.fst hro
  have hp : U.node.ac.mayPtc = L.node.ac.mayPtc := congrArg Prod.snd hro
  refine ⟨⟨ps, hg.1 hps, hcl⟩, ?_⟩
  rw [hg.2.2.1, hh, hp]
  exact hr

theorem OutOK.mono {S S' : List (Object p.n)} {m : Message p.n} {U : Local ep p}
    (h : OutOK S m U) (hs : S ⊆ S') : OutOK S' m U :=
  let ⟨⟨ps, hps, hcl⟩, hr⟩ := h
  ⟨⟨ps, hps, fun z hz => (hcl z hz).mono hs⟩, hr⟩

/-! ## What the node holds is a part of its engine log -/

/-- Seen and queued objects are parts of `S`, and queued objects are items. -/
def MI (S : List (Object p.n)) (L : Local ep p) : Prop :=
  (∀ z ∈ L.seen, InCl S z) ∧ (∀ e ∈ L.pending ++ L.inbox, InCl S e.1) ∧
    ∀ e ∈ L.pending, ∃ i, e.1.msg = .item i

theorem mi_iff (S : List (Object p.n)) (L : Local ep p) : MI S L ↔
    (∀ z ∈ L.seen, InCl S z) ∧ (∀ e ∈ L.pending ++ L.inbox, InCl S e.1) ∧
      ∀ e ∈ L.pending, ∃ i, e.1.msg = .item i := Iff.rfl

theorem MI.keep {S : List (Object p.n)} {L U : Local ep p} (h : MI S L)
    (hs : ∀ z ∈ U.seen, z ∈ L.seen ∨ InCl S z)
    (hq : ∀ e ∈ U.pending ++ U.inbox, e ∈ L.pending ++ L.inbox ∨ InCl S e.1)
    (hi : ∀ e ∈ U.pending, e ∈ L.pending ∨ ∃ i, e.1.msg = .item i) : MI S U :=
  ⟨fun z hz => (hs z hz).elim (h.1 z) id, fun e he => (hq e he).elim (h.2.1 e) id,
    fun e he => (hi e he).elim (h.2.2 e) id⟩

theorem MI.same {S : List (Object p.n)} {L U : Local ep p} (h : MI S L) (hs : U.seen = L.seen)
    (hp : U.pending = L.pending) (hi : U.inbox = L.inbox) : MI S U :=
  h.keep (fun z hz => Or.inl (hs ▸ hz)) (fun e he => Or.inl (by rw [hp, hi] at he; exact he))
    (fun e he => Or.inl (hp ▸ he))

theorem MI.mono {S S' : List (Object p.n)} {L : Local ep p} (h : MI S L) (hs : S ⊆ S') :
    MI S' L :=
  ⟨fun z hz => (h.1 z hz).mono hs, fun e he => (h.2.1 e he).mono hs, h.2.2⟩

theorem MI.ingest {S : List (Object p.n)} {L : Local ep p} (h : MI S L) {o : Object p.n}
    (ho : InCl S o) (ds : List (Item p.n × Nat)) : MI S (Family.ingest L o ds) := by
  classical
  have hL' : MI S {L with seen := o :: L.seen} :=
    h.keep (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr ho
      · exact Or.inl hz) (fun e he => Or.inl he) (fun e he => Or.inl he)
  unfold Family.ingest
  split; · exact h
  split; · exact h
  split; · exact h
  split
  · rename_i hmd
    refine h.keep (fun z hz => Or.inl hz) (fun e he => ?_) (fun e he => ?_)
    · rcases List.mem_append.mp he with he | he
      · split at he
        · exact Or.inl (List.mem_append_left _ he)
        · rcases List.mem_append.mp he with he | he
          · exact Or.inl (List.mem_append_left _ he)
          · rw [List.mem_singleton.mp he]; exact Or.inr ho
      · exact Or.inl (List.mem_append_right _ he)
    · split at he
      · exact Or.inl he
      · rcases List.mem_append.mp he with he | he
        · exact Or.inl he
        · rw [List.mem_singleton.mp he]
          obtain ⟨i, hi, -⟩ := hmd
          exact Or.inr ⟨i, hi⟩
  dsimp only
  split
  · split
    · exact hL'.same rfl rfl rfl
    · exact hL'
  · split
    · exact hL'.same rfl rfl rfl
    · exact hL'
  · exact hL'
  · split
    · split
      · split
        · exact hL'.same rfl rfl rfl
        · exact hL'.same rfl rfl rfl
      · exact hL'
    · exact hL'

theorem MI.release {S : List (Object p.n)} {L : Local ep p} (h : MI S L) :
    MI S (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h.same rfl rfl rfl

theorem MI.retry {S : List (Object p.n)} {L : Local ep p} (h : MI S L) (n : Nat) :
    MI S (Family.retry n L) := by
  classical
  induction n generalizing L with
  | zero => exact h
  | succ n ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have hmem : e ∈ L.pending := List.mem_of_find?_eq_some he
      have h1 : MI S {L with pending := L.pending.erase e} :=
        h.keep (fun z hz => Or.inl hz) (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact Or.inl (List.mem_append_left _ (List.erase_subset hx))
          · exact Or.inl (List.mem_append_right _ hx))
          (fun x hx => Or.inl (List.erase_subset hx))
      exact ih (h1.ingest (h.2.1 e (List.mem_append_left _ hmem)) e.2).release

theorem MI.noteProposals {S : List (Object p.n)} {L : Local ep p} (h : MI S L)
    (os : List (Object p.n)) (ds : List (Item p.n × Nat)) :
    MI S (Family.noteProposals L os ds) := h.same rfl rfl rfl

theorem MI.process {S : List (Object p.n)} {L : Local ep p} (h : MI S L) {o : Object p.n}
    (ho : InCl S o) (ds : List (Item p.n × Nat)) : MI S (Family.process L o ds) := by
  unfold Family.process
  refine List.foldlRecOn (motive := MI S) _ _ (h.noteProposals _ ds) ?_
  intro U hU x hx
  exact ((hU.ingest (ho.part (List.mem_reverse.mp hx)) ds).release).retry _

theorem MI.recordOwn {S : List (Object p.n)} {L : Local ep p} (h : MI S L) {c : Object p.n}
    (hc : InCl S c) (ds : List (Item p.n × Nat)) : MI S (Family.recordOwn L c ds) := by
  have hu := (((h.noteProposals [c] ds).ingest hc ds).release).retry
    (if L.atTick then 0 else
      (Family.release (Family.ingest (Family.noteProposals L [c] ds) c ds)).pending.length)
  unfold Family.recordOwn
  dsimp only
  generalize Family.retry (if L.atTick then 0 else
    (Family.release (Family.ingest (Family.noteProposals L [c] ds) c ds)).pending.length)
    (Family.release (Family.ingest (Family.noteProposals L [c] ds) c ds)) = U at hu ⊢
  split
  · split
    · exact MI.retry (L := publish U none _) (hu.same rfl rfl rfl) _
    · exact hu
  · exact hu

/-! ## Publications -/

theorem publish_outbox (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    (publish L origin r).outbox = L.outbox ++ r.2.flatMap fun c => match c with
      | .fg _ => []
      | .ac l => l.emits.map fun e => (.data (.ac e.msg), L.seen.filter fun o => o.auth ≠ .none) :=
  rfl

theorem publish_forwards (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    L.forwards ⊆ (publish L origin r).forwards := by
  classical
  intro f hf
  refine List.mem_append_left _ ?_
  cases origin with
  | none => exact hf
  | some o =>
    dsimp only [Option.elim]
    suffices H : ∀ (Bs : List (Beacon p.n)) (W : List (Nat × Object p.n) × List (Forward p.n)),
        f ∈ W.2 → f ∈ (Bs.foldl (queueAccepted L o) W).2 from H _ _ hf
    intro Bs
    induction Bs with
    | nil => intro W h; exact h
    | cons B Bs ih =>
      intro W h
      refine ih _ ?_
      unfold queueAccepted
      dsimp only
      split
      · exact h
      · exact List.mem_append_left _ h

theorem transition_outbox (L : Local ep p)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    L.outbox ⊆ (transition L r).outbox := fun _ h => List.mem_append_left _ h

theorem publish_outbox_sub (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    L.outbox ⊆ (publish L origin r).outbox := fun _ h => List.mem_append_left _ h

theorem publish_outbox' {L L0 : Local ep p} (h : L.outbox = L0.outbox)
    (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    L0.outbox ⊆ (publish L origin r).outbox := fun _ hx => List.mem_append_left _ (h ▸ hx)

theorem transition_outbox' {L L0 : Local ep p} (h : L.outbox = L0.outbox)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    L0.outbox ⊆ (transition L r).outbox := fun _ hx => List.mem_append_left _ (h ▸ hx)

theorem publish_forwards' {L L0 : Local ep p} (h : L.forwards = L0.forwards)
    (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    L0.forwards ⊆ (publish L origin r).forwards := fun _ hx => publish_forwards L origin r (h ▸ hx)

/-- Ingesting grows the outbox and the forwards. -/
theorem ingest_grows (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Grows L (ingest L o ds) := by
  classical
  refine ⟨?_, ?_, congrArg Prod.fst (ingest_key_time L o ds), ingest_roles L o ds⟩
  all_goals
    unfold ingest
    split; · exact List.Subset.refl _
    split; · exact List.Subset.refl _
    split; · exact List.Subset.refl _
    split; · exact List.Subset.refl _
    dsimp only
    split
    · split
      · first
        | (refine publish_outbox' ?_ _ _; rfl)
        | (refine publish_forwards' ?_ _ _; rfl)
      · exact List.Subset.refl _
    · split
      · first
        | (refine transition_outbox' ?_ _; rfl)
        | exact List.Subset.refl _
      · exact List.Subset.refl _
    · exact List.Subset.refl _
    · split
      · split
        · split
          · first
            | exact fun _ hx => List.mem_append_left _ hx
            | (intro f hf
               change f ∈ (publish _ _ _).forwards
               revert f
               refine publish_forwards' ?_ _ _
               rfl)
          · first
            | (refine publish_outbox' ?_ _ _; rfl)
            | (refine publish_forwards' ?_ _ _; rfl)
        · exact List.Subset.refl _
      · exact List.Subset.refl _

theorem noteProposals_grows (L : Local ep p) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : Grows L (noteProposals L os ds) :=
  ⟨List.Subset.refl _, List.Subset.refl _, rfl, by rw [roles_eq, roles_eq]; rfl⟩

theorem release_grows (L : Local ep p) : Grows L (release L) := by
  refine ⟨?_, ?_, ?_, release_roles L⟩
  all_goals
    unfold release
    dsimp only
    split
  all_goals first
    | exact List.Subset.refl _
    | exact fun _ hx => List.mem_append_left _ hx
    | rfl

theorem retry_grows (k : Nat) (L : Local ep p) : Grows L (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact Grows.refl L
  | succ k ih =>
    simp only [retry]
    split
    · exact Grows.refl L
    · rename_i e _
      have h0 : Grows L {L with pending := L.pending.erase e} :=
        ⟨List.Subset.refl _, List.Subset.refl _, rfl, by rw [roles_eq, roles_eq]⟩
      exact h0.trans (((ingest_grows _ _ _).trans (release_grows _)).trans (ih _))

theorem process_grows (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Grows L (process L o ds) := by
  unfold process
  refine List.foldlRecOn (motive := fun U => Grows L U) _ _ (noteProposals_grows L _ ds) ?_
  intro U hU x _
  exact hU.trans (((ingest_grows _ _ _).trans (release_grows _)).trans (retry_grows _ _))

theorem recordOwn_grows (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Grows L (recordOwn L o ds) := by
  have hU := (((noteProposals_grows L [o] ds).trans (ingest_grows _ o ds)).trans
    (release_grows _)).trans (retry_grows (if L.atTick then 0 else
      (release (ingest (noteProposals L [o] ds) o ds)).pending.length) _)
  unfold recordOwn
  dsimp only
  generalize retry (if L.atTick then 0 else
    (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
    (release (ingest (noteProposals L [o] ds) o ds)) = U at hU ⊢
  split
  · split
    · refine hU.trans (Grows.trans ?_ (retry_grows _ _))
      exact ⟨fun _ hx => List.mem_append_left _ hx, publish_forwards _ _ _, rfl,
        (roles_publish _ _ _).trans (transition_onMessage_roles _ _)⟩
    · exact hU
  · exact hU

/-! ## A call's publication -/

/-- The AC cut of an AC message handler. -/
theorem onMessage_cut {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (m' : Message sp.n) :
    ∀ c ∈ (Goldilocks.Node.onMessage k st t m').2, ∀ ℓ, c = .ac ℓ →
      ∃ Φ, ℓ.call = .message m' ∧ ℓ.emits = ((epbsAC sp).step k st.ac Φ t (.message m')).2 ∧
        (Goldilocks.Node.onMessage k st t m').1.ac =
          ((epbsAC sp).step k st.ac Φ t (.message m')).1 := by
  intro c hc ℓ hcl
  obtain rfl := List.mem_singleton.mp hc
  simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall] at hcl ⊢
  cases hcl
  exact ⟨_, rfl, rfl, rfl⟩

/-- The AC cut of a block handler. -/
theorem onBlock_cut {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n) :
    ∀ c ∈ (Goldilocks.Node.onBlock k st t B).2, ∀ ℓ, c = .ac ℓ →
      ∃ Φ, ℓ.call = .block B ∧ ℓ.emits = ((epbsAC sp).step k st.ac Φ t (.block B)).2 ∧
        (Goldilocks.Node.onBlock k st t B).1.ac = ((epbsAC sp).step k st.ac Φ t (.block B)).1 := by
  intro c hc ℓ hcl
  unfold Goldilocks.Node.onBlock at hc ⊢
  split at hc
  · cases hc
  rename_i h1
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  split at hc
  · obtain rfl := List.mem_singleton.mp hc; cases hcl
  · rename_i fg' hfg
    rcases List.mem_cons.mp hc with rfl | hc
    · cases hcl
    obtain rfl := List.mem_singleton.mp hc
    simp only [Goldilocks.Node.acCall] at hcl ⊢
    cases hcl
    exact ⟨_, rfl, rfl, rfl⟩

/-- **A logged AC call of a publication** that emits or newly holds a networked `m` queues `m`
as the node's own outbox candidate, or is the receipt of `m` itself, not emitted, newly held. -/
theorem publish_pub {S : List (Object p.n)} {τ : Time} (L : Local ep p)
    (hS : ∀ z ∈ L.seen, InCl S z)
    (origin : Origin p.n) (o : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : ∀ c ∈ r.2, ∀ ℓ, c = .ac ℓ → ∃ Φ, ℓ.call ≠ .restart ∧
      ℓ.emits = ((epbsAC (params L)).step L.key L.node.ac Φ τ ℓ.call).2 ∧
      r.1.ac = ((epbsAC (params L)).step L.key L.node.ac Φ τ ℓ.call).1)
    {e} (he : e ∈ entries L origin r) {m : Message p.n} (hea : EmitAdmit e m) :
    OutOK S m (publish L o r) ∨ ∃ ℓ, .ac ℓ ∈ r.2 ∧ ℓ.call = .message m ∧
      (∀ em ∈ ℓ.emits, em.msg ≠ m) ∧ ¬ (epbsAC (params L)).holdsMsg L.node.ac m ∧
      (epbsAC (params L)).holdsMsg r.1.ac m := by
  classical
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  obtain ⟨ℓ, hcl, hcase⟩ := hea
  simp only at hcl
  subst hcl
  obtain ⟨Φ, hne, hem, hpost⟩ := hr _ hc ℓ rfl
  -- an emission is queued
  have emitted : ∀ em ∈ ℓ.emits, em.msg = m → OutOK S m (publish L o r) := by
    intro em hemm hm
    have hcand : ((.data (.ac em.msg), L.seen.filter fun o => o.auth ≠ .none) : Candidate p.n) ∈
        (publish L o r).outbox := by
      rw [publish_outbox]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨.ac ℓ, hc, ?_⟩)
      exact List.mem_map_of_mem hemm
    rw [hem] at hemm
    obtain ⟨hmay, hall⟩ := Family.step_emits L.node.ac Φ τ L.key ℓ.call hne
    have hself := AC.step_emits_self (params L) L.key L.node.ac Φ τ ℓ.call em hemm
    have hhd : (publish L o r).node.ac.mayHead = L.node.ac.mayHead := by
      change r.1.ac.mayHead = _; rw [hpost]; exact (Family.sameMay_iff.mp hmay).1
    have hpt : (publish L o r).node.ac.mayPtc = L.node.ac.mayPtc := by
      change r.1.ac.mayPtc = _; rw [hpost]; exact (Family.sameMay_iff.mp hmay).2
    refine ⟨⟨_, hm ▸ hcand, fun z hz => hS z (List.mem_filter.mp hz).1⟩, ?_⟩
    rw [hhd, hpt]
    rcases hall em hemm with ⟨a, ha, -, hm'⟩ | ⟨b, hb, -, hm'⟩
    · rcases hself with ⟨a', ha', hs⟩ | ⟨b', hb', -⟩
      · rw [ha] at ha'; cases ha'
        exact Or.inl ⟨a, hm.symm.trans ha, hs, hm'⟩
      · rw [ha] at hb'; cases hb'
    · rcases hself with ⟨a', ha', -⟩ | ⟨b', hb', hs⟩
      · rw [hb] at ha'; cases ha'
      · rw [hb] at hb'; cases hb'
        exact Or.inr ⟨b, hm.symm.trans hb, hs, hm'⟩
  rcases hcase with ⟨em, hemm, hm⟩ | ⟨-, hpre, hh⟩
  · exact Or.inl (emitted em hemm hm)
  by_cases hown : ∃ em ∈ ℓ.emits, em.msg = m
  · obtain ⟨em, hemm, hm⟩ := hown
    exact Or.inl (emitted em hemm hm)
  push Not at hown
  have hh' : (epbsAC (params L)).holdsMsg
      ((epbsAC (params L)).step L.key L.node.ac Φ τ ℓ.call).1 m := hpost ▸ hh
  rcases AC.step_newHeld (params L) L.key L.node.ac Φ τ ℓ.call m hpre hh' with
    hcall | ⟨em, hemm, hm⟩
  · exact Or.inr ⟨ℓ, hc, hcall, hown, hpre, hh⟩
  · rw [← hem] at hemm
    exact Or.inl (emitted em hemm hm)

/-- **A received message newly held, not emitted, is forwarded** in the object it arrived in. -/
theorem publish_fwd (L : Local ep p) (o : Object p.n)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    {ℓ : Goldilocks.ACLabel (epbsAC (params L))} (hc : .ac ℓ ∈ r.2) {m : Message p.n}
    (hcall : ℓ.call = .message m) (hn : Networked m)
    (hpre : ¬ (epbsAC (params L)).holdsMsg L.node.ac m)
    (hpost : (epbsAC (params L)).holdsMsg r.1.ac m)
    (hown : ∀ c ∈ r.2, ∀ l, c = .ac l → ∀ em ∈ l.emits, em.msg ≠ m) :
    (L.time, some m, [o]) ∈ (publish L (some o) r).forwards := by
  classical
  have hobs : ∀ x, m ≠ .observation x := by
    rintro x rfl; exact hn
  have hnot : m ∉ r.2.flatMap fun c => match c with
      | .fg _ => []
      | .ac l => l.emits.map (·.msg) := by
    intro h
    obtain ⟨c, hc', hm⟩ := List.mem_flatMap.mp h
    cases c with
    | fg _ => cases hm
    | ac l =>
      obtain ⟨em, hem, hm⟩ := List.mem_map.mp hm
      exact hown _ hc' l rfl em hem hm
  unfold publish
  dsimp only
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨m, ?_, ?_⟩)
  · refine List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨.ac ℓ, hc, ?_⟩), ?_⟩
    · simp only [hcall]
      exact List.mem_append_left _ (List.mem_singleton_self m)
    · simp only [decide_eq_true_eq]
      exact ⟨hobs, hpre, hpost⟩
  · simp only [Option.map_eq_some_iff]
    refine ⟨o, ?_, rfl⟩
    split
    · rename_i h; exact absurd h hnot
    · rfl

/-- **An ingest's call that emits or newly holds a networked `m`** queues it as the node's own
outbox candidate, or receives it in the ingested object and forwards that object. -/
theorem ingestLog_pub {S : List (Object p.n)} (L : Local ep p) (o : Object p.n) (ds)
    (origin : Origin p.n) (hS : ∀ z ∈ L.seen, InCl S z) (ho : InCl S o) {e}
    (he : e ∈ (ingestLog L o ds origin).2) {m : Message p.n} (hn : Networked m)
    (hea : EmitAdmit e m) :
    OutOK S m (ingestLog L o ds origin).1 ∨ (o.msg = .data (.ac m) ∧ authentic o m ∧
      ∃ f ∈ (ingestLog L o ds origin).1.forwards, f.2.1 = some m ∧ f.2.2 = [o]) := by
  classical
  have hS' : ∀ z ∈ o :: L.seen, InCl S z := fun z hz =>
    (List.mem_cons.mp hz).elim (fun h => h ▸ ho) (hS z)
  have nofg : ∀ (L' : Local ep p) (r : Goldilocks.NodeState (epbsAC (params L')) ×
      List (Goldilocks.Cut (epbsAC (params L')))), (∀ c ∈ r.2, ∀ ℓ, c ≠ .ac ℓ) →
      e ∈ entries L' origin r → EmitAdmit e m → False := by
    intro L' r hr he' hea'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he'
    obtain ⟨ℓ, hcl, -⟩ := hea'
    exact hr c hc ℓ hcl
  unfold ingestLog at he ⊢
  by_cases fwd : Forwarding o
  · simp [fwd] at he
  by_cases seen : o ∈ L.seen
  · simp [fwd, seen] at he
  by_cases fut : futureSlot L o
  · simp [fwd, seen, fut] at he
  by_cases dep : missingDependency L o
  · simp [fwd, seen, fut, dep] at he
  simp only [fwd, seen, fut, dep, ite_false] at he ⊢
  split
  · rename_i m' hm
    simp only [hm] at he
    by_cases hauth : authentic o m'
    · simp only [hauth, ite_true] at he ⊢
      have hr := onMessage_cut (sp := params L) L.key L.node L.time m'
      rcases publish_pub (S := S) _ hS' origin (some o) _ (fun c hc ℓ hcl => by
          obtain ⟨Φ, h1, h2, h3⟩ := hr c hc ℓ hcl
          exact ⟨Φ, by rw [h1]; exact nofun, by rw [h1]; exact h2, by rw [h1]; exact h3⟩)
        he hea with h | ⟨ℓ, hc, hcall, hown, hpre, hpost⟩
      · exact Or.inl h
      · obtain ⟨Φ, h1, -, -⟩ := hr _ hc ℓ rfl
        have hmm : m' = m := by
          rw [h1] at hcall; injection hcall
        subst hmm
        refine Or.inr ⟨hm, hauth, _, publish_fwd _ o _ hc hcall hn hpre hpost ?_, rfl, rfl⟩
        intro c hc' l hcl em hem
        have : c = .ac ℓ := by
          have h1 := List.mem_singleton.mp hc
          have h2 := List.mem_singleton.mp hc'
          exact h2.trans h1.symm
        subst this
        cases hcl
        exact hown em hem
    · simp only [hauth, ite_false] at he
      cases he
  · rename_i a hm
    simp only [hm] at he
    split at he
    · exact (nofg _ _ (fun c hc ℓ hcl => by
        obtain rfl := List.mem_singleton.mp hc; cases hcl) he hea).elim
    · cases he
  · rename_i b hb hm
    simp only [hm] at he
    cases he
  · rename_i i hm
    simp only [hm] at he
    split at he
    · rename_i k s dg hauth hlook
      split at he
      · rename_i hcond
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hr := fun st => onBlock_cut (sp := params L) L.key st L.time
          (i.beacon ep.genesisRoot dg k)
        split at he <;> split
        all_goals first
          | (exfalso; contradiction)
          | (rcases publish_pub (S := S) _ hS' origin (some o) _ (fun c hc ℓ hcl => by
                obtain ⟨Φ, h1, h2, h3⟩ := hr _ c hc ℓ hcl
                exact ⟨Φ, by rw [h1]; exact nofun, by rw [h1]; exact h2, by rw [h1]; exact h3⟩)
              he hea with h | ⟨ℓ, hc, hcall, -⟩
             · exact Or.inl h
             · obtain ⟨Φ, h1, -⟩ := hr _ _ hc ℓ rfl
               rw [h1] at hcall; cases hcall)
      · cases he
    · cases he

/-! ## Queued forwards, and the handler folds -/

/-- `m` is queued as a forward whose carried objects are parts of `S`, one of them saying `m`. -/
def FwdOK (S : List (Object p.n)) (m : Message p.n) (U : Local ep p) : Prop :=
  ∃ f ∈ U.forwards, f.2.1 = some m ∧ (∀ z ∈ f.2.2, InCl S z) ∧
    ∃ z ∈ f.2.2, z.msg = .data (.ac m) ∧ authentic z m

theorem fwdOK_iff (S : List (Object p.n)) (m : Message p.n) (U : Local ep p) : FwdOK S m U ↔
    ∃ f ∈ U.forwards, f.2.1 = some m ∧ (∀ z ∈ f.2.2, InCl S z) ∧
      ∃ z ∈ f.2.2, z.msg = .data (.ac m) ∧ authentic z m := Iff.rfl

theorem FwdOK.grows {S : List (Object p.n)} {m : Message p.n} {L U : Local ep p}
    (h : FwdOK S m L) (hg : Grows L U) : FwdOK S m U :=
  let ⟨f, hf, rest⟩ := h; ⟨f, hg.2.1 hf, rest⟩

/-- An invariant and an obligation on entries, kept and met along a log fold. -/
theorem foldl_obl {α : Type} {sp : Goldilocks.AC.ACParams}
    (f : Local ep p → α → Local ep p × List (LogEntry sp)) (P : Local ep p → Prop)
    (Q : Local ep p → LogEntry sp → Prop) (hQ : ∀ u v e, Grows u v → Q u e → Q v e)
    (xs : List α) (hstep : ∀ u x, x ∈ xs → P u →
      P (f u x).1 ∧ Grows u (f u x).1 ∧ ∀ e ∈ (f u x).2, Q (f u x).1 e) :
    ∀ r : Local ep p × List (LogEntry sp), P r.1 → (∀ e ∈ r.2, Q r.1 e) →
      let res := xs.foldl (fun (r : Local ep p × List (LogEntry sp)) x =>
        let u := f r.1 x; (u.1, r.2 ++ u.2)) r
      P res.1 ∧ Grows r.1 res.1 ∧ ∀ e ∈ res.2, Q res.1 e := by
  induction xs with
  | nil => intro r hP hr; exact ⟨hP, Grows.refl _, hr⟩
  | cons x xs ih =>
    intro r hP hr
    obtain ⟨h1, h2, h3⟩ := hstep r.1 x List.mem_cons_self hP
    have ih' := ih (fun u y hy => hstep u y (List.mem_cons_of_mem _ hy)) ((f r.1 x).1,
      r.2 ++ (f r.1 x).2) h1 (fun e he => by
        rcases List.mem_append.mp he with he | he
        · exact hQ _ _ e h2 (hr e he)
        · exact h3 e he)
    exact ⟨ih'.1, h2.trans ih'.2.1, ih'.2.2⟩

/-- **Retries** make only calls whose networked emissions are queued as outbox candidates. -/
theorem retryLog_pub {S : List (Object p.n)} (k : Nat) (L : Local ep p) (h : MI S L) :
    ∀ e ∈ (retryLog k L).2, ∀ m, Networked m → EmitAdmit e m → OutOK S m (retryLog k L).1 := by
  classical
  induction k generalizing L with
  | zero => intro e he; cases he
  | succ k ih =>
    unfold retryLog
    split
    · intro e he; cases he
    rename_i x hfe
    have hmem := List.mem_of_find?_eq_some hfe
    have h1 : MI S {L with pending := L.pending.erase x} :=
      h.keep (fun z hz => Or.inl hz) (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact Or.inl (List.mem_append_left _ (List.erase_subset hy))
        · exact Or.inl (List.mem_append_right _ hy))
        (fun y hy => Or.inl (List.erase_subset hy))
    have hx : InCl S x.1 := h.2.1 x (List.mem_append_left _ hmem)
    obtain ⟨i, hi⟩ := h.2.2 x hmem
    have h2 : MI S (release (ingestLog {L with pending := L.pending.erase x} x.1 x.2
        (.retry x.1)).1) := by
      rw [ingestLog_state]; exact (h1.ingest hx _).release
    intro e he m hn hea
    dsimp only at he ⊢
    rcases List.mem_append.mp he with he | he
    · rcases ingestLog_pub _ x.1 x.2 _ h1.1 hx he hn hea with hO | ⟨hm, -⟩
      · refine hO.grows ((release_grows _).trans ?_)
        rw [retryLog_state]; exact retry_grows _ _
      · rw [hi] at hm; cases hm
    · exact ih _ h2 e he m hn hea

/-- What a handler owes for a logged call that emits or newly holds a networked message: the
message queued as an own outbox candidate, or as a forward. -/
def Owes (S : List (Object p.n)) (U : Local ep p) (e : LogEntry (params U)) : Prop :=
  ∀ m, Networked m → EmitAdmit e m → OutOK S m U ∨ FwdOK S m U

theorem owes_iff (S : List (Object p.n)) (U : Local ep p) (e : LogEntry (params U)) : Owes S U e ↔
      ∀ m, Networked m → EmitAdmit e m → OutOK S m U ∨ FwdOK S m U := Iff.rfl

theorem Owes.grows {S : List (Object p.n)} {U U' : Local ep p}
    {e : LogEntry (params U)} (h : Owes S U e) (hg : Grows U U') : Owes S U' e := fun m hn hea =>
  (h m hn hea).imp (fun h => h.grows hg) (fun h => h.grows hg)

/-- **Processing an object** queues every networked message its calls emit or newly hold. -/
theorem processLog_pub {S : List (Object p.n)} (L : Local ep p) (o : Object p.n) (ds)
    (origin : Origin p.n) (h : MI S L) (ho : InCl S o) :
    MI S (processLog L o ds origin).1 ∧ Grows L (processLog L o ds origin).1 ∧
      ∀ e ∈ (processLog L o ds origin).2, Owes S (processLog L o ds origin).1 e := by
  classical
  have key := foldl_obl (sp := params L) (fun (u : Local ep p) x =>
      let a := ingestLog u x ds origin
      let v := release a.1
      let b := retryLog v.pending.length v
      (b.1, a.2 ++ b.2)) (MI S) (fun u (e : LogEntry (params L)) => Owes S u e)
    (fun u v _ hg h => Owes.grows (U := u) (U' := v) h hg)
    o.parts.reverse (fun u x hx hu => by
      have hx' : InCl S x := ho.part (List.mem_reverse.mp hx)
      have hv : MI S (release (ingestLog u x ds origin).1) := by
        rw [ingestLog_state]; exact (hu.ingest hx' ds).release
      have hg2 : Grows (ingestLog u x ds origin).1
          (retryLog (release (ingestLog u x ds origin).1).pending.length
            (release (ingestLog u x ds origin).1)).1 := by
        rw [retryLog_state]; exact (release_grows _).trans (retry_grows _ _)
      refine ⟨?_, ?_, ?_⟩
      · dsimp only; rw [retryLog_state]; exact hv.retry _
      · refine Grows.trans ?_ hg2
        rw [ingestLog_state]; exact ingest_grows _ _ _
      · intro e he m hn hea
        dsimp only at he ⊢
        rcases List.mem_append.mp he with he | he
        · rcases ingestLog_pub _ x ds origin hu.1 hx' he hn hea with hO | ⟨hm, ha, f, hf, h1, h2⟩
          · exact Or.inl (hO.grows hg2)
          · refine Or.inr (FwdOK.grows ⟨f, hf, h1, ?_, x, ?_, hm, ha⟩ hg2)
            · intro z hz; rw [h2] at hz; rw [List.mem_singleton.mp hz]; exact hx'
            · rw [h2]; exact List.mem_singleton_self x
        · exact Or.inl (retryLog_pub _ _ hv e he m hn hea))
  obtain ⟨h1, h2, h3⟩ := key (noteProposals L o.parts ds, []) (h.noteProposals _ ds)
    (fun e he => by cases he)
  exact ⟨h1, (noteProposals_grows L _ ds).trans h2, h3⟩

/-- A cut with no emissions that newly holds nothing logs no send or admission. -/
theorem entries_quiet (L : Local ep p) (origin : Origin p.n)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : ∀ c ∈ r.2, ∀ ℓ, c = .ac ℓ → ℓ.emits = [] ∧
      ∀ m, (epbsAC (params L)).holdsMsg r.1.ac m → (epbsAC (params L)).holdsMsg L.node.ac m) :
    ∀ e ∈ entries L origin r, ∀ m, ¬ EmitAdmit e m := by
  intro e he m hea
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  obtain ⟨ℓ, hcl, hcase⟩ := hea
  simp only at hcl
  subst hcl
  obtain ⟨h1, h2⟩ := hr _ hc ℓ rfl
  rcases hcase with ⟨em, hem, -⟩ | ⟨-, hpre, hpost⟩
  · rw [h1] at hem; cases hem
  · exact hpre (h2 m hpost)

/-- A draining act: its state empties the outbox and forwards of `U`, and it outputs them. -/
def Drains (A : Local ep p × List (Candidate p.n)) (U : Local ep p) : Prop :=
  A = ({U with outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate)

theorem drains_iff (A : Local ep p × List (Candidate p.n)) (U : Local ep p) : Drains A U ↔
    A = ({U with outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate) :=
  Iff.rfl

/-- **A duty's act** either keeps what is queued and logs no send or admission, or drains a
state that grew from the node's and queues every networked message its calls emit or newly
hold. -/
theorem actLog_pub {S : List (Object p.n)} (L : Local ep p) (d : Duty) (h : MI S L) :
    MI S (actLog L d).1.1 ∧
      ((Grows L (actLog L d).1.1 ∧ ∀ e ∈ (actLog L d).2, ∀ m, ¬ EmitAdmit e m) ∨
        ∃ U, MI S U ∧ Grows L U ∧ Drains (actLog L d).1 U ∧
          ∀ e ∈ (actLog L d).2, Owes S U e) := by
  classical
  cases d with
  | retry =>
    have hU : MI S (retryLog L.pending.length L).1 := by
      rw [retryLog_state]; exact h.retry _
    refine ⟨hU.same rfl rfl rfl, Or.inr ⟨_, hU, ?_, rfl, fun e he m hn hea =>
      Or.inl (retryLog_pub _ L h e he m hn hea)⟩⟩
    rw [retryLog_state]; exact retry_grows _ _
  | receive t =>
    have h0 : MI S {L with time := t, inbox := []} :=
      h.keep (fun z hz => Or.inl hz) (fun e he => Or.inl (by
        rw [List.append_nil] at he; exact List.mem_append_left _ he)) (fun e he => Or.inl he)
    have g0 : Grows L {L with time := t, inbox := []} :=
      ⟨List.Subset.refl _, List.Subset.refl _, rfl, by rw [roles_eq, roles_eq]⟩
    have key := foldl_obl (sp := params L) (fun (u : Local ep p)
        (x : Object p.n × List (Item p.n × Nat)) => processLog u x.1 x.2 (.duty (.receive t)))
      (MI S) (fun u (e : LogEntry (params L)) => Owes S u e)
      (fun u v _ hg h => Owes.grows (U := u) (U' := v) h hg) L.inbox
      (fun u x hx hu => processLog_pub u x.1 x.2 _ hu
        (h.2.1 x (List.mem_append_right _ hx)))
      ({L with time := t, inbox := []}, []) h0 (fun e he => by cases he)
    obtain ⟨h1, h2, h3⟩ := key
    exact ⟨h1.same rfl rfl rfl, Or.inr ⟨_, h1, g0.trans h2, rfl, h3⟩⟩
  | tick t =>
    have hU : MI S (publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
        [(Goldilocks.Node.acCall L.key L.node t .tick).2])) := h.same rfl rfl rfl
    have hg : Grows L (publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
        [(Goldilocks.Node.acCall L.key L.node t .tick).2])) := by
      refine ⟨fun _ hx => List.mem_append_left _ hx, publish_forwards _ _ _, rfl, ?_⟩
      rw [roles_publish, roles_eq, roles_eq]
      exact acCall_roles L L.node t _
    refine ⟨hU.same rfl rfl rfl, Or.inr ⟨_, hU, hg, rfl, fun e he m hn hea => ?_⟩⟩
    rcases publish_pub (S := S) (τ := t) L h.1 _ none _ (fun c hc ℓ hcl => by
        obtain rfl := List.mem_singleton.mp hc
        simp only [Goldilocks.Node.acCall] at hcl
        cases hcl
        exact ⟨_, nofun, rfl, rfl⟩) he hea with
      hO | ⟨ℓ, hc, hcall, -⟩
    · exact Or.inl hO
    · have hc' := List.mem_singleton.mp hc
      simp only [Goldilocks.Node.acCall] at hc'
      cases hc'
      cases hcall
  | propose s =>
    have hq := entries_quiet L (.duty (.propose s))
      ((Goldilocks.Node.acProposal L.node L.time).1,
        [(Goldilocks.Node.acProposal L.node L.time).2.1]) (fun c hc ℓ hcl => by
        obtain rfl := List.mem_singleton.mp hc
        simp only [Goldilocks.Node.acProposal] at hcl
        cases hcl
        refine ⟨rfl, fun m hm => ?_⟩
        have hE : AC.SamePools (params L) (eraseState L.node.ac) L.node.ac :=
          (AC.samePools_iff _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact (AC.holdsMsg_samePools _ hE m).mp ((AC.holdsMsg_samePools _
          (AC.samePools_proposal _ _ _ _) m).mp hm))
    have hst := actLog_state L (.propose s)
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [hst]; simp only [act]; split <;> exact h.same rfl rfl rfl
    · rw [hst]
      refine ⟨?_, ?_, ?_, act_roles L _⟩ <;> simp only [act] <;> split <;>
        first | exact List.Subset.refl _ | rfl
    · simp only [actLog]
      split <;> exact hq
  | offer s =>
    refine ⟨?_, Or.inl ⟨?_, fun e he => by cases he⟩⟩
    · change MI S (act L (.offer s)).1
      simp only [act]; split <;> exact h.same rfl rfl rfl
    · change Grows L (act L (.offer s)).1
      refine ⟨?_, ?_, ?_, act_roles L _⟩ <;> simp only [act] <;> split <;>
        first | exact List.Subset.refl _ | rfl
  | release =>
    have hU : MI S (release L) := h.release
    refine ⟨hU.same rfl rfl rfl, Or.inr ⟨_, hU, release_grows L, rfl, fun e he => by cases he⟩⟩
  | attest =>
    have hst := actLog_state L .attest
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [hst]; simp only [act]
      split; · exact h
      split; · exact h.same rfl rfl rfl
      split <;> exact h.same rfl rfl rfl
    · rw [hst]
      refine ⟨?_, ?_, ?_, act_roles L _⟩ <;> simp only [act] <;>
        (split; · first | exact List.Subset.refl _ | rfl) <;>
        (split; · first | exact List.Subset.refl _ | rfl) <;>
        split <;> first | exact List.Subset.refl _ | rfl
    · have hq := entries_quiet L (.duty .attest)
        ((Goldilocks.Node.acToFG L.node L.time).1,
          [(Goldilocks.Node.acToFG L.node L.time).2.1]) (fun c hc ℓ hcl => by
          obtain rfl := List.mem_singleton.mp hc
          simp only [Goldilocks.Node.acToFG] at hcl
          cases hcl
          exact ⟨rfl, fun m hm => (AC.holdsMsg_samePools _
            ((AC.samePools_iff _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩) m).mp hm⟩)
      intro e he m hea
      simp only [actLog] at he
      split at he; · cases he
      split at he; · exact hq e he m hea
      split at he
      all_goals
        rcases List.mem_append.mp he with he | he
        · exact hq e he m hea
        · obtain rfl := List.mem_singleton.mp he
          obtain ⟨ℓ, hcl, -⟩ := hea
          cases hcl

/-- **Recording an own released object** queues every networked message its calls emit or
newly hold as an own outbox candidate, unless the object itself says it. -/
theorem recordOwnLog_pub {S : List (Object p.n)} (L : Local ep p) (c : Object p.n) (ds)
    (d : Option Duty) (h : MI S L) (hc : InCl S c) :
    MI S (recordOwnLog L c ds d).1 ∧ Grows L (recordOwnLog L c ds d).1 ∧
      ∀ e ∈ (recordOwnLog L c ds d).2, ∀ m, Networked m → EmitAdmit e m →
        OutOK S m (recordOwnLog L c ds d).1 ∨ (c.msg = .data (.ac m) ∧ authentic c m) := by
  classical
  refine ⟨by rw [recordOwnLog_state]; exact h.recordOwn hc ds,
    by rw [recordOwnLog_state]; exact recordOwn_grows L c ds, ?_⟩
  intro e he m hn hea
  have hN : MI S (noteProposals L [c] ds) := h.noteProposals _ ds
  unfold recordOwnLog at he ⊢
  dsimp only at he ⊢
  set a := ingestLog (noteProposals L [c] ds) c ds (.own d c true) with ha
  have hv : MI S (release a.1) := by rw [ha, ingestLog_state]; exact (hN.ingest hc ds).release
  set k := if L.atTick then 0 else (release a.1).pending.length
  set b := retryLog k (release a.1) with hbdef
  have hb : MI S b.1 := by rw [hbdef, retryLog_state]; exact hv.retry _
  have gab : Grows a.1 b.1 := by
    rw [hbdef, retryLog_state]; exact (release_grows _).trans (retry_grows _ _)
  have hlog : ∀ U, Grows b.1 U → ∀ e ∈ a.2 ++ b.2, EmitAdmit e m →
      OutOK S m U ∨ (c.msg = .data (.ac m) ∧ authentic c m) := by
    intro U hU e he hea
    rcases List.mem_append.mp he with he | he
    · rcases ingestLog_pub _ c ds _ hN.1 hc he hn hea with hO | ⟨hm, ha', -⟩
      · exact Or.inl (hO.grows (gab.trans hU))
      · exact Or.inr ⟨hm, ha'⟩
    · exact Or.inl ((retryLog_pub k _ hv e he m hn hea).grows hU)
  split at he
  · rename_i P hP
    split at he
    · rename_i hcond
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      set r := Goldilocks.Node.onMessage b.1.key b.1.node b.1.time
        (.observation ⟨P.slot, P.root, P.payload⟩) with hr
      have hV : MI S (publish b.1 none r) := hb.same rfl rfl rfl
      have gV : Grows b.1 (publish b.1 none r) := by
        refine ⟨fun _ hx => List.mem_append_left _ hx, publish_forwards _ _ _, rfl, ?_⟩
        rw [roles_publish]; exact transition_onMessage_roles _ _
      set k' := if L.atTick then 0 else (publish b.1 none r).pending.length
      have gc : Grows (publish b.1 none r) (retryLog k' (publish b.1 none r)).1 := by
        rw [retryLog_state k' (publish b.1 none r)]; exact retry_grows _ _
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact hlog _ (gV.trans gc) e he hea
        · rcases publish_pub (S := S) (τ := b.1.time) b.1 hb.1 _ none r (fun c' hc' ℓ hcl => by
              obtain ⟨Φ, h1, h2, h3⟩ := onMessage_cut (sp := params b.1) b.1.key b.1.node b.1.time
                (.observation ⟨P.slot, P.root, P.payload⟩) c' hc' ℓ hcl
              exact ⟨Φ, by rw [h1]; exact nofun, by rw [h1]; exact h2, by rw [h1]; exact h3⟩)
            he hea with hO | ⟨ℓ, hc', hcall, -⟩
          · exact Or.inl (hO.grows gc)
          · obtain ⟨Φ, h1, -⟩ := onMessage_cut (sp := params b.1) b.1.key b.1.node b.1.time
              (.observation ⟨P.slot, P.root, P.payload⟩) _ hc' ℓ rfl
            rw [h1] at hcall
            cases hcall
            exact hn.elim
      · exact Or.inl (retryLog_pub k' _ hV e he m hn hea)
    · rename_i hcond
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      exact hlog _ (Grows.refl _) e he hea
  · exact hlog _ (Grows.refl _) e he hea

end Consensus.EpbsGoldilocks.CallLog

end
