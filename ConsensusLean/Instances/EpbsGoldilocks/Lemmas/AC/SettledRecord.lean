module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledFinal
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.PayloadSide
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot

/-! # Final own records leave the outbox unchanged

After an event's last outbox-draining duty, the node is *final*: empty outbox, quiet release,
queued items blocked or refused by the store. Recording one of its drained candidates (an own
HEAD whose seat is held with the guard at the slot, a PTC ballot past the HEAD deadline, an own
envelope of a fired release of the slot queued on a settled node, a forwarding wrapper) or a
gossip wrapper keeps it final and queues nothing (`final_record`). The own envelope and its local
sample are current-slot payload messages on a settled state: `AC.settled_payload_quiet`, with the
side conditions of `AC.payload_side_conditions`. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- **A final node** in slot `s`. -/
def FinalOK (s : Nat) (L : Local ep p) : Prop :=
  L.outbox = [] ∧ QuietRelease L ∧ (L.atTick = false → PendOK L ∧ PendSlot L) ∧ Headers L ∧
    (params L).slot L.time = s ∧ AC.NodeChain (sp := params L) L.node ∧
    AC.LockSlot (sp := params L) s L.node

theorem finalOK_iff {s : Nat} {L : Local ep p} : FinalOK s L ↔
    L.outbox = [] ∧ QuietRelease L ∧ (L.atTick = false → PendOK L ∧ PendSlot L) ∧ Headers L ∧
      (params L).slot L.time = s ∧ AC.NodeChain (sp := params L) L.node ∧
      AC.LockSlot (sp := params L) s L.node := Iff.rfl

/-- The AC call of a message on a node with stored headers. -/
theorem onMessage_ac_eq {L : Local ep p} (hh : Headers L) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac =
      (AC.tryHead (params L) (AC.optimistic (params L) (AC.receive (params L) L.node.ac L.time m)
        (acFrame L) L.time) (acFrame L) L.time L.key).1 := by
  change (AC.tryHead (params L) (AC.optimistic (params L)
    (AC.receive (params L) (eraseState L.node.ac) L.time m) (acFrame L) L.time) (acFrame L)
    L.time L.key).1 = _
  rw [hh.eraseState_eq]

/-- **A quiet AC message call is calm** for the roots where the receipt adds payload. -/
theorem message_calm {L : Local ep p} (hn : AC.NodeChain L.node) (hh : Headers L)
    (origin : Option (Object p.n)) (m : Message p.n) (R : Nat → Prop)
    (hq : (AC.tryHead (params L) (AC.optimistic (params L)
      (AC.receive (params L) L.node.ac L.time m) (acFrame L) L.time) (acFrame L) L.time
      L.key).2 = [])
    (hH : (AC.receive (params L) L.node.ac L.time m).heads = L.node.ac.heads)
    (hE : ∀ P, (AC.receive (params L) L.node.ac L.time m).holds P → L.node.ac.holds P ∨ R P.root)
    (hS : ∀ P, (AC.receive (params L) L.node.ac L.time m).sampled P →
      L.node.ac.sampled P ∨ R P.root)
    (hEv : (AC.receive (params L) L.node.ac L.time m).envelopes = L.node.ac.envelopes ∨ Fired L) :
    let U := publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)
    Calm R L U ∧ Sett U := by
  intro U
  obtain ⟨hm, hs, -⟩ := message_step hn hh origin m
  have hac := onMessage_ac_eq hh m
  set X := AC.receive (params L) L.node.ac L.time m with hX
  obtain ⟨f1, -, f3, -, -, f6, f7, -, -, -⟩ :=
    AC.optimistic_fields (Φ := acFrame L) (t := L.time) X
  obtain ⟨q1, q2, q3, q4⟩ := AC.tryHead_quiet_fields _ _ _ _ hq
  have hU : U.node.ac = _ := hac
  have hb : X.blocks = L.node.ac.blocks := (AC.receive_heads_blocks _ _ _).2
  have ho : U.outbox = L.outbox := by
    obtain ⟨new, hnew, hc⟩ := transition_outbox L (Goldilocks.Node.onMessage L.key L.node L.time m)
    change (transition L _).outbox = _
    rw [hnew]
    cases new with
    | nil => rw [List.append_nil]
    | cons c _ =>
      exfalso
      obtain ⟨q, hq', l, rfl, e, hel, -⟩ := hc c List.mem_cons_self
      simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall, List.mem_singleton] at hq'
      cases hq'
      change e ∈ (AC.tryHead (params L) (AC.optimistic (params L)
        (AC.receive (params L) (eraseState L.node.ac) L.time m) (acFrame L) L.time) (acFrame L)
        L.time L.key).2 at hel
      rw [hh.eraseState_eq, hq] at hel
      cases hel
  have hev : U.node.ac.envelopes = X.envelopes := by rw [hU, q3, f6]
  have hob : U.node.ac.observations = X.observations := by rw [hU, q4, f7]
  refine ⟨calm_iff.mpr ⟨ho, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, by rw [hU, q1, f1, hH],
    by rw [hU, q2, f3, hb], fun P hP => hE P ?_, fun P hP => hS P ?_, ?_,
    (mono_iff.mp hm).2.2.2.2.2⟩, hs⟩
  · obtain ⟨u, hu⟩ := hP; exact ⟨u, by rw [← hev]; exact hu⟩
  · obtain ⟨u, hu⟩ := hP; exact ⟨u, by rw [← hob]; exact hu⟩
  · rcases hEv with h | h
    · exact Or.inl (hev.trans h)
    · exact Or.inr h

/-- **The shapes of ingesting an AC message**: nothing changes, only the seen log and relay
change, or those change and the message is called on the AC. -/
theorem ingest_ac (L : Local ep p) {o : Object p.n} {m : Message p.n}
    (hm : o.msg = .data (.ac m)) (ds : List (Item p.n × Nat)) :
    Quietly L (ingest L o ds) ∨ ∃ L₁ : Local ep p, Quietly L L₁ ∧ L₁.node = L.node ∧
      ingest L o ds = publish L₁ (some o) (Goldilocks.Node.onMessage L₁.key L₁.node L₁.time m) := by
  classical
  have hF : ¬ Forwarding o := by
    rintro ⟨t, h | ⟨m', h⟩⟩ <;> rw [hm] at h <;> cases h
  have hM : ¬ missingDependency L o := by
    rintro ⟨i, hi, -⟩; rw [hm] at hi; cases hi
  unfold ingest
  by_cases hS : o ∈ L.seen
  · simp only [hF, hS, ↓reduceIte]; exact Or.inl (Quietly.refl L)
  by_cases hU : futureSlot L o
  · simp only [hF, hS, hU, ↓reduceIte]; exact Or.inl (Quietly.refl L)
  simp only [hF, hS, hU, hM, ↓reduceIte, hm]
  split
  · refine Or.inr ⟨_, ?_, ?_, rfl⟩
    · exact quietly_iff.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h,
        L.node.ac.declarations, rfl, fun _ _ => rfl⟩
    · rfl
  · exact Or.inl (quietly_iff.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h,
      L.node.ac.declarations, rfl, fun _ _ => rfl⟩)

theorem Quietly.nodeChain {L U : Local ep p} (h : Quietly L U)
    (hn : AC.NodeChain (sp := params L) L.node) : AC.NodeChain (sp := params U) U.node := by
  obtain ⟨-, -, -, -, -, -, g, -, -, d, hd, -⟩ := quietly_iff.mp h
  exact AC.nodeChain_keep hn g (by rw [hd])

theorem Quietly.lockSlot {L U : Local ep p} (h : Quietly L U) {s : Nat}
    (hl : AC.LockSlot (sp := params L) s L.node) : AC.LockSlot (sp := params U) s U.node := by
  obtain ⟨-, -, -, -, -, -, g, -, -, d, hd, -⟩ := quietly_iff.mp h
  exact AC.lockSlot_keep hl (by rw [g]) (by rw [hd])

/-- Roots `R` name no held block below the clock's slot. -/
def RootOK (L : Local ep p) (R : Nat → Prop) : Prop :=
  ∀ r, R r → ∀ P ∈ L.node.fg.tree, P.root = r → (params L).slot L.time ≤ P.slot

theorem rootOK_iff {L : Local ep p} {R : Nat → Prop} : RootOK L R ↔
    ∀ r, R r → ∀ P ∈ L.node.fg.tree, P.root = r → (params L).slot L.time ≤ P.slot := Iff.rfl

/-- **A retry after a calm step is quiet**, and the node stays final apart from its outbox. -/
theorem retry_after_calm {R : Nat → Prop} {s : Nat} {L V : Local ep p} (hF : FinalOK s L)
    (hR : RootOK L R) (hc : Calm R L V) (k : Nat) (hk : k = 0 ∨ L.atTick = false) :
    Calm R L (retry k V) ∧ QuietRelease (retry k V) ∧
      (L.atTick = false → PendOK (retry k V)) ∧ Quietly V (retry k V) := by
  obtain ⟨-, hq, hpp, hh, -, hn, -⟩ := finalOK_iff.mp hF
  have hr := (AC.nodeChain_iff.mp hn).1
  have hfg := (calm_iff.mp hc).2.2.2.2.2.2.1
  rcases hk with rfl | hk
  · exact ⟨hc, hc.quiet hq, fun h => hc.pendOK hr (hpp h).1 (hpp h).2 hR, Quietly.refl V⟩
  obtain ⟨h1, h2, h3⟩ := retry_quietly k (L := V) (by rw [hfg]; exact hr) (hc.headers hh)
    (hc.quiet hq) (hc.pendOK hr (hpp hk).1 (hpp hk).2 hR)
  exact ⟨hc.trans (h1.calm R), h2, fun _ => h3, h1⟩

/-- **A payload message of a held slot-`s` block on a settled final-shaped node casts no HEAD.** -/
theorem payload_quiet_at {s : Nat} {L : Local ep p} (hn : AC.NodeChain (sp := params L) L.node)
    (hls : AC.LockSlot (sp := params L) s L.node) (hs : (params L).slot L.time = s)
    (hh : Headers L) (hS : Sett L) {X : Beacon p.n} (hX : X ∈ L.node.fg.tree) (hXs : X.slot = s)
    (m : Message p.n)
    (hm : (∃ E : Envelope p.n, m = .envelope E ∧ E.root = X.root) ∨
      ∃ o : SampleObs, m = .observation o ∧ o.root = X.root) :
    (AC.tryHead (params L) (AC.optimistic (params L) (AC.receive (params L) L.node.ac L.time m)
      (acFrame L) L.time) (acFrame L) L.time L.key).2 = [] := by
  obtain ⟨c1, c2, c3, c4⟩ := AC.payload_side_conditions hn hls hs hX hXs
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  have he := hh.eraseState_eq
  simp only [he] at c2 c3 c4
  exact AC.settled_payload_quiet (AC.erase_finite hr) (AC.erase_injOn hr) (AC.erase_anchored hb)
    (AC.erase_F_mem hr) (sett_iff.mp hS) m hm c1 c2 c3 c4

/-! ## Receipts of the candidates -/

theorem receive_ptc_fields {sp : Goldilocks.AC.ACParams} (A : State sp.n) (τ : Time)
    (v : PtcVote sp.n) :
    (AC.receive sp A τ (.ptc v)).heads = A.heads ∧
      (AC.receive sp A τ (.ptc v)).envelopes = A.envelopes ∧
      (AC.receive sp A τ (.ptc v)).observations = A.observations := ⟨rfl, rfl, rfl⟩

theorem receive_envelope_fields {sp : Goldilocks.AC.ACParams} (A : State sp.n) (τ : Time)
    (E : Envelope sp.n) :
    (AC.receive sp A τ (.envelope E)).heads = A.heads ∧
      (AC.receive sp A τ (.envelope E)).observations = A.observations ∧
      ∀ P, (AC.receive sp A τ (.envelope E)).holds P → A.holds P ∨ P = E := by
  classical
  unfold AC.receive
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl, fun P h => Or.inl h⟩
  · refine ⟨rfl, rfl, fun P ⟨u, hu⟩ => ?_⟩
    rcases List.mem_cons.mp hu with h | h
    · exact Or.inr (Prod.mk.inj h).1
    · exact Or.inl ⟨u, h⟩

theorem receive_observation_fields {sp : Goldilocks.AC.ACParams} (A : State sp.n) (τ : Time)
    (x : SampleObs) :
    (AC.receive sp A τ (.observation x)).heads = A.heads ∧
      (AC.receive sp A τ (.observation x)).envelopes = A.envelopes ∧
      ∀ P, (AC.receive sp A τ (.observation x)).sampled P →
        A.sampled P ∨ (⟨P.slot, P.root, P.payload⟩ : SampleObs) = x := by
  classical
  unfold AC.receive
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl, fun P h => Or.inl h⟩
  · refine ⟨rfl, rfl, fun P ⟨u, hu⟩ => ?_⟩
    rcases List.mem_cons.mp hu with h | h
    · exact Or.inr (Prod.mk.inj h).1
    · exact Or.inl ⟨u, h⟩

/-- The node chain and the lock-slot bound after an AC message call at a time of slot `s`. -/
theorem message_chain_slot {s : Nat} {L : Local ep p} (hn : AC.NodeChain (sp := params L) L.node)
    (hls : AC.LockSlot (sp := params L) s L.node) (hs : (params L).slot L.time = s)
    (origin : Option (Object p.n)) (m : Message p.n) :
    let U := publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)
    AC.NodeChain (sp := params U) U.node ∧ AC.LockSlot (sp := params U) s U.node :=
  ⟨AC.nodeChain_acCall hn _ _ _, AC.lockSlot_acCall hn hls _ hs.le _⟩

/-- The held block of a safe envelope candidate. -/
theorem envelope_block {L : Local ep p} (hh : Headers L) {E : Envelope p.n}
    (he : ∃ e ∈ L.node.ac.blocks, e.1.root = E.root ∧ e.1.slot = (params L).slot L.time) :
    ∃ X ∈ L.node.fg.tree, X.root = E.root ∧ X.slot = (params L).slot L.time := by
  obtain ⟨e, he, hr, hs⟩ := he
  obtain ⟨-, -, D, hD, hDe⟩ := (headers_iff L).mp hh e he
  have hDr : D.root = e.1.root := by rw [← hDe]; rfl
  refine ⟨D, ?_, hDr.trans hr, ?_⟩
  · change L.node.fg.blocks D.root = some D; rw [hDr]; exact hD
  · rw [← hs, ← hDe]; rfl

/-- A root named by a held block of slot `s` names no other held block. -/
theorem rootOK_of_block {L : Local ep p} {X : Beacon p.n} (hX : X ∈ L.node.fg.tree)
    (hXs : X.slot = (params L).slot L.time) : RootOK L (· = X.root) := by
  rintro r rfl P hP hPr
  have h1 : L.node.fg.blocks P.root = some P := hP
  have h2 : L.node.fg.blocks X.root = some X := hX
  rw [hPr, h2] at h1
  cases h1
  exact hXs.ge

/-- **Ingesting a final candidate is calm.** -/
theorem ingest_final {s : Nat} {L : Local ep p} (hF : FinalOK s L) (o : Object p.n)
    (ds : List (Item p.n × Nat))
    (hc : CandOK L o.msg ∨ Forwarding o ∨ o.msg = .data .forwarded) :
    ∃ R, RootOK L R ∧ (∀ r, R r → ∀ E, o.msg = .data (.ac (.envelope E)) → r = E.root) ∧
      Calm R L (ingest L o ds) ∧
      AC.NodeChain (sp := params L) (ingest L o ds).node ∧
      AC.LockSlot (sp := params L) s (ingest L o ds).node ∧
      (Sett L → Sett (ingest L o ds)) := by
  classical
  obtain ⟨-, hq, -, hh, hs, hn, hls⟩ := finalOK_iff.mp hF
  have quiet : Quietly L (ingest L o ds) → ∃ R, RootOK L R ∧
      (∀ r, R r → ∀ E, o.msg = .data (.ac (.envelope E)) → r = E.root) ∧
      Calm R L (ingest L o ds) ∧
      AC.NodeChain (sp := params L) (ingest L o ds).node ∧
      AC.LockSlot (sp := params L) s (ingest L o ds).node ∧
      (Sett L → Sett (ingest L o ds)) := fun h =>
    ⟨fun _ => False, fun _ h => h.elim, fun _ h => h.elim, h.calm _, h.nodeChain hn,
      h.lockSlot hls, h.sett⟩
  -- An AC call on a node `L₁` agreeing with `L` up to the seen log and relay.
  have call : ∀ (m : Message p.n) (L₁ : Local ep p), Quietly L L₁ → L₁.node = L.node →
      ∀ R, RootOK L R →
      (AC.tryHead (params L) (AC.optimistic (params L)
        (AC.receive (params L) L₁.node.ac L₁.time m) (acFrame L₁) L₁.time) (acFrame L₁) L₁.time
        L₁.key).2 = [] →
      (AC.receive (params L) L₁.node.ac L₁.time m).heads = L₁.node.ac.heads →
      (∀ P, (AC.receive (params L) L₁.node.ac L₁.time m).holds P →
        L₁.node.ac.holds P ∨ R P.root) →
      (∀ P, (AC.receive (params L) L₁.node.ac L₁.time m).sampled P →
        L₁.node.ac.sampled P ∨ R P.root) →
      ((AC.receive (params L) L₁.node.ac L₁.time m).envelopes = L₁.node.ac.envelopes ∨
        Fired L₁) →
        Calm R L (publish L₁ (some o) (Goldilocks.Node.onMessage L₁.key L₁.node L₁.time m)) ∧
        AC.NodeChain (sp := params L)
          (publish L₁ (some o) (Goldilocks.Node.onMessage L₁.key L₁.node L₁.time m)).node ∧
        AC.LockSlot (sp := params L) s
          (publish L₁ (some o) (Goldilocks.Node.onMessage L₁.key L₁.node L₁.time m)).node ∧
        (Sett L →
          Sett (publish L₁ (some o) (Goldilocks.Node.onMessage L₁.key L₁.node L₁.time m))) := by
    intro m L₁ hq₁ hnd R hR hqe hH hE hS hEv
    have hn₁ := hq₁.nodeChain hn
    obtain ⟨hc₁, hs₁⟩ := message_calm hn₁ (hq₁.headers hh) (some o) m R hqe hH hE hS hEv
    obtain ⟨hn₂, hl₂⟩ := message_chain_slot hn₁ (hq₁.lockSlot hls)
      (by rw [(quietly_iff.mp hq₁).2.2.1]; exact hs) (some o) m
    exact ⟨(hq₁.calm R).trans hc₁, hn₂, hl₂, fun _ => hs₁⟩
  rcases hc with hc | hw | hfw
  · rcases candOK_iff.mp hc with ⟨v, hm, hv, hhv⟩ | ⟨v, hm, hd⟩ | ⟨E, hm, hf, hS, hEs, hb⟩
    · rcases ingest_ac L hm ds with h | ⟨L₁, hq₁, hnd, he⟩
      · exact quiet h
      rw [he]
      have hk := quietly_iff.mp hq₁
      have hidle : AC.HeadIdle (sp := params L) L₁.node.ac L₁.time := by
        refine AC.headIdle_iff.mpr (Or.inr (Or.inl ?_))
        rw [hnd, hk.2.2.1]; exact hv
      have hrv : AC.receive (params L) L₁.node.ac L₁.time (.head v) = L₁.node.ac := by
        rw [hnd]; exact AC.receive_of_headHeld hhv _
      have e1 := congrArg State.heads hrv
      have e2 := congrArg State.envelopes hrv
      have e3 := congrArg State.observations hrv
      refine ⟨fun _ => False, fun _ h => h.elim, fun _ h => h.elim, ?_⟩
      refine call _ L₁ hq₁ hnd (fun _ => False) (fun _ h => h.elim)
        ((hidle.receive_optimistic _).tryHead_nil _) e1 (fun P ⟨u, hu⟩ => Or.inl ⟨u, e2 ▸ hu⟩)
        (fun P ⟨u, hu⟩ => Or.inl ⟨u, e3 ▸ hu⟩) (Or.inl e2)
    · rcases ingest_ac L hm ds with h | ⟨L₁, hq₁, hnd, he⟩
      · exact quiet h
      rw [he]
      have hk := quietly_iff.mp hq₁
      have hidle : AC.HeadIdle (sp := params L) L₁.node.ac L₁.time := by
        refine AC.headIdle_iff.mpr (Or.inr (Or.inr ?_))
        rw [hk.2.2.1]; exact hd
      obtain ⟨f1, f2, f3⟩ := receive_ptc_fields (sp := params L) L₁.node.ac L₁.time v
      refine ⟨fun _ => False, fun _ h => h.elim, fun _ h => h.elim, ?_⟩
      refine call _ L₁ hq₁ hnd (fun _ => False) (fun _ h => h.elim)
        ((hidle.receive_optimistic _).tryHead_nil _) f1 (fun P ⟨u, hu⟩ => Or.inl ⟨u, f2 ▸ hu⟩)
        (fun P ⟨u, hu⟩ => Or.inl ⟨u, f3 ▸ hu⟩) (Or.inl f2)
    · obtain ⟨X, hX, hXr, hXs⟩ := envelope_block hh hb
      rcases ingest_ac L hm ds with h | ⟨L₁, hq₁, hnd, he⟩
      · exact quiet h
      rw [he]
      have hk := quietly_iff.mp hq₁
      obtain ⟨f1, f2, f3⟩ := receive_envelope_fields (sp := params L) L₁.node.ac L₁.time E
      have hqe := payload_quiet_at (s := s) (L := L₁) (hq₁.nodeChain hn) (hq₁.lockSlot hls)
        (by rw [hk.2.2.1]; exact hs) (hq₁.headers hh) (hq₁.sett hS)
        (X := X) (by rw [hk.2.2.2.2.2.2.1]; exact hX) (by rw [hXs, hs]) _
        (Or.inl ⟨E, rfl, hXr.symm⟩)
      refine ⟨(· = X.root), rootOK_of_block hX hXs, fun r hr E' hE' => ?_, ?_⟩
      · rw [hm] at hE'; cases hE'; rw [hr, hXr]
      refine call _ L₁ hq₁ hnd (· = X.root) (rootOK_of_block hX hXs) hqe f1
        (fun P h => (f3 P h).imp_right fun h' => by rw [h', hXr])
        (fun P ⟨u, hu⟩ => Or.inl ⟨u, f2 ▸ hu⟩) (Or.inr ?_)
      · obtain ⟨b, hb', hbs⟩ := fired_iff.mp hf
        exact fired_iff.mpr ⟨b, by rw [hk.2.2.2.1]; exact hb', by rw [hk.2.2.1]; exact hbs⟩
  · exact quiet (by rw [ingest_of_forwarding L ds hw]; exact Quietly.refl L)
  · refine quiet ?_
    have hF' : ¬ Forwarding o := by
      rintro ⟨t, h | ⟨m', h⟩⟩ <;> rw [hfw] at h <;> cases h
    have hM : ¬ missingDependency L o := by
      rintro ⟨i, hi, -⟩; rw [hfw] at hi; cases hi
    unfold ingest
    by_cases hS : o ∈ L.seen
    · simp only [hF', hS, ↓reduceIte]; exact Quietly.refl L
    by_cases hU : futureSlot L o
    · simp only [hF', hS, hU, ↓reduceIte]; exact Quietly.refl L
    simp only [hF', hS, hU, hM, ↓reduceIte, hfw]
    exact quietly_iff.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h,
      L.node.ac.declarations, rfl, fun _ _ => rfl⟩

theorem Calm.weaken {R R' : Nat → Prop} {L U : Local ep p} (h : Calm R L U)
    (hR : ∀ r, R r → R' r) : Calm R' L U := by
  obtain ⟨o, k, t, r, f, s, g, a, pd, he, b, ho, hs, ev, v⟩ := calm_iff.mp h
  exact calm_iff.mpr ⟨o, k, t, r, f, s, g, a, pd, he, b, fun P hP => (ho P hP).imp_right (hR _),
    fun P hP => (hs P hP).imp_right (hR _), ev, v⟩

/-- From a calm, quiet, final-shaped successor, the record conclusion. -/
theorem final_of_calm {R : Nat → Prop} {s : Nat} {L U : Local ep p} (hF : FinalOK s L)
    (hc : Calm R L U) (hq : QuietRelease U) (hp : L.atTick = false → PendOK U)
    (hn : AC.NodeChain (sp := params U) U.node) (hl : AC.LockSlot (sp := params U) s U.node) :
    U.outbox = L.outbox ∧ FinalOK s U ∧ Mono L U ∧ U.atTick = L.atTick ∧
      U.node.fg.blocks = L.node.fg.blocks := by
  obtain ⟨ho, -, hpp, hh, hs, -, -⟩ := finalOK_iff.mp hF
  have hk := calm_iff.mp hc
  have ha : U.atTick = L.atTick := hk.2.2.2.2.2.2.2.1
  exact ⟨hk.1, finalOK_iff.mpr ⟨by rw [hk.1, ho], hq, fun h => ⟨hp (ha ▸ h),
    hc.pendSlot (hpp (ha ▸ h)).2⟩, hc.headers hh,
    by rw [hk.2.2.1]; exact hs, hn, hl⟩, hc.mono, ha, by rw [hk.2.2.2.2.2.2.1]⟩

/-- Equal nodes have equal FG blocks. -/
theorem blocks_of_eq {L U X : Local ep p} (h : U.node.fg.blocks = L.node.fg.blocks)
    (hX : X = U) : X.node.fg.blocks = L.node.fg.blocks := by
  subst hX; exact h

/-- **`final_recordOwn_outbox_stable` at one record.** Recording a drained candidate or a gossip
wrapper on a final node queues nothing and leaves the node final; settledness persists. -/
theorem final_record {s : Nat} {L : Local ep p} (hF : FinalOK s L) (o : Object p.n)
    (ds : List (Item p.n × Nat))
    (hc : CandOK L o.msg ∨ Forwarding o ∨ o.msg = .data .forwarded) :
    (recordOwn L o ds).outbox = L.outbox ∧ FinalOK s (recordOwn L o ds) ∧
      Mono L (recordOwn L o ds) ∧ (Sett L → Sett (recordOwn L o ds)) ∧
      (recordOwn L o ds).atTick = L.atTick ∧
      (recordOwn L o ds).node.fg.blocks = L.node.fg.blocks := by
  classical
  have hF' := finalOK_iff.mp hF
  obtain ⟨-, hq, -, hh, hs, hn, hls⟩ := hF'
  have hmsg : ∀ i, o.msg ≠ .item i := by
    intro i h
    rcases hc with hc | hw | h'
    · rcases candOK_iff.mp hc with ⟨v, h', -⟩ | ⟨v, h', -⟩ | ⟨E, h', -⟩ <;> rw [h] at h' <;>
        cases h'
    · obtain ⟨t, h' | ⟨m, h'⟩⟩ := hw <;> rw [h] at h' <;> cases h'
    · rw [h] at h'; cases h'
  have hnote : noteProposals L [o] ds = L :=
    noteProposals_of_not_item L o ds (fun _ _ i _ => hmsg i)
  obtain ⟨R, hR, hRe, hcV, hnV, hlV, hsV⟩ := ingest_final hF o ds hc
  obtain ⟨hq1, hqr⟩ := Quietly.release_of_quiet (hcV.quiet hq)
  let k := if L.atTick then 0 else (release (ingest L o ds)).pending.length
  obtain ⟨hcW, hqW, hpW, hqqW⟩ := retry_after_calm hF hR (hcV.trans (hq1.calm R)) k
    (by by_cases h : L.atTick <;> simp [k, h])
  have hnW := hqqW.nodeChain (hq1.nodeChain hnV)
  have hlW := hqqW.lockSlot (hq1.lockSlot hlV)
  have hsW : Sett L → Sett (retry k (release (ingest L o ds))) :=
    fun h => hqqW.sett (hq1.sett (hsV h))
  unfold recordOwn
  rw [hnote]
  dsimp only
  generalize hW : retry k (release (ingest L o ds)) = W at hcW hqW hpW hnW hlW hsW
  split
  · rename_i e hoe
    split
    · rename_i hcond
      -- the candidate is a safe envelope
      have hE : Fired L ∧ Sett L ∧ ∃ X ∈ L.node.fg.tree, X.root = e.root ∧
          X.slot = (params L).slot L.time := by
        rcases hc with hc | hw | h'
        · rcases candOK_iff.mp hc with ⟨v, h', -⟩ | ⟨v, h', -⟩ | ⟨E, h', hf, hS, -, hb⟩ <;>
            rw [hoe] at h' <;> cases h'
          exact ⟨hf, hS, envelope_block hh hb⟩
        · obtain ⟨t, h' | ⟨m, h'⟩⟩ := hw <;> rw [hoe] at h' <;> cases h'
        · rw [hoe] at h'; cases h'
      obtain ⟨-, hS, X, hX, hXr, hXs⟩ := hE
      have hkW := calm_iff.mp hcW
      have hSW := hsW hS
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      obtain ⟨f1, f2, f3⟩ := receive_observation_fields (sp := params L) W.node.ac W.time
        ⟨e.slot, e.root, e.payload⟩
      have hqe := payload_quiet_at (s := s) (L := W) hnW hlW (by rw [hkW.2.2.1]; exact hs)
        (hcW.headers hh) hSW (X := X) (by rw [hkW.2.2.2.2.2.2.1]; exact hX)
        (by rw [hXs, hs]) m (Or.inr ⟨_, rfl, hXr.symm⟩)
      have hR' : RootOK L (· = X.root) := rootOK_of_block hX hXs
      obtain ⟨hcM, hsM⟩ := message_calm hnW (hcW.headers hh) none m (· = X.root) hqe f1
        (fun P ⟨u, hu⟩ => Or.inl ⟨u, f2 ▸ hu⟩)
        (fun P h => (f3 P h).imp_right fun h' => by
          have := congrArg (·.root) h'; rw [← hXr] at this; exact this)
        (Or.inl f2)
      -- the first call's roots
      have hcW' : Calm (· = X.root) L W :=
        hcW.weaken fun r hr => by rw [hRe r hr e hoe, hXr]
      have hcV' := hcW'.trans hcM
      obtain ⟨hn₂, hl₂⟩ := message_chain_slot hnW hlW (by rw [hkW.2.2.1]; exact hs) none m
      obtain ⟨hcF, hqF, hpF, hqqF⟩ := retry_after_calm hF hR' hcV' (if L.atTick then 0 else
        (publish W none (Goldilocks.Node.onMessage W.key W.node W.time m)).pending.length)
        (by by_cases h : L.atTick <;> simp [h])
      obtain ⟨h1, h2, h3, h4, h5⟩ := final_of_calm hF hcF hqF hpF (hqqF.nodeChain hn₂)
        (hqqF.lockSlot hl₂)
      refine ⟨h1, h2, h3, fun _ => hqqF.sett hsM, h4, blocks_of_eq h5 ?_⟩
      dsimp only
      exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
    · rename_i hcond
      obtain ⟨h1, h2, h3, h4, h5⟩ := final_of_calm hF hcW hqW hpW hnW hlW
      refine ⟨h1, h2, h3, hsW, h4, blocks_of_eq h5 ?_⟩
      dsimp only
      exact ite_eq_right_of_eq_false _ _ (eq_false hcond)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := final_of_calm hF hcW hqW hpW hnW hlW
    refine ⟨h1, h2, h3, hsW, h4, blocks_of_eq h5 ?_⟩
    split
    · exfalso
      rename_i hne _ e' he'
      exact hne e' he'
    · rfl

end Consensus.EpbsGoldilocks.Family

end
