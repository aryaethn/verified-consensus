module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledEvent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledForward
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Tick
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Final events

The engine steps of an event after its last outbox-draining duty keep a final node final: the
records of the drained candidates and of the gossip. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **A selected draining duty** whose act leaves a final node with safe candidates leaves, after
its records, a final node. -/
theorem dutyStep_final (r : (epbsSystem ep V).Run) (v : V) {s : Nat}
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (d : Duty)
    (hk : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d))
    (hF : FinalOK s (Family.act nd.st d).1)
    (hc : ∀ c ∈ (Family.act nd.st d).2, DrainCand (Family.act nd.st d).1 c.1) :
    FinalOK s (r.2.dutyStep v nd d).1.st := by
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  simp only [hk, ↓reduceIte]
  refine final_releaseAll r v s _ _ hF fun o ho => ?_
  obtain ⟨m, cs, hmc, -, -, rfl⟩ := r.2.mem_signedCandidate.mp ho
  exact (hc (m, cs) hmc).finalCand

/-- **Gossip records keep a final node final.** -/
theorem gossip_final (r : (epbsSystem ep V).Run) (v : V) {s : Nat}
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (t : Time) (hF : FinalOK s nd.st) :
    FinalOK s (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.st := by
  refine final_releaseAll r v s _ _ hF fun o ho => ?_
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp ho
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · rw [List.mem_singleton.mp hmc]
    exact finalCand_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- **A selected draining duty** whose act empties the forwards and leaves a final node with
safe candidates leaves, after its records, a final node whose forwards all name messages. -/
theorem dutyStep_final_msg (r : (epbsSystem ep V).Run) (v : V) {s : Nat}
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (d : Duty)
    (hk : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d))
    (hF : FinalOK s (Family.act nd.st d).1)
    (hc : ∀ c ∈ (Family.act nd.st d).2, DrainCand (Family.act nd.st d).1 c.1)
    (hf : (Family.act nd.st d).1.forwards = []) :
    FinalOK s (r.2.dutyStep v nd d).1.st ∧ MsgFwd (r.2.dutyStep v nd d).1.st := by
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  simp only [hk, ↓reduceIte]
  refine final_releaseAll_msg r v s _ _ hF (fun o ho => ?_) (msgFwd_of_nil hf)
  obtain ⟨m, cs, hmc, -, -, rfl⟩ := r.2.mem_signedCandidate.mp ho
  exact (hc (m, cs) hmc).finalCand

/-- **Gossip records** keep a final node final with every forward naming a message. -/
theorem gossip_final_msg (r : (epbsSystem ep V).Run) (v : V) {s : Nat}
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (t : Time) (hF : FinalOK s nd.st)
    (hm : MsgFwd nd.st) :
    FinalOK s (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.st ∧
    MsgFwd (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.st := by
  refine final_releaseAll_msg r v s nd _ hF (fun o ho => ?_) hm
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp ho
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · rw [List.mem_singleton.mp hmc]
    exact finalCand_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))

variable {p : Model.Public}

theorem gossip_final_msg' (r : (epbsSystem ep V).Run) (v : V) {s : Nat}
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (t : Time)
    (h : FinalOK s nd.st ∧ MsgFwd nd.st) :
    FinalOK s (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.st ∧
    MsgFwd (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.st :=
  gossip_final_msg r v nd t h.1 h.2

/-- A time of slot `s` is before the start of slot `s + 1`. -/
theorem lt_slotStart (L : Local ep p) {t : Time} {s : Nat} (h : (params L).slot t = s) :
    t < 4 * p.ΔAC * (s + 1 : Nat) := by
  by_contra hc
  rw [not_lt] at hc
  have hΔ := p.ΔAC_pos
  have h1 : ((s + 1 : Nat) : Int) ≤ 4 * p.ΔAC * (s + 1 : Nat) := by
    have h3 : (1 : Int) ≤ p.ΔAC := Int.lt_iff_add_one_le.mp hΔ
    have : (1 : Int) ≤ 4 * p.ΔAC :=
      le_trans h3 (le_mul_of_one_le_left (le_of_lt hΔ) (by decide))
    have h0 : (0 : Int) ≤ ((s + 1 : Nat) : Int) := by omega
    exact le_mul_of_one_le_left h0 this
  have h2 : ((s + 1 : Nat) : Int) ≤ t := le_trans h1 hc
  have hle : s + 1 ≤ (params L).slot t := by
    apply Nat.le_findGreatest
    · omega
    · change 4 * p.ΔAC * ((s + 1 : Nat) : Int) ≤ t
      exact hc
  omega

/-- A final node satisfies the lifted lock-slot invariant at its clock. -/
theorem invG_of_final {s : Nat} {L : Local ep p} (h : FinalOK s L) :
    InvG (fun _ => True) (fun t => t < 4 * p.ΔAC * (s + 1 : Nat))
      (fun L : Local ep p => AC.LockSlot (sp := params L) s L.node) L := by
  obtain ⟨-, -, -, -, hs, hn, hl⟩ := finalOK_iff.mp h
  exact invG_iff.mpr ⟨⟨⟨hl, hn⟩, seenOk_iff.mpr ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩,
    lt_slotStart L hs⟩

theorem good_of_final {s : Nat} {L : Local ep p} (h : FinalOK s L) : Good L := by
  obtain ⟨ho, hq, -⟩ := finalOK_iff.mp h
  exact good_iff.mpr ⟨Or.inl hq, oB_iff.mpr fun c hc => by rw [ho] at hc; cases hc⟩

/-- **A delivery ends final** from a node with an empty inbox and outbox whose release stays
quiet at the delivery's time. -/
theorem deliver_final (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (o : (protoOf (epbsFamily ep) r.1).Object)
    (t : Time)
    {s : Nat} (hs : (params nd.st).slot t = s) (hin : nd.st.inbox = [])
    (hob : nd.st.outbox = []) (hq : QuietRelease { nd.st with time := t })
    (hps : PendSlot { nd.st with time := t }) (hh : Headers nd.st)
    (hn : AC.NodeChain (sp := params nd.st) nd.st.node)
    (hl : AC.LockSlot (sp := params nd.st) s nd.st.node)
    (hG₀ : nd.st.time < 4 * r.1.ΔAC * (s + 1 : Nat)) :
    FinalOK s (r.2.deliver nd v o t).1.st ∧ MsgFwd (r.2.deliver nd v o t).1.st := by
  have H := (lockSlot_lift (ep := ep) (p := Model.pubOf r.1) (fun _ => True) s).toStep
  rw (config := {transparency := .default}) [r.2.deliver_eq]
  apply gossip_final_msg'
  change FinalOK s (r.2.runDuties v _ [.receive t, .release]).1.st ∧
    MsgFwd (r.2.runDuties v _ [.receive t, .release]).1.st
  rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons,
    r.2.runDuties_nil]
  dsimp only
  set nd₁ : Model.Node (protoOf (epbsFamily ep) r.1) :=
    ⟨(protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
  have hkL : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.receive t)) := by
    change r.2.ownKey v ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hkB : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role .release) := by
    change r.2.ownKey v ∈ r.2.sel .builder
    rw [show r.2.sel .builder = Finset.univ from hv.selValid .builder]
    exact Finset.mem_univ _
  have hI₁ : InvG (fun _ => True) (fun t => t < 4 * r.1.ΔAC * (s + 1 : Nat))
      (fun L : Local ep (Model.pubOf r.1) => AC.LockSlot (sp := params L) s L.node) nd₁.st :=
    invG_iff.mpr ⟨⟨⟨hl, hn⟩, seenOk_iff.mpr ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩, hG₀⟩
  obtain ⟨hF₁, hc₁⟩ := receive_final (L := nd₁.st) (o := o) (ds := digests r.2.hash o) H hI₁
    (lt_slotStart nd.st hs) (by change nd.st.inbox ++ _ = _; rw [hin]; rfl) hob
    (QuietRelease.of_inputs hq rfl rfl rfl rfl rfl rfl rfl) (hh.of_eq rfl rfl)
    (hps.of_sub (fun _ h => h) rfl) hs
  have hF₂ := dutyStep_final r v nd₁ (.receive t) hkL hF₁ hc₁
  obtain ⟨hF₃, hc₃⟩ := release_final H (invG_of_final hF₂) (good_of_final hF₂)
    (finalOK_iff.mp hF₂).2.2.1 (finalOK_iff.mp hF₂).2.2.2.1 (finalOK_iff.mp hF₂).2.2.2.2.1
  exact dutyStep_final_msg r v _ .release hkB hF₃ hc₃ rfl

/-! ## Ticks -/

/-- The state of a tick before its release duty. -/
def Pre (s : Nat) (t : Time) (L : Local ep p) : Prop :=
  Good L ∧ Headers L ∧ InvG (fun _ => True) (fun t => t < 4 * p.ΔAC * (s + 1 : Nat))
    (fun L : Local ep p => AC.LockSlot (sp := params L) s L.node) L ∧ L.time = t ∧
    L.inbox = [] ∧ L.atTick = true ∧ PendSlot L ∧ (params L).slot t = s

theorem pre_iff {s : Nat} {t : Time} {L : Local ep p} : Pre s t L ↔
    Good L ∧ Headers L ∧ InvG (fun _ => True) (fun t => t < 4 * p.ΔAC * (s + 1 : Nat))
      (fun L : Local ep p => AC.LockSlot (sp := params L) s L.node) L ∧ L.time = t ∧
      L.inbox = [] ∧ L.atTick = true ∧ PendSlot L ∧ (params L).slot t = s := Iff.rfl

theorem pre_record {s : Nat} {t : Time} {L : Local ep p} (h : Pre s t L) (o : Object p.n)
    (ds : List (Item p.n × Nat))
    (hn : noteProposals L [o] ds = L ∨
      (QuietRelease L ∧ ∀ c ∈ L.outbox, ∀ E, c.1 ≠ .data (.ac (.envelope E)))) :
    Pre s t (recordOwn L o ds) := by
  have H := (lockSlot_lift (ep := ep) (p := p) (fun _ => True) s).toStep
  obtain ⟨hg, hh, hI, ht, hin, ha, hps, hs⟩ := h
  obtain ⟨-, hg'⟩ := recordOwn_step H hI hh o ds hn
  have hkt := Prod.mk.inj (recordOwn_key_time L o ds)
  obtain ⟨hi', ha'⟩ := recordOwn_inbox_atTick L o ds
  exact ⟨hg' hg, hh.recordOwn o ds, invRecordOwn H hI o ds (fun _ _ => trivial), hkt.2.trans ht,
    hi'.trans hin, ha'.trans ha, recordOwn_pendSlot hps o ds, hs⟩

theorem CandOK.not_item {L : Local ep p} {m : Model.Msg (Item p.n) (Body p.n)} (h : CandOK L m)
    (i : Item p.n) : m ≠ .item i := by
  rcases candOK_iff.mp h with ⟨v, rfl, -⟩ | ⟨v, rfl, -⟩ | ⟨E, rfl, -⟩ <;> exact nofun

/-- **A selected or skipped duty** whose act keeps the pre-release state and queues no item keeps
it after its records. -/
theorem dutyStep_pre {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run) (v : V)
    {s : Nat} {t : Time} (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (d : Duty)
    (h : Pre s t nd.st) (hact : Pre s t (Family.act nd.st d).1)
    (hni : ∀ c ∈ (Family.act nd.st d).2, ∀ i, c.1 ≠ .item i) :
    Pre s t (r.2.dutyStep v nd d).1.st := by
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  split
  · refine releaseAll_invariant_digests r v (Pre s t) _ _ (fun L o ho hL => ?_) hact
    refine pre_record hL o _ (Or.inl (noteProposals_of_not_item L o _ fun _ _ i _ => ?_))
    obtain ⟨m, cs, hmc, -, -, rfl⟩ := r.2.mem_signedCandidate.mp (releaseAll_subset _ _ _ _ o ho)
    exact hni _ hmc i
  · exact h

theorem drained_not_item (U : Local ep p) (hob : ∀ c ∈ U.outbox, ∀ i, c.1 ≠ .item i) :
    ∀ c ∈ U.outbox ++ U.forwards.map forwardCandidate, ∀ i, c.1 ≠ .item i := by
  intro c hc i
  rcases List.mem_append.mp hc with hc | hc
  · exact hob c hc i
  · obtain ⟨⟨t, m?, cs⟩, -, rfl⟩ := List.mem_map.mp hc
    cases m? <;> exact nofun

theorem OB.not_item {L : Local ep p} (h : OB L) : ∀ c ∈ L.outbox, ∀ i, c.1 ≠ .item i :=
  fun c hc i => (oB_iff.mp h c hc).not_item i

/-- **The tick duty** keeps the pre-release state and queues no item. -/
theorem tick_pre {s : Nat} {t : Time} {L : Local ep p} (h : Pre s t L) :
    Pre s t (act L (.tick t)).1 ∧ ∀ c ∈ (act L (.tick t)).2, ∀ i, c.1 ≠ .item i := by
  have H := (lockSlot_lift (ep := ep) (p := p) (fun _ => True) s).toStep
  obtain ⟨hg, hh, hI, ht, hin, ha, hps, hs⟩ := h
  have hkt := Prod.mk.inj (act_key_time L (.tick t))
  refine ⟨⟨tick_good hh hg ht, hh.act _, invAct H hI _ (fun u hu => ?_), hkt.2.trans ht, hin, ha,
    hps.of_sub (fun _ h => h) hkt.2, hs⟩, ?_⟩
  · rcases hu with hu | hu <;> cases hu
    exact ht ▸ (invG_iff.mp hI).2
  · refine drained_not_item _ fun c hc i => ?_
    obtain ⟨new, hnew, hcn⟩ := transition_outbox L ((Goldilocks.Node.acCall L.key L.node t
      .tick).1, [(Goldilocks.Node.acCall L.key L.node t .tick).2])
    change c ∈ (transition L _).outbox at hc
    rw [hnew] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (good_iff.mp hg).2.not_item c hc i
    · obtain ⟨q, -, l, rfl, e, -, he⟩ := hcn c hc
      rw [he]; exact nofun

/-- **The offer duty past the deadline** keeps the pre-release state and queues no item. -/
theorem offer_pre {s : Nat} {t : Time} {L : Local ep p} (h : Pre s t L)
    (hd : (params L).ts ((params L).slot L.time) + (params L).Δ < L.time) (s' : Nat) :
    Pre s t (act L (.offer s')).1 ∧ ∀ c ∈ (act L (.offer s')).2, ∀ i, c.1 ≠ .item i := by
  have H := (lockSlot_lift (ep := ep) (p := p) (fun _ => True) s).toStep
  obtain ⟨hg, hh, hI, ht, hin, ha, hps, hs⟩ := h
  have hI' := invAct H hI (.offer s') (fun u hu => by rcases hu with hu | hu <;> cases hu)
  have hH := hh.act (.offer s')
  have hG := (offer_good hg hd s').1
  revert hI' hH hG
  unfold act
  dsimp only
  split
  · intro hI' hH hG
    exact ⟨⟨hG, hH, hI', ht, hin, ha, hps.of_sub (fun _ h => h) rfl, hs⟩,
      fun c hc i => by rw [List.mem_singleton.mp hc]; exact nofun⟩
  · intro hI' hH hG
    exact ⟨⟨hG, hH, hI', ht, hin, ha, hps, hs⟩, fun c hc => by cases hc⟩

/-- **The receive duty of a tick** keeps the pre-release state and queues no item. -/
theorem receive_pre {s : Nat} {t : Time} {L : Local ep p} (h : Pre s t L) :
    Pre s t (act L (.receive t)).1 ∧ ∀ c ∈ (act L (.receive t)).2, ∀ i, c.1 ≠ .item i := by
  have H := (lockSlot_lift (ep := ep) (p := p) (fun _ => True) s).toStep
  obtain ⟨hg, hh, hI, ht, hin, ha, hps, hs⟩ := h
  have hI' := invAct H hI (.receive t) (fun u hu => by
    rcases hu with hu | hu <;> cases hu
    exact ht ▸ (invG_iff.mp hI).2)
  have hH := hh.act (.receive t)
  have hG := receive_tick_good hg hin ht
  revert hI' hH hG
  unfold act
  dsimp only
  rw [hin]
  intro hI' hH hG
  exact ⟨⟨hG, hH, hI', rfl, rfl, ha, hps.of_sub (fun _ h => h) ht.symm, hs⟩,
    drained_not_item _ (good_iff.mp hg).2.not_item⟩

/-- A property kept by an act and by every record holds after the duty. -/
theorem dutyStep_inv {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run) (v : V)
    (Q : Local ep (Model.pubOf r.1) → Prop) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (d : Duty) (h : Q nd.st) (hact : Q (Family.act nd.st d).1)
    (hrec : ∀ L o ds, Q L → Q (recordOwn L o ds)) : Q (r.2.dutyStep v nd d).1.st := by
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  split
  · exact releaseAll_invariant_digests r v Q _ _ (fun L o _ hL => hrec L o _ hL) hact
  · exact h

/-- The tick flag, the queue slots and the clock through a record. -/
theorem record_flags {t : Time} {L : Local ep p} (h : L.atTick = true ∧ PendSlot L ∧ L.time = t)
    (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (recordOwn L o ds).atTick = true ∧ PendSlot (recordOwn L o ds) ∧ (recordOwn L o ds).time = t :=
  ⟨(recordOwn_inbox_atTick L o ds).2.trans h.1, recordOwn_pendSlot h.2.1 o ds,
    (Prod.mk.inj (recordOwn_key_time L o ds)).2.trans h.2.2⟩

theorem attest_flags (L : Local ep p) :
    (act L .attest).1.atTick = L.atTick ∧ (act L .attest).1.pending = L.pending ∧
      (act L .attest).1.time = L.time := by
  by_cases hp : (params L).toParams.IsPublic L.time
  · rw [act_attest_of_public L hp]
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl⟩
  · rw [act_attest_of_not_public L hp]
    exact ⟨rfl, rfl, rfl⟩

/-- **The draining tail of a tick ends final.** -/
theorem tail_final {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (hv : (epbsSystem ep V).Valid r) (v : V) {s : Nat} {t : Time}
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (h : Pre s t nd.st) :
    FinalOK s (r.2.runDuties v nd [.receive t, .release, .attest, .retry]).1.st ∧
      MsgFwd (r.2.runDuties v nd [.receive t, .release, .attest, .retry]).1.st := by
  have H := (lockSlot_lift (ep := ep) (p := Model.pubOf r.1) (fun _ => True) s).toStep
  rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons,
    r.2.runDuties_cons, r.2.runDuties_cons, r.2.runDuties_nil]
  dsimp only
  have hsel : ∀ ro, (selection ep (Fintype.card V) ro = .fixed Finset.univ) →
      r.2.ownKey v ∈ r.2.sel ro := fun ro hro => by
    have := hv.selValid ro
    change (selection ep (Fintype.card V) ro).Admits (r.2.sel ro) at this
    rw [hro] at this
    change r.2.sel ro = Finset.univ at this
    rw [this]; exact Finset.mem_univ _
  -- receive
  have h₁ := dutyStep_pre r v nd (.receive t) h (receive_pre h).1 (receive_pre h).2
  set nd₁ := (r.2.dutyStep v nd (.receive t)).1
  obtain ⟨hg₁, hh₁, hI₁, ht₁, -, ha₁, hps₁, hs₁⟩ := h₁
  -- release
  obtain ⟨hF₂', hc₂⟩ := release_final H hI₁ hg₁ (fun h' => by rw [ha₁] at h'; cases h') hh₁
    (by rw [ht₁]; exact hs₁)
  have hF₂ := dutyStep_final r v nd₁ .release (hsel .builder rfl) hF₂' hc₂
  have hf₂ := dutyStep_inv r v (fun L => L.atTick = true ∧ PendSlot L ∧ L.time = t) nd₁ .release
    ⟨ha₁, hps₁, ht₁⟩ (by
      have e3 := (Prod.mk.inj (act_key_time nd₁.st .release)).2
      refine ⟨(release_inbox_atTick nd₁.st).2.trans ha₁, hps₁.of_sub ?_ e3, e3.trans ht₁⟩
      change (release nd₁.st).pending ⊆ _
      exact (release_pending nd₁.st).symm ▸ fun _ h => h) (fun L o ds hL => record_flags hL o ds)
  set nd₂ := (r.2.dutyStep v nd₁ .release).1
  -- attest
  obtain ⟨hF₃', ha₃, hc₃⟩ := attest_final hF₂
  have hF₃ : FinalOK s (r.2.dutyStep v nd₂ .attest).1.st := by
    rw (config := {transparency := .default}) [r.2.dutyStep_eq]
    split
    · refine final_releaseAll r v s _ _ hF₃' fun o ho => ?_
      obtain ⟨m, cs, hmc, -, -, rfl⟩ := r.2.mem_signedCandidate.mp ho
      obtain ⟨a, ha⟩ := hc₃ (m, cs) hmc
      exact finalCand_iff.mpr (Or.inr (Or.inr (Or.inr ⟨ha₃.trans hf₂.1, a, ha⟩)))
    · exact hF₂
  have hf₃ := dutyStep_inv r v (fun L => L.atTick = true ∧ PendSlot L ∧ L.time = t) nd₂ .attest
    hf₂ (by
      obtain ⟨e1, e2, e3⟩ := attest_flags nd₂.st
      exact ⟨e1.trans hf₂.1, hf₂.2.1.of_sub (by rw [e2]) e3, e3.trans hf₂.2.2⟩)
    (fun L o ds hL => record_flags hL o ds)
  set nd₃ := (r.2.dutyStep v nd₂ .attest).1
  -- retry
  obtain ⟨-, hq₃, -, hh₃, hs₃, -⟩ := finalOK_iff.mp hF₃
  obtain ⟨hF₄', hc₄⟩ := retry_final H (invG_of_final hF₃) (good_of_final hF₃) hq₃ hf₃.2.1 hh₃ hs₃
  exact dutyStep_final_msg r v nd₃ .retry (hsel .localDuty rfl) hF₄' hc₄ rfl

/-- The start of the slot of a time from `0` on. -/
theorem ts_slot (L : Local ep p) {t : Time} (ht : 0 ≤ t) :
    (params L).ts ((params L).slot t) = t - t % (4 * p.ΔAC) := by
  have he := ProtocolBlocks.slot_eq (params L) ht
  change 4 * p.ΔAC * ((params L).slot t : Int) = _
  rw [he, Int.emod_def, Int.sub_sub_self]
  rfl

/-- At the start of a slot the AC tick changes nothing. -/
theorem tick_slotStart {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) {t : Time}
    (self : Fin sp.n) (ht : sp.ts (sp.slot t) = t) : AC.tick sp A Φ t self = (A, []) := by
  have hΔ := sp.toParams.hΔ
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · rename_i _ h; change t = sp.ts (sp.slot t) + sp.toParams.Δ at h; rw [ht] at h; linarith
  split
  · rename_i _ _ h; change t = sp.ts (sp.slot t) + 2 * sp.toParams.Δ at h; rw [ht] at h
    linarith
  · rfl

/-- **A tick duty at a slot start on a final node** leaves it final. -/
theorem tick_slotStart_final {s : Nat} {L : Local ep p} (hF : FinalOK s L) {t : Time}
    (hts : (params L).ts ((params L).slot t) = t) :
    FinalOK s (act L (.tick t)).1 ∧
      ∀ c ∈ (act L (.tick t)).2, DrainCand (act L (.tick t)).1 c.1 := by
  have hh := (finalOK_iff.mp hF).2.2.2.1
  have hob := (finalOK_iff.mp hF).1
  have hac : (act L (.tick t)).1.node.ac = L.node.ac := by
    change (AC.tick (params L) (eraseState L.node.ac) (acFrame L) t L.key).1 = _
    exact (congrArg Prod.fst (tick_slotStart (eraseState L.node.ac) (acFrame L) L.key hts)).trans
      hh.eraseState_eq
  refine ⟨hF.of_quietly (quietly_of_eq (by rw [hob]; rfl) rfl rfl rfl rfl rfl rfl rfl rfl hac),
    fun c hc => drainCand_iff.mpr ?_⟩
  change c ∈ (publish L none _).outbox ++ (publish L none _).forwards.map forwardCandidate at hc
  rcases List.mem_append.mp hc with hc | hc
  · exfalso
    change c ∈ (transition L _).outbox at hc
    obtain ⟨new, hnew, hcn⟩ := transition_outbox L ((Goldilocks.Node.acCall L.key L.node t
      .tick).1, [(Goldilocks.Node.acCall L.key L.node t .tick).2])
    rw [hnew, hob, List.nil_append] at hc
    obtain ⟨q, hq, l, rfl, e, hel, -⟩ := hcn c hc
    simp only [Goldilocks.Node.acCall, List.mem_singleton] at hq
    cases hq
    change e ∈ (AC.tick (params L) (eraseState L.node.ac) (acFrame L) t L.key).2 at hel
    have := congrArg Prod.snd (tick_slotStart (eraseState L.node.ac) (acFrame L) L.key hts)
    rw [this] at hel
    cases hel
  · obtain ⟨⟨t', m?, cs⟩, -, rfl⟩ := List.mem_map.mp hc
    cases m? with
    | none => exact Or.inr (Or.inl ⟨t', rfl⟩)
    | some m => exact Or.inr (Or.inr ⟨t', m, rfl⟩)

/-- Records of at most one candidate. -/
theorem releaseAll_le_one {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (Q : Local ep (Model.pubOf r.1) → Prop) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (cs : List (protoOf (epbsFamily ep) r.1).Object) (hl : cs.length ≤ 1) (h : Q nd.st)
    (hrec : ∀ o ∈ cs, Q (recordOwn nd.st o (digests (P := protoOf (epbsFamily ep) r.1)
      r.2.hash o))) :
    Q (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.st := by
  match cs, hl with
  | [], _ => exact h
  | [o], _ =>
    simp only [releaseAll]
    split
    · exact hrec o List.mem_cons_self
    · exact h

/-- **The proposal duty at a slot start on a final node** keeps the pre-release state. -/
theorem propose_pre {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run) (v : V)
    {s : Nat} {t : Time} (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (s' : Nat)
    (h : Pre s t nd.st) (hF : FinalOK s nd.st) :
    Pre s t (r.2.dutyStep v nd (.propose s')).1.st := by
  have H := (lockSlot_lift (ep := ep) (p := Model.pubOf r.1) (fun _ => True) s).toStep
  obtain ⟨hg, hh, hI, ht, hin, ha, hps, hs⟩ := h
  obtain ⟨hob, hq, -⟩ := finalOK_iff.mp hF
  obtain ⟨hgP, hoP⟩ := propose_good hh hg s'
  have hP : Pre s t (Family.act nd.st (.propose s')).1 ∧
      (Family.act nd.st (.propose s')).1.node.fg = nd.st.node.fg ∧
      (Family.act nd.st (.propose s')).1.released = nd.st.released ∧
      (Family.act nd.st (.propose s')).1.offered = nd.st.offered ∧
      (Family.act nd.st (.propose s')).1.reservations = nd.st.reservations := by
    have hI' := invAct H hI (.propose s') (fun u hu => by rcases hu with hu | hu <;> cases hu)
    have hH := hh.act (.propose s')
    revert hgP hI' hH
    unfold act
    dsimp only
    split <;> intro hgP hI' hH <;>
      exact ⟨⟨hgP, hH, hI', ht, hin, ha, hps.of_sub (fun _ h => h) rfl, hs⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨hpre, hfg, hrl, hof, hres⟩ := hP
  -- the AC state differs only in its tallies, so the release stays quiet
  have hqP : QuietRelease (Family.act nd.st (.propose s')).1 := by
    have hac : (Family.act nd.st (.propose s')).1.node.ac = nd.st.node.ac ∨
        ∃ tl, (Family.act nd.st (.propose s')).1.node.ac = {nd.st.node.ac with tallies := tl} := by
      have e : (Family.act nd.st (.propose s')).1.node =
          (Goldilocks.Node.acProposal nd.st.node nd.st.time).1 := by
        unfold act; dsimp only; split <;> rfl
      rw [e]
      change (AC.proposal (params nd.st) (eraseState nd.st.node.ac) (acFrame nd.st)
        nd.st.time).1 = _ ∨ ∃ tl, (AC.proposal (params nd.st) (eraseState nd.st.node.ac)
        (acFrame nd.st) nd.st.time).1 = _
      rw [hh.eraseState_eq]
      unfold AC.proposal
      dsimp only
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
    have hfr : Goldilocks.Node.frame (Family.act nd.st (.propose s')).1.node =
        Goldilocks.Node.frame nd.st.node := by
      change (Family.act nd.st (.propose s')).1.node.fg.toFrame = _; rw [hfg]; rfl
    refine QuietRelease.of_inputs hq (Prod.mk.inj (act_key_time nd.st (.propose s'))).1
      (hpre.2.2.2.1.trans ht.symm) hrl hof hres ?_ ?_
    · rcases hac with e | ⟨tl, e⟩ <;> rw [e]
    · rw [hfr, hpre.2.2.2.1, ← ht]
      rcases hac with e | ⟨tl, e⟩
      · rw [e]
      · rw [e]; rfl
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  split
  · refine releaseAll_le_one r v (Pre s t) _ _ ?_ hpre fun o _ => pre_record hpre o _
      (Or.inr ⟨hqP, fun c hc => by rw [hoP, hob] at hc; cases hc⟩)
    unfold Model.Run.signedCandidate
    split <;>
      exact (List.length_filterMap_le _ _).trans (FGProjection.Calls.act_propose_length nd.st s')
  · exact ⟨hg, hh, hI, ht, hin, ha, hps, hs⟩

/-- **The clock state of a tick** is final and in the pre-release state, from a node with an empty
inbox and outbox whose release stays quiet at the tick's time. -/
theorem clock_final {s : Nat} {L : Local ep p} {t : Time} (tx : List Tx)
    (hs : (params L).slot t = s) (hin : L.inbox = []) (hob : L.outbox = [])
    (hq : QuietRelease { L with time := t }) (hps : PendSlot { L with time := t })
    (hh : Headers L) (hn : AC.NodeChain (sp := params L) L.node)
    (hl : AC.LockSlot (sp := params L) s L.node) :
    let C : Local ep p := { L with
      time := t
      relay := []
      atTick := true
      node := { L.node with ac := { L.node.ac with input := Blocks.encodeTxs tx } } }
    FinalOK s C ∧ Pre s t C := by
  intro C
  have hqC : QuietRelease C := QuietRelease.of_inputs hq rfl rfl rfl rfl rfl rfl rfl
  have hnC : AC.NodeChain (sp := params C) C.node := AC.nodeChain_keep hn rfl rfl
  have hlC : AC.LockSlot (sp := params C) s C.node := AC.lockSlot_keep hl rfl rfl
  have hF : FinalOK s C := finalOK_iff.mpr ⟨hob, hqC, (fun h => nomatch h), hh.of_eq rfl rfl, hs,
    hnC, hlC⟩
  exact ⟨hF, good_of_final hF, hh.of_eq rfl rfl, invG_of_final hF, rfl, hin, rfl,
    hps.of_sub (fun _ h => h) rfl, hs⟩

/-- **A tick ends final**, from a node with an empty inbox and outbox whose release stays quiet at
the tick's time. -/
theorem tick_final {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (hv : (epbsSystem ep V).Valid r) (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (t : Time) {s : Nat} (ht0 : 0 ≤ t) (hs : (params nd.st).slot t = s)
    (hin : nd.st.inbox = []) (hob : nd.st.outbox = []) (hq : QuietRelease { nd.st with time := t })
    (hps : PendSlot { nd.st with time := t }) (hh : Headers nd.st)
    (hn : AC.NodeChain (sp := params nd.st) nd.st.node)
    (hl : AC.LockSlot (sp := params nd.st) s nd.st.node) (hm : MsgFwd nd.st) :
    FinalOK s (r.2.tick nd v t).1.st ∧ MsgFwd (r.2.tick nd v t).1.st := by
  obtain ⟨hF₀, hP₀⟩ := clock_final (mempool r.2.inbox v t) hs hin hob hq hps hh hn hl
  cases hw : r.1.awake v t
  · rw [r.2.tick_of_asleep nd v t hw]; exact ⟨hF₀, msgFwd_iff.mpr fun f hf => msgFwd_iff.mp hm f hf⟩
  rw [r.2.tick_of_awake nd v t hw]
  apply gossip_final_msg'
  set nd₀ : Model.Node (protoOf (epbsFamily ep) r.1) :=
    ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  have hsel : r.2.ownKey v ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hΔ := (Model.pubOf r.1).ΔAC_pos
  change (fun X => FinalOK s X ∧ MsgFwd X) (r.2.runDuties v nd₀ ([.tick t] ++
    (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
    (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
    [.receive t, .release, .attest, .retry])).1.st
  have htick := dutyStep_pre r v nd₀ (.tick t) hP₀ (tick_pre hP₀).1 (tick_pre hP₀).2
  split_ifs with hp ho ho
  · exfalso; rw [hp.2] at ho; linarith
  · change (fun X => FinalOK s X ∧ MsgFwd X) (r.2.runDuties v nd₀ (.tick t :: .propose _ ::
      [.receive t, .release, .attest, .retry])).1.st
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons]
    dsimp only
    have hts : (params nd₀.st).ts ((params nd₀.st).slot t) = t := by
      rw [ts_slot nd₀.st ht0, hp.2, sub_zero]
    obtain ⟨hF₁', hc₁⟩ := tick_slotStart_final hF₀ hts
    have hF₁ := dutyStep_final r v nd₀ (.tick t) hsel hF₁' hc₁
    exact tail_final r hv v _ (propose_pre r v _ _ htick hF₁)
  · change (fun X => FinalOK s X ∧ MsgFwd X) (r.2.runDuties v nd₀ (.tick t :: .offer _ ::
      [.receive t, .release, .attest, .retry])).1.st
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons]
    dsimp only
    have hd : (params nd₀.st).ts ((params nd₀.st).slot (r.2.dutyStep v nd₀ (.tick t)).1.st.time) +
        (params nd₀.st).Δ < (r.2.dutyStep v nd₀ (.tick t)).1.st.time := by
      rw [(pre_iff.mp htick).2.2.2.1, ts_slot nd₀.st ht0, ho]
      change t - 2 * r.1.ΔAC + r.1.ΔAC < t
      linarith
    exact tail_final r hv v _ (dutyStep_pre r v _ _ htick (offer_pre htick hd _).1
      (offer_pre htick hd _).2)
  · change (fun X => FinalOK s X ∧ MsgFwd X) (r.2.runDuties v nd₀ (.tick t ::
      [.receive t, .release, .attest, .retry])).1.st
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    dsimp only
    exact tail_final r hv v _ htick

end Consensus.EpbsGoldilocks.Family

end
