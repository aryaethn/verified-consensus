module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance

/-! # Settled nodes through the steps of an event

Inside one node event, the node is *good* when its builder release is quiet or its AC state is
settled (`Sett`), and every queued AC candidate is safe to record: an own HEAD whose seat is held
with the guard at the slot, a PTC ballot past the HEAD deadline, or an envelope of a fired release
of the slot queued while the AC state is settled. Every step keeps this, except a proposal note
that changes the receipts, which keeps it only on a quiet node with no queued envelope. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- The erased frame the node gives its AC. -/
noncomputable abbrev acFrame (L : Local ep p) : Frame p.n :=
  eraseFrame (Goldilocks.Node.frame L.node)

/-- **The node's AC state is settled** at its clock and key. -/
def Sett (L : Local ep p) : Prop := AC.Settled (sp := params L) L.node.ac (acFrame L) L.time L.key

theorem sett_iff {L : Local ep p} :
    Sett L ↔ AC.Settled (sp := params L) L.node.ac (acFrame L) L.time L.key := Iff.rfl

/-- The node released an envelope in the slot of its clock. -/
def Fired (L : Local ep p) : Prop := ∃ b ∈ L.released, b.slot = (params L).slot L.time

theorem fired_iff {L : Local ep p} :
    Fired L ↔ ∃ b ∈ L.released, b.slot = (params L).slot L.time := Iff.rfl

/-- A queued candidate that is safe to record. -/
def CandOK (L : Local ep p) (m : Model.Msg (Item p.n) (Body p.n)) : Prop :=
  (∃ v, m = .data (.ac (.head v)) ∧ L.node.ac.voted = (params L).slot L.time ∧
    AC.HeadHeld L.node.ac v) ∨
  (∃ v, m = .data (.ac (.ptc v)) ∧
    (params L).ts ((params L).slot L.time) + (params L).Δ < L.time) ∨
  (∃ E : Envelope p.n, m = .data (.ac (.envelope E)) ∧ Fired L ∧ Sett L ∧
    E.slot = (params L).slot L.time ∧
    ∃ e ∈ L.node.ac.blocks, e.1.root = E.root ∧ e.1.slot = (params L).slot L.time)

theorem candOK_iff {L : Local ep p} {m : Model.Msg (Item p.n) (Body p.n)} : CandOK L m ↔
    ((∃ v, m = .data (.ac (.head v)) ∧ L.node.ac.voted = (params L).slot L.time ∧
      AC.HeadHeld L.node.ac v) ∨
    (∃ v, m = .data (.ac (.ptc v)) ∧
      (params L).ts ((params L).slot L.time) + (params L).Δ < L.time) ∨
    (∃ E : Envelope p.n, m = .data (.ac (.envelope E)) ∧ Fired L ∧ Sett L ∧
      E.slot = (params L).slot L.time ∧
      ∃ e ∈ L.node.ac.blocks, e.1.root = E.root ∧ e.1.slot = (params L).slot L.time)) := Iff.rfl

/-- Every queued candidate is safe to record. -/
def OB (L : Local ep p) : Prop := ∀ c ∈ L.outbox, CandOK L c.1

theorem oB_iff {L : Local ep p} : OB L ↔ ∀ c ∈ L.outbox, CandOK L c.1 := Iff.rfl

/-- **A good node**: a quiet builder release or a settled AC state, and safe candidates. -/
def Good (L : Local ep p) : Prop := (QuietRelease L ∨ Sett L) ∧ OB L

theorem good_iff {L : Local ep p} : Good L ↔ (QuietRelease L ∨ Sett L) ∧ OB L := Iff.rfl

/-- What only grows inside an event: the key and clock stay, released bids, held blocks and the
HEAD pool (at the front) grow, and a guard at the slot stays. -/
def Mono (L U : Local ep p) : Prop :=
  U.key = L.key ∧ U.time = L.time ∧ L.released ⊆ U.released ∧
    L.node.ac.blocks ⊆ U.node.ac.blocks ∧ (∃ l, U.node.ac.heads = l ++ L.node.ac.heads) ∧
    (L.node.ac.voted = (params L).slot L.time → U.node.ac.voted = (params L).slot L.time)

theorem mono_iff {L U : Local ep p} : Mono L U ↔ U.key = L.key ∧ U.time = L.time ∧
    L.released ⊆ U.released ∧ L.node.ac.blocks ⊆ U.node.ac.blocks ∧
    (∃ l, U.node.ac.heads = l ++ L.node.ac.heads) ∧
    (L.node.ac.voted = (params L).slot L.time → U.node.ac.voted = (params L).slot L.time) :=
  Iff.rfl

theorem Mono.refl (L : Local ep p) : Mono L L :=
  ⟨rfl, rfl, fun _ h => h, fun _ h => h, ⟨[], rfl⟩, id⟩

theorem Mono.trans {L U W : Local ep p} (h₁ : Mono L U) (h₂ : Mono U W) : Mono L W := by
  obtain ⟨k1, t1, r1, b1, ⟨l1, hl1⟩, v1⟩ := h₁
  obtain ⟨k2, t2, r2, b2, ⟨l2, hl2⟩, v2⟩ := h₂
  refine ⟨k2.trans k1, t2.trans t1, List.Subset.trans r1 r2, List.Subset.trans b1 b2, ⟨l2 ++ l1, by
    rw [hl2, hl1, List.append_assoc]⟩, fun h => ?_⟩
  have h' := v1 h
  rw [← t1] at h' ⊢
  exact v2 h'

/-- Safe candidates stay safe along growth, given settledness when it is needed. -/
theorem CandOK.mono {L U : Local ep p} {m : Model.Msg (Item p.n) (Body p.n)} (h : CandOK L m)
    (hm : Mono L U) (hs : Sett L → Sett U) : CandOK U m := by
  obtain ⟨-, ht, hr, hb, hh, hv⟩ := hm
  rcases h with ⟨v, rfl, h1, h2⟩ | ⟨v, rfl, h1⟩ | ⟨E, rfl, ⟨b, hb', hbs⟩, h2, h3, e, he, h4, h5⟩
  · exact Or.inl ⟨v, rfl, by rw [ht]; exact hv h1, h2.mono hh⟩
  · exact Or.inr (Or.inl ⟨v, rfl, by rw [ht]; exact h1⟩)
  · refine Or.inr (Or.inr ⟨E, rfl, ⟨b, hr hb', by rw [ht]; exact hbs⟩, hs h2, by rw [ht]; exact h3,
      e, hb he, h4, by rw [ht]; exact h5⟩)

/-- The queued candidates stay safe when the outbox only grows by safe ones. -/
theorem OB.mono {L U : Local ep p} (h : OB L) (hm : Mono L U) (hs : Sett L → Sett U)
    (ho : ∃ new, U.outbox = L.outbox ++ new ∧ ∀ c ∈ new, CandOK U c.1) : OB U := by
  obtain ⟨new, he, hn⟩ := ho
  intro c hc
  rw [he] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact (h c hc).mono hm hs
  · exact hn c hc

/-- Stored headers make the erased AC state the AC state. -/
theorem Headers.eraseState_eq {L : Local ep p} (h : Headers L) :
    eraseState L.node.ac = L.node.ac := by
  have hb : L.node.ac.blocks.map (Prod.map eraseBlock id) = L.node.ac.blocks := by
    conv_rhs => rw [← List.map_id L.node.ac.blocks]
    apply List.map_congr_left
    rintro ⟨⟨_, _, _, _, _, _, ⟨_, _, _, pe⟩⟩, u⟩ hB
    have hpe : pe = [] := ((headers_iff L).mp h _ hB).2.1
    subst hpe
    rfl
  change {L.node.ac with blocks := L.node.ac.blocks.map (Prod.map eraseBlock id)} = L.node.ac
  rw [hb]
  rfl

/-- Stored headers read only the AC blocks and the store. -/
theorem Headers.of_eq {L U : Local ep p} (h : Headers L) (hb : U.node.ac.blocks = L.node.ac.blocks)
    (hf : U.node.fg = L.node.fg) : Headers U := by
  rw [headers_iff] at h ⊢
  rw [hb, hf]; exact h

/-! ## AC calls -/

/-- The outbox after a transition: the node's AC emissions are queued after the old entries. -/
theorem transition_outbox (L : Local ep p)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    ∃ new, (transition L r).outbox = L.outbox ++ new ∧ ∀ c ∈ new, ∃ q ∈ r.2, ∃ l,
      q = .ac l ∧ ∃ e ∈ l.emits, c.1 = .data (.ac e.msg) := by
  refine ⟨_, rfl, fun c hc => ?_⟩
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
  cases q with
  | fg _ => cases hc
  | ac l =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact ⟨_, hq, l, rfl, e, he, rfl⟩

/-- Facts of one AC message or block call `tryHead (optimistic X)` on a state with the lock
chain of `X`: settled, the blocks and pool grow, the guard at the slot stays, and every emission
is an own HEAD of the slot whose seat is held, with the guard at the slot. -/
theorem acStep_facts {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n} {t : Time} {A X : State sp.n}
    (self : Fin sp.n) (hX : AC.LockChain Φ X) (hb : A.blocks ⊆ X.blocks)
    (hh : ∃ l, X.heads = l ++ A.heads) (hv : X.voted = A.voted) :
    let r := AC.tryHead sp (AC.optimistic sp X Φ t) Φ t self
    AC.Settled r.1 Φ t self ∧ A.blocks ⊆ r.1.blocks ∧ (∃ l, r.1.heads = l ++ A.heads) ∧
      (A.voted = sp.slot t → r.1.voted = sp.slot t) ∧
      ∀ e ∈ r.2, ∃ v : HeadVote sp.n, e.msg = .head v ∧ r.1.voted = sp.slot t ∧
        AC.HeadHeld r.1 v := by
  intro r
  obtain ⟨f1, -, f3, -, -, -, -, -, f9, -⟩ := AC.optimistic_fields (Φ := Φ) (t := t) X
  obtain ⟨⟨l1, hl1⟩, hb1, he⟩ := AC.tryHead_facts (AC.optimistic sp X Φ t) Φ t self
  obtain ⟨l2, hl2⟩ := hh
  refine ⟨AC.settled_tryHead_optimistic hX self, ?_, ⟨l1 ++ l2, ?_⟩, fun h => ?_, he⟩
  · rw [hb1, f3]; exact hb
  · rw [hl1, f1, hl2, List.append_assoc]
  · rcases AC.tryHead_cases (AC.optimistic sp X Φ t) Φ t self with h' | ⟨h', -⟩
    · change (AC.tryHead sp (AC.optimistic sp X Φ t) Φ t self).1.voted = _
      rw [h']
      change (AC.optimistic sp X Φ t).voted = _
      rw [f9, hv]; exact h
    · exact h'

/-- **An AC message call** leaves a settled node, grows, and queues only safe HEADs. -/
theorem message_step {L : Local ep p} (hn : AC.NodeChain L.node) (hh : Headers L)
    (origin : Option (Object p.n)) (m : Message p.n) :
    let U := publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)
    Mono L U ∧ Sett U ∧ (OB L → OB U) := by
  intro U
  have hrc := AC.receive_heads_blocks (sp := params L) L.node.ac L.time m
  have hrl := AC.receive_fields (sp := params L) L.node.ac L.time m
  have hX : AC.LockChain (acFrame L) (AC.receive (params L) L.node.ac L.time m) :=
    AC.lockChain_of_locks_eq hrl.1 (AC.nodeChain_iff.mp hn).2.2.2
  obtain ⟨hs, hb, hp, hv, he⟩ := acStep_facts (t := L.time) L.key hX
    (by rw [hrc.2]) hrc.1 hrl.2.1
  have hac : U.node.ac = (AC.tryHead (params L) (AC.optimistic (params L)
      (AC.receive (params L) L.node.ac L.time m) (acFrame L) L.time) (acFrame L) L.time
      L.key).1 := by
    change (AC.tryHead (params L) (AC.optimistic (params L)
      (AC.receive (params L) (eraseState L.node.ac) L.time m) (acFrame L) L.time) (acFrame L)
      L.time L.key).1 = _
    rw [hh.eraseState_eq]
  have hmono : Mono L U := ⟨rfl, rfl, fun _ h => h, hac ▸ hb, hac ▸ hp, fun h => hac ▸ hv h⟩
  have hsU : Sett U := by
    change AC.Settled (sp := params L) U.node.ac (acFrame L) L.time L.key
    rw [hac]; exact hs
  refine ⟨hmono, hsU, fun hg => hg.mono hmono (fun _ => hsU) ?_⟩
  obtain ⟨new, hnew, hc⟩ := transition_outbox L (Goldilocks.Node.onMessage L.key L.node L.time m)
  refine ⟨new, hnew, fun c hcn => ?_⟩
  obtain ⟨q, hq, l, rfl, e, hel, hce⟩ := hc c hcn
  simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall, List.mem_singleton] at hq
  cases hq
  change e ∈ ((epbsAC (params L)).onMessage L.key L.node.ac (Goldilocks.Node.frame L.node)
    L.time m).2 at hel
  change e ∈ (AC.tryHead (params L) (AC.optimistic (params L)
      (AC.receive (params L) (eraseState L.node.ac) L.time m) (acFrame L) L.time) (acFrame L)
      L.time L.key).2 at hel
  rw [hh.eraseState_eq] at hel
  obtain ⟨v, hmv, hvv, hhv⟩ := he e hel
  refine Or.inl ⟨v, by rw [hce, hmv]; rfl, ?_, ?_⟩
  · rw [hac]; exact hvv
  · rw [hac]; exact hhv

/-- An AC message call keeps the blocks and the store. -/
theorem message_headers {L : Local ep p} (hh : Headers L) (origin : Option (Object p.n))
    (m : Message p.n) :
    Headers (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  refine hh.of_eq ?_ rfl
  change (AC.tryHead (params L) (AC.optimistic (params L)
      (AC.receive (params L) (eraseState L.node.ac) L.time m) (acFrame L) L.time) (acFrame L)
      L.time L.key).1.blocks = _
  rw [hh.eraseState_eq]
  exact (AC.tryHead_facts _ _ _ _).2.1.trans
    (((AC.optimistic_fields (Φ := acFrame L) (t := L.time)
      (AC.receive (params L) L.node.ac L.time m)).2.2.1).trans
      (AC.receive_heads_blocks (sp := params L) L.node.ac L.time m).2)

/-- The AC block insertion keeps everything but the blocks, which grow. -/
theorem insertBlock_fields {n : Nat} (A : State n) (B : Beacon n) (τ : Time) (c : Prop)
    [Decidable c] :
    let X := if c then A else {A with blocks := (eraseBlock B, τ) :: A.blocks}
    X.locks = A.locks ∧ X.voted = A.voted ∧ A.blocks ⊆ X.blocks ∧ X.heads = A.heads := by
  intro X
  by_cases hc : c
  · have hX : X = A := by simp only [X, hc, ↓reduceIte]
    rw [hX]
    exact ⟨rfl, rfl, fun _ h => h, rfl⟩
  · have hX : X = {A with blocks := (eraseBlock B, τ) :: A.blocks} := by
      simp only [X, hc, ↓reduceIte]
    rw [hX]
    exact ⟨rfl, rfl, fun _ h => List.mem_cons_of_mem _ h, rfl⟩

/-- **A node block call** changes nothing, or leaves a settled node that grew and queued only safe
HEADs. -/
theorem block_step {L : Local ep p} (hn : AC.NodeChain L.node) (hh : Headers L)
    (origin : Option (Object p.n)) (B : Beacon p.n)
    (hbind : ∀ P ∈ L.node.fg.tree, B.parent = some P.root →
      B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some P.acPayload.bid.digest) :
    let U := publish L origin (Goldilocks.Node.onBlock L.key L.node L.time B)
    (U.node = L.node ∧ U.outbox = L.outbox) ∨ (Mono L U ∧ Sett U ∧ (OB L → OB U)) := by
  classical
  intro U
  by_cases h1 : (params L).toParams.slotOf L.time < B.slot
  · left
    have e : Goldilocks.Node.onBlock L.key L.node L.time B = (L.node, []) := by
      unfold Goldilocks.Node.onBlock; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    unfold U; rw [e]
    refine ⟨rfl, ?_⟩
    change L.outbox ++ [] = L.outbox
    rw [List.append_nil]
  cases hfg : L.node.fg.onBlock B with
  | none =>
    left
    have e : Goldilocks.Node.onBlock L.key L.node L.time B =
        (L.node, [.fg (.block B false)]) := by
      unfold Goldilocks.Node.onBlock; rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hfg]
    unfold U; rw [e]
    refine ⟨rfl, ?_⟩
    change L.outbox ++ ([] ++ []) = L.outbox
    rw [List.append_nil, List.append_nil]
  | some fg' =>
  right
  have e : Goldilocks.Node.onBlock L.key L.node L.time B =
      ((Goldilocks.Node.acCall L.key {L.node with fg := fg'} L.time (.block B)).1,
        [.fg (.block B true), (Goldilocks.Node.acCall L.key {L.node with fg := fg'} L.time
          (.block B)).2]) := by
    unfold Goldilocks.Node.onBlock; rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hfg]
  unfold U; rw [e]
  let nd : Goldilocks.NodeState (epbsAC (params L)) := {L.node with fg := fg'}
  have hn' := AC.nodeChain_fgBlock hn hfg hbind
  let A := L.node.ac
  let X : State p.n := if ∃ C u, (C, u) ∈ A.blocks ∧ C.root = (eraseBlock B).root then A else
    {A with blocks := (eraseBlock B, L.time) :: A.blocks}
  have hXf : X.locks = A.locks ∧ X.voted = A.voted ∧ A.blocks ⊆ X.blocks ∧ X.heads = A.heads :=
    insertBlock_fields A B L.time _
  let Φ' := eraseFrame (Goldilocks.Node.frame nd)
  have hX : AC.LockChain Φ' X := AC.lockChain_of_locks_eq hXf.1 (AC.nodeChain_iff.mp hn').2.2.2
  obtain ⟨hs, hb, hp, hv, he⟩ := acStep_facts (t := L.time) L.key hX hXf.2.2.1
    ⟨[], by rw [hXf.2.2.2]; rfl⟩ hXf.2.1
  have hac : (publish L origin ((Goldilocks.Node.acCall L.key nd L.time (.block B)).1,
      [.fg (.block B true), (Goldilocks.Node.acCall L.key nd L.time (.block B)).2])).node.ac =
      (AC.tryHead (params L) (AC.optimistic (params L) X Φ' L.time) Φ' L.time L.key).1 := by
    change (AC.tryHead (params L) (AC.optimistic (params L)
      (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, L.time) :: (eraseState A).blocks})
      Φ' L.time) Φ' L.time L.key).1 = _
    rw [hh.eraseState_eq]
    rfl
  refine ⟨⟨rfl, rfl, fun _ h => h, hac ▸ hb, hac ▸ hp, fun h => hac ▸ hv h⟩, ?_, fun hg => ?_⟩
  · change AC.Settled (sp := params L) _ Φ' L.time L.key
    rw [hac]; exact hs
  · refine hg.mono ⟨rfl, rfl, fun _ h => h, hac ▸ hb, hac ▸ hp, fun h => hac ▸ hv h⟩
      (fun _ => by change AC.Settled (sp := params L) _ Φ' L.time L.key; rw [hac]; exact hs) ?_
    obtain ⟨new, hnew, hc⟩ := transition_outbox L ((Goldilocks.Node.acCall L.key nd L.time
      (.block B)).1, [.fg (.block B true), (Goldilocks.Node.acCall L.key nd L.time (.block B)).2])
    refine ⟨new, hnew, fun c hcn => ?_⟩
    obtain ⟨q, hq, l, rfl, e, hel, hce⟩ := hc c hcn
    simp only [Goldilocks.Node.acCall, List.mem_cons, reduceCtorEq,
      false_or, List.not_mem_nil, or_false] at hq
    cases hq
    change e ∈ (AC.tryHead (params L) (AC.optimistic (params L)
      (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, L.time) :: (eraseState A).blocks})
      Φ' L.time) Φ' L.time L.key).2 at hel
    rw [hh.eraseState_eq] at hel
    obtain ⟨v, hmv, hvv, hhv⟩ := he e hel
    exact Or.inl ⟨v, by rw [hce, hmv]; rfl, by rw [hac]; exact hvv, by rw [hac]; exact hhv⟩

/-! ## Steps that do not call the AC -/

/-- **A node change that keeps the AC state, the frame and the release inputs keeps a good
node.** -/
theorem Good.of_same {L U : Local ep p} (h : Good L) (hk : U.key = L.key) (ht : U.time = L.time)
    (hac : U.node.ac = L.node.ac)
    (hfr : Goldilocks.Node.frame U.node = Goldilocks.Node.frame L.node)
    (hr : U.released = L.released) (hof : U.offered = L.offered)
    (hres : U.reservations = L.reservations) (ho : U.outbox = L.outbox) :
    Mono L U ∧ Good U := by
  have hm : Mono L U := ⟨hk, ht, hr ▸ fun _ h => h, by rw [hac], ⟨[], by rw [hac]; rfl⟩,
    fun h => by rw [hac]; exact h⟩
  have hs : Sett L → Sett U := by
    intro h'
    change AC.Settled (sp := params L) U.node.ac (eraseFrame (Goldilocks.Node.frame U.node))
      U.time U.key
    rw [hac, hfr, ht, hk]; exact h'
  refine ⟨hm, ?_, h.2.mono hm hs ⟨[], by rw [ho, List.append_nil], fun _ h => by cases h⟩⟩
  rcases h.1 with hq | hq
  · left
    refine QuietRelease.of_inputs hq hk ht hr hof hres (by rw [hac]) ?_
    rw [hac, hfr, ht]
  · exact Or.inr (hs hq)

/-- A node change that keeps the AC state and the frame keeps a settled node. -/
theorem Sett.of_same {L U : Local ep p} (h : Sett L) (hk : U.key = L.key) (ht : U.time = L.time)
    (hac : U.node.ac = L.node.ac)
    (hfr : Goldilocks.Node.frame U.node = Goldilocks.Node.frame L.node) : Sett U := by
  change AC.Settled (sp := params L) U.node.ac (eraseFrame (Goldilocks.Node.frame U.node))
    U.time U.key
  rw [hac, hfr, ht, hk]; exact h

/-- A processed attestation keeps the frame. -/
theorem frame_onAttestation {L : Local ep p} (hn : AC.NodeChain L.node)
    (a : Goldilocks.FG.Att p.n) :
    Goldilocks.Node.frame (Goldilocks.Node.onAttestation L.node a).1 =
      Goldilocks.Node.frame L.node :=
  (Goldilocks.Store.accept_is_frame_step _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).2 a

/-- **A processed attestation keeps a good node.** -/
theorem attestation_step {L : Local ep p} (hn : AC.NodeChain L.node)
    (a : Goldilocks.FG.Att p.n) :
    Mono L (transition L (Goldilocks.Node.onAttestation L.node a)) ∧
      (Good L → Good (transition L (Goldilocks.Node.onAttestation L.node a))) :=
  ⟨⟨rfl, rfl, fun _ h => h, fun _ h => h, ⟨[], rfl⟩, id⟩, fun h =>
    (h.of_same (U := transition L (Goldilocks.Node.onAttestation L.node a)) rfl rfl rfl
      (frame_onAttestation hn a) rfl rfl rfl
      (by change L.outbox ++ [] = L.outbox; rw [List.append_nil])).2⟩

/-- **A declaration at a root that names no held block keeps a good node.** -/
theorem declare_step {L : Local ep p} (hh : Headers L) (r : Nat)
    (hr : L.node.fg.blocks r = none) (d : Declaration p.n Node) :
    let U : Local ep p := {L with node := {L.node with ac := {L.node.ac with
      declarations := Function.update L.node.ac.declarations r d}}}
    Mono L U ∧ (Good L → Good U) := by
  intro U
  have hm : Mono L U := ⟨rfl, rfl, fun _ h => h, fun _ h => h, ⟨[], rfl⟩, id⟩
  have hs : Sett L → Sett U := by
    intro h'
    refine AC.Settled.of_walkAgree h' (fun B hB => hB.declare r ?_ d) rfl rfl
    intro e he her
    obtain ⟨-, -, D, hD, hDe⟩ := (headers_iff L).mp hh e he
    rw [← her, hD] at hr
    cases hr
  refine ⟨hm, fun h => ⟨?_, h.2.mono hm hs ⟨[], by rw [List.append_nil], fun _ h => by cases h⟩⟩⟩
  rcases h.1 with hq | hq
  · exact Or.inl (QuietRelease.of_inputs hq rfl rfl rfl rfl rfl rfl rfl)
  · exact Or.inr (hs hq)

/-! ## The builder release -/

/-- A node that released in the slot of its clock has a quiet release. -/
theorem quiet_of_fired {L : Local ep p} (h : Fired L) : QuietRelease L := by
  classical
  obtain ⟨b, hb, hbs⟩ := h
  have hany : L.released.any (·.slot == (params L).slot L.time) = true :=
    List.any_eq_true.mpr ⟨b, hb, by rw [hbs]; exact beq_self_eq_true _⟩
  rw [quietRelease_iff]
  unfold release
  dsimp only
  simp only [hany, ↓reduceIte]

/-- **The two outcomes of a release**: only the check log changes, or an own block of the slot,
held, is released, queueing its envelope. -/
theorem release_cases (L : Local ep p) :
    (∃ cs, release L = {L with releaseChecks := cs}) ∨
    ∃ B u cs, ∃ c : Candidate p.n, (B, u) ∈ L.node.ac.blocks ∧ B.slot = (params L).slot L.time ∧
      (∃ d, c.1 = .data (.ac (.envelope ⟨L.key, (params L).slot L.time, B.root, d⟩))) ∧
      release L = {L with
        releaseChecks := cs
        released := B.acPayload.bid :: L.released
        outbox := L.outbox ++ [c]} := by
  classical
  unfold release
  dsimp only
  split
  · exact Or.inl ⟨_, rfl⟩
  · rename_i B hB
    right
    split_ifs at hB
    all_goals
      obtain ⟨hm, hp⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hB)
      obtain ⟨⟨B', u⟩, hBu, rfl⟩ := List.mem_map.mp hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨B', u, _, _, hBu, hp.1.2, ⟨_, rfl⟩, rfl⟩

/-- **A release step** grows, leaves a quiet release, and keeps a good node: a release that fires
does so on a settled node and queues a safe envelope. -/
theorem release_step {L : Local ep p} (hh : Headers L) :
    Mono L (release L) ∧ QuietRelease (release L) ∧ (Good L → Good (release L)) := by
  rcases release_cases L with ⟨cs, he⟩ | ⟨B, u, cs, c, hBu, hBs, ⟨d, hc⟩, he⟩
  · have hq : QuietRelease L := by rw [quietRelease_iff, he]
    have hq' : QuietRelease (release L) := by
      rw [he]; exact QuietRelease.of_inputs hq rfl rfl rfl rfl rfl rfl rfl
    refine ⟨by rw [he]; exact Mono.refl L, hq', fun hg => ?_⟩
    rw [he]
    exact (hg.of_same (U := {L with releaseChecks := cs}) rfl rfl rfl rfl rfl rfl rfl rfl).2
  · have hbs : B.acPayload.bid.slot = (params L).slot L.time := by
      rw [← hBs]; exact ((headers_iff L).mp hh (B, u) hBu).1.symm
    have hf : Fired (release L) := by
      rw [he]; exact ⟨B.acPayload.bid, List.mem_cons_self, hbs⟩
    have hm : Mono L (release L) := by
      rw [he]; exact ⟨rfl, rfl, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, ⟨[], rfl⟩, id⟩
    refine ⟨hm, quiet_of_fired hf, fun hg => ⟨Or.inl (quiet_of_fired hf), ?_⟩⟩
    have hsL : Sett L := by
      rcases hg.1 with hq | hq
      · exfalso
        have := congrArg List.length ((quietRelease_iff L).mp hq)
        rw [he] at this
        simp at this
      · exact hq
    have hsR : Sett L → Sett (release L) := fun h => h.of_same (by rw [he]) (by rw [he])
      (by rw [he]) (by rw [he])
    refine hg.2.mono hm hsR ⟨[c], by rw [he], fun c' hc' => ?_⟩
    rw [List.mem_singleton.mp hc', hc]
    refine Or.inr (Or.inr ⟨_, rfl, hf, hsR hsL, ?_, (B, u), ?_, rfl, ?_⟩)
    · rw [he]
    · rw [he]; exact hBu
    · rw [he]; exact hBs

/-- A node change that keeps the node, the released bids and the outbox keeps a settled node
good. -/
theorem good_of_sett_same {L U : Local ep p} (hs : Sett L) (h : OB L) (hk : U.key = L.key)
    (ht : U.time = L.time) (hn : U.node = L.node) (hr : U.released = L.released)
    (ho : U.outbox = L.outbox) : Mono L U ∧ Good U := by
  have hm : Mono L U := ⟨hk, ht, hr ▸ fun _ h => h, by rw [hn], ⟨[], by rw [hn]; rfl⟩,
    fun h => by rw [hn]; exact h⟩
  have hsU : Sett U := hs.of_same hk ht (by rw [hn]) (by rw [hn])
  exact ⟨hm, Or.inr hsU, h.mono hm (fun _ => hsU) ⟨[], by rw [ho, List.append_nil],
    fun _ h => by cases h⟩⟩

/-- **An ingest step** grows and keeps a good node. -/
theorem ingest_step {L : Local ep p} (hn : AC.NodeChain L.node) (hh : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    Mono L (ingest L o ds) ∧ (Good L → Good (ingest L o ds)) := by
  classical
  have same : ∀ U : Local ep p, U.key = L.key → U.time = L.time → U.node = L.node →
      U.released = L.released → U.offered = L.offered → U.reservations = L.reservations →
      U.outbox = L.outbox → Mono L U ∧ (Good L → Good U) := by
    intro U hk ht hnd hr hof hres ho
    refine ⟨⟨hk, ht, hr ▸ fun _ h => h, by rw [hnd], ⟨[], by rw [hnd]; rfl⟩,
      fun h => by rw [hnd]; exact h⟩, fun hg => ?_⟩
    exact (hg.of_same hk ht (by rw [hnd]) (by rw [hnd]) hr hof hres ho).2
  unfold ingest
  dsimp only
  split
  · exact same L rfl rfl rfl rfl rfl rfl rfl
  split
  · exact same L rfl rfl rfl rfl rfl rfl rfl
  split
  · exact same L rfl rfl rfl rfl rfl rfl rfl
  split
  · exact same _ rfl rfl rfl rfl rfl rfl rfl
  let L' : Local ep p := { L with seen := o :: L.seen }
  have hL' := same L' rfl rfl rfl rfl rfl rfl rfl
  split
  · rename_i m hm
    split
    · let L₁ : Local ep p :=
        {L' with relay := if (∀ x, m ≠ Message.observation x) then o :: L.relay else L.relay}
      have h₁ := same L₁ rfl rfl rfl rfl rfl rfl rfl
      have hh₁ : Headers L₁ := hh.of_eq rfl rfl
      obtain ⟨hm₂, hs₂, ho₂⟩ := message_step (L := L₁) hn hh₁ (some o) m
      refine ⟨h₁.1.trans hm₂, fun hg => ⟨Or.inr hs₂, ho₂ (h₁.2 hg).2⟩⟩
    · exact hL'
  · split
    · rename_i a _ _
      have h₁ := same {L' with relay := o :: L.relay} rfl rfl rfl rfl rfl rfl rfl
      obtain ⟨hm₂, hg₂⟩ := attestation_step (L := {L' with relay := o :: L.relay}) hn a
      exact ⟨h₁.1.trans hm₂, fun hg => hg₂ (h₁.2 hg)⟩
    · exact hL'
  · exact hL'
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · rename_i hguard
        let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let dec := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U₀ : Local ep p := { L' with
          node := {L.node with ac := {L.node.ac with declarations := dec}} }
        have hroot : L.node.fg.blocks B.root = none := Option.isNone_iff_eq_none.mp hguard.1
        have hd₀ := declare_step (L := L') (hh.of_eq rfl rfl) B.root hroot
          ⟨held, i.header.heads.support ∩ held⟩
        have hn₀ : AC.NodeChain U₀.node := AC.nodeChain_keep hn rfl rfl
        have hh₀ : Headers U₀ := hh.of_eq rfl rfl
        have hbind : ∀ Q ∈ U₀.node.fg.tree, B.parent = some Q.root →
            B.acPayload.parentPayload = none ∨
              B.acPayload.parentPayload = some Q.acPayload.bid.digest := by
          intro Q hQ hpar
          obtain ⟨P, hP, hpp⟩ := hguard.2.2.2.1
          have hQr : Q.root = parentRoot ep.genesisRoot i.parent :=
            (Option.some.inj hpar).symm
          have hQb : U₀.node.fg.blocks Q.root = some Q := hQ
          rw [hQr] at hQb
          obtain rfl : Q = P := Option.some.inj (hQb.symm.trans hP)
          exact hpp
        have hb := block_step (L := U₀) hn₀ hh₀ (some o) B hbind
        let W := publish U₀ (some o) (Goldilocks.Node.onBlock U₀.key U₀.node U₀.time B)
        change Mono L (if W.node.fg.blocks B.root = some B then _ else W) ∧
          (Good L → Good (if W.node.fg.blocks B.root = some B then _ else W))
        rcases hb with ⟨hnd, hob⟩ | ⟨hmW, hsW, hoW⟩
        · have hne : ¬ W.node.fg.blocks B.root = some B := by
            change ¬ (publish U₀ (some o) _).node.fg.blocks B.root = some B
            rw [publish_node]
            change ¬ (Goldilocks.Node.onBlock U₀.key U₀.node U₀.time B).1.fg.blocks B.root = some B
            have : (Goldilocks.Node.onBlock U₀.key U₀.node U₀.time B).1 = U₀.node := hnd
            rw [this]
            change ¬ L.node.fg.blocks B.root = some B
            rw [hroot]; exact nofun
          simp only [hne, ↓reduceIte]
          have hW : Good U₀ → Mono U₀ W ∧ Good W := fun hg =>
            hg.of_same (U := W) rfl rfl (by rw [hnd]) (by rw [hnd]) rfl rfl rfl hob
          have hmW : Mono U₀ W := by
            refine ⟨rfl, rfl, fun _ h => h, ?_, ⟨[], ?_⟩, fun h => ?_⟩
            · rw [hnd]
            · rw [hnd]; rfl
            · rw [hnd]; exact h
          exact ⟨hL'.1.trans (hd₀.1.trans hmW), fun hg => (hW (hd₀.2 (hL'.2 hg))).2⟩
        · have hmm : Mono L W := hL'.1.trans (hd₀.1.trans hmW)
          have hgW : Good L → Good W := fun hg => ⟨Or.inr hsW, hoW (hd₀.2 (hL'.2 hg)).2⟩
          split
          · refine ⟨hmm.trans ⟨rfl, rfl, fun _ h => h, fun _ h => h, ⟨[], rfl⟩, id⟩,
              fun hg => (good_of_sett_same hsW (hgW hg).2 ?_ ?_ ?_ ?_ ?_).2⟩ <;> rfl
          · exact ⟨hmm, hgW⟩
      · exact hL'
    · exact hL'

/-! ## Composite steps

The node chain at the intermediate states comes from a step lift `H` through `InvG`; the
seen-provenance predicate is trivial. -/

section Composite

variable {G : Time → Prop} {Q : Local ep p → Prop} (H : NodeStepOn (fun _ => True) G Q)
include H

/-- **A retry** grows and keeps a good node. -/
theorem retry_step (k : Nat) {L : Local ep p} (hI : InvG (fun _ => True) G Q L)
    (hh : Headers L) : Mono L (retry k L) ∧ (Good L → Good (retry k L)) := by
  classical
  induction k generalizing L with
  | zero => exact ⟨Mono.refl L, id⟩
  | succ k ih =>
    simp only [retry]
    split
    · exact ⟨Mono.refl L, id⟩
    · rename_i e he
      let L₀ : Local ep p := {L with pending := L.pending.erase e}
      have hI' := invG_iff.mp hI
      have hI₀ : InvG (fun _ => True) G Q L₀ := invG_iff.mpr
        ⟨⟨⟨H.frame L L₀ hI'.1.1.2 (fun _ _ => trivial) hI'.1.1.1 rfl rfl, hI'.1.1.2⟩,
          seenOk_iff.mpr ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩, hI'.2⟩
      have hh₀ : Headers L₀ := hh.of_eq rfl rfl
      have hg₀ : Good L → Good L₀ := fun hg =>
        (hg.of_same (U := L₀) rfl rfl rfl rfl rfl rfl rfl rfl).2
      have hI₁ := invIngest H hI₀ e.1 e.2 (fun _ _ => trivial)
      have hh₁ := hh₀.ingest e.1 e.2
      obtain ⟨hm₁, hg₁⟩ := ingest_step (invG_iff.mp hI₀).1.1.2 hh₀ e.1 e.2
      obtain ⟨hm₂, -, hg₂⟩ := release_step hh₁
      obtain ⟨hm₃, hg₃⟩ := ih (invRelease H hI₁) hh₁.release
      exact ⟨(Mono.refl L |>.trans ⟨rfl, rfl, fun _ h => h, fun _ h => h, ⟨[], rfl⟩, id⟩).trans
        (hm₁.trans (hm₂.trans hm₃)), fun hg => hg₃ (hg₂ (hg₁ (hg₀ hg)))⟩

end Composite

/-- Without a proposer item, a proposal note of one object changes nothing. -/
theorem noteProposals_of_not_item (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat))
    (h : ∀ k s i, o.auth = .signed k (.proposer s) → o.msg ≠ .item i) :
    noteProposals L [o] ds = L := by
  unfold noteProposals
  simp only [List.foldl_cons, List.foldl_nil]
  first
  | rfl
  | split
    · rename_i k s i hk hi
      exact absurd hi (h k s i hk)
    · rfl

/-- **A proposal note on a quiet node with no queued envelope** keeps a good node. -/
theorem note_step {L : Local ep p} (hg : Good L) (hq : QuietRelease L)
    (he : ∀ c ∈ L.outbox, ∀ E, c.1 ≠ .data (.ac (.envelope E))) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) :
    Mono L (noteProposals L os ds) ∧ Good (noteProposals L os ds) ∧
      QuietRelease (noteProposals L os ds) := by
  have hm : Mono L (noteProposals L os ds) := ⟨rfl, rfl, fun _ h => h, fun _ h => h, ⟨[], rfl⟩, id⟩
  have hq' : QuietRelease (noteProposals L os ds) :=
    QuietRelease.of_inputs hq rfl rfl rfl rfl rfl rfl rfl
  refine ⟨hm, ⟨Or.inl hq', fun c hc => ?_⟩, hq'⟩
  rcases hg.2 c hc with ⟨v, h1, h2, h3⟩ | ⟨v, h1, h2⟩ | ⟨E, h1, -⟩
  · exact Or.inl ⟨v, h1, h2, h3.mono ⟨[], rfl⟩⟩
  · exact Or.inr (Or.inl ⟨v, h1, h2⟩)
  · exact absurd h1 (he c hc E)

section Composite2

variable {G : Time → Prop} {Q : Local ep p → Prop} (H : NodeStepOn (fun _ => True) G Q)
include H

/-- The lifted invariant after an AC message call. -/
theorem invG_message {L : Local ep p} (hI : InvG (fun _ => True) G Q L) (m : Message p.n)
    (hm : ∃ x, m = .observation x) (origin : Option (Object p.n)) :
    InvG (fun _ => True) G Q (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  invG_iff.mpr ⟨⟨inv0_iff.mp (invMessage H (inv0_iff.mpr (invG_iff.mp hI).1.1)
    (fun _ _ => trivial) (invG_iff.mp hI).2 m (Or.inr hm) origin),
    seenOk_iff.mpr ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩, (invG_iff.mp hI).2⟩

/-- **A process step** from a quiet node with no queued envelope grows and keeps a good node. -/
theorem process_step {L : Local ep p} (hI : InvG (fun _ => True) G Q L) (hh : Headers L)
    (hq : QuietRelease L) (he : ∀ c ∈ L.outbox, ∀ E, c.1 ≠ .data (.ac (.envelope E)))
    (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Mono L (process L o ds) ∧ (Good L → Good (process L o ds)) := by
  unfold process
  let P := fun U : Local ep p => InvG (fun _ => True) G Q U ∧ Headers U ∧ Mono L U ∧
    (Good L → Good U)
  suffices hP : P (o.parts.reverse.foldl (fun u x =>
      let v := release (ingest u x ds)
      retry v.pending.length v) (noteProposals L o.parts ds)) from hP.2.2
  apply List.foldlRecOn (motive := P)
  · exact ⟨invNote H hI o.parts ds, hh.of_eq rfl rfl,
      ⟨rfl, rfl, fun _ h => h, fun _ h => h, ⟨[], rfl⟩, id⟩,
      fun hg => (note_step hg hq he o.parts ds).2.1⟩
  · intro U hU x _
    obtain ⟨hIU, hhU, hmU, hgU⟩ := hU
    have hI₁ := invIngest H hIU x ds (fun _ _ => trivial)
    have hh₁ := hhU.ingest x ds
    obtain ⟨hm₁, hg₁⟩ := ingest_step (invG_iff.mp hIU).1.1.2 hhU x ds
    obtain ⟨hm₂, -, hg₂⟩ := release_step hh₁
    obtain ⟨hm₃, hg₃⟩ := retry_step H (release (ingest U x ds)).pending.length
      (invRelease H hI₁) hh₁.release
    exact ⟨invRetry H _ (invRelease H hI₁), hh₁.release.retry _,
      hmU.trans (hm₁.trans (hm₂.trans hm₃)), fun hg => hg₃ (hg₂ (hg₁ (hgU hg)))⟩

/-- **A recording step** grows and keeps a good node, when its proposal note changes nothing or
the node is quiet with no queued envelope. -/
theorem recordOwn_step {L : Local ep p} (hI : InvG (fun _ => True) G Q L) (hh : Headers L)
    (o : Object p.n) (ds : List (Item p.n × Nat))
    (hn : noteProposals L [o] ds = L ∨
      (QuietRelease L ∧ ∀ c ∈ L.outbox, ∀ E, c.1 ≠ .data (.ac (.envelope E)))) :
    Mono L (recordOwn L o ds) ∧ (Good L → Good (recordOwn L o ds)) := by
  let R := noteProposals L [o] ds
  have hR : Mono L R ∧ (Good L → Good R) := by
    rcases hn with hn | ⟨hq, he⟩
    · exact ⟨by rw [show R = L from hn]; exact Mono.refl L, fun hg => by
        rw [show R = L from hn]; exact hg⟩
    · exact ⟨⟨rfl, rfl, fun _ h => h, fun _ h => h, ⟨[], rfl⟩, id⟩,
        fun hg => (note_step hg hq he [o] ds).2.1⟩
  have hIR := invNote H hI [o] ds
  have hhR : Headers R := hh.of_eq rfl rfl
  have hI₁ := invIngest H hIR o ds (fun _ _ => trivial)
  have hh₁ := hhR.ingest o ds
  obtain ⟨hm₁, hg₁⟩ := ingest_step (invG_iff.mp hIR).1.1.2 hhR o ds
  obtain ⟨hm₂, -, hg₂⟩ := release_step hh₁
  let S := release (ingest R o ds)
  obtain ⟨hm₃, hg₃⟩ := retry_step H (if L.atTick then 0 else S.pending.length)
    (invRelease H hI₁) hh₁.release
  have hIU := invRetry H (if L.atTick then 0 else S.pending.length) (invRelease H hI₁)
  have hhU := hh₁.release.retry (if L.atTick then 0 else S.pending.length)
  have hmU := hR.1.trans (hm₁.trans (hm₂.trans hm₃))
  have hgU := fun hg => hg₃ (hg₂ (hg₁ (hR.2 hg)))
  unfold recordOwn
  dsimp only
  generalize retry (if L.atTick then 0 else S.pending.length) S = U at hIU hhU hmU hgU ⊢
  split
  · split
    · rename_i e _ _
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      obtain ⟨hm₄, hs₄, ho₄⟩ := message_step (L := U) (invG_iff.mp hIU).1.1.2 hhU none m
      have hI₄ := invG_message H hIU m ⟨_, rfl⟩ none
      have hh₄ := message_headers hhU none m
      obtain ⟨hm₅, hg₅⟩ := retry_step H (if L.atTick then 0 else
        (publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)).pending.length) hI₄ hh₄
      exact ⟨hmU.trans (hm₄.trans hm₅), fun hg => hg₅ ⟨Or.inr hs₄, ho₄ (hgU hg).2⟩⟩
    · exact ⟨hmU, hgU⟩
  · exact ⟨hmU, hgU⟩

end Composite2

end Consensus.EpbsGoldilocks.Family

end
