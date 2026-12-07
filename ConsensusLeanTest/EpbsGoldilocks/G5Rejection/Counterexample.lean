module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLeanTest.EpbsGoldilocks.G5Rejection.Run
public import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Candidates

@[expose] public section

/-! # G5(a) through FG import: the counterexample

`confirmedFullAncestorsAvailable_needs_sampleSound`: `SampleSound` is necessary for G5(a). G5(a)
with only the M1 C1 fault bound and without sample soundness
(`ConfirmedFullAncestorsAvailableNoSampleSound`, restated here) is false for the current Spec. In
the run of `G5Rejection.Run` the faulty FG supermajority finalizes `C`, the honest reader admits `C`
(it holds `B`'s signed envelope and an adversarially injected unsigned sample, as admission
requires), and its confirmed chain, which always reaches down from the finalized beacon, contains
`(B, FULL)`. The availability predicate that is false everywhere satisfies both oracles and R: the
reader has no tally and releases no envelope. It violates only sample soundness
(`sampleSound3_fails`), so `SampleSound` is necessary for G5(a). -/

namespace Consensus.EpbsGoldilocks.G5Rejection

open Goldilocks Model

/-! ## The honest node's local state -/

noncomputable abbrev Loc := Family.Local ep3 pub3

noncomputable def acBlocks : Nat → List (Blk × Time)
  | 0 => [(bG, 0)]
  | 1 => [(bB, 16), (bG, 0)]
  | 2 => [(bC, 16), (bB, 16), (bG, 0)]
  | 3 => [(bD, 16), (bC, 16), (bB, 16), (bG, 0)]
  | _ => [(bE, 16), (bD, 16), (bC, 16), (bB, 16), (bG, 0)]

/-- The sample of `B`'s payload, injected unsigned. -/
def oId : SampleObs := ⟨1, 2, 7⟩

/-- After `k` blocks, holding the envelope when `e` and the sample when `sm`; never joined,
nothing recorded. -/
structure Inv (k : Nat) (e sm : Bool) (L : Loc) : Prop where
  key : L.key = k0
  time : L.time = 16
  fg : StoreIs k L.node.fg
  blocks : L.node.ac.blocks = acBlocks k
  env : L.node.ac.envelopes = if e then [(envP, 16)] else []
  obs : L.node.ac.observations = if sm then [(oId, 16)] else []
  tallies : L.node.ac.tallies = []
  lc : L.node.ac.latestConfirmed = ⟨0, .pending⟩
  rt : L.node.ac.restartTime = ((16 : Time) : WithBot Time)
  pending : L.pending = []
  inbox : L.inbox = []
  outbox : L.outbox = []
  relay : ∀ x ∈ L.relay, x ∈ wObj.parts

theorem Inv.noteProposals {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L)
    (os : List Obj) (ds : List (Wire.Item N × Nat)) :
    Inv k e sm (Family.noteProposals L os ds) := {h with key := h.key}

theorem map_erase_acBlocks (k : Nat) : (acBlocks k).map (Prod.map eraseBlock id) = acBlocks k := by
  rcases k with _ | _ | _ | _ | _ <;> rfl

theorem eraseState_of {A : State sp3.n} {k : Nat} (h : A.blocks = acBlocks k) :
    eraseState A = A := by
  cases A
  simp only [eraseState] at h ⊢
  rw [h]
  congr 1
  exact map_erase_acBlocks k

theorem Inv.erase {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) :
    eraseState L.node.ac = L.node.ac := eraseState_of h.blocks

theorem Inv.notJoined {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) :
    ¬ AC.joined (Family.params L) L.node.ac L.time := by
  rw [h.time]; exact G5Rejection.notJoined h.rt

/-- Fields the invariant does not read. -/
theorem Inv.of_eq {k : Nat} {e sm : Bool} {L L' : Loc} (h : Inv k e sm L) (hn : L'.node = L.node)
    (hk : L'.key = L.key) (ht : L'.time = L.time) (hp : L'.pending = L.pending)
    (hr : L'.relay = L.relay) (ho : L'.outbox = L.outbox)
    (hi : L'.inbox = L.inbox := by rfl) : Inv k e sm L' where
  key := hk ▸ h.key
  time := ht ▸ h.time
  fg := hn ▸ h.fg
  blocks := hn ▸ h.blocks
  env := hn ▸ h.env
  obs := hn ▸ h.obs
  tallies := hn ▸ h.tallies
  lc := hn ▸ h.lc
  rt := hn ▸ h.rt
  pending := hp ▸ h.pending
  inbox := hi ▸ h.inbox
  outbox := ho ▸ h.outbox
  relay := hr ▸ h.relay

/-- The invariant does not read the forwarding state. -/
theorem Inv.publish {k : Nat} {e sm : Bool} {L : Loc} {origin : Option Obj}
    {r : NodeState (epbsAC (Family.params L)) × List (Cut (epbsAC (Family.params L)))}
    (h : Inv k e sm (Family.transition L r)) : Inv k e sm (Family.publish L origin r) :=
  h.of_eq rfl rfl rfl rfl rfl rfl

/-- A transition to a node state with the indicated fields and no AC emission. -/
theorem Inv.transition {k k' : Nat} {e e' sm sm' : Bool} {L : Loc} (h : Inv k e sm L)
    {st : NodeState (epbsAC (Family.params L))} {cuts : List (Cut (epbsAC (Family.params L)))}
    (hfg : StoreIs k' st.fg) (hb : st.ac.blocks = acBlocks k')
    (he : st.ac.envelopes = if e' then [(envP, 16)] else [])
    (hob : st.ac.observations = if sm' then [(oId, 16)] else []) (hta : st.ac.tallies = [])
    (hlc : st.ac.latestConfirmed = ⟨0, .pending⟩)
    (hrt : st.ac.restartTime = ((16 : Time) : WithBot Time))
    (hem : ∀ l, Cut.ac l ∈ cuts → l.emits = []) :
    Inv k' e' sm' (Family.transition L (st, cuts)) where
  key := h.key
  time := h.time
  fg := hfg
  blocks := hb
  env := he
  obs := hob
  tallies := hta
  lc := hlc
  rt := hrt
  pending := h.pending
  inbox := h.inbox
  outbox := by
    simp only [Family.transition, h.outbox, List.nil_append, List.flatMap_eq_nil_iff]
    intro c hc
    cases c with
    | fg _ => rfl
    | ac l => simp [hem l hc]
  relay := h.relay

/-- Admission's first write: `o` is seen and the relay becomes `r`, which adds at most `o`. -/
theorem Inv.pre {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) {o : Obj}
    (r : List Obj) (hr : ∀ x ∈ r, x ∈ L.relay ∨ (x = o ∧ o ∈ wObj.parts)) :
    Inv k e sm { L with seen := o :: L.seen, relay := r } :=
  { h with relay := fun x hx => (hr x hx).elim (h.relay x) (fun ⟨e, ho⟩ => e ▸ ho) }

theorem Inv.attest {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) (a : FG.Att N) :
    Inv k e sm (Family.transition L (Node.onAttestation L.node a)) :=
  h.transition (storeIs_onAttestation h.fg) h.blocks h.env h.obs h.tallies h.lc h.rt
    (fun l hl => by simp at hl)

open Classical in
theorem receive_env {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time) (p : Envelope sp.n) :
    (AC.receive sp A t (.envelope p)).blocks = A.blocks ∧
    (AC.receive sp A t (.envelope p)).tallies = A.tallies ∧
    (AC.receive sp A t (.envelope p)).latestConfirmed = A.latestConfirmed ∧
    (AC.receive sp A t (.envelope p)).restartTime = A.restartTime ∧
    (AC.receive sp A t (.envelope p)).observations = A.observations ∧
    ((AC.receive sp A t (.envelope p)).envelopes =
      if A.holds p ∨ p.root = sp.genesisRoot then A.envelopes else (p, t) :: A.envelopes) := by
  classical
  simp only [AC.receive]
  split_ifs <;> simp

theorem Inv.envelope {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) :
    Inv k true sm (Family.transition L (Node.onMessage L.key L.node L.time (.envelope envP))) := by
  classical
  have hj := h.notJoined
  unfold Node.onMessage Node.acCall
  dsimp only
  have hs : (epbsAC (Family.params L)).step L.key L.node.ac (Node.frame L.node) L.time
      (.message (.envelope envP)) =
        (AC.receive _ (eraseState L.node.ac) L.time (.envelope envP), []) :=
    onMessage_idle hj _ _ _
  rw [hs, h.erase]
  obtain ⟨h1, h2, h3, h4, h6, h5⟩ := receive_env (sp := Family.params L) L.node.ac L.time envP
  refine h.transition h.fg (h1.trans h.blocks) ?_ (h6.trans h.obs) (h2.trans h.tallies)
    (h3.trans h.lc)
    (h4.trans h.rt) (fun l hl => by
    simp only [List.mem_singleton, Cut.ac.injEq] at hl; subst hl; rfl)
  refine h5.trans ?_
  cases e
  · rw [ite_eq_right (by
      rintro (⟨u, hu⟩ | hg)
      · rw [h.env] at hu; cases hu
      · cases hg), h.env, h.time]
    rfl
  · have hh : L.node.ac.holds envP := ⟨16, by rw [h.env]; exact List.mem_singleton_self _⟩
    rw [ite_eq_left (Or.inl hh), h.env]

theorem Inv.ingest_att {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) {a : FG.Att N}
    (ho : attObj a ∈ wObj.parts) (ds : List (Wire.Item N × Nat)) :
    Inv k e sm (Family.ingest L (attObj a) ds) := by
  classical
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · rename_i hm; obtain ⟨i, hi, -⟩ := hm; cases hi
  dsimp only [attObj, Obj.msg, Obj.auth]
  by_cases hw : a.WellFormed
  · simp only [hw, and_self, ↓reduceIte]
    exact (h.pre _ fun x hx => (List.mem_cons.1 hx).elim (fun e => Or.inr ⟨e, ho⟩) Or.inl).attest a
  · simp only [hw, and_false, ↓reduceIte]; exact h.pre _ fun x hx => Or.inl hx

theorem Inv.ingest_env {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L)
    (he : e = true ∨ oP ∉ L.seen)
    (ds : List (Wire.Item N × Nat)) : Inv k true sm (Family.ingest L oP ds) := by
  classical
  unfold Family.ingest
  split
  · rename_i hw; obtain ⟨_, hw | ⟨_, hw⟩⟩ := hw <;> cases hw
  split
  · rename_i hs; rcases he with rfl | he
    · exact h
    · exact absurd hs he
  split
  · rename_i hf
    exact absurd hf (Family.not_futureSlot_of_msg _ (fun _ h => by simp [oP, Obj.msg] at h)
      (fun _ h => by simp [oP, Obj.msg] at h) (fun _ h => by simp [oP, Obj.msg] at h))
  split
  · rename_i hm; obtain ⟨i, hi, -⟩ := hm; cases hi
  have hoP : oP ∈ wObj.parts := by rw [wObj_parts]; simp
  dsimp only [oP, Obj.msg]
  have ha : Wire.authentic oP (.envelope envP) := rfl
  simp only [show Obj.mk (.signed k1 .builder) (.data (.ac (.envelope envP))) [] = oP from rfl, ha,
    ↓reduceIte]
  refine (h.pre (o := oP) _ fun x hx => ?_).envelope.publish
  split at hx
  · exact (List.mem_cons.1 hx).elim (fun e => Or.inr ⟨e, hoP⟩) Or.inl
  · exact Or.inl hx

open Classical in
theorem receive_obs {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time) (x : SampleObs) :
    (AC.receive sp A t (.observation x)).blocks = A.blocks ∧
    (AC.receive sp A t (.observation x)).tallies = A.tallies ∧
    (AC.receive sp A t (.observation x)).latestConfirmed = A.latestConfirmed ∧
    (AC.receive sp A t (.observation x)).restartTime = A.restartTime ∧
    (AC.receive sp A t (.observation x)).envelopes = A.envelopes ∧
    ((AC.receive sp A t (.observation x)).observations =
      if ∃ u, (x, u) ∈ A.observations then A.observations else (x, t) :: A.observations) := by
  classical
  simp only [AC.receive]
  split_ifs <;> simp

theorem Inv.observation {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) :
    Inv k e true (Family.transition L (Node.onMessage L.key L.node L.time (.observation oId))) := by
  classical
  have hj := h.notJoined
  unfold Node.onMessage Node.acCall
  dsimp only
  have hs : (epbsAC (Family.params L)).step L.key L.node.ac (Node.frame L.node) L.time
      (.message (.observation oId)) =
        (AC.receive _ (eraseState L.node.ac) L.time (.observation oId), []) :=
    onMessage_idle hj _ _ _
  rw [hs, h.erase]
  obtain ⟨h1, h2, h3, h4, h6, h5⟩ := receive_obs (sp := Family.params L) L.node.ac L.time oId
  refine h.transition h.fg (h1.trans h.blocks) (h6.trans h.env) ?_ (h2.trans h.tallies)
    (h3.trans h.lc) (h4.trans h.rt) (fun l hl => by
    simp only [List.mem_singleton, Cut.ac.injEq] at hl; subst hl; rfl)
  refine h5.trans ?_
  cases sm
  · rw [ite_eq_right (by intro hh; obtain ⟨u, hu⟩ := hh; rw [h.obs] at hu; cases hu), h.obs, h.time]
    rfl
  · have hh : ∃ u, (oId, u) ∈ L.node.ac.observations :=
      ⟨16, by rw [h.obs]; exact List.mem_singleton_self _⟩
    rw [ite_eq_left hh, h.obs]

theorem ite_of_pos {α : Type} {c : Prop} [Decidable c] {a b : α} {P : α → Prop} (hc : c)
    (ha : P a) : P (if c then a else b) := by rw [ite_eq_left hc]; exact ha

theorem Inv.ingest_obs {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L)
    (hs : sm = true ∨ oS ∉ L.seen) (ds : List (Wire.Item N × Nat)) :
    Inv k e true (Family.ingest L oS ds) := by
  classical
  unfold Family.ingest
  split
  · rename_i hw; obtain ⟨_, hw | ⟨_, hw⟩⟩ := hw <;> cases hw
  split
  · rename_i hseen; rcases hs with rfl | hs
    · exact h
    · exact absurd hseen hs
  split
  · rename_i hf
    exact absurd hf (Family.not_futureSlot_of_msg _ (fun _ h => by simp [oS, Obj.msg] at h)
      (fun _ h => by simp [oS, Obj.msg] at h) (fun _ h => by simp [oS, Obj.msg] at h))
  split
  · rename_i hm; obtain ⟨i, hi, -⟩ := hm; cases hi
  have hp : Inv k e sm { L with seen := oS :: L.seen, relay :=
      if (∀ x, (Message.observation (⟨1, 2, 7⟩ : SampleObs) : Message N) ≠ Message.observation x)
      then oS :: L.relay else L.relay } := by
    refine h.pre _ fun x hx => ?_
    split at hx
    · rename_i hc; exact absurd rfl (hc ⟨1, 2, 7⟩)
    · exact Or.inl hx
  dsimp only [oS, Obj.msg]
  exact ite_of_pos (P := Inv k e true) trivial hp.observation.publish

theorem Inv.ingest_fwd {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) {o : Obj}
    (hm : o.msg = .data .forwarded) (_ha : o.auth = .none) (ds : List (Wire.Item N × Nat)) :
    Inv k e sm (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · rename_i hm'; obtain ⟨i, hi, -⟩ := hm'; rw [hm] at hi; cases hi
  have hp : Inv k e sm { L with seen := o :: L.seen } := h.pre _ fun x hx => Or.inl hx
  dsimp only
  simp only [hm]
  exact hp

theorem slotOf16 : sp3.toParams.slotOf 16 = 4 := by decide

/-- Accepting the next block: the FG store advances and the AC records the block. -/
theorem Inv.accept {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) {b : Blk}
    (hst : ∀ as, ∃ st', ({ stk k with atts := as } : St).onBlock b = some st' ∧ StoreIs (k + 1) st')
    (hnew : ¬ ∃ C u, (C, u) ∈ acBlocks k ∧ C.root = b.root)
    (hacb : (b, (16 : Time)) :: acBlocks k = acBlocks (k + 1)) (he : eraseBlock b = b)
    (hs : b.slot ≤ 4) (decl : Declaration N Node) :
    let L2 : Loc := { L with node := { L.node with ac := { L.node.ac with
      declarations := Function.update L.node.ac.declarations b.root decl}}}
    Inv (k + 1) e sm (Family.transition L2 (Node.onBlock L2.key L2.node L2.time b)) := by
  classical
  intro L2
  have h2 : Inv k e sm L2 := ⟨h.key, h.time, h.fg, h.blocks, h.env, h.obs, h.tallies, h.lc, h.rt,
    h.pending, h.inbox, h.outbox, h.relay⟩
  obtain ⟨as, has⟩ := h.fg
  obtain ⟨st', hon, hst'⟩ := hst as
  have hj := h2.notJoined
  unfold Node.onBlock
  rw [ite_eq_right (by
    rw [h2.time]; change ¬ sp3.toParams.slotOf 16 < b.slot; rw [slotOf16]; omega)]
  have hfg : L2.node.fg.onBlock b = some st' := by
    change L.node.fg.onBlock b = some st'
    rw [has]; exact hon
  rw [hfg]
  dsimp only
  unfold Node.acCall
  dsimp only
  have hstep : (epbsAC (Family.params L2)).step L2.key L2.node.ac
      (Node.frame { L2.node with fg := st' }) L2.time (.block b) =
      (if ∃ C u, (C, u) ∈ (eraseState L2.node.ac).blocks ∧
        C.root = (eraseBlock b).root then eraseState L2.node.ac
        else {eraseState L2.node.ac with blocks := (eraseBlock b, L2.time) ::
          (eraseState L2.node.ac).blocks}, []) := onBlock_idle hj _ _ _
  rw [hstep, h2.erase, he, ite_eq_right (by rw [h2.blocks]; exact hnew)]
  refine h2.transition hst' ?_ h2.env h2.obs h2.tallies h2.lc h2.rt ?_
  · change (b, L2.time) :: L2.node.ac.blocks = acBlocks (k + 1)
    rw [h2.blocks, h2.time]; exact hacb
  · intro l hl
    simp only [List.mem_cons, reduceCtorEq, Cut.ac.injEq, List.not_mem_nil, or_false,
      false_or] at hl
    subst hl; rfl

theorem lookup_some {β : Type} [BEq (Wire.Item N)] [LawfulBEq (Wire.Item N)]
    {ds : List (Wire.Item N × β)} {i : Wire.Item N} {d : β} (h : ds.lookup i = some d) :
    (i, d) ∈ ds := by
  induction ds with
  | nil => cases h
  | cons p ds ih =>
    obtain ⟨j, e⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hj
      cases h; rw [beq_iff_eq] at hj; subst hj; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_ne_none {β : Type} [BEq (Wire.Item N)] [LawfulBEq (Wire.Item N)]
    {ds : List (Wire.Item N × β)} {i : Wire.Item N} {d : β} (h : (i, d) ∈ ds) :
    ds.lookup i ≠ none := by
  induction ds with
  | nil => cases h
  | cons p ds ih =>
    obtain ⟨j, e⟩ := p
    simp only [List.lookup]
    split
    · simp
    · rename_i hj
      rcases List.mem_cons.1 h with h | h
      · cases h; simp at hj
      · exact ih h

theorem Inv.ite_cert {k : Nat} {e sm : Bool} {U : Loc} (h : Inv k e sm U) {c : Prop} [Decidable c]
    {o : Obj} (ho : o ∈ wObj.parts)
    {X : List (Nat × PaymentEvidence N)} {Y : List (Bid N × Nat)} :
    Inv k e sm (if c then { U with relay := o :: U.relay, certificates := X, reservations := Y }
      else U) := by
  split
  · exact { h with relay := fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ ho) (h.relay x) }
  · exact h

theorem mem_partsList {x : Obj} : ∀ {cs : List Obj}, x ∈ cs → x ∈ Obj.parts.partsList cs
  | c :: cs, h => by
    rcases List.mem_cons.1 h with rfl | h
    · cases x; exact List.mem_append_left _ (List.mem_cons_self ..)
    · exact List.mem_append_right _ (mem_partsList h)

/-- Admitting the item that carries the next block. -/
theorem Inv.ingest_block {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) {i : Wire.Item N}
    {s : Nat} {cs : List Obj} {b : Blk} {ds : List (Wire.Item N × Nat)}
    (hmem : Obj.mk (.signed k1 (.proposer s)) (.item i) cs ∈ wObj.parts)
    (hseen : Obj.mk (.signed k1 (.proposer s)) (.item i) cs ∉ L.seen)
    (hmiss : ¬ Family.missingDependency L (.mk (.signed k1 (.proposer s)) (.item i) cs))
    (hds : ∀ j d, (j, d) ∈ ds → d = hash3 j) (hin : (i, hash3 i) ∈ ds)
    (hb : i.beacon 0 (hash3 i) k1 = b)
    (hroot : (stk k).blocks b.root = none) (hslot : i.slot = s) (hbid : i.header.bid.slot = s)
    (hpar : ∃ P, (stk k).blocks (Wire.parentRoot 0 i.parent) = some P ∧
      (i.header.parentPayload = none ∨ i.header.parentPayload = some P.acPayload.bid.digest))
    (hatts : ∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ cs, x.auth = .signed a.val .fg ∧
      x.msg = .data (.fg a))
    (hbuilder : i.header.bid.builder = k1)
    (hst : ∀ as, ∃ st', ({ stk k with atts := as } : St).onBlock b = some st' ∧ StoreIs (k + 1) st')
    (hnew : ¬ ∃ C u, (C, u) ∈ acBlocks k ∧ C.root = b.root)
    (hacb : (b, (16 : Time)) :: acBlocks k = acBlocks (k + 1)) (he : eraseBlock b = b)
    (hs : b.slot ≤ 4) :
    Inv (k + 1) e sm (Family.ingest L (.mk (.signed k1 (.proposer s)) (.item i) cs) ds) := by
  classical
  have hp := h.pre (o := .mk (.signed k1 (.proposer s)) (.item i) cs) _ fun x hx => Or.inl hx
  obtain ⟨as, has⟩ := h.fg
  have hfut : ¬ Family.futureSlot L (.mk (.signed k1 (.proposer s)) (.item i) cs) :=
    Family.not_futureSlot_item L rfl (by
      rw [h.time]
      have : i.slot ≤ 4 := by rw [← hb] at hs; exact hs
      exact this.trans (show 4 ≤ sp3.slot 16 by decide))
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;>
      cases hfw))]
  rw [ite_eq_right hseen, ite_eq_right hfut, ite_eq_right hmiss]
  dsimp only [Obj.msg, Obj.auth]
  split
  · rename_i k' s' digest hk hd
    simp only [Auth.signed.injEq, Role.proposer.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    obtain rfl : digest = hash3 i := hds _ _ (lookup_some hd)
    have hg : ep3.genesisRoot = 0 := rfl
    rw [hg, hb]
    have hc : (L.node.fg.blocks b.root).isNone = true ∧ i.slot = s ∧ i.header.bid.slot = s ∧
        (∃ P, L.node.fg.blocks (Wire.parentRoot 0 i.parent) = some P ∧
          (i.header.parentPayload = none ∨
            i.header.parentPayload = some P.acPayload.bid.digest)) ∧
        (∀ a ∈ i.atts, a.WellFormed ∧
          ∃ x ∈ (Obj.mk (.signed k1 (.proposer s)) (.item i) cs).parts,
            x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
        (i.header.bid.builder = k1 ∨
          Family.backed (Obj.mk (.signed k1 (.proposer s)) (.item i) cs).parts
            (.bid i.header.bid)) := by
      obtain ⟨P, hP, hpp⟩ := hpar
      refine ⟨by rw [has]; simp only [hroot]; rfl, hslot, hbid, ⟨P, by rw [has]; exact hP, hpp⟩,
        fun a ha => ⟨(hatts a ha).1, ?_⟩, Or.inl hbuilder⟩
      obtain ⟨x, hx, hx'⟩ := (hatts a ha).2
      exact ⟨x, List.mem_cons_of_mem _ (mem_partsList hx), hx'⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    dsimp only [Obj.auth, Obj.msg] at c5
    simp only [c1, c2, c3, c4, c6, true_and]
    split
    · apply Inv.ite_cert (o := .mk (.signed k1 (.proposer s)) (.item i) cs) (ho := hmem)
      exact (hp.accept hst hnew hacb he hs _).publish
    · rename_i hn
      exact absurd ⟨c5, trivial⟩ hn
  · rename_i hne
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (lookup_ne_none hin)
    exact (hne k1 s d rfl hd).elim

theorem ingest_seen (L : Loc) (o : Obj) (ds : List (Wire.Item N × Nat)) :
    (Family.ingest L o ds).seen = L.seen ∨ (Family.ingest L o ds).seen = o :: L.seen := by
  classical
  unfold Family.ingest
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  right
  dsimp only
  repeat' split
  all_goals rfl

theorem release_seen (L : Loc) : (Family.release L).seen = L.seen := by
  classical
  unfold Family.release
  dsimp only
  split <;> rfl

theorem mem_acBlocks {k : Nat} {B : Blk} (h : B ∈ (acBlocks k).map Prod.fst) :
    B = bE ∨ B = bD ∨ B = bC ∨ B = bB ∨ B = bG := by
  rcases k with _ | _ | _ | _ | _ <;> simp [acBlocks] at h <;> tauto

theorem Inv.release {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) :
    Inv k e sm (Family.release L) := by
  classical
  unfold Family.release
  dsimp only
  split
  · exact h.of_eq rfl rfl rfl rfl rfl rfl
  · rename_i B hB
    exfalso
    have hmem : B ∈ (L.node.ac.blocks.map Prod.fst).filter fun B =>
        B.acPayload.bid.builder == L.key && B.slot == (Family.params L).slot L.time &&
          B.parent.isSome := by
      split at hB
      · cases hB
      · exact List.mem_of_find?_eq_some hB
    obtain ⟨hB1, hB2⟩ := List.mem_filter.1 hmem
    rw [h.blocks] at hB1
    rw [h.key, h.time] at hB2
    have hs : (Family.params L).slot 16 = 4 := slot16
    rw [hs] at hB2
    have hk : k0 ≠ k1 := by decide
    have hB : B = bE ∨ B = bD ∨ B = bC ∨ B = bB ∨ B = bG := mem_acBlocks hB1
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> revert hB2 <;> decide

/-! ## Processing the delivery -/

theorem ds3_hash : ∀ j d, (j, d) ∈ ds3 → d = hash3 j := by
  intro j d h
  obtain ⟨x, -, hx⟩ := List.mem_map.1 h
  cases hx; rfl

theorem ds3_mem {o : Obj} {i : Wire.Item N} (ho : o ∈ wObj.parts) (hi : o.item? = some i) :
    (i, hash3 i) ∈ ds3 := List.mem_map.2 ⟨i, List.mem_filterMap.2 ⟨o, ho, hi⟩, rfl⟩

theorem hash3_B : hash3 itB = 1 := by unfold hash3; rw [ite_eq_left rfl]
theorem hash3_C : hash3 itC = 2 := by
  unfold hash3; rw [ite_eq_right (by simp [itB, itC]), ite_eq_left rfl]
theorem hash3_D : hash3 itD = 3 := by
  unfold hash3
  rw [ite_eq_right (by simp [itB, itD]), ite_eq_right (by simp [itC, itD]), ite_eq_left rfl]
theorem hash3_E : hash3 itE = 4 := by
  unfold hash3
  rw [ite_eq_right (by simp [itB, itE]), ite_eq_right (by simp [itC, itE]),
    ite_eq_right (by simp [itD, itE]),
    ite_eq_left rfl]

theorem fullHeld_B {L : Loc} (h : Inv 1 true true L) :
    ReadyPayload bB L.node.ac.holds L.node.ac.sampled id :=
  ⟨envP, ⟨16, by rw [h.env]; exact List.mem_singleton_self _⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨16, by rw [h.obs]; exact List.mem_singleton_self _⟩⟩

theorem Inv.not_missing {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) {a : Auth N Role}
    {i : Wire.Item N} {cs : List Obj} {P : Blk}
    (hP : (stk k).blocks (Wire.parentRoot 0 i.parent) = some P)
    (hpp : i.header.parentPayload = none ∨ ReadyPayload P L.node.ac.holds L.node.ac.sampled id) :
    ¬ Family.missingDependency L (.mk a (.item i) cs) := by
  rintro ⟨j, hj, hm⟩
  cases hj
  obtain ⟨as, has⟩ := h.fg
  have hb : L.node.fg.blocks (Wire.parentRoot ep3.genesisRoot i.parent) = some P := by
    rw [has]; exact hP
  rw [hb] at hm
  rcases hpp with hpp | hpp
  · rw [hpp] at hm; cases hm.1
  · exact hm.2 hpp

theorem mem_w_B : oB ∈ wObj.parts := by rw [wObj_parts]; simp
theorem mem_w_C : oC ∈ wObj.parts := by rw [wObj_parts]; simp
theorem mem_w_D : oD ∈ wObj.parts := by rw [wObj_parts]; simp
theorem mem_w_E : oE ∈ wObj.parts := by rw [wObj_parts]; simp

theorem Inv.ingest_B {L : Loc} (h : Inv 0 false false L) (hs : oB ∉ L.seen) :
    Inv 1 false false (Family.ingest L oB ds3) :=
  h.ingest_block mem_w_B hs (h.not_missing (P := bG) (by rw [blocks_eq_k 0 (by omega)]; rfl)
      (Or.inl rfl)) ds3_hash (ds3_mem mem_w_B rfl) (by rw [hash3_B]; rfl)
    (by rw [blocks_eq_k 0 (by omega)]; rfl) rfl rfl ⟨bG, by rw [blocks_eq_k 0 (by omega)]; rfl,
      Or.inl rfl⟩ (by simp [itB]) rfl (fun as => onBlock_B as)
    (by simp [acBlocks]) rfl rfl (by decide)

theorem atts_ok {as : List (FG.Att N)} (hw : ∀ a ∈ as, a.WellFormed) :
    ∀ a ∈ as, a.WellFormed ∧ ∃ x ∈ as.map attObj, x.auth = .signed a.val .fg ∧
      x.msg = .data (.fg a) :=
  fun a ha => ⟨hw a ha, attObj a, List.mem_map_of_mem ha, rfl, rfl⟩

theorem Inv.ingest_C {L : Loc} (h : Inv 1 true true L) (hs : oC ∉ L.seen) :
    Inv 2 true true (Family.ingest L oC ds3) :=
  h.ingest_block mem_w_C hs (h.not_missing (P := bB) (by rw [blocks_eq_k 1 (by omega)]; rfl)
      (Or.inr (fullHeld_B h))) ds3_hash (ds3_mem mem_w_C rfl) (by rw [hash3_C]; rfl)
    (by rw [blocks_eq_k 1 (by omega)]; rfl) rfl rfl ⟨bB, by rw [blocks_eq_k 1 (by omega)]; rfl,
      Or.inr rfl⟩ (atts_ok (by decide)) rfl (fun as => onBlock_C as)
    (by simp only [acBlocks]; simp; intro x u hx; rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) rfl rfl (by decide)

theorem Inv.ingest_D {L : Loc} (h : Inv 2 true true L) (hs : oD ∉ L.seen) :
    Inv 3 true true (Family.ingest L oD ds3) :=
  h.ingest_block mem_w_D hs (h.not_missing (P := bC) (by rw [blocks_eq_k 2 (by omega)]; rfl)
      (Or.inl rfl)) ds3_hash (ds3_mem mem_w_D rfl) (by rw [hash3_D]; rfl)
    (by rw [blocks_eq_k 2 (by omega)]; rfl) rfl rfl ⟨bC, by rw [blocks_eq_k 2 (by omega)]; rfl,
      Or.inl rfl⟩ (atts_ok (by decide)) rfl (fun as => onBlock_D as)
    (by simp only [acBlocks]; simp; intro x u hx; rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) rfl rfl (by decide)

theorem Inv.ingest_E {L : Loc} (h : Inv 3 true true L) (hs : oE ∉ L.seen) :
    Inv 4 true true (Family.ingest L oE ds3) :=
  h.ingest_block mem_w_E hs (h.not_missing (P := bD) (by rw [blocks_eq_k 3 (by omega)]; rfl)
      (Or.inl rfl)) ds3_hash (ds3_mem mem_w_E rfl) (by rw [hash3_E]; rfl)
    (by rw [blocks_eq_k 3 (by omega)]; rfl) rfl rfl ⟨bD, by rw [blocks_eq_k 3 (by omega)]; rfl,
      Or.inl rfl⟩ (atts_ok (by decide)) rfl (fun as => onBlock_E as)
    (by simp only [acBlocks]; simp; intro x u hx; rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) rfl rfl (by decide)

noncomputable def stepP (u : Loc) (x : Obj) : Loc :=
  let v := Family.release (Family.ingest u x ds3)
  Family.retry v.pending.length v

theorem process_eq (U : Loc) : Family.process U wObj ds3 =
    let L := Family.noteProposals U wObj.parts ds3
    stepP (stepP (stepP (stepP (stepP (stepP (stepP (stepP (stepP (stepP (stepP (stepP (stepP L oB)
      oP) oS) (attObj (att k2 1 0 none))) (attObj (att k1 1 0 none))) oC)
      (attObj (att k2 2 3 (some (1, 0))))) (attObj (att k1 2 3 (some (1, 0))))) oD)
      (attObj (att k2 3 4 (some (2, 3))))) (attObj (att k1 3 4 (some (2, 3))))) oE) wObj := by
  have hrev : wObj.parts.reverse = [oB, oP, oS, attObj (att k2 1 0 none),
      attObj (att k1 1 0 none), oC,
      attObj (att k2 2 3 (some (1, 0))), attObj (att k1 2 3 (some (1, 0))), oD,
      attObj (att k2 3 4 (some (2, 3))), attObj (att k1 3 4 (some (2, 3))), oE, wObj] := by
    rw [wObj_parts]; rfl
  unfold Family.process
  rw [hrev]
  simp only [List.foldl_cons, List.foldl_nil, stepP]

theorem step_ok {k' : Nat} {e' sm' : Bool} {u : Loc} {x : Obj} {S : List Obj}
    (hS : ∀ y ∈ u.seen, y ∈ S) (hi : Inv k' e' sm' (Family.ingest u x ds3)) :
    Inv k' e' sm' (stepP u x) ∧ ∀ y ∈ (stepP u x).seen, y ∈ x :: S := by
  have hv := hi.release
  have he : stepP u x = Family.release (Family.ingest u x ds3) := by
    unfold stepP; dsimp only; rw [hv.pending]; rfl
  rw [he]
  refine ⟨hv, fun y hy => ?_⟩
  rw [release_seen] at hy
  rcases ingest_seen u x ds3 with h | h <;> rw [h] at hy
  · exact List.mem_cons_of_mem _ (hS y hy)
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hS y hy)


theorem process_main {L : Loc} (h : Inv 0 false false L) (hs : L.seen = []) :
    Inv 4 true true (Family.process L wObj ds3) := by
  rw [process_eq]
  have hs' : (Family.noteProposals L wObj.parts ds3).seen = [] := hs
  have hU := h.noteProposals wObj.parts ds3
  obtain ⟨i1, s1⟩ := step_ok (S := []) (by simp [hs']) (hU.ingest_B (by simp [hs']))
  obtain ⟨i2, s2⟩ := step_ok s1 (i1.ingest_env (Or.inr fun hh => by
    have := s1 _ hh; simp [oP, oB] at this) ds3)
  obtain ⟨i2', s2'⟩ := step_ok s2 (i2.ingest_obs (Or.inr fun hh => by
    have := s2 _ hh; simp [oP, oB, oS] at this) ds3)
  obtain ⟨i3, s3⟩ := step_ok s2' (i2'.ingest_att (a := att k2 1 0 none)
    (by rw [wObj_parts]; simp) ds3)
  obtain ⟨i4, s4⟩ := step_ok s3 (i3.ingest_att (a := att k1 1 0 none)
    (by rw [wObj_parts]; simp) ds3)
  obtain ⟨i5, s5⟩ := step_ok s4 (i4.ingest_C fun hh => by
    have := s4 _ hh; simp [oP, oB, oC, oS, attObj, itB, itC] at this)
  obtain ⟨i6, s6⟩ := step_ok s5 (i5.ingest_att (a := att k2 2 3 (some (1, 0)))
    (by rw [wObj_parts]; simp) ds3)
  obtain ⟨i7, s7⟩ := step_ok s6 (i6.ingest_att (a := att k1 2 3 (some (1, 0)))
    (by rw [wObj_parts]; simp) ds3)
  obtain ⟨i8, s8⟩ := step_ok s7 (i7.ingest_D fun hh => by
    have := s7 _ hh; simp [oP, oB, oC, oD, oS, attObj, itB, itC, itD] at this)
  obtain ⟨i9, s9⟩ := step_ok s8 (i8.ingest_att (a := att k2 3 4 (some (2, 3)))
    (by rw [wObj_parts]; simp) ds3)
  obtain ⟨i10, s10⟩ := step_ok s9 (i9.ingest_att (a := att k1 3 4 (some (2, 3)))
    (by rw [wObj_parts]; simp) ds3)
  obtain ⟨i11, s11⟩ := step_ok s10 (i10.ingest_E fun hh => by
    have := s10 _ hh; simp [oP, oB, oC, oD, oE, oS, attObj, itB, itC, itD, itE] at this)
  exact (step_ok s11 (i11.ingest_fwd rfl rfl ds3)).1

/-! ## The run, event by event -/

theorem ownKey0 : run3.ownKey 0 = k0 := rfl

noncomputable abbrev L1 : Loc := P3.restore (run3.ownKey 0) (P3.durable (run3.initWorld 0).st) 16

theorem inv_L1 : Inv 0 false false L1 := by
  refine ⟨rfl, rfl, ⟨[], rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro x hx; cases hx

theorem L1_seen : L1.seen = [] := rfl

theorem Inv.clock {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) (tx : List Tx) :
    Inv k e sm (P3.clock L 16 tx) :=
  ⟨h.key, rfl, h.fg, h.blocks, h.env, h.obs, h.tallies, h.lc, h.rt, h.pending, h.inbox, h.outbox,
    fun _ hx => by cases hx⟩

theorem Inv.flush {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) :
    Inv k e sm { L with outbox := [], forwards := [] } :=
  ⟨h.key, h.time, h.fg, h.blocks, h.env, h.obs, h.tallies, h.lc, h.rt,
    h.pending, h.inbox, rfl, h.relay⟩

/-- A duty's candidates are only signed forwarding wrappers. -/
def WrapOut (cs : List (Family.Candidate N)) : Prop :=
  ∀ c ∈ cs, ∃ f, c = Family.forwardCandidate f

theorem wrapOut_drain {U : Loc} (h : U.outbox = []) :
    WrapOut (U.outbox ++ U.forwards.map Family.forwardCandidate) := by
  intro c hc
  rw [h, List.nil_append] at hc
  obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
  exact ⟨f, rfl⟩

theorem Inv.act_tick {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) :
    Inv k e sm (Family.act L (.tick 16)).1 ∧ WrapOut (Family.act L (.tick 16)).2 := by
  have hj := h.notJoined
  rw [h.time] at hj
  have hs : (epbsAC (Family.params L)).step L.key L.node.ac (Node.frame L.node) 16 .tick =
      (eraseState L.node.ac, []) := onTick_idle hj _ _
  unfold Family.act Node.acCall
  dsimp only
  rw [hs, h.erase]
  have ht : Inv k e sm (Family.transition L ({ L.node with ac := L.node.ac },
      [Cut.ac ⟨.tick, Node.frame L.node, []⟩])) :=
    h.transition h.fg h.blocks h.env h.obs h.tallies h.lc h.rt (fun l hl => by
      simp only [List.mem_singleton, Cut.ac.injEq] at hl; subst hl; rfl)
  have ht' := ht.publish (origin := none)
  exact ⟨ht'.flush, wrapOut_drain ht'.outbox⟩

theorem Inv.act_receive {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) :
    Inv k e sm (Family.act L (.receive 16)).1 ∧ WrapOut (Family.act L (.receive 16)).2 := by
  unfold Family.act
  dsimp only
  rw [h.inbox]
  have h' : Inv k e sm { L with time := 16, inbox := [] } :=
    ⟨h.key, rfl, h.fg, h.blocks, h.env, h.obs, h.tallies, h.lc, h.rt, h.pending, rfl, h.outbox,
      h.relay⟩
  exact ⟨h'.flush, wrapOut_drain (U := { L with time := 16, inbox := [] }) h.outbox⟩

theorem Inv.act_release {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) :
    Inv k e sm (Family.act L .release).1 ∧ WrapOut (Family.act L .release).2 := by
  have hr := h.release
  exact ⟨hr.flush, wrapOut_drain hr.outbox⟩

/-- Every time is public at `Δ = 1`. -/
theorem attest_public_one (L : Loc) : (Family.params L).toParams.IsPublic L.time :=
  ⟨L.time, (one_mul _).symm⟩

theorem Inv.act_attest {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) :
    Inv k e sm (Family.act L .attest).1 ∧ WrapOut (Family.act L .attest).2 := by
  have hj := h.notJoined
  have hs : (epbsAC (Family.params L)).toFG L.node.ac (Node.frame L.node) L.time =
      (eraseState L.node.ac, none) := toFG_idle hj _
  rw [Family.act_attest_of_public L (attest_public_one L)]
  unfold Node.acToFG
  dsimp only
  rw [hs, h.erase]
  exact ⟨⟨h.key, h.time, h.fg, h.blocks, h.env, h.obs, h.tallies, h.lc, h.rt,
    h.pending, h.inbox, h.outbox,
    h.relay⟩, fun _ hc => by cases hc⟩

/-! ## Gossip after the delivery: everything is already held -/

theorem ite_of_not {α : Type} {c : Prop} [Decidable c] {a b : α} {P : α → Prop} (hc : ¬c)
    (hb : P b) : P (if c then a else b) := by rw [ite_eq_right hc]; exact hb

theorem Inv.ingest_item4 {L : Loc} (h : Inv 4 true true L) {s : Nat} {i : Wire.Item N}
    {cs : List Obj}
    (_hmem : Obj.mk (.signed k1 (.proposer s)) (.item i) cs ∈ wObj.parts) {P : Blk}
    (hP : (stk 4).blocks (Wire.parentRoot 0 i.parent) = some P)
    (hpp : i.header.parentPayload = none ∨ ReadyPayload P L.node.ac.holds L.node.ac.sampled id)
    (hroot : (stk 4).blocks (Wire.taggedRoot 0 (hash3 i)) ≠ none)
    {ds : List (Wire.Item N × Nat)} (hds : ∀ j d, (j, d) ∈ ds → d = hash3 j) :
    Inv 4 true true (Family.ingest L (.mk (.signed k1 (.proposer s)) (.item i) cs) ds) := by
  classical
  have hp := h.pre (o := .mk (.signed k1 (.proposer s)) (.item i) cs) _ fun x hx => Or.inl hx
  obtain ⟨as, has⟩ := h.fg
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · exact h
  rw [ite_eq_right (h.not_missing hP hpp)]
  dsimp only [Obj.msg, Obj.auth]
  split
  · rename_i k' s' digest hk hd
    obtain rfl : digest = hash3 i := hds _ _ (lookup_some hd)
    refine ite_of_not (P := Inv 4 true true) (fun hc => ?_) hp
    have h1 := hc.1
    rw [has] at h1
    exact hroot (Option.isNone_iff_eq_none.1 h1)
  · exact hp

theorem fullHeld4 {L : Loc} (h : Inv 4 true true L) :
    ReadyPayload bB L.node.ac.holds L.node.ac.sampled id :=
  ⟨envP, ⟨16, by rw [h.env]; exact List.mem_singleton_self _⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨16, by rw [h.obs]; exact List.mem_singleton_self _⟩⟩

theorem Inv.ingest_known {L : Loc} (h : Inv 4 true true L) {x : Obj}
    (hx : x ∈ wObj.parts ∨ (x.msg = .data .forwarded ∧ x.auth = .none))
    {ds : List (Wire.Item N × Nat)} (hds : ∀ j d, (j, d) ∈ ds → d = hash3 j) :
    Inv 4 true true (Family.ingest L x ds) := by
  rcases hx with hx | ⟨hm, ha⟩
  · have hx' := hx
    rw [wObj_parts] at hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.ingest_fwd rfl rfl ds
    · exact h.ingest_item4 hx (P := bD) (by rw [blocks_eq_k 4 le_rfl]; rfl) (Or.inl rfl)
        (by rw [hash3_E, blocks_eq_k 4 le_rfl]; simp [Wire.taggedRoot]) hds
    · exact h.ingest_att hx ds
    · exact h.ingest_att hx ds
    · exact h.ingest_item4 hx (P := bC) (by rw [blocks_eq_k 4 le_rfl]; rfl) (Or.inl rfl)
        (by rw [hash3_D, blocks_eq_k 4 le_rfl]; simp [Wire.taggedRoot]) hds
    · exact h.ingest_att hx ds
    · exact h.ingest_att hx ds
    · exact h.ingest_item4 hx (P := bB) (by rw [blocks_eq_k 4 le_rfl]; rfl) (Or.inr (fullHeld4 h))
        (by rw [hash3_C, blocks_eq_k 4 le_rfl]; simp [Wire.taggedRoot]) hds
    · exact h.ingest_att hx ds
    · exact h.ingest_att hx ds
    · exact h.ingest_obs (Or.inl rfl) ds
    · exact h.ingest_env (Or.inl rfl) ds
    · exact h.ingest_item4 hx (P := bG) (by rw [blocks_eq_k 4 le_rfl]; rfl) (Or.inl rfl)
        (by rw [hash3_B, blocks_eq_k 4 le_rfl]; simp [Wire.taggedRoot]) hds
  · exact h.ingest_fwd hm ha ds

theorem Inv.process_known {L : Loc} (h : Inv 4 true true L) {c : Obj}
    (hc : ∀ x ∈ c.parts, x ∈ wObj.parts ∨ (x.msg = .data .forwarded ∧ x.auth = .none))
    {ds : List (Wire.Item N × Nat)} (hds : ∀ j d, (j, d) ∈ ds → d = hash3 j) :
    Inv 4 true true (Family.process L c ds) := by
  unfold Family.process
  suffices ∀ (l : List Obj) (u : Loc), (∀ x ∈ l, x ∈ c.parts) → Inv 4 true true u →
      Inv 4 true true (l.foldl (fun u x => let v := Family.release (Family.ingest u x ds)
        Family.retry v.pending.length v) u) from
    this _ _ (fun x hx => List.mem_reverse.1 hx) (h.noteProposals _ _)
  intro l
  induction l with
  | nil => intro u _ hu; exact hu
  | cons x l ih =>
    intro u hl hu
    have hv := (hu.ingest_known (hc x (hl x List.mem_cons_self)) hds).release
    apply ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simpa only [hv.pending, List.length_nil, Family.retry] using hv

theorem Inv.recordOwn_fwd {L : Loc} (h : Inv 4 true true L) {c : Obj}
    (hc : ∀ x ∈ c.parts, x ∈ wObj.parts ∨ (x.msg = .data .forwarded ∧ x.auth = .none))
    (hm : c.msg = .data .forwarded) {ds : List (Wire.Item N × Nat)}
    (hds : ∀ j d, (j, d) ∈ ds → d = hash3 j) : Inv 4 true true (Family.recordOwn L c ds) := by
  unfold Family.recordOwn
  dsimp only
  rw [hm]
  have hv := ((h.noteProposals [c] ds).ingest_known (hc c (Obj.Contains.refl c)) hds).release
  rw [hv.pending, List.length_nil, ite_self, Family.retry]
  exact hv

theorem digests_hash (c : Obj) : ∀ j d, (j, d) ∈ digests (P := P3) hash3 c → d = hash3 j := by
  intro j d h
  obtain ⟨x, -, hx⟩ := List.mem_map.1 h
  cases hx; rfl

theorem mem_partsList_iff {y : Obj} :
    ∀ {cs : List Obj}, y ∈ Obj.parts.partsList cs → ∃ c ∈ cs, y ∈ c.parts
  | [], h => by cases h
  | c :: cs, h => by
    rcases List.mem_append.1 h with h | h
    · exact ⟨c, List.mem_cons_self .., h⟩
    · obtain ⟨d, hd, hy⟩ := mem_partsList_iff h
      exact ⟨d, List.mem_cons_of_mem _ hd, hy⟩

/-- A gossip candidate carries only parts of the delivery. -/
theorem fwd_parts {rl : List Obj} (hrl : ∀ x ∈ rl, x ∈ wObj.parts) :
    ∀ x ∈ (Obj.mk .none (.data .forwarded) rl : Obj).parts,
      x ∈ wObj.parts ∨ (x.msg = .data .forwarded ∧ x.auth = .none) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨c, hc, hxc⟩ := mem_partsList_iff hx
    exact Or.inl (Obj.Contains.trans (hrl c hc) hxc)

theorem releaseAll_inv : ∀ (cs : List Obj) (nd : Model.Node P3), Inv 4 true true nd.st →
    (∀ c ∈ cs, ∃ rl : List Obj, (∀ x ∈ rl, x ∈ wObj.parts) ∧
      c = Obj.mk .none (.data .forwarded) rl) →
    Inv 4 true true (releaseAll P3 hash3 k0 nd cs).1.st ∧
      ∀ o ∈ (releaseAll P3 hash3 k0 nd cs).2, o ∈ cs
  | [], nd, h, _ => ⟨h, fun _ ho => by cases ho⟩
  | c :: cs, nd, h, hcs => by
    obtain ⟨rl, hrl, rfl⟩ := hcs c List.mem_cons_self
    have hcs' := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    simp only [Consensus.Model.releaseAll]
    split
    · have h' : Inv 4 true true (P3.recordOwn nd.st (.mk .none (.data .forwarded) rl)
          (digests hash3 (.mk .none (.data .forwarded) rl))) :=
        h.recordOwn_fwd (fwd_parts hrl) rfl (digests_hash _)
      obtain ⟨h1, h2⟩ := releaseAll_inv cs ⟨_, nd.seen ++ [.mk .none (.data .forwarded) rl]⟩ h' hcs'
      refine ⟨h1, fun o ho => ?_⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h2 o ho)
    · obtain ⟨h1, h2⟩ := releaseAll_inv cs nd h hcs'
      exact ⟨h1, fun o ho => List.mem_cons_of_mem _ (h2 o ho)⟩

/-- Recording an own forwarding wrapper processes nothing: its own ingestion is skipped. -/
theorem recordOwn_of_wrap (L : Loc) {o : Obj} (hw : Wire.Forwarding o)
    (ds : List (Wire.Item N × Nat)) :
    Family.recordOwn L o ds =
      Family.retry (if L.atTick then 0 else
        (Family.release (Family.noteProposals L [o] ds)).pending.length)
        (Family.release (Family.noteProposals L [o] ds)) := by
  unfold Family.recordOwn
  rw [Family.ingest_of_forwarding _ ds hw]
  obtain ⟨t, h | ⟨m, h⟩⟩ := hw <;> rw [h]

theorem Inv.recordOwn_wrap {k : Nat} {e sm : Bool} {L : Loc} (h : Inv k e sm L) {o : Obj}
    (hw : Wire.Forwarding o) (ds : List (Wire.Item N × Nat)) :
    Inv k e sm (Family.recordOwn L o ds) := by
  rw [recordOwn_of_wrap L hw]
  have hv := (h.noteProposals [o] ds).release
  rw [hv.pending, List.length_nil, ite_self, Family.retry]
  exact hv

/-- A duty whose candidates are signed wrappers releases only wrappers and keeps any state
property that recording a wrapper keeps. -/
theorem dutyStep_wrap (Q : Loc → Prop)
    (hQ : ∀ L o ds, Q L → Wire.Forwarding o → Q (P3.recordOwn L o ds))
    (nd : Model.Node P3) (d : P3.Duty)
    (h : run3.ownKey 0 ∈ run3.sel (P3.role d) → Q (P3.act nd.st d).1 ∧ WrapOut (P3.act nd.st d).2)
    (hq : run3.ownKey 0 ∉ run3.sel (P3.role d) → Q nd.st) :
    Q (run3.dutyStep 0 nd d).1.st ∧ ∀ o ∈ (run3.dutyStep 0 nd d).2, Wire.Forwarding o := by
  unfold Run.dutyStep
  split
  · rename_i hs
    obtain ⟨h1, h2⟩ := h hs
    have hc : ∀ o ∈ run3.signedCandidate 0 d (P3.act nd.st d).2, Wire.Forwarding o := by
      intro o ho
      obtain ⟨m, cs, hm, -, -, rfl⟩ := run3.mem_signedCandidate.1 ho
      obtain ⟨f, hf⟩ := h2 _ hm
      have hm' : m = (Family.forwardCandidate f).1 := congrArg Prod.fst hf
      obtain ⟨t, ht | ⟨x, ht⟩⟩ := Family.forwardCandidate_msg f
      · exact ⟨t, Or.inl (hm'.trans ht)⟩
      · exact ⟨t, Or.inr ⟨x, hm'.trans ht⟩⟩
    exact ⟨Consensus.Model.releaseAll_invariant Q _ _ _ _
        (fun s o hs ho hQs => hQ s o hs hQs (hc o (Consensus.Model.releaseAll_subset _ _ _ _ o ho)))
        h1,
      fun o ho => hc o (Consensus.Model.releaseAll_subset _ _ _ _ o ho)⟩
  · rename_i hs
    exact ⟨hq hs, fun _ h => by cases h⟩

theorem runDuties_wrap (Q : Loc → Prop)
    (hQ : ∀ L o ds, Q L → Wire.Forwarding o → Q (P3.recordOwn L o ds)) :
    ∀ (ds : List P3.Duty) (nd : Model.Node P3) (acc : List P3.Object),
    (∀ d ∈ ds, run3.ownKey 0 ∈ run3.sel (P3.role d) → ∀ L, Q L →
      Q (P3.act L d).1 ∧ WrapOut (P3.act L d).2) → Q nd.st →
    Q (ds.foldl (fun r d => let s := run3.dutyStep 0 r.1 d; (s.1, r.2 ++ s.2)) (nd, acc)).1.st ∧
      ∀ o ∈ (ds.foldl (fun r d => let s := run3.dutyStep 0 r.1 d; (s.1, r.2 ++ s.2))
        (nd, acc)).2, o ∈ acc ∨ Wire.Forwarding o
  | [], nd, acc, _, h => ⟨h, fun o ho => Or.inl ho⟩
  | d :: ds, nd, acc, hds, h => by
    simp only [List.foldl_cons]
    have hd := hds d List.mem_cons_self
    obtain ⟨q1, r1⟩ := dutyStep_wrap Q hQ nd d (fun hs => hd hs nd.st h) (fun _ => h)
    obtain ⟨q2, r2⟩ := runDuties_wrap Q hQ ds (run3.dutyStep 0 nd d).1
      (acc ++ (run3.dutyStep 0 nd d).2) (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) q1
    refine ⟨q2, fun o ho => ?_⟩
    rcases r2 o ho with ho | ho
    · rcases List.mem_append.1 ho with ho | ho
      · exact Or.inl ho
      · exact Or.inr (r1 o ho)
    · exact Or.inr ho

/-- Before the delivery: nothing seen and nothing to relay. -/
def TInv (L : Loc) : Prop := Inv 0 false false L ∧ L.seen = [] ∧ L.relay = []

theorem release_relay (L : Loc) : (Family.release L).relay = L.relay := by
  classical
  unfold Family.release
  dsimp only
  split <;> rfl

theorem TInv.act {L : Loc} (h : TInv L) {d : P3.Duty}
    (hd : d = .tick 16 ∨ d = .receive 16 ∨ d = .release ∨ d = .attest ∨ d = .retry) :
    TInv (P3.act L d).1 ∧ WrapOut (P3.act L d).2 := by
  obtain ⟨hi, hs, hr⟩ := h
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2⟩ := hi.act_tick
    exact ⟨⟨h1, hs, hr⟩, h2⟩
  · obtain ⟨h1, h2⟩ := hi.act_receive
    refine ⟨⟨h1, ?_, ?_⟩, h2⟩
    · change (Family.act L (.receive 16)).1.seen = []
      unfold Family.act; dsimp only; rw [hi.inbox]; exact hs
    · change (Family.act L (.receive 16)).1.relay = []
      unfold Family.act; dsimp only; rw [hi.inbox]; exact hr
  · obtain ⟨h1, h2⟩ := hi.act_release
    exact ⟨⟨h1, (release_seen L).trans hs, (release_relay L).trans hr⟩, h2⟩
  · obtain ⟨h1, h2⟩ := hi.act_attest
    refine ⟨⟨h1, ?_, ?_⟩, h2⟩
    · change (Family.act L .attest).1.seen = []
      rw [Family.act_attest_of_public L (attest_public_one L)]
      dsimp only; split <;> (try split) <;> exact hs
    · change (Family.act L .attest).1.relay = []
      rw [Family.act_attest_of_public L (attest_public_one L)]
      dsimp only; split <;> (try split) <;> exact hr
  · have he : Family.retry L.pending.length L = L := by rw [hi.pending]; rfl
    change TInv {Family.retry L.pending.length L with outbox := [], forwards := []} ∧
      WrapOut ((Family.retry L.pending.length L).outbox ++
        (Family.retry L.pending.length L).forwards.map Family.forwardCandidate)
    rw [he]
    exact ⟨⟨hi.flush, hs, hr⟩, wrapOut_drain hi.outbox⟩

theorem duties16 :
    P3.duties 16 = [.tick 16, .propose 4, .receive 16, .release, .attest, .retry] := by
  change [Duty.tick 16] ++ (if (16 : Int) > 0 ∧ (16 : Int) % (4 * 1) = 0 then
      [Duty.propose ((16 : Int) / (4 * 1)).toNat] else []) ++
    (if (16 : Int) % (4 * 1) = 2 * 1 then [Duty.offer (((16 : Int) / (4 * 1)).toNat + 1)]
      else []) ++
    [.receive 16, .release, .attest, .retry] = _
  rw [ite_eq_left (by decide), ite_eq_right (by decide)]
  rfl

theorem gossip_nil {st : Loc} (h : st.relay = []) : gossipCandidates P3 st 16 = [] := by
  unfold gossipCandidates
  change (if st.relay.isEmpty then [] else [(_, st.relay)]).map _ = []
  rw [h]; rfl

theorem TInv.recordOwn_wrap {L : Loc} (h : TInv L) {o : Obj} (hw : Wire.Forwarding o)
    (ds : List (Wire.Item N × Nat)) : TInv (Family.recordOwn L o ds) := by
  obtain ⟨hi, hs, hr⟩ := h
  rw [recordOwn_of_wrap L hw]
  have hv := (hi.noteProposals [o] ds).release
  rw [hv.pending, List.length_nil, ite_self, Family.retry]
  exact ⟨hv, (release_seen _).trans hs, (release_relay _).trans hr⟩

theorem tick_step : TInv (run3.tick ⟨L1, []⟩ 0 16).1.st ∧
    ∀ o ∈ (run3.tick ⟨L1, []⟩ 0 16).2, Wire.Forwarding o := by
  have h1 : TInv (P3.clock L1 16 (mempool run3.inbox 0 16)) :=
    ⟨inv_L1.clock _, L1_seen, rfl⟩
  unfold Run.tick
  rw [ite_eq_left (by rw [awake0]; decide)]
  dsimp only
  obtain ⟨hr1, hr2⟩ := runDuties_wrap TInv (fun L o ds hL hw => hL.recordOwn_wrap hw ds)
    (P3.duties 16) ⟨P3.clock L1 16 (mempool run3.inbox 0 16), []⟩ [] (fun d hd hsel L hL => by
      rw [duties16] at hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hL.act (Or.inl rfl)
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hsel (by decide)
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hL.act (Or.inr (Or.inl rfl))
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hL.act (Or.inr (Or.inr (Or.inl rfl)))
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hL.act (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hL.act (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_singleton.1 hd)))))) h1
  unfold Run.runDuties
  rw [gossip_nil hr1.2.2]
  simp only [Consensus.Model.releaseAll, List.append_nil]
  exact ⟨hr1, fun o ho => (hr2 o ho).resolve_left (List.not_mem_nil)⟩

theorem receive_deliver {L : Loc} (h : TInv L) :
    Inv 4 true true
      (Family.act { L with atTick := false, relay := [], inbox := [(wObj, ds3)] } (.receive 16)).1 ∧
    WrapOut (Family.act { L with atTick := false, relay := [], inbox := [(wObj, ds3)] }
      (.receive 16)).2 := by
  obtain ⟨hi, hs, hr⟩ := h
  have h0 : Inv 0 false false
      ({ L with atTick := false, relay := [], inbox := [], time := 16 } : Loc) :=
    ⟨hi.key, rfl, hi.fg, hi.blocks, hi.env, hi.obs, hi.tallies, hi.lc, hi.rt, hi.pending, rfl,
      hi.outbox, fun _ hx => by cases hx⟩
  have hU := process_main h0 hs
  unfold Family.act
  simp only [List.foldl_cons, List.foldl_nil]
  exact ⟨hU.flush, wrapOut_drain hU.outbox⟩

theorem gossip_fwd {st : Loc} (h : ∀ x ∈ st.relay, x ∈ wObj.parts) :
    ∀ c ∈ gossipCandidates P3 st 16, ∃ rl : List Obj, (∀ x ∈ rl, x ∈ wObj.parts) ∧
      c = Obj.mk .none (.data .forwarded) rl := by
  intro c hc
  unfold gossipCandidates at hc
  change c ∈ (if st.relay.isEmpty then [] else [(_, st.relay)]).map _ at hc
  split at hc
  · cases hc
  · obtain ⟨mc, hmc, rfl⟩ := List.mem_map.1 hc
    rw [List.mem_singleton.1 hmc]
    exact ⟨st.relay, h, rfl⟩

theorem receive_deliver' {L : Loc} (h : TInv L) :
    Inv 4 true true (P3.act (P3.process L wP (digests run3.hash wP)) (.receive 16)).1 ∧
      WrapOut (P3.act (P3.process L wP (digests run3.hash wP)) (.receive 16)).2 := by
  change Inv 4 true true
    (Family.act { L with atTick := false, relay := [], inbox := L.inbox ++ [(wObj, ds3)] }
      (.receive 16)).1 ∧
    WrapOut (Family.act { L with atTick := false, relay := [], inbox := L.inbox ++ [(wObj, ds3)] }
      (.receive 16)).2
  rw [h.1.inbox, List.nil_append]
  exact receive_deliver h

theorem runDuties2 (nd : Model.Node P3) (d1 d2 : P3.Duty) (Q : Loc → Prop)
    (hQ : ∀ L o ds, Q L → Wire.Forwarding o → Q (P3.recordOwn L o ds))
    (h1 : run3.ownKey 0 ∈ run3.sel (P3.role d1)) (h2 : run3.ownKey 0 ∈ run3.sel (P3.role d2))
    (hq1 : Q (P3.act nd.st d1).1) (he1 : WrapOut (P3.act nd.st d1).2)
    (hq2 : ∀ L, Q L → Q (P3.act L d2).1 ∧ WrapOut (P3.act L d2).2) :
    Q ([d1, d2].foldl (fun r d => let s := run3.dutyStep 0 r.1 d; (s.1, r.2 ++ s.2))
      (nd, [])).1.st ∧
    ∀ o ∈ ([d1, d2].foldl (fun r d => let s := run3.dutyStep 0 r.1 d; (s.1, r.2 ++ s.2))
      (nd, [])).2, Wire.Forwarding o := by
  simp only [List.foldl_cons, List.foldl_nil]
  obtain ⟨q1, r1⟩ := dutyStep_wrap Q hQ nd d1 (fun _ => ⟨hq1, he1⟩) (fun hn => absurd h1 hn)
  obtain ⟨q2, r2⟩ := dutyStep_wrap Q hQ _ d2 (fun _ => hq2 _ q1) (fun hn => absurd h2 hn)
  refine ⟨q2, fun o ho => ?_⟩
  rcases List.mem_append.1 ho with ho | ho
  · rw [List.nil_append] at ho; exact r1 o ho
  · exact r2 o ho

theorem deliver_step (nd : Model.Node P3) (h : TInv nd.st) :
    Inv 4 true true (run3.deliver nd 0 wP 16).1.st ∧
      ∀ o ∈ (run3.deliver nd 0 wP 16).2, o.msg = .data .forwarded ∨ Wire.Forwarding o := by
  obtain ⟨hr1, hr2⟩ := receive_deliver' h
  have R := runDuties2 ⟨P3.process nd.st wP (digests run3.hash wP), nd.seen ++ [wP]⟩
    (.receive 16) .release (Inv 4 true true) (fun L o ds hL hw => hL.recordOwn_wrap hw ds)
    (by decide) (by decide) hr1 hr2 (fun L hL => hL.act_release)
  obtain ⟨g1, g2⟩ := releaseAll_inv _ _ R.1 (gossip_fwd R.1.relay)
  refine ⟨g1, fun o ho => ?_⟩
  rcases List.mem_append.1 ho with ho' | ho'
  · exact Or.inr (R.2 o ho')
  · obtain ⟨rl, -, rfl⟩ := gossip_fwd R.1.relay o (g2 o ho')
    exact Or.inl rfl

theorem ev0 : run3.events[0]? = some (.restart 0 16) := rfl
theorem ev1 : run3.events[1]? = some (.tick 0 16) := rfl
theorem ev2 : run3.events[2]? = some (.deliver 0 wP 16) := rfl
theorem evs_length : run3.events.length = 3 := rfl

theorem sb1 : run3.stateBefore 1 = Function.update run3.initWorld 0 ⟨L1, []⟩ := by
  rw [Run.stateBefore_succ run3 ev0]; rfl

theorem sb2 : run3.stateBefore 2 =
    Function.update (run3.stateBefore 1) 0 (run3.tick ⟨L1, []⟩ 0 16).1 := by
  rw [Run.stateBefore_succ run3 ev1, sb1]
  simp only [Run.step, Function.update_self]

theorem sb3 : run3.stateBefore 3 =
    Function.update (run3.stateBefore 2) 0 (run3.deliver (run3.stateBefore 2 0) 0 wP 16).1 := by
  rw [Run.stateBefore_succ run3 ev2]; rfl

theorem sb_other {v : V3} (hv : v ≠ 0) : ∀ i, run3.stateBefore i v = run3.initWorld v
  | 0 => rfl
  | 1 => by rw [sb1, Function.update_of_ne hv]
  | 2 => by rw [sb2, Function.update_of_ne hv, sb1, Function.update_of_ne hv]
  | i + 3 => by
    have : run3.stateBefore (i + 3) = run3.stateBefore 3 := by
      unfold Run.stateBefore
      rw [List.take_of_length_le (by rw [evs_length]; omega),
        List.take_of_length_le (by rw [evs_length])]
    rw [this, sb3, Function.update_of_ne hv, sb2, Function.update_of_ne hv, sb1,
      Function.update_of_ne hv]

theorem tinv2 : TInv (run3.stateBefore 2 0).st := by
  rw [sb2, Function.update_self]; exact tick_step.1

theorem inv3 : Inv 4 true true (run3.stateBefore 3 0).st := by
  rw [sb3, Function.update_self]; exact (deliver_step _ tinv2).1

theorem sb_late (i : Nat) : run3.stateBefore (i + 3) = run3.stateBefore 3 := by
  unfold Run.stateBefore
  rw [List.take_of_length_le (by rw [evs_length]; omega),
    List.take_of_length_le (by rw [evs_length])]

/-! ## The honest read at `16` -/

theorem path4 : refinedPath ((acBlocks 4).map Prod.fst) ⟨3, .pending⟩ =
    [(bG, .empty), (bB, .full), (bC, .pending)] := by
  rfl

/-- No block of a frame rooted at `C` has the genesis root. -/
theorem no_genesis_in_frame {as : List (FG.Att sp3.n)} {X : Blk}
    (hX : X ∈ (({ st4 with atts := as } : St).toFrame).tree) : X.root ≠ 0 := by
  intro h0
  obtain ⟨hmem, hanc⟩ := hX
  have hb : X = bG := by
    have e : (stk 4).blocks X.root = some X := hmem
    rw [h0, blocks_eq_k 4 le_rfl] at e
    exact (Option.some.inj e).symm
  subst hb
  rcases Relation.ReflTransGen.cases_tail hanc with he | ⟨c, -, hc⟩
  · have h3 : (0 : Nat) = 3 := congrArg Block.root he
    exact absurd h3 (by decide)
  · obtain ⟨-, -, hp⟩ := hc
    rw [show bG.parent = none from rfl] at hp
    cases hp

theorem extends_genesis {as : List (FG.Att sp3.n)} {x : Node}
    (h : Extends (({ st4 with atts := as } : St).toFrame) x ⟨0, .pending⟩) : x = ⟨0, .pending⟩ := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨c, -, hc⟩
  · exact he.symm
  · exfalso
    obtain ⟨B, -, -, hc⟩ := hc
    rcases hc with ⟨-, -, hne⟩ | ⟨-, C, hC, hCr, -⟩
    · exact hne rfl
    · exact no_genesis_in_frame hC hCr

open Classical in
theorem tip_of {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hn : ¬ ∃ x, Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x A.latestConfirmed) :
    AC.refinedTip sp A Φ t = ⟨Φ.F.root, .pending⟩ := by
  unfold AC.refinedTip Confirmation.deepest
  dsimp only
  rw [dite_eq_right (fun ⟨x, ⟨h1, h2, _⟩, _⟩ => hn ⟨x, h1, h2⟩)]
  rfl

theorem Inv.tip {L : Loc} (h : Inv 4 true true L) :
    AC.refinedTip (Family.params L) L.node.ac (Node.frame L.node) L.time = ⟨3, .pending⟩ := by
  obtain ⟨as, has⟩ := h.fg
  have hfr : Node.frame L.node = ({ st4 with atts := as } : St).toFrame := by
    change L.node.fg.toFrame = _; rw [has]; rfl
  refine (tip_of (sp := Family.params L) L.node.ac (Node.frame L.node) L.time ?_).trans ?_
  · rintro ⟨x, h1, h2⟩
    rw [h.lc] at h2
    rw [hfr] at h1 h2
    have hx := extends_genesis h2
    subst hx
    have := extends_genesis h1
    have h3 : (3 : Nat) = 0 := congrArg Node.root this
    exact absurd h3 (by decide)
  · rw [hfr]; rfl

theorem Inv.chain {L : Loc} (h : Inv 4 true true L) :
    (bB, Status.full) ∈ Family.chain L .confirmed := by
  change (bB, Status.full) ∈ refinedPath (L.node.ac.blocks.map Prod.fst)
    (AC.refinedTip (Family.params L) L.node.ac (Node.frame L.node) L.time)
  rw [h.tip, h.blocks, path4]
  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-! ## The counterexample -/

theorem endCut16 : ((epbsSystem ep3 V3).trace R3).endCut 16 = 3 :=
  Nat.findGreatest_eq (P := fun i => ((epbsSystem ep3 V3).trace R3).cutTime i ≤ 16)
    (show run3.cutTime 3 ≤ 16 from le_refl _)

theorem onChain3 : OnChain ep3 R3 .confirmed 0 16 bB .full := by
  unfold OnChain localAt
  rw [endCut16]
  exact inv3.chain

theorem honestRead3 : HonestRead R3 0 16 := by
  refine ⟨by decide, le_refl _, ?_, ?_⟩
  · change (0 : V3) ∉ ({1, 2} : Finset V3); decide
  intro u h1 h2
  have : u = 16 := le_antisymm h2 h1
  subst this
  change env3.awake 0 16 = true
  rw [awake0]; decide

theorem headFaultBound3 (s : Nat) : HeadFaultBound ep3 R3 s 2 R3.2.horizon := by
  unfold HeadFaultBound
  change 2 * ((({k0} : Finset (Fin N)).map (Equiv.refl V3).toEmbedding) ∩ {1, 2}).card <
    (({k0} : Finset (Fin N)).map (Equiv.refl V3).toEmbedding).card
  decide

theorem tallies_all (v : V3) (i : Nat) : (run3.stateBefore i v).st.node.ac.tallies = [] := by
  by_cases hv : v = 0
  · subst hv
    rcases i with _ | _ | _ | i
    · rfl
    · rw [sb1, Function.update_self]; exact inv_L1.tallies
    · exact tinv2.1.tallies
    · rw [sb_late]; exact inv3.tallies
  · rw [sb_other hv]; rfl

theorem talliesAt_nil (v : V3) (i : Nat) : Reads.talliesAt R3 v i = [] := by
  unfold Reads.talliesAt Reads.atCut
  change ((run3.stateBefore (i + 1) v).st.node.ac.tallies.take _).reverse = []
  rw [tallies_all]; simp

theorem releases_fwd {v : V3} {o : P3.Object} {t : Time} (h : run3.releases v o t) :
    o.msg = .data .forwarded ∨ Wire.Forwarding o := by
  obtain ⟨i, -, ho⟩ := h
  unfold Run.releasesAt at ho
  rcases i with _ | _ | _ | i
  · rw [ev0] at ho; cases ho
  · rw [ev1] at ho
    change o ∈ (run3.tick (run3.stateBefore 1 0) 0 16).2 at ho
    rw [sb1] at ho
    exact Or.inr (tick_step.2 o ho)
  · rw [ev2] at ho
    exact (deliver_step _ tinv2).2 o ho
  · have e : run3.events[i + 3]? = none := by
      rw [List.getElem?_eq_none_iff, evs_length]; omega
    rw [e] at ho; cases ho

/-- Admissibility without sample soundness: the two oracles and R. -/
def AdmissibleNoSampleSound (r : (epbsSystem ep3 V3).Run) (avail : PayloadId → Time → Prop) :
    Prop :=
  PtcOracle r avail ∧ HeadOracle r avail ∧ ServiceR r avail

/-- G5(a) with the M1 C1 fault bound, over admissibility without sample soundness. -/
def ConfirmedFullAncestorsAvailableNoSampleSound : Prop := ∀ r avail,
  (epbsSystem ep3 V3).Valid r → ¬ (epbsSystem ep3 V3).Excuse r → AdmissibleNoSampleSound r avail →
  (∀ s : Nat, 4*r.1.ΔAC*s ≤ r.2.horizon → HeadFaultBound ep3 r s 2 r.2.horizon) →
    ∀ v t b, HonestRead r v t → OnChain ep3 r .confirmed v t b .full → avail (payloadId b) t

theorem admissible3 : AdmissibleNoSampleSound R3 (fun _ _ => False) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ h _ _ => h, fun _ _ _ _ _ _ _ h => h.elim⟩
  · intro v i _ q hq; rw [talliesAt_nil] at hq; cases hq
  · intro v i _ q hq; rw [talliesAt_nil] at hq; cases hq
  · intro v B P o t _ _ _ hrel hm _
    rcases releases_fwd hrel with h | ⟨_, h | ⟨_, h⟩⟩ <;>
      exact absurd (h.symm.trans hm) (by intro h; cases h)

/-- **G5(a) needs sample soundness**: with the M1 C1 fault bound but without `SampleSound` it is
false. A faulty FG supermajority (validators `1` and `2` of three) finalizes block `C`, which binds
the FULL status of a self-built `B` whose payload is never available, while every C1 committee is
the honest validator `0` (so the C1 fault bound holds). Validator `0` wakes at `16`, receives the
blocks, the faulty builder's envelope and an injected sample of `B`, and its confirmed chain
contains `(B, FULL)`. Nothing in `Valid`, `¬Excuse`, the oracles or R bounds FG faults or injected
samples. -/
theorem confirmedFullAncestorsAvailable_needs_sampleSound :
    ¬ ConfirmedFullAncestorsAvailableNoSampleSound := by
  intro h
  exact h R3 (fun _ _ => False) run3_valid run3_noExcuse admissible3
    (fun s _ => headFaultBound3 s) 0 16 bB honestRead3 onChain3

/-- The run violates sample soundness for the false availability predicate: the honest reader
holds the injected sample at the final cut. -/
theorem sampleSound3_fails : ¬ SampleSound R3 (fun _ _ => False) := by
  intro h
  refine h 0 3 (le_refl _) ?_ oId 16 ?_
  · change (0 : V3) ∉ ({1, 2} : Finset V3); decide
  · change (oId, (16 : Time)) ∈ (run3.stateBefore 3 0).st.node.ac.observations
    rw [inv3.obs]; exact List.mem_singleton_self _

/-- The trace violates both candidate FG fault premises: two of three validators are faulty at
the horizon, so neither `3 f < n` nor `f < q` (that is `3 f < 2 n`) holds. -/
theorem run3_violates_fg_fault_bounds :
    ¬ 3 * (R3.2.point.faultyAt R3.2.horizon).card < Fintype.card V3 ∧
      ¬ 3 * (R3.2.point.faultyAt R3.2.horizon).card < 2 * Fintype.card V3 := by
  change ¬ 3 * ({1, 2} : Finset V3).card < 3 ∧ ¬ 3 * ({1, 2} : Finset V3).card < 2 * 3
  decide

end Consensus.EpbsGoldilocks.G5Rejection
