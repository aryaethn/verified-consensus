module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.WaitingRun

@[expose] public section

/-! # The waiting-builder run: the builder's node

Validator `1` restarts at `2`, so its AC is not joined at `2` and every AC call only records what
it receives (`G5Rejection.onMessage_idle` and its siblings). Its AC blocks stay genesis alone, so
`release` has no candidate and records no check (`Q.release`). The item it receives does not carry
its bid, so the item is not admitted. Its tick releases `oBid` (`tick_releases`); every object it
releases or receives carries no HEAD vote (`NoHead`). -/

namespace Consensus.EpbsGoldilocks.MultiNode.Waiting

open Goldilocks Model G5Rejection

noncomputable abbrev Loc := Family.Local epW pubW
noncomputable abbrev spW : Goldilocks.AC.ACParams := clock epW pubW (by decide)
noncomputable abbrev acW : NodeAC spW.toParams := epbsAC spW
abbrev BlkW := NodeBlock spW.toParams (Header spW.n)
noncomputable abbrev GW : BlkW := spW.toParams.genesisBlock acW.genesisPayload

theorem eraseBlock_GW : eraseBlock GW = GW := rfl

/-- No part of the object is a HEAD vote. -/
def NoHead (o : Obj) : Prop := ∀ x ∈ o.parts, ∀ a, x.msg ≠ .data (.ac (.head a))

/-- The objects the builder may relay. -/
def Relayable (o : Obj) : Prop := o = oBid ∨ o = oItem

theorem Relayable.noHead {o : Obj} (h : Relayable o) : NoHead o := by
  rcases h with rfl | rfl <;> intro x hx a hm <;>
    rcases List.mem_singleton.1 hx with rfl <;> cases hm

/-- The builder's state between its handlers. -/
structure Q (L : Loc) : Prop where
  key : L.key = k1
  time : L.time = 2
  fg : L.node.fg = Store.init acW.genesisPayload
  blocks : L.node.ac.blocks = [(GW, 0)]
  rt : L.node.ac.restartTime = ((2 : Time) : WithBot Time)
  inp : L.node.ac.input = Blocks.encodeTxs []
  checks : L.releaseChecks = []
  pending : L.pending = []
  inbox : L.inbox = []
  outbox : L.outbox = []
  relay : ∀ x ∈ L.relay, Relayable x
  fwd : ∀ f ∈ L.forwards, ∀ x ∈ f.2.2, NoHead x
  wrp : ∀ w ∈ L.wrappers, NoHead w.2

theorem Q.noteProposals {L : Loc} (h : Q L) (os : List Obj) (ds : List (Wire.Item NW × Nat)) :
    Q (Family.noteProposals L os ds) := {h with key := h.key}

theorem slot2 : spW.slot 2 = 0 := by decide

theorem Q.notJoined {L : Loc} (h : Q L) : ¬ AC.joined (Family.params L) L.node.ac L.time := by
  unfold AC.joined
  rw [h.rt, h.time, WithBot.coe_le_coe]
  change ¬ (2 : Int) ≤ 4 * 1 * (((spW.slot 2 : Nat) : Int) - 1)
  rw [slot2]; decide

theorem eraseState_of {A : State spW.n} (h : A.blocks = [(GW, 0)]) : eraseState A = A := by
  cases A; simp only [eraseState] at h ⊢; subst h; rfl

theorem Q.erase {L : Loc} (h : Q L) : eraseState L.node.ac = L.node.ac := eraseState_of h.blocks

theorem Q.transition {L : Loc} (h : Q L) {st : NodeState (epbsAC (Family.params L))}
    {cuts : List (Cut (epbsAC (Family.params L)))}
    (hfg : st.fg = Store.init acW.genesisPayload) (hb : st.ac.blocks = [(GW, 0)])
    (hrt : st.ac.restartTime = ((2 : Time) : WithBot Time))
    (hin : st.ac.input = Blocks.encodeTxs []) (hem : ∀ l, Cut.ac l ∈ cuts → l.emits = []) :
    Q (Family.transition L (st, cuts)) where
  key := h.key
  time := h.time
  fg := hfg
  blocks := hb
  rt := hrt
  inp := hin
  checks := h.checks
  pending := h.pending
  inbox := h.inbox
  outbox := by
    simp only [Family.transition, h.outbox, List.nil_append, List.flatMap_eq_nil_iff]
    intro c hc
    cases c with
    | fg _ => rfl
    | ac l => simp [hem l hc]
  relay := h.relay
  fwd := h.fwd
  wrp := h.wrp

/-- A wrapper over objects without a HEAD has none. -/
theorem noHead_wrap {a : Auth NW Role} {b : Wire.Body NW} (hb : ∀ x, b ≠ .ac (.head x))
    {cs : List Obj} (hcs : ∀ c ∈ cs, NoHead c) : NoHead (Obj.mk a (.data b) cs) := by
  intro x hx y hy
  rw [Obj.parts_eq] at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hb y (Model.Msg.data.inj hy)
  · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact hcs c hc x hx y hy

/-- Queueing forwarding wrappers of a call without emissions over a HEAD-free object. -/
theorem Q.publish {L : Loc} {origin : Option Obj}
    {r : NodeState (epbsAC (Family.params L)) × List (Cut (epbsAC (Family.params L)))}
    (h : Q (Family.transition L r)) (ho : ∀ x, origin = some x → NoHead x)
    (hem : ∀ l, Cut.ac l ∈ r.2 → l.emits = []) : Q (Family.publish L origin r) :=
  have hc := Family.publish_closed L origin r NoHead
    (fun _ _ hp => noHead_wrap (fun _ h => by cases h) hp) h.wrp h.fwd ho
    (fun l hl e he => by rw [hem l hl] at he; cases he)
  { h with fwd := hc.2, wrp := hc.1 }

theorem receive_blocks_rt {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time)
    (m : Message sp.n) : (AC.receive sp A t m).blocks = A.blocks ∧
      (AC.receive sp A t m).restartTime = A.restartTime ∧
        (AC.receive sp A t m).input = A.input := by
  classical
  cases m <;> simp only [AC.receive] <;> (try split_ifs) <;> simp

/-- An AC message only records it. -/
theorem Q.message {L : Loc} (h : Q L) (m : Message spW.n) {origin : Option Obj}
    (ho : ∀ x, origin = some x → NoHead x) :
    Q (Family.publish L origin (Node.onMessage L.key L.node L.time m)) := by
  have hj := h.notJoined
  have hs : (epbsAC (Family.params L)).step L.key L.node.ac (Node.frame L.node) L.time
      (.message m) = (AC.receive _ (eraseState L.node.ac) L.time m, []) :=
    onMessage_idle hj _ _ _
  have hem : ∀ l, Cut.ac l ∈ (Node.onMessage L.key L.node L.time m).2 → l.emits = [] := by
    intro l hl
    unfold Node.onMessage Node.acCall at hl
    dsimp only at hl
    rw [hs] at hl
    simp only [List.mem_singleton, Cut.ac.injEq] at hl; subst hl; rfl
  refine Q.publish ?_ ho hem
  unfold Node.onMessage Node.acCall
  dsimp only
  rw [hs, h.erase]
  have hrb := receive_blocks_rt (sp := Family.params L) L.node.ac L.time m
  exact h.transition h.fg (hrb.1.trans h.blocks) (hrb.2.1.trans h.rt) (hrb.2.2.trans h.inp)
    (fun l hl => by
    simp only [List.mem_singleton, Cut.ac.injEq] at hl; subst hl; rfl)

theorem Q.release {L : Loc} (h : Q L) : Family.release L = L := by
  classical
  have hc : ((L.node.ac.blocks.map Prod.fst).filter fun B =>
      B.acPayload.bid.builder == L.key && B.slot == (Family.params L).slot L.time &&
        B.parent.isSome) = [] := by
    rw [h.blocks]; simp [show GW.parent = none from rfl]
  unfold Family.release
  simp only [hc, List.map_nil, List.reverse_nil, List.nil_append]
  split
  · rfl
  · rename_i B hB
    split at hB
    · cases hB
    · rw [List.find?_nil] at hB; cases hB

theorem retry_nil {L : Loc} (h : L.pending = []) (k : Nat) : Family.retry k L = L := by
  cases k with
  | zero => rfl
  | succ k => unfold Family.retry; rw [h]; rfl

theorem ite_of_not {α : Type} {c : Prop} [Decidable c] {a b : α} {P : α → Prop} (hc : ¬c)
    (hb : P b) : P (if c then a else b) := by rw [ite_eq_right hc]; exact hb

def preL (L : Loc) (o : Obj) : Loc :=
  { L with seen := o :: L.seen, relay := if o.auth = .none then L.relay else o :: L.relay }

theorem Q.pre {L : Loc} (h : Q L) {o : Obj} (ho : o.auth = .none ∨ Relayable o) : Q (preL L o) :=
  { h with
    relay := fun x hx => by
      simp only [preL] at hx
      split at hx
      · exact h.relay x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ho.resolve_left ‹_›
        · exact h.relay x hx }

theorem Q.ingest_bid {L : Loc} (h : Q L) (ds : List (Wire.Item NW × Nat)) :
    Q (Family.ingest L oBid ds) := by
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
  have hp := h.pre (o := oBid) (Or.inr (Or.inl rfl))
  dsimp only [oBid, Obj.msg]
  have ha : Wire.authentic oBid (.bid bidW) := rfl
  simp only [show Obj.mk (.signed k1 .builder) (.data (.ac (.bid bidW))) [] = oBid from rfl, ha,
    ↓reduceIte]
  exact hp.message _ (fun x hx => by
    cases hx; exact Relayable.noHead (Or.inl rfl))

theorem Q.ingest_fwd {L : Loc} (h : Q L) {o : Obj} (hm : o.msg = .data .forwarded)
    (ha : o.auth = .none) (ds : List (Wire.Item NW × Nat)) : Q (Family.ingest L o ds) := by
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
  have hp := h.pre (Or.inl ha)
  dsimp only
  simp only [hm]
  convert hp using 2 <;> simp [preL, ha]

theorem Q.ingest_item {L : Loc} (h : Q L) (ds : List (Wire.Item NW × Nat)) :
    Q (Family.ingest L oItem ds) := by
  classical
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · rename_i hm
    obtain ⟨i, hi, hm⟩ := hm
    cases hi
    rw [h.fg, show (Store.init acW.genesisPayload).blocks (Wire.parentRoot epW.genesisRoot
      itW.parent) = some GW from rfl] at hm
    exact absurd hm.1 (by simp [itW])
  have hp := h.pre (o := oItem) (Or.inr (Or.inr rfl))
  dsimp only [oItem, Obj.msg, Obj.auth]
  split
  · rename_i k s digest hk hd
    obtain ⟨rfl, rfl⟩ : k0 = k ∧ (1 : Nat) = s := by cases hk; exact ⟨rfl, rfl⟩
    refine ite_of_not (P := Q) (fun hc => ?_) ?_
    · obtain ⟨-, -, -, -, -, hb⟩ := hc
      rcases hb with hb | ⟨x, hx, hxm, -⟩
      · exact absurd hb (by decide)
      · rcases List.mem_singleton.1 hx with rfl
        cases hxm
    · convert hp using 2 <;> simp only [preL] <;> rfl
  · convert hp using 2 <;> simp only [preL] <;> rfl

/-- What the builder may ingest: its bid, the item, unsigned gossip. -/
def Ok (o : Obj) : Prop := o = oBid ∨ o = oItem ∨ (o.msg = .data .forwarded ∧ o.auth = .none)

theorem Q.ingest_ok {L : Loc} (h : Q L) {o : Obj} (ho : Ok o) (ds : List (Wire.Item NW × Nat)) :
    Q (Family.ingest L o ds) := by
  rcases ho with rfl | rfl | ⟨hm, ha⟩
  · exact h.ingest_bid ds
  · exact h.ingest_item ds
  · exact h.ingest_fwd hm ha ds

theorem Q.process {L : Loc} (h : Q L) {o : Obj} (ho : ∀ x ∈ o.parts, Ok x)
    (ds : List (Wire.Item NW × Nat)) : Q (Family.process L o ds) := by
  unfold Family.process
  suffices ∀ (l : List Obj) (u : Loc), (∀ x ∈ l, Ok x) → Q u →
      Q (l.foldl (fun u x => let v := Family.release (Family.ingest u x ds)
        Family.retry v.pending.length v) u) from
    this _ _ (fun x hx => ho x (List.mem_reverse.1 hx)) (h.noteProposals _ _)
  intro l
  induction l with
  | nil => intro u _ hu; exact hu
  | cons x l ih =>
    intro u hl hu
    have hv := hu.ingest_ok (hl x List.mem_cons_self) ds
    apply ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simp only [hv.release, hv.pending, List.length_nil, Family.retry]
    exact hv

theorem Q.recordOwn {L : Loc} (h : Q L) {o : Obj} (ho : ∀ x ∈ o.parts, Ok x)
    (hm : ∀ e, o.msg ≠ .data (.ac (.envelope e))) (ds : List (Wire.Item NW × Nat)) :
    Q (Family.recordOwn L o ds) := by
  let V := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hv := (h.noteProposals [o] ds).ingest_ok (ho o (Obj.Contains.refl o)) ds
  have hU : Q (Family.retry (if L.atTick then 0 else V.pending.length) V) := by
    change Q (Family.retry (if L.atTick then 0 else (Family.release _).pending.length)
      (Family.release _))
    simp only [hv.release, hv.pending, List.length_nil, ite_self, Family.retry]
    exact hv
  unfold Family.recordOwn
  dsimp only
  split
  · rename_i e he; exact absurd he (hm e)
  · exact hU

theorem Q.flush {L : Loc} (h : Q L) : Q { L with outbox := [], forwards := [] } :=
  { h with outbox := rfl, fwd := fun _ hf => by cases hf }

/-- A duty's candidates: only signed forwarding wrappers over HEAD-free objects. -/
def OutW (cs : List (Family.Candidate NW)) : Prop :=
  ∀ c ∈ cs, ∃ f : Family.Forward NW, c = Family.forwardCandidate f ∧ ∀ x ∈ f.2.2, NoHead x

theorem Q.drain {U : Loc} (h : Q U) :
    OutW (U.outbox ++ U.forwards.map Family.forwardCandidate) := by
  intro c hc
  rw [h.outbox, List.nil_append] at hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
  exact ⟨f, rfl, h.fwd f hf⟩

theorem Q.act_tick {L : Loc} (h : Q L) :
    Q (Family.act L (.tick 2)).1 ∧ OutW (Family.act L (.tick 2)).2 := by
  have hj := h.notJoined
  rw [h.time] at hj
  have hs : (epbsAC (Family.params L)).step L.key L.node.ac (Node.frame L.node) 2 .tick =
      (eraseState L.node.ac, []) := onTick_idle hj _ _
  unfold Family.act Node.acCall
  dsimp only
  rw [hs, h.erase]
  have ht : Q (Family.transition L ({ L.node with ac := L.node.ac },
      [Cut.ac ⟨.tick, Node.frame L.node, []⟩])) :=
    h.transition h.fg h.blocks h.rt h.inp (fun l hl => by
      simp only [List.mem_singleton, Cut.ac.injEq] at hl; subst hl; rfl)
  have ht' := ht.publish (origin := none) (fun _ h => by cases h) (fun l hl => by
    simp only [List.mem_singleton, Cut.ac.injEq] at hl; subst hl; rfl)
  exact ⟨ht'.flush, ht'.drain⟩

theorem Q.act_receive {L : Loc} (h : Q L) :
    Q (Family.act L (.receive 2)).1 ∧ OutW (Family.act L (.receive 2)).2 := by
  unfold Family.act
  dsimp only
  rw [h.inbox]
  have h' : Q { L with time := 2, inbox := [] } := { h with time := rfl, inbox := rfl }
  exact ⟨h'.flush, h'.drain⟩

theorem Q.act_release {L : Loc} (h : Q L) :
    Q (Family.act L .release).1 ∧ OutW (Family.act L .release).2 := by
  unfold Family.act
  dsimp only
  rw [h.release]
  exact ⟨h.flush, h.drain⟩

/-- Every time is public at `Δ = 1`. -/
theorem attest_public_one (L : Loc) : (Family.params L).toParams.IsPublic L.time :=
  ⟨L.time, (one_mul _).symm⟩

theorem Q.act_attest {L : Loc} (h : Q L) :
    Q (Family.act L .attest).1 ∧ OutW (Family.act L .attest).2 := by
  have hj := h.notJoined
  have hs : (epbsAC (Family.params L)).toFG L.node.ac (Node.frame L.node) L.time =
      (eraseState L.node.ac, none) := toFG_idle hj _
  rw [Family.act_attest_of_public L (attest_public_one L)]
  unfold Node.acToFG
  dsimp only
  rw [hs, h.erase]
  exact ⟨h, fun _ hc => by cases hc⟩

theorem Q.act_offer {L : Loc} (h : Q L) :
    Q (Family.act L (.offer 1)).1 ∧
      (Family.act L (.offer 1)).2 = [(.data (.ac (.bid bidW)), [])] := by
  have hb : (⟨1, L.key, L.node.ac.input, epW.bidValue L.key.val⟩ : Bid NW) = bidW := by
    rw [h.key, h.inp]; rfl
  unfold Family.act
  dsimp only
  rw [ite_eq_left (show epW.bidValue L.key.val ≤ epW.collateral L.key.val from le_rfl)]
  dsimp only
  rw [hb]
  exact ⟨{ h with }, rfl⟩

/-! ## The engine steps of the builder -/

theorem mem_partsList_iff {y : Obj} :
    ∀ {cs : List Obj}, y ∈ Obj.parts.partsList cs → ∃ c ∈ cs, y ∈ c.parts
  | [], h => by cases h
  | c :: cs, h => by
    rcases List.mem_append.1 h with h | h
    · exact ⟨c, List.mem_cons_self .., h⟩
    · obtain ⟨d, hd, hy⟩ := mem_partsList_iff h
      exact ⟨d, List.mem_cons_of_mem _ hd, hy⟩

theorem Relayable.parts {o : Obj} (h : Relayable o) : ∀ x ∈ o.parts, x = o := by
  rcases h with rfl | rfl <;> intro x hx <;> exact List.mem_singleton.1 hx

/-- A gossip object over relayable objects. -/
def Fwd (o : Obj) : Prop :=
  ∃ rl : List Obj, (∀ x ∈ rl, Relayable x) ∧ o = .mk .none (.data .forwarded) rl

theorem Fwd.ok {o : Obj} (h : Fwd o) : ∀ x ∈ o.parts, Ok x := by
  obtain ⟨rl, hrl, rfl⟩ := h
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨c, hc, hxc⟩ := mem_partsList_iff hx
    have hR := hrl c hc
    rw [hR.parts x hxc]
    rcases hR with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

theorem Fwd.noHead {o : Obj} (h : Fwd o) : NoHead o := by
  intro x hx a hm
  rcases h.ok x hx with rfl | rfl | ⟨hf, -⟩
  · cases hm
  · cases hm
  · rw [hf] at hm; cases hm

theorem oBid_ok : ∀ x ∈ oBid.parts, Ok x := by
  intro x hx; rw [List.mem_singleton.1 hx]; exact Or.inl rfl

theorem gossip_fwd {st : Loc} (h : Q st) : ∀ c ∈ gossipCandidates PW st 2, Fwd c := by
  intro c hc
  unfold gossipCandidates at hc
  change c ∈ (if st.relay.isEmpty then [] else [(_, st.relay)]).map _ at hc
  split at hc
  · cases hc
  · obtain ⟨mc, hmc, rfl⟩ := List.mem_map.1 hc
    rw [List.mem_singleton.1 hmc]
    exact ⟨st.relay, h.relay, rfl⟩

/-- Releasing gossip keeps the builder's state and releases only gossip. -/
theorem releaseAll_fwd : ∀ (cs : List Obj) (nd : Model.Node PW), Q nd.st → (∀ c ∈ cs, Fwd c) →
    Q (releaseAll PW hashW k1 nd cs).1.st ∧ ∀ o ∈ (releaseAll PW hashW k1 nd cs).2, o ∈ cs
  | [], nd, h, _ => ⟨h, fun _ ho => by cases ho⟩
  | c :: cs, nd, h, hcs => by
    have hc := hcs c List.mem_cons_self
    have hcs' := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    simp only [Consensus.Model.releaseAll]
    split
    · obtain ⟨rl, -, rfl⟩ := hc
      have h' : Q (PW.recordOwn nd.st (.mk .none (.data .forwarded) rl)
          (digests hashW (.mk .none (.data .forwarded) rl))) :=
        h.recordOwn (hcs _ List.mem_cons_self).ok (fun e he => by cases he) _
      obtain ⟨h1, h2⟩ := releaseAll_fwd cs ⟨_, nd.seen ++ [.mk .none (.data .forwarded) rl]⟩ h' hcs'
      refine ⟨h1, fun o ho => ?_⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h2 o ho)
    · obtain ⟨h1, h2⟩ := releaseAll_fwd cs nd h hcs'
      exact ⟨h1, fun o ho => List.mem_cons_of_mem _ (h2 o ho)⟩

theorem ownKey1 : runW.ownKey 1 = k1 := rfl

theorem sel_univ (d : PW.Duty) (hd : PW.role d = .builder ∨ PW.role d = .localDuty ∨
    PW.role d = .fg) : runW.ownKey 1 ∈ runW.sel (PW.role d) := by
  rcases hd with h | h | h <;> rw [h] <;> exact Finset.mem_univ _

theorem dutyStep_offer (nd : Model.Node PW) (h : Q nd.st) :
    Q (runW.dutyStep 1 nd (.offer 1)).1.st ∧ (runW.dutyStep 1 nd (.offer 1)).2 = [oBid] := by
  obtain ⟨h1, h2⟩ := h.act_offer
  unfold Run.dutyStep
  rw [ite_eq_left (sel_univ (.offer 1) (Or.inl rfl))]
  change Q (releaseAll PW hashW (runW.ownKey 1) ⟨(Family.act nd.st (.offer 1)).1, nd.seen⟩
      (runW.signedCandidate 1 (.offer 1) (Family.act nd.st (.offer 1)).2)).1.st ∧
    (releaseAll PW hashW (runW.ownKey 1) ⟨(Family.act nd.st (.offer 1)).1, nd.seen⟩
      (runW.signedCandidate 1 (.offer 1) (Family.act nd.st (.offer 1)).2)).2 = [oBid]
  rw [h2]
  have hs : runW.signedCandidate 1 (.offer 1) [(.data (.ac (.bid bidW)), [])] = [oBid] := by
    unfold Run.signedCandidate
    rw [ite_eq_left (sel_univ (.offer 1) (Or.inl rfl))]
    simp only [List.filterMap_cons, List.filterMap_nil]
    split
    · rename_i hh; split at hh
      · cases hh
      · exact absurd (Finset.mem_univ _) ‹_›
    · rename_i hh; split at hh
      · cases hh; rfl
      · cases hh
  erw [hs]
  simp only [Consensus.Model.releaseAll]
  rw [ite_eq_left (by rfl)]
  exact ⟨h1.recordOwn oBid_ok (fun e he => by cases he) _, rfl⟩

/-- The builder's duties at `2`. -/
def Duty2 (d : PW.Duty) : Prop :=
  d = .tick 2 ∨ d = .offer 1 ∨ d = .receive 2 ∨ d = .release ∨ d = .attest ∨ d = .retry

/-- A signed forwarding wrapper the builder releases: no HEAD inside. -/
def SW (o : Obj) : Prop := Wire.Forwarding o ∧ NoHead o

theorem Q.recordOwn_wrap {L : Loc} (h : Q L) {o : Obj} (hw : Wire.Forwarding o)
    (ds : List (Wire.Item NW × Nat)) : Q (Family.recordOwn L o ds) := by
  rw [Family.recordOwn_of_forwarding L hw]
  have hv := h.noteProposals [o] ds
  rw [hv.release, hv.pending, List.length_nil, ite_self, Family.retry]
  exact hv

/-- A selected duty whose candidates are wrappers releases only wrappers. -/
theorem dutyStep_wrap (nd : Model.Node PW) (d : PW.Duty)
    (hs : runW.ownKey 1 ∈ runW.sel (PW.role d)) (hq : Q (PW.act nd.st d).1)
    (he : OutW (PW.act nd.st d).2) :
    Q (runW.dutyStep 1 nd d).1.st ∧ ∀ o ∈ (runW.dutyStep 1 nd d).2, SW o := by
  unfold Run.dutyStep
  rw [ite_eq_left hs]
  dsimp only
  have hc : ∀ o ∈ runW.signedCandidate 1 d (PW.act nd.st d).2, SW o := by
    intro o ho
    obtain ⟨m, cs, hm, -, -, rfl⟩ := runW.mem_signedCandidate.1 ho
    obtain ⟨f, hf, hfc⟩ := he _ hm
    have hm' : m = (Family.forwardCandidate f).1 := congrArg Prod.fst hf
    have hcs : cs = f.2.2 := by
      rw [show cs = (Family.forwardCandidate f).2 from congrArg Prod.snd hf]
      obtain ⟨t, _ | x, cs'⟩ := f <;> rfl
    subst hcs
    obtain ⟨t, ht | ⟨x, ht⟩⟩ := Family.forwardCandidate_msg f <;> rw [hm'.trans ht]
    · exact ⟨⟨t, Or.inl rfl⟩, noHead_wrap (fun _ h => by cases h) hfc⟩
    · exact ⟨⟨t, Or.inr ⟨x, rfl⟩⟩, noHead_wrap (fun _ h => by cases h) hfc⟩
  exact ⟨Consensus.Model.releaseAll_invariant Q _ _ _ _
      (fun s o hs ho (hQs : Q s) => hQs.recordOwn_wrap
        (hc o (Consensus.Model.releaseAll_subset _ _ _ _ o ho)).1 hs) hq,
    fun o ho => hc o (Consensus.Model.releaseAll_subset _ _ _ _ o ho)⟩

theorem dutyStep_Q (nd : Model.Node PW) (h : Q nd.st) {d : PW.Duty} (hd : Duty2 d) :
    Q (runW.dutyStep 1 nd d).1.st ∧ (∀ o ∈ (runW.dutyStep 1 nd d).2, o = oBid ∨ SW o) ∧
      (d = .offer 1 → oBid ∈ (runW.dutyStep 1 nd d).2) := by
  have quiet : ∀ (hr : PW.role d = .builder ∨ PW.role d = .localDuty ∨ PW.role d = .fg),
      Q (PW.act nd.st d).1 → OutW (PW.act nd.st d).2 → (d = .offer 1 → False) →
      Q (runW.dutyStep 1 nd d).1.st ∧ (∀ o ∈ (runW.dutyStep 1 nd d).2, o = oBid ∨ SW o) ∧
        (d = .offer 1 → oBid ∈ (runW.dutyStep 1 nd d).2) := by
    intro hr hq he hn
    obtain ⟨h1, h2⟩ := dutyStep_wrap nd d (sel_univ d hr) hq he
    exact ⟨h1, fun o ho => Or.inr (h2 o ho), fun hh => (hn hh).elim⟩
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact quiet (Or.inr (Or.inl rfl)) h.act_tick.1 h.act_tick.2 (fun hh => by cases hh)
  · obtain ⟨h1, h2⟩ := dutyStep_offer nd h
    rw [h2]
    exact ⟨h1, fun o ho => Or.inl (List.mem_singleton.1 ho), fun _ => List.mem_singleton_self _⟩
  · exact quiet (Or.inr (Or.inl rfl)) h.act_receive.1 h.act_receive.2 (fun hh => by cases hh)
  · exact quiet (Or.inl rfl) h.act_release.1 h.act_release.2 (fun hh => by cases hh)
  · exact quiet (Or.inr (Or.inr rfl)) h.act_attest.1 h.act_attest.2 (fun hh => by cases hh)
  · have he : Family.retry nd.st.pending.length nd.st = nd.st := by rw [h.pending]; rfl
    apply quiet (Or.inr (Or.inl rfl)) _ _ (fun hh => by cases hh)
    · change Q {Family.retry nd.st.pending.length nd.st with outbox := [], forwards := []}
      rw [he]; exact h.flush
    · change OutW ((Family.retry nd.st.pending.length nd.st).outbox ++
        (Family.retry nd.st.pending.length nd.st).forwards.map Family.forwardCandidate)
      rw [he]; exact h.drain

theorem runDuties_Q : ∀ (ds : List PW.Duty) (nd : Model.Node PW) (acc : List PW.Object),
    (∀ d ∈ ds, Duty2 d) → Q nd.st →
    let r := ds.foldl (fun r d => let s := runW.dutyStep 1 r.1 d; (s.1, r.2 ++ s.2)) (nd, acc)
    Q r.1.st ∧ (∀ o ∈ r.2, o ∈ acc ∨ o = oBid ∨ SW o) ∧ (∀ o ∈ acc, o ∈ r.2) ∧
      ((Duty.offer 1 : PW.Duty) ∈ ds → oBid ∈ r.2)
  | [], nd, acc, _, h => ⟨h, fun o ho => Or.inl ho, fun _ ho => ho, fun hh => by cases hh⟩
  | d :: ds, nd, acc, hds, h => by
    simp only [List.foldl_cons]
    obtain ⟨q1, r1, o1⟩ := dutyStep_Q nd h (hds d List.mem_cons_self)
    obtain ⟨q2, r2, a2, o2⟩ := runDuties_Q ds (runW.dutyStep 1 nd d).1
      (acc ++ (runW.dutyStep 1 nd d).2) (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) q1
    refine ⟨q2, fun o ho => ?_, fun o ho => a2 o (List.mem_append_left _ ho), fun hh => ?_⟩
    · rcases r2 o ho with ho | ho
      · rcases List.mem_append.1 ho with ho | ho
        · exact Or.inl ho
        · exact Or.inr (r1 o ho)
      · exact Or.inr ho
    · rcases List.mem_cons.1 hh with hh | hh
      · exact a2 _ (List.mem_append_right _ (o1 hh.symm))
      · exact o2 hh

theorem duties2 : PW.duties 2 = [.tick 2, .offer 1, .receive 2, .release, .attest, .retry] := by
  change [Duty.tick 2] ++ (if (2 : Int) > 0 ∧ (2 : Int) % (4 * 1) = 0 then
      [Duty.propose ((2 : Int) / (4 * 1)).toNat] else []) ++
    (if (2 : Int) % (4 * 1) = 2 * 1 then [Duty.offer (((2 : Int) / (4 * 1)).toNat + 1)]
      else []) ++
    [.receive 2, .release, .attest, .retry] = _
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  rfl

/-- The builder's tick at `2`: its only signed release is its bid, then it gossips. -/
theorem tick_step (nd : Model.Node PW) (h : Q (PW.clock nd.st 2 (mempool runW.inbox 1 2))) :
    Q (runW.tick nd 1 2).1.st ∧ oBid ∈ (runW.tick nd 1 2).2 ∧
      ∀ o ∈ (runW.tick nd 1 2).2, o = oBid ∨ Fwd o ∨ SW o := by
  unfold Run.tick
  rw [ite_eq_left (show envW.awake 1 2 = true from rfl)]
  dsimp only
  unfold Run.runDuties
  obtain ⟨q, r, -, o⟩ := runDuties_Q (PW.duties 2)
    ⟨PW.clock nd.st 2 (mempool runW.inbox 1 2), nd.seen⟩ [] (by
      rw [duties2]; intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Or.inl rfl
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Or.inr (Or.inl rfl)
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Or.inr (Or.inr (Or.inl rfl))
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_singleton.1 hd)))))) h
  obtain ⟨g1, g2⟩ := releaseAll_fwd _ _ q (gossip_fwd q)
  have hoff : (Duty.offer 1 : PW.Duty) ∈ PW.duties 2 := by
    rw [duties2]; exact List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨g1, List.mem_append_left _ (o hoff), fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · rcases r x hx with hx | hx | hx
    · cases hx
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)
  · exact Or.inr (Or.inl (gossip_fwd q x (g2 x hx)))

theorem receive_item {L : Loc} (h : Q L) (ds : List (Wire.Item NW × Nat)) :
    Q (PW.act (PW.process L oItemP ds) (.receive 2)).1 ∧
      OutW (PW.act (PW.process L oItemP ds) (.receive 2)).2 := by
  change Q (Family.act { L with atTick := false, relay := [], inbox := L.inbox ++ [(oItem, ds)] }
      (.receive 2)).1 ∧
    OutW (Family.act { L with atTick := false, relay := [], inbox := L.inbox ++ [(oItem, ds)] }
      (.receive 2)).2
  rw [h.inbox, List.nil_append]
  have h0 : Q ({ L with atTick := false, relay := [], inbox := [], time := 2 } : Loc) :=
    { h with relay := fun _ hx => (by cases hx), inbox := rfl, time := rfl }
  have hU := h0.process (o := oItem) (fun x hx => by
    rw [List.mem_singleton.1 hx]; exact Or.inr (Or.inl rfl)) ds
  unfold Family.act
  simp only [List.foldl_cons, List.foldl_nil]
  exact ⟨hU.flush, hU.drain⟩

theorem runDuties2 (nd : Model.Node PW) (d1 d2 : PW.Duty)
    (h1 : runW.ownKey 1 ∈ runW.sel (PW.role d1)) (h2 : runW.ownKey 1 ∈ runW.sel (PW.role d2))
    (hq1 : Q (PW.act nd.st d1).1) (he1 : OutW (PW.act nd.st d1).2)
    (hq2 : ∀ L, Q L → Q (PW.act L d2).1 ∧ OutW (PW.act L d2).2) :
    Q ([d1, d2].foldl (fun r d => let s := runW.dutyStep 1 r.1 d; (s.1, r.2 ++ s.2))
      (nd, [])).1.st ∧
    ∀ o ∈ ([d1, d2].foldl (fun r d => let s := runW.dutyStep 1 r.1 d; (s.1, r.2 ++ s.2))
      (nd, [])).2, SW o := by
  simp only [List.foldl_cons, List.foldl_nil]
  obtain ⟨q1, r1⟩ := dutyStep_wrap nd d1 h1 hq1 he1
  obtain ⟨q2, r2⟩ := dutyStep_wrap _ d2 h2 (hq2 _ q1).1 (hq2 _ q1).2
  refine ⟨q2, fun o ho => ?_⟩
  rcases List.mem_append.1 ho with ho | ho
  · rw [List.nil_append] at ho; exact r1 o ho
  · exact r2 o ho

/-- The delivery of the item: the builder only gossips and forwards its HEAD-free wrappers. -/
theorem deliver_step (nd : Model.Node PW) (h : Q nd.st) :
    Q (runW.deliver nd 1 oItemP 2).1.st ∧
      ∀ o ∈ (runW.deliver nd 1 oItemP 2).2, Fwd o ∨ SW o := by
  obtain ⟨hr1, hr2⟩ := receive_item h (digests runW.hash oItemP)
  have R := runDuties2 ⟨PW.process nd.st oItemP (digests runW.hash oItemP), nd.seen ++ [oItemP]⟩
    (.receive 2) .release (sel_univ _ (Or.inr (Or.inl rfl))) (sel_univ _ (Or.inl rfl)) hr1 hr2
    (fun L hL => hL.act_release)
  obtain ⟨g1, g2⟩ := releaseAll_fwd _ _ R.1 (gossip_fwd R.1)
  refine ⟨g1, fun o ho => ?_⟩
  rcases List.mem_append.1 ho with ho' | ho'
  · exact Or.inr (R.2 o ho')
  · exact Or.inl (gossip_fwd R.1 o (g2 o ho'))

/-! ## The run, event by event -/

theorem mempoolW (v : VW) (t : Time) : mempool runW.inbox v t = [] := by
  unfold mempool
  split
  · rfl
  · simp [Run.inbox, runW]

noncomputable abbrev L1 : Loc := PW.restore (runW.ownKey 1) (PW.durable (runW.initWorld 1).st) 2

theorem q_clock : Q (PW.clock L1 2 (mempool runW.inbox 1 2)) := by
  rw [mempoolW]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ hx => by cases hx),
    (fun _ hx => by cases hx), (fun _ hx => by cases hx)⟩

theorem ev0 : runW.events[0]? = some (.restart 1 2) := rfl
theorem ev1 : runW.events[1]? = some (.tick 1 2) := rfl
theorem ev2 : runW.events[2]? = some (.deliver 1 oItemP 2) := rfl
theorem evs_length : runW.events.length = 3 := rfl

theorem sb1 : runW.stateBefore 1 = Function.update runW.initWorld 1 ⟨L1, []⟩ := by
  rw [Run.stateBefore_succ runW ev0]; rfl

theorem sb2 : runW.stateBefore 2 =
    Function.update (runW.stateBefore 1) 1 (runW.tick ⟨L1, []⟩ 1 2).1 := by
  rw [Run.stateBefore_succ runW ev1, sb1]
  simp only [Run.step, Function.update_self]

theorem sb3 : runW.stateBefore 3 =
    Function.update (runW.stateBefore 2) 1 (runW.deliver (runW.stateBefore 2 1) 1 oItemP 2).1 := by
  rw [Run.stateBefore_succ runW ev2]; rfl

theorem sb_late (i : Nat) : runW.stateBefore (i + 3) = runW.stateBefore 3 := by
  unfold Run.stateBefore
  rw [List.take_of_length_le (by rw [evs_length]; omega),
    List.take_of_length_le (by rw [evs_length])]

theorem q2 : Q (runW.stateBefore 2 1).st := by
  rw [sb2, Function.update_self]; exact (tick_step _ q_clock).1

theorem q3 : Q (runW.stateBefore 3 1).st := by
  rw [sb3, Function.update_self]; exact (deliver_step _ q2).1

theorem releasesAt_eq (i : Nat) : runW.releasesAt i =
    if i = 1 then (runW.tick ⟨L1, []⟩ 1 2).2
    else if i = 2 then (runW.deliver (runW.stateBefore 2 1) 1 oItemP 2).2 else [] := by
  unfold Run.releasesAt
  rcases i with _ | _ | _ | i
  · rw [ev0]; rfl
  · rw [ev1, sb1]; exact congrArg (fun n => (runW.tick n 1 2).2) (Function.update_self ..)
  · rw [ev2]; rfl
  · rw [List.getElem?_eq_none_iff.2 (by rw [evs_length]; omega)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Every object released in the run carries no HEAD vote. -/
theorem released_noHead {i : Nat} {o : PW.Object} (ho : o ∈ runW.releasesAt i) : NoHead o := by
  rw [releasesAt_eq] at ho
  split at ho
  · rcases (tick_step _ q_clock).2.2 o ho with rfl | hf | hf
    · exact Relayable.noHead (Or.inl rfl)
    · exact hf.noHead
    · exact hf.2
  · split at ho
    · rcases (deliver_step _ q2).2 o ho with hf | hf
      · exact hf.noHead
      · exact hf.2
    · cases ho

/-- The builder never records a release check. -/
theorem checks_nil (i : Nat) : (runW.stateBefore i 1).st.releaseChecks = [] := by
  rcases i with _ | _ | _ | i
  · rfl
  · rw [sb1, Function.update_self]; rfl
  · exact q2.checks
  · rw [sb_late]; exact q3.checks

end Consensus.EpbsGoldilocks.MultiNode.Waiting
