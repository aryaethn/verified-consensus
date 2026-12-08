module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes

-- The proposal-duty facts share the private run invariants (`NoItems`, `NoProposerAppend`).
set_option linter.style.longFile 1900

/-! # The walk recorded by a proposal duty -/

public section

namespace Consensus.EpbsGoldilocks

private theorem slot_at_start (ep : EpbsParams) (p : Model.Public) (hn : 0 < p.n) (s : Nat) :
    (clock ep p hn).slot (4 * p.ΔAC * s) = s := by
  change Nat.findGreatest (fun j => 4 * p.ΔAC * j ≤ 4 * p.ΔAC * s)
    (4 * p.ΔAC * (s : Int)).toNat = s
  have hpos : 0 < 4 * p.ΔAC := Int.mul_pos (by decide) p.ΔAC_pos
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => le_rfl, fun j hj _ h => ?_⟩
  · have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 4 * p.ΔAC from hpos)
      (Int.natCast_nonneg s)
    exact (Int.le_toNat (Int.mul_nonneg hpos.le (Int.natCast_nonneg s))).2 (by simpa using h)
  · exact (Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hj) hpos).not_ge h

private theorem parentRoot_parentRef (g r : Nat) :
    Wire.parentRoot g (Wire.parentRef g r) = r := by
  unfold Wire.parentRef
  split
  · rename_i h; exact h.symm
  · rename_i h
    simp only [Wire.parentRoot, Option.elim_some, Wire.rawRoot, Wire.taggedRoot]
    split_ifs <;> omega

private theorem deepest_property {n : Nat} {Φ : Frame n} {f : Node → Prop} {x : Node}
    (h : Confirmation.deepest Φ f = some x) : f x := by
  unfold Confirmation.deepest at h
  split at h
  · rename_i he
    exact (Option.some.inj h) ▸ he.choose_spec.1
  · cases h

private theorem beacon_of_mem {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    (unique : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C)
    {B : Beacon sp.n} {x : Node} (hB : B ∈ Φ.tree) (hx : B.root = x.root) :
    AC.beacon sp Φ x = B := by
  unfold AC.beacon
  split
  · rename_i h
    exact unique _ h.choose_spec.1 B hB (h.choose_spec.2.trans hx.symm)
  · rename_i h
    exact (h ⟨B,hB,hx⟩).elim

private theorem node_eq {x y : Node} (hr : x.root = y.root) (hs : x.status = y.status) :
    x = y := by
  cases x; cases y; exact (Node.mk.injEq ..).mpr ⟨hr,hs⟩

private theorem walk_full_tip_in_domain {n : Nat} {Φ : Frame n} (a : Node) (s : Nat)
    (heads votes : Declaration n Node) (ptc : Beacon n → PtcCount n) (dom : Node → Prop)
    (signed : Envelope n → Prop) (fuel : Nat) (B : Beacon n) (initial : Status)
    (hstart : initial = .full → dom ⟨B.root, .full⟩) :
    let x := headWalk Φ a s heads ptc votes dom signed id fuel B initial
    x.status = .full → dom x := by
  classical
  have localTip (D : Beacon n) (i : Status) (hD : i = .full → dom ⟨D.root,.full⟩) :
      let u := if i = .pending then chooseStatus Φ a s D heads (ptc D) dom signed id votes else i
      u = .full → dom ⟨D.root,u⟩ := by
    dsimp only
    split
    · intro he
      rw [he]
      exact chooseStatus_full_mem_domain he
    · intro he
      rw [he]
      exact hD he
  induction fuel generalizing B initial with
  | zero => exact localTip B initial hstart
  | succ k ih =>
    rw [headWalk]
    dsimp only
    generalize hu : (if initial = .pending then
      chooseStatus Φ a s B heads (ptc B) dom signed id votes else initial) = u
    split
    · exact ih _ .pending Status.noConfusion
    · exact hu ▸ localTip B initial hstart

private theorem anchor_full_in_domain {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (hs : (AC.anchor sp A Φ t).status = .full) :
    AC.domain sp A Φ Φ.tree (AC.anchor sp A Φ t) := by
  classical
  unfold AC.anchor at hs ⊢
  cases he : Confirmation.deepest Φ (fun x => ∃ l ∈ AC.live sp A Φ t, l.target = x) with
  | none => rw [he] at hs; cases hs
  | some x =>
    obtain ⟨l, hl, rfl⟩ := deepest_property he
    unfold AC.live at hl
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hl
    split at hk
    · cases hdeep : Confirmation.deepest Φ
          (fun x => AC.domain sp A Φ Φ.tree x ∧ Extends Φ x k.target) with
      | none => rw [hdeep] at hk; cases hk
      | some x =>
        rw [hdeep] at hk
        have h := Option.some.inj hk
        rw [← h]
        exact (deepest_property hdeep).1
    · cases hk

/-- Like a chosen FULL split, a FULL starting lock is in the domain of the output walk. -/
theorem outputHead_full_in_domain (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (h : (AC.outputHead sp A Φ t).status = .full) :
    AC.domain sp A Φ Φ.tree (AC.outputHead sp A Φ t) := by
  classical
  let a := AC.anchor sp A Φ t
  have hstart (hs : a.status = .full) :
      AC.domain sp A Φ Φ.tree ⟨(AC.beacon sp Φ a).root, .full⟩ := by
    have ha := anchor_full_in_domain A Φ t hs
    have hroot : (AC.beacon sp Φ a).root = a.root := by
      obtain ⟨B, hB, hr, -⟩ := ha
      unfold AC.beacon
      split
      · rename_i he; exact he.choose_spec.2
      · rename_i hn; exact (hn ⟨B, hB.1, hr⟩).elim
    rw [node_eq (x := ⟨(AC.beacon sp Φ a).root, .full⟩) (y := a) hroot hs.symm]
    exact ha
  unfold AC.outputHead at h ⊢
  exact walk_full_tip_in_domain _ _ _ _ _ _ _ _ _ _ hstart h

/-- A proposal only returns FULL at a node inside its domain, including when the
walk starts from a projected FULL lock rather than taking a status split. -/
theorem proposal_full_in_domain (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (h : (AC.walk sp A Φ t true).2.1.status = .full) :
    AC.domain sp A Φ Φ.tree (AC.walk sp A Φ t true).2.1 := by
  classical
  let V := AC.views sp A Φ t true
  let a := AC.anchor sp (AC.unlock sp A Φ t V) Φ t
  let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root,.pending⟩ <
    Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
    ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C}
  let frozen := fun x => AC.domain sp A Φ Φ.tree x ∧
    (((true : Bool) = true ∨ (false : Bool) = true ∨ Φ.viableTree S = ∅) ∨ x.status ≠ .full ∨
      A.targetStamp x < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ x ⟨C.root,.pending⟩)
  let dom := fun x => (frozen x ∨ (x.root = a.root ∧ x.status ≠ .pending ∧
      AC.beacon sp Φ a ∉ Φ.viableTree Φ.tree ∧ AC.domain sp A Φ Φ.tree x)) ∧
    (True ∨ False ∨ AC.freshFullReady sp A Φ (sp.slot t) x ∨
      (frozen x ∧ x.status = .full ∧ ¬ AC.domain sp A Φ Φ.tree ⟨x.root, .empty⟩))
  have hr {x : Node} (hD : AC.domain sp A Φ Φ.tree x) : dom x :=
    ⟨Or.inl ⟨hD, Or.inl (Or.inl rfl)⟩, Or.inl trivial⟩
  have hstart : a.status = .full → dom ⟨(AC.beacon sp Φ a).root,.full⟩ := by
    intro hs
    have ha := anchor_full_in_domain (AC.unlock sp A Φ t V) Φ t hs
    obtain ⟨B,hB,hbr, hrest⟩ := ha
    have hbr' : (AC.beacon sp Φ a).root = a.root := by
      unfold AC.beacon
      split
      · rename_i he; exact he.choose_spec.2
      · rename_i hn; exact (hn ⟨B,hB.1,hbr⟩).elim
    rw [node_eq (x := ⟨(AC.beacon sp Φ a).root,.full⟩) (y := a) hbr' hs.symm]
    exact hr ⟨B,hB,hbr,hrest⟩
  let x := headWalk Φ a (sp.slot t) V (AC.splitCount sp A Φ (sp.slot t) true) V dom A.holds id
    Φ.tree.ncard (AC.beacon sp Φ a) a.status
  have eq : (AC.walk sp A Φ t true).2.1 = x := by
    simp only [AC.walk, V, a, x, dom, frozen, Bool.false_eq_true, true_or, ite_true, ite_false]
  rw [eq] at h ⊢
  exact (walk_full_tip_in_domain a (sp.slot t) V V _ dom A.holds Φ.tree.ncard
    (AC.beacon sp Φ a) a.status hstart h).1.elim (fun h => h.1) (fun h => h.2.2.2)

/-- The recorded proposer tally uses the full frame tree, without a receipt cutoff. -/
theorem proposer_tally_domain (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) {q : Tally sp.n}
    (hq : (AC.walk sp A Φ t true).1.tallies = q :: A.tallies) :
    q.frame = Φ ∧ ∀ a dom, q.walkDomain = some (a,dom) →
      ∀ x, dom x → AC.domain sp A Φ Φ.tree x := by
  classical
  unfold AC.walk at hq
  have he := (List.cons.inj hq).1
  subst q
  refine ⟨rfl, ?_⟩
  intro a dom h x hx
  have hd := congrArg Prod.snd (Option.some.inj h)
  change _ = dom at hd
  rw [← hd] at hx
  exact hx.1.elim (fun h => h.1) (fun h => h.2.2.2)

/-- A FULL header identifies a parent in the exact domain of its proposer walk. -/
theorem full_header_parent_domain {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B C : Beacon sp.n}
    (unique : ∀ D ∈ Φ.tree, ∀ E ∈ Φ.tree, D.root = E.root → D = E)
    (hparent : C.parent = some (AC.walk sp A Φ t true).2.2.head.root)
    (hheader : C.acPayload.parentPayload =
      (if (AC.walk sp A Φ t true).2.1.status = .full then
        some (AC.walk sp A Φ t true).2.2.head.acPayload.bid.digest else none))
    (hbind : ChildBinds B C .full) : AC.domain sp A Φ Φ.tree ⟨B.root, .full⟩ := by
  classical
  let w := AC.walk sp A Φ t true
  have hs : w.2.1.status = .full := by
    by_contra hn
    rw [show (AC.walk sp A Φ t true).2.1.status = w.2.1.status from rfl, ite_eq_right hn] at hheader
    have h := hbind.2.2
    rw [hheader] at h
    cases h
  have hD := proposal_full_in_domain sp A Φ t hs
  obtain ⟨D, hm, hr, hrest⟩ := hD
  have hw : w.2.2.head = D := beacon_of_mem unique hm.1 hr
  have hr' : D.root = B.root := by
    change C.parent = some w.2.2.head.root at hparent
    rw [hw] at hparent
    exact Option.some.inj (hparent.symm.trans hbind.1)
  have he : w.2.1 = (⟨B.root, .full⟩ : Node) := node_eq (hr.symm.trans hr') hs
  rw [← he]
  exact ⟨D, hm, hr, hrest⟩

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- Unlike the backing wire hash, local frame uniqueness follows just from the FG
store being keyed by root, even after erasing payment evidence. -/
theorem erased_frame_root_unique (L : Family.Local ep p) :
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C := by
  intro Φ B hB C hC hr
  obtain ⟨B', hB', rfl⟩ := hB
  obtain ⟨C', hC', rfl⟩ := hC
  change B'.root = C'.root at hr
  change L.node.fg.blocks B'.root = some B' ∧ _ at hB'
  change L.node.fg.blocks C'.root = some C' ∧ _ at hC'
  rw [hr] at hB'
  exact congrArg eraseBlock (Option.some.inj (hB'.1.symm.trans hC'.1))

/-- A ready payload stays ready while envelopes and payload stamps grow. -/
theorem ready_mono {n : Nat} {A U : State n} {B : Beacon n}
    (he : A.envelopes ⊆ U.envelopes) (ho : A.observations ⊆ U.observations)
    (h : ReadyPayload B A.holds A.sampled id) : ReadyPayload B U.holds U.sampled id :=
  let ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  ⟨P, ⟨u, he hu⟩, hb, ⟨w, ho hw⟩⟩

/-- Readiness stores an observation of the exact slot, root, and payload digest. -/
theorem sample_of_ready {n : Nat} {B : Beacon n} {A : State n}
    (h : ReadyPayload B A.holds A.sampled id) : ∃ t, (payloadId B, t) ∈ A.observations := by
  obtain ⟨P, _, hP, t, ht⟩ := h
  obtain ⟨_, hs, hr, hp⟩ := hP
  exact ⟨t, by simpa only [payloadId, ← hs, ← hr, ← hp, id_eq] using ht⟩

private def SampleUpdate (t : Time) (pre post : List (SampleObs × Time)) : Prop :=
  pre ⊆ post ∧ ∀ x ∈ post, x ∈ pre ∨ x.2 = t

private theorem SampleUpdate.refl (t : Time) (pre : List (SampleObs × Time)) :
    SampleUpdate t pre pre := ⟨List.Subset.refl _, fun _ h => Or.inl h⟩

private theorem SampleUpdate.trans {t : Time} {pre mid post : List (SampleObs × Time)}
    (h : SampleUpdate t pre mid) (h' : SampleUpdate t mid post) : SampleUpdate t pre post :=
  ⟨List.Subset.trans h.1 h'.1, fun x hx => (h'.2 x hx).elim (h.2 x) Or.inr⟩

private theorem samples_receive (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (t : Time) (m : Message sp.n) :
    SampleUpdate t A.observations (AC.receive sp A t m).observations := by
  have cons : ∀ (o : SampleObs) (l : List (SampleObs × Time)), SampleUpdate t l ((o, t) :: l) :=
    fun _ _ => ⟨List.subset_cons_self _ _, fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => Or.inr (congrArg Prod.snd h)) Or.inl⟩
  cases m <;> simp only [AC.receive] <;> (try split_ifs) <;> first | exact .refl .. | exact cons ..

private theorem samples_record (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (x : Node) : (AC.record sp A Φ x).observations = A.observations := by
  unfold AC.record; split <;> rfl

private theorem samples_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).observations = A.observations := by
  simp only [AC.optimistic]
  split <;> split_ifs <;> first | rfl | rw [samples_record]

private theorem samples_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.observations = A.observations := by
  simp only [AC.tryHead]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · rw [samples_optimistic]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem samples_onMessage (L : Family.Local ep p) (m : Message p.n) :
    SampleUpdate L.time L.node.ac.observations
      (Family.transition L
        (Goldilocks.Node.onMessage L.key L.node L.time m)).node.ac.observations := by
  let sp := Family.params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  change SampleUpdate _ _
    (AC.tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key).1.observations
  rw [samples_tryHead, samples_optimistic]
  exact samples_receive sp (eraseState L.node.ac) L.time m

set_option backward.isDefEq.respectTransparency false in
private theorem samples_onBlock (L : Family.Local ep p) (B : Beacon p.n) :
    L.node.ac.observations =
      (Family.transition L
        (Goldilocks.Node.onBlock L.key L.node L.time B)).node.ac.observations := by
  classical
  change L.node.ac.observations = (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.observations
  simp only [Goldilocks.Node.onBlock]
  split
  · rfl
  split
  · rfl
  · rename_i fg hfg
    let sp := Family.params L
    let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,L.time) :: A.blocks}
    change _ = (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1.observations
    rw [samples_tryHead, samples_optimistic]
    dsimp only [U]; split <;> rfl

private def SamplesAtTime (L U : Family.Local ep p) : Prop :=
  SampleUpdate L.time L.node.ac.observations U.node.ac.observations ∧ U.time = L.time

private theorem SamplesAtTime.of_eq {L U : Family.Local ep p}
    (h : U.node.ac.observations = L.node.ac.observations) (ht : U.time = L.time) :
    SamplesAtTime L U := ⟨h.symm ▸ SampleUpdate.refl .., ht⟩

private theorem SamplesAtTime.trans {L U W : Family.Local ep p}
    (h : SamplesAtTime L U) (h' : SamplesAtTime U W) : SamplesAtTime L W :=
  ⟨h.1.trans (h.2 ▸ h'.1), h'.2.trans h.2⟩

/-- Separate the successful item branch from the reservations update, which is
irrelevant to the tally, observations and outbox projections. -/
private theorem ingest_block_branch (L : Family.Local ep p) (o : Wire.Object p.n)
    (i : Wire.Item p.n) (k : Fin p.n) (slot digest : Nat) (P : Family.Local ep p → Prop)
    (h : ∀ U B, U.node.ac.observations = L.node.ac.observations → U.time = L.time →
      U.node.ac.tallies = L.node.ac.tallies → U.outbox = L.outbox →
      ∀ rl cs rs, P { Family.publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B) with
        relay := rl, certificates := cs, reservations := rs }) :
    let B := i.beacon ep.genesisRoot digest k
    open Classical in
    let held := i.header.heads.held.filter fun v => v.slot + 1 = slot
    let decl := Function.update L.node.ac.declarations B.root
      ⟨held, i.header.heads.support ∩ held⟩
    let U : Family.Local ep p := {L with
      seen := o :: L.seen
      node := {L.node with ac := {L.node.ac with declarations := decl}}}
    let W := Family.publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
    ∀ cs rs, P (if W.node.fg.blocks B.root = some B then
      {W with relay := o :: W.relay, certificates := cs, reservations := rs} else W) := by
  classical
  intro B screened decl U W cs rs
  by_cases hb : W.node.fg.blocks B.root = some B
  · rw [ite_eq_left hb]
    exact h U B rfl rfl rfl rfl _ cs rs
  · rw [ite_eq_right hb]
    exact h U B rfl rfl rfl rfl W.relay W.certificates W.reservations

private theorem samples_ingest (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    SamplesAtTime L (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact .of_eq rfl rfl
  split
  · exact .of_eq rfl rfl
  split
  · exact .of_eq rfl rfl
  split
  · exact .of_eq rfl rfl
  split
  next m hm =>
    split
    · exact ⟨samples_onMessage _ m, rfl⟩
    · exact .of_eq rfl rfl
  next => split <;> exact .of_eq rfl rfl
  next => exact .of_eq rfl rfl
  next =>
    split
    next k slot digest hk hd =>
      split
      · exact ingest_block_branch L o _ k slot digest (SamplesAtTime L)
          (fun U B ho ht _ _ _ _ _ => .of_eq ((samples_onBlock U B).symm.trans ho) ht) _ _
      · exact .of_eq rfl rfl
    next => exact .of_eq rfl rfl

private theorem samples_release (L : Family.Local ep p) :
    SamplesAtTime L (Family.release L) := by
  simp only [Family.release]; split <;> exact .of_eq rfl rfl

private theorem samples_retry (L : Family.Local ep p) (k : Nat) :
    SamplesAtTime L (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact .of_eq rfl rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact .of_eq rfl rfl
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      exact ((.of_eq rfl rfl : SamplesAtTime L U).trans
        ((samples_ingest U e.1 e.2).trans (samples_release _))).trans (ih _)

private theorem samples_foldl {α : Type} (L : Family.Local ep p) (xs : List α)
    (f : Family.Local ep p → α → Family.Local ep p)
    (h : ∀ L x, SamplesAtTime L (f L x)) : SamplesAtTime L (xs.foldl f L) := by
  induction xs generalizing L with
  | nil => exact .of_eq rfl rfl
  | cons x xs ih => exact (h L x).trans (ih _)

private theorem samples_process (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    SamplesAtTime L (Family.process L o ds) :=
  (.of_eq rfl rfl : SamplesAtTime L (Family.noteProposals L o.parts ds)).trans
    (samples_foldl _ _ _ fun U x =>
      ((samples_ingest U x ds).trans (samples_release _)).trans (samples_retry _ _))

private theorem samples_recordOwn (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    SamplesAtTime L (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest R o ds)
  have hp : SamplesAtTime L (Family.retry (if L.atTick then 0 else U.pending.length) U) :=
    (.of_eq rfl rfl : SamplesAtTime L R).trans
      (((samples_ingest R o ds).trans (samples_release _)).trans (samples_retry _ _))
  simp only [Family.recordOwn]
  exact hp

private theorem samples_tick (L : Family.Local ep p) (t : Time) :
    (Family.act L (.tick t)).1.node.ac.observations = L.node.ac.observations := by
  let sp := Family.params L
  let U := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change (AC.tick sp U Φ t L.key).1.observations = U.observations
  have hreg : (AC.regular sp U Φ t (sp.slot t - 1)).observations = U.observations := by
    unfold AC.regular
    dsimp only
    split
    · rfl
    · split <;> first | rfl | rw [samples_record]
  unfold AC.tick
  dsimp only
  split
  · rfl
  · split
    · exact samples_tryHead sp U Φ t L.key
    · split
      · split <;> split <;> first | rfl | exact hreg
      · rfl

private def dutyTime (L : Family.Local ep p) (d : Duty) : Time :=
  match d with
  | .receive t => t
  | _ => L.time

private theorem samples_act (L : Family.Local ep p) (d : Duty) :
    SampleUpdate (dutyTime L d) L.node.ac.observations
      (Family.act L d).1.node.ac.observations ∧ (Family.act L d).1.time = dutyTime L d := by
  have h : SamplesAtTime {L with time := dutyTime L d} (Family.act L d).1 := by
    cases d with
    | receive t =>
      exact samples_foldl {L with time := t, inbox := []} L.inbox
        (fun U (o,ds) => Family.process U o ds) (fun U (o,ds) => samples_process U o ds)
    | release => exact samples_release L
    | retry => exact samples_retry _ _
    | offer s => simp only [Family.act]; split <;> exact .of_eq rfl rfl
    | attest =>
      simp only [Family.act]
      split
      · exact .of_eq rfl rfl
      split
      · exact .of_eq rfl rfl
      · split <;> exact .of_eq rfl rfl
    | propose s =>
      have h : (Goldilocks.Node.acProposal L.node L.time).1.ac.observations =
          L.node.ac.observations := by
        change (AC.proposal (Family.params L) (eraseState L.node.ac)
          (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.observations = _
        simp only [AC.proposal]
        split <;> rfl
      simp only [Family.act]
      split <;> exact .of_eq h rfl
    | tick t => exact .of_eq (samples_tick L t) rfl
  exact h

/-- Admitting an object never drops a payload observation. -/
theorem observations_ingest (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    L.node.ac.observations ⊆ (Family.ingest L o ds).node.ac.observations :=
  (samples_ingest L o ds).1.1

/-- An AC message never drops a payload observation. -/
theorem observations_onMessage (L : Family.Local ep p) (m : Message p.n) :
    L.node.ac.observations ⊆ (Family.transition L
      (Goldilocks.Node.onMessage L.key L.node L.time m)).node.ac.observations :=
  (samples_onMessage L m).1

/-- A duty never drops a payload observation. -/
theorem observations_act (L : Family.Local ep p) (d : Duty) :
    L.node.ac.observations ⊆ (Family.act L d).1.node.ac.observations :=
  (samples_act L d).1.1

private theorem act_tick_start (L : Family.Local ep p) (t : Time)
    (s : Nat) (ht : t = 4 * p.ΔAC * s) :
    Family.act L (.tick t) = ({L with
      node := {L.node with ac := eraseState L.node.ac}, outbox := [], forwards := []},
      L.outbox ++ L.forwards.map Family.forwardCandidate) := by
  have hslot := slot_at_start ep p (Nat.zero_lt_of_lt L.key.isLt) s
  rw [← ht] at hslot
  have ha : AC.tick (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key = (eraseState L.node.ac, []) := by
    have hd := p.ΔAC_pos
    simp only [AC.tick]
    simp only [hslot]
    have hts : (Family.params L).ts s = t := ht.symm
    have h₁ : ¬t = (Family.params L).ts s + (Family.params L).Δ := by
      rw [hts]; change ¬t = t + p.ΔAC
      exact ne_of_lt (lt_add_of_pos_right _ hd)
    have h₂ : ¬t = (Family.params L).ts s + 2 * (Family.params L).Δ := by
      rw [hts]; change ¬t = t + 2 * p.ΔAC
      exact ne_of_lt (lt_add_of_pos_right _ (Int.mul_pos (by decide) hd))
    simp only [h₁,h₂,↓reduceIte]
    split <;> rfl
  -- At the slot boundary the AC tick only erases payment evidence.
  have hr : (Goldilocks.Node.acCall L.key L.node t .tick).1.ac = eraseState L.node.ac ∧
      (Goldilocks.Node.acCall L.key L.node t .tick).2 =
        .ac ⟨.tick, Goldilocks.Node.frame L.node, []⟩ := by
    refine ⟨congrArg Prod.fst ha, ?_⟩
    change Goldilocks.Cut.ac ⟨.tick, Goldilocks.Node.frame L.node, (AC.tick (Family.params L)
      (eraseState L.node.ac) (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).2⟩ = _
    rw [ha]
    rfl
  simp only [Family.act, Family.publish, Family.transition, hr.2, List.flatMap_cons,
    List.flatMap_nil, List.map_nil, List.append_nil, List.filterMap_cons, List.filterMap_nil,
    List.dedup_nil, List.filter_nil, Option.elim]
  have hn : (Goldilocks.Node.acCall L.key L.node t .tick).1 =
      {L.node with ac := eraseState L.node.ac} := by
    change {L.node with ac := (Goldilocks.Node.acCall L.key L.node t .tick).1.ac} = _
    rw [hr.1]
  rw [hn]
  erw [List.filterMap_nil, List.append_nil]

private theorem tallies_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : ∃ qs,
    (AC.optimistic sp A Φ t).tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.kind ≠ .proposer := by
  have record (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
    unfold AC.record; split <;> rfl
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp⟩
    | (simp only [record]; first | exact ⟨[], rfl, by simp⟩ | exact ⟨[_], rfl, by simp⟩)

private theorem tallies_receive (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (t : Time) (m : Message sp.n) : (AC.receive sp A t m).tallies = A.tallies := by
  cases m <;> simp only [AC.receive] <;> try (split <;> rfl)

private theorem tallies_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) : ∃ qs,
    (AC.tryHead sp A Φ t k).1.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.kind ≠ .proposer := by
  simp only [AC.tryHead]
  split
  · exact ⟨[],rfl,by simp⟩
  split
  · exact ⟨[],rfl,by simp⟩
  split
  · exact ⟨[_], rfl, by simp⟩
  rename_i h
  obtain ⟨qs, hqs, hkind⟩ := tallies_optimistic sp _ Φ t
  rw [hqs, tallies_receive]
  refine ⟨qs ++ [_], by simp only [List.append_assoc]; rfl, ?_⟩
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hkind q hq
  · obtain rfl := List.mem_singleton.mp hq
    exact TallyKind.noConfusion

private def NoProposerAppend (pre post : Family.Local ep p) : Prop :=
  ∃ qs, post.node.ac.tallies = qs ++ pre.node.ac.tallies ∧ ∀ q ∈ qs, q.kind ≠ .proposer

private theorem NoProposerAppend.refl (L : Family.Local ep p) : NoProposerAppend L L :=
  ⟨[], rfl, by simp⟩

private theorem NoProposerAppend.trans {L U W : Family.Local ep p}
    (h₁ : NoProposerAppend L U) (h₂ : NoProposerAppend U W) : NoProposerAppend L W := by
  obtain ⟨xs, hx, hxs⟩ := h₁
  obtain ⟨ys, hy, hys⟩ := h₂
  exact ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq =>
    (List.mem_append.mp hq).elim (hys q) (hxs q)⟩

private theorem NoProposerAppend.of_eq {L U : Family.Local ep p}
    (h : U.node.ac.tallies = L.node.ac.tallies) : NoProposerAppend L U := ⟨[], h, by simp⟩

private theorem NoProposerAppend.onMessage (L : Family.Local ep p) (m : Message p.n) :
    NoProposerAppend L (Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  let sp := Family.params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  change ∃ qs, (AC.tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key).1.tallies =
    qs ++ L.node.ac.tallies ∧ _
  obtain ⟨xs,hx,hxs⟩ := tallies_tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key
  obtain ⟨ys,hy,hys⟩ := tallies_optimistic sp A Φ L.time
  have hA : A.tallies = L.node.ac.tallies := tallies_receive sp _ L.time m
  exact ⟨xs ++ ys, by rw [hx,hy,hA,List.append_assoc], fun q hq =>
    (List.mem_append.mp hq).elim (hxs q) (hys q)⟩

private theorem NoProposerAppend.onBlock (L : Family.Local ep p) (B : Beacon p.n) :
    NoProposerAppend L (Family.transition L (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  simp only [Goldilocks.Node.onBlock]
  split
  · exact .of_eq rfl
  split
  · exact .of_eq rfl
  · rename_i fg hfg
    let sp := Family.params L
    let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,L.time) :: A.blocks}
    change ∃ qs, (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1.tallies =
      qs ++ L.node.ac.tallies ∧ _
    obtain ⟨xs,hx,hxs⟩ := tallies_tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key
    obtain ⟨ys,hy,hys⟩ := tallies_optimistic sp U Φ L.time
    have hU : U.tallies = L.node.ac.tallies := by dsimp only [U]; split <;> rfl
    exact ⟨xs ++ ys, by rw [hx,hy,hU,List.append_assoc], fun q hq =>
      (List.mem_append.mp hq).elim (hxs q) (hys q)⟩

private theorem NoProposerAppend.ingest (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : NoProposerAppend L (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact .refl _
  split
  · exact .refl _
  split
  · exact .refl _
  split
  · exact .of_eq rfl
  split
  next m hm =>
    split
    · exact NoProposerAppend.onMessage _ m
    · exact .of_eq rfl
  next a ha => split <;> exact .of_eq rfl
  next => exact .of_eq rfl
  next i hi =>
    split
    next k slot digest hk hd =>
      split
      · exact ingest_block_branch L o i k slot digest (NoProposerAppend L)
          (fun U B _ _ ht _ _ _ _ => by
            obtain ⟨qs, hqs, hk⟩ := NoProposerAppend.onBlock U B
            exact ⟨qs, hqs.trans (congrArg (qs ++ ·) ht), hk⟩) _ _
      · exact .of_eq rfl
    next => exact .of_eq rfl

private theorem NoProposerAppend.release (L : Family.Local ep p) :
    NoProposerAppend L (Family.release L) := by
  simp only [Family.release]
  split <;> exact .of_eq rfl

private theorem NoProposerAppend.retry (L : Family.Local ep p) (k : Nat) :
    NoProposerAppend L (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact .refl L
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact .refl L
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      exact ((.of_eq rfl : NoProposerAppend L U).trans
        ((ingest U e.1 e.2).trans (release _))).trans (ih _)

private theorem NoProposerAppend.foldl {α : Type} (L : Family.Local ep p) (xs : List α)
    (f : Family.Local ep p → α → Family.Local ep p) (h : ∀ L x, NoProposerAppend L (f L x)) :
    NoProposerAppend L (xs.foldl f L) := by
  induction xs generalizing L with
  | nil => exact .refl L
  | cons x xs ih => exact (h L x).trans (ih _)

private theorem NoProposerAppend.process (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : NoProposerAppend L (Family.process L o ds) :=
  (.of_eq rfl : NoProposerAppend L (Family.noteProposals L o.parts ds)).trans
    (foldl _ _ _ fun U x => ((ingest U x ds).trans (release _)).trans (retry _ _))

private theorem NoProposerAppend.recordOwn (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : NoProposerAppend L (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest R o ds)
  have hp : NoProposerAppend L (Family.retry (if L.atTick then 0 else U.pending.length) U) :=
    (.of_eq rfl : NoProposerAppend L R).trans
      (((ingest R o ds).trans (release _)).trans (retry _ _))
  simp only [Family.recordOwn]
  exact hp

private theorem NoProposerAppend.act_tail (L : Family.Local ep p) (d : Duty)
    (hd : ∀ s, d ≠ .propose s) (ht : ∀ t, d ≠ .tick t) :
    NoProposerAppend L (Family.act L d).1 := by
  cases d with
  | propose s => exact (hd s rfl).elim
  | tick t => exact (ht t rfl).elim
  | receive t =>
    exact ((.of_eq rfl : NoProposerAppend L {L with time := t, inbox := []}).trans
      (foldl _ _ _ fun _ _ => process _ _ _)).trans (.of_eq rfl)
  | release => exact (release L).trans (.of_eq rfl)
  | retry => exact retry _ _
  | offer s => simp only [Family.act]; split <;> exact .of_eq rfl
  | attest =>
    simp only [Family.act]
    have hAC : (Goldilocks.Node.acToFG L.node L.time).1.ac.tallies = L.node.ac.tallies := rfl
    split
    · exact .of_eq rfl
    split
    · exact .of_eq hAC
    · split <;> exact .of_eq hAC

private def NoItems (L : Family.Local ep p) : Prop :=
  ∀ i cs, (Model.Msg.item i,cs) ∉ L.outbox

private theorem noItems_transition {L : Family.Local ep p} (h : NoItems L) (r) :
    NoItems (Family.transition L r) := by
  intro i cs hi
  simp only [Family.transition, List.mem_append, List.mem_flatMap] at hi
  rcases hi with hi | ⟨c, _, hi⟩
  · exact h i cs hi
  cases c with
  | fg _ => cases hi
  | ac l =>
    obtain ⟨_, _, he⟩ := List.mem_map.mp hi
    cases he

private theorem noItems_ingest {L : Family.Local ep p} (h : NoItems L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : NoItems (Family.ingest L o ds) := by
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
  next m hm => split
               · apply noItems_transition
                 exact h
               · exact h
  next a ha => split
               · apply noItems_transition
                 exact h
               · exact h
  next => exact h
  next i hi =>
    split
    next k slot digest hk hd =>
      split
      · exact ingest_block_branch L o i k slot digest NoItems
          (fun U _ _ _ _ he _ _ _ => noItems_transition (L := U) (fun _ _ hm => h _ _ (he ▸ hm)) _)
          _ _
      · exact h
    next => exact h

private theorem noItems_release {L : Family.Local ep p} (h : NoItems L) :
    NoItems (Family.release L) := by
  intro i cs hi
  simp only [Family.release] at hi
  split at hi
  · exact h i cs hi
  · exact h i cs (by simpa using hi)

private theorem noItems_retry {L : Family.Local ep p} (h : NoItems L) (k : Nat) :
    NoItems (Family.retry k L) := by
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · apply ih
      apply noItems_release
      apply noItems_ingest
      exact h

private theorem noItems_foldl {α : Type} {L : Family.Local ep p} (h : NoItems L) (xs : List α)
    (f : Family.Local ep p → α → Family.Local ep p) (hstep : ∀ L x, NoItems L → NoItems (f L x)) :
    NoItems (xs.foldl f L) := by
  induction xs generalizing L with
  | nil => exact h
  | cons x xs ih => exact ih (hstep L x h)

private theorem noItems_process {L : Family.Local ep p} (h : NoItems L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : NoItems (Family.process L o ds) := by
  have hR : NoItems (Family.noteProposals L o.parts ds) := h
  exact noItems_foldl hR _ _ fun _ x hU =>
    noItems_retry (noItems_release (noItems_ingest hU x ds)) _

private theorem noItems_recordOwn {L : Family.Local ep p} (h : NoItems L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : NoItems (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest R o ds)
  have hR : NoItems R := h
  have hp : NoItems (Family.retry (if L.atTick then 0 else U.pending.length) U) :=
    noItems_retry (noItems_release (noItems_ingest hR o ds)) _
  simp only [Family.recordOwn]
  exact hp

private theorem noItems_act {L : Family.Local ep p} (h : NoItems L) (d : Duty) :
    NoItems (Family.act L d).1 ∧
      ((∀ s, d ≠ .propose s) → ∀ i cs, (Model.Msg.item i,cs) ∉ (Family.act L d).2) := by
  cases d with
  | propose s =>
    simp only [Family.act]
    split <;> exact ⟨h, fun hn => (hn s rfl).elim⟩
  | tick t =>
    refine ⟨fun _ _ => List.not_mem_nil, fun _ i cs hi => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact noItems_transition h _ i cs hi
    · exact Family.not_mem_forwards_item hi
  | receive t =>
    refine ⟨fun _ _ => List.not_mem_nil, fun _ i cs hi => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact noItems_foldl (L := {L with time := t, inbox := []}) (fun i cs => h i cs)
        L.inbox _ (fun _ x hU => noItems_process hU x.1 x.2) i cs hi
    · exact Family.not_mem_forwards_item hi
  | release =>
    refine ⟨fun _ _ => List.not_mem_nil, fun _ i cs hi => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact noItems_release h i cs hi
    · exact Family.not_mem_forwards_item hi
  | retry =>
    refine ⟨fun _ _ => List.not_mem_nil, fun _ i cs hi => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact noItems_retry h _ i cs hi
    · exact Family.not_mem_forwards_item hi
  | offer s => simp only [Family.act]; split <;> exact ⟨h, fun _ _ _ => by simp⟩
  | attest =>
    simp only [Family.act]
    split
    · exact ⟨(fun i cs => h i cs), fun _ _ _ => by simp⟩
    split
    · exact ⟨(fun i cs => h i cs), fun _ _ _ => by simp⟩
    · split <;> exact ⟨(fun i cs => h i cs), fun _ _ _ => by simp⟩

end Local

section Run

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

private noncomputable abbrev Proto (ep : EpbsParams) (E : Env V) := protoOf (epbsFamily ep) E

private def SamplesBounded (L : Family.Local ep (pubOf E)) (t : Time) : Prop :=
  L.time ≤ t ∧ ∀ x ∈ L.node.ac.observations, x.2 ≤ t

omit [DecidableEq V] in
private theorem SamplesBounded.mono {L : Family.Local ep (pubOf E)} {t u : Time}
    (h : SamplesBounded L t) (htu : t ≤ u) : SamplesBounded L u :=
  ⟨h.1.trans htu, fun x hx => (h.2 x hx).trans htu⟩

omit [DecidableEq V] in
private theorem SamplesBounded.recordOwn {L : Family.Local ep (pubOf E)} {t : Time}
    (h : SamplesBounded L t) (o : Wire.Object (Fintype.card V)) (ds) :
    SamplesBounded (Family.recordOwn L o ds) t := by
  have hr := samples_recordOwn L o ds
  exact ⟨hr.2.le.trans h.1, fun x hx => (hr.1.2 x hx).elim (h.2 x) (·.le.trans h.1)⟩

omit [DecidableEq V] in
private theorem SamplesBounded.act {L : Family.Local ep (pubOf E)} {t : Time}
    (h : SamplesBounded L t) (d : Duty) (hd : ∀ u, d = .receive u → u ≤ t) :
    SamplesBounded (Family.act L d).1 t := by
  have ha := samples_act L d
  have ht : dutyTime L d ≤ t := by
    cases d <;> first | exact h.1 | exact hd _ rfl
  exact ⟨ha.2.le.trans ht, fun x hx => (ha.1.2 x hx).elim (h.2 x) (·.le.trans ht)⟩

omit [DecidableEq V] in
private theorem due_receive_time {t u : Time} {d : Duty}
    (hd : d ∈ (Proto ep E).duties t) (he : d = .receive u) : u = t := by
  subst d
  change Duty.receive u ∈ [Duty.tick t] ++ (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then
    [.propose (t / (4 * E.ΔAC)).toNat] else []) ++
    (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
    [.receive t, .release, .attest, .retry] at hd
  split_ifs at hd <;> simpa using hd

private theorem run_samples_bounded (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (i : Nat) (hi : i ≤ ρ.events.length) (v : V) :
    SamplesBounded (ρ.stateBefore i v).st (ρ.cutTime i) := by
  induction i with
  | zero => exact ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | succ i ih =>
    have hi' : i < ρ.events.length := hi
    let e := ρ.events[i]
    have he : ρ.events[i]? = some e := List.getElem?_eq_getElem hi'
    have hcut : ρ.cutTime (i + 1) = e.time := by simp only [Run.cutTime, he]
    have hm : ρ.cutTime i ≤ ρ.cutTime (i + 1) :=
      ((sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, ρ⟩ hv).cutTime_mono
        i (i + 1) (Nat.le_succ i) hi
    rw [ρ.stateBefore_succ he, hcut]
    have h := (ih (Nat.le_of_lt hi')).mono (hm.trans_eq hcut)
    generalize he' : e = ev at h ⊢
    cases ev with
    | tick w t =>
      simp only [Run.step, Event.time] at h ⊢
      by_cases hw : v = w
      · subst w
        rw [Function.update_self]
        refine ρ.tick_invariant (fun L => SamplesBounded L t) _ _ _
          (fun L d hd hL => hL.act d (fun u he => (due_receive_time (E := E) hd he).le))
          (fun _ o ds _ hL => hL.recordOwn o ds) ⟨le_rfl, h.2⟩
      · simpa only [Function.update_of_ne hw] using h
    | deliver w o t =>
      simp only [Run.step, Event.time] at h ⊢
      by_cases hw : v = w
      · subst w
        rw [Function.update_self]
        refine ρ.deliver_invariant (fun L => SamplesBounded L t) _ _ _ _ ?_
          (fun _ o' ds _ hL => hL.recordOwn o' ds) h
        intro L d hd hL
        apply hL.act d
        intro u he
        change d ∈ [Duty.receive t, .release] at hd
        subst d
        rcases List.mem_cons.mp hd with h' | h'
        · exact (Duty.receive.inj h').le
        · cases List.mem_singleton.mp h'
      · simpa only [Function.update_of_ne hw] using h
    | restart w t =>
      simp only [Run.step, Event.time] at h ⊢
      by_cases hw : v = w
      · subst w
        rw [Function.update_self]
        exact ⟨le_rfl, h.2⟩
      · simpa only [Function.update_of_ne hw] using h

private theorem run_noItems (ρ : Run (epbsFamily ep) E) (i : Nat) (v : V) :
    NoItems (ρ.stateBefore i v).st := by
  induction i with
  | zero => exact fun _ _ => List.not_mem_nil
  | succ i ih =>
    cases he : ρ.events[i]? with
    | none =>
      have h : ρ.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      simp only [Run.stateBefore, List.take_of_length_le h, List.take_of_length_le (by omega :
        ρ.events.length ≤ i + 1)] at ih ⊢
      exact ih
    | some e =>
      rw [ρ.stateBefore_succ he]
      cases e with
      | tick w t =>
        simp only [Run.step]
        by_cases h : v = w
        · subst w
          rw [Function.update_self]
          exact ρ.tick_invariant (fun L => NoItems L) _ _ _
            (fun _ _ _ h => (noItems_act h _).1)
            (fun _ o ds _ h => noItems_recordOwn h o ds) ih
        · simpa only [Function.update_of_ne h] using ih
      | deliver w o t =>
        simp only [Run.step]
        by_cases h : v = w
        · subst w
          rw [Function.update_self]
          exact ρ.deliver_invariant (fun L => NoItems L) _ _ _ _
            (fun _ _ _ h => (noItems_act h _).1)
            (fun _ o' ds _ h => noItems_recordOwn h o' ds) ih
        · simpa only [Function.update_of_ne h] using ih
      | restart w t =>
        simp only [Run.step]
        by_cases h : v = w
        · subst w
          rw [Function.update_self]
          exact fun _ _ => List.not_mem_nil
        · simpa only [Function.update_of_ne h] using ih

omit [DecidableEq V] in
private theorem noItem_duties (ρ : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (Proto ep E)) {ds : List (Proto ep E).Duty} (h : NoItems nd.st)
    (hd : ∀ d ∈ ds, ∀ s, d ≠ Duty.propose s) {o : Wire.Object (Fintype.card V)}
    (ho : o ∈ (ρ.runDuties v nd ds).2) (it : Wire.Item (Fintype.card V)) :
    o.msg ≠ .item it := by
  induction ds generalizing nd with
  | nil => cases ho
  | cons d ds ih =>
    rw [ρ.runDuties_cons] at ho
    have htail : ∀ d ∈ ds, ∀ s, d ≠ Duty.propose s :=
      fun d hd' => hd d (List.mem_cons_of_mem _ hd')
    have hd' := noItems_act h d
    rw [ρ.dutyStep_eq] at ho
    split at ho
    · rename_i hkey
      rcases List.mem_append.mp ho with ho | ho
      · intro he
        have hc := releaseAll_subset (P := Proto ep E) ρ.hash (ρ.ownKey v) _ _ o ho
        obtain ⟨msg, cs, hm, _, _, rfl⟩ := (ρ.mem_signedCandidate (d := d)).mp hc
        change msg = .item it at he
        subst msg
        exact hd'.2 (hd d List.mem_cons_self) it cs hm
      · apply ih _ ?_ htail ho
        exact releaseAll_invariant (fun L : (Proto ep E).State => NoItems L) _ _ _ _
          (fun _ o ds _ h => noItems_recordOwn h o ds) hd'.1
    · exact ih nd h htail (by simpa using ho)

omit [DecidableEq V] in
private theorem NoProposerAppend.duties (ρ : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (Proto ep E)) (ds : List (Proto ep E).Duty)
    (hd : ∀ d ∈ ds, (∀ s, d ≠ Duty.propose s) ∧ (∀ t, d ≠ Duty.tick t)) :
    NoProposerAppend nd.st (ρ.runDuties v nd ds).1.st :=
  ρ.runDuties_invariant (fun L => NoProposerAppend nd.st L) v ds nd
    (fun L d h hL => hL.trans (NoProposerAppend.act_tail L d (hd d h).1 (hd d h).2))
    (fun L o ds _ hL => hL.trans (NoProposerAppend.recordOwn L o ds)) (.refl _)

omit [DecidableEq V] in
private theorem NoProposerAppend.emissions (ρ : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (Proto ep E)) (cs : List (Wire.Object (Fintype.card V))) :
    NoProposerAppend nd.st (releaseAll (Proto ep E) ρ.hash (ρ.ownKey v) nd cs).1.st :=
  releaseAll_invariant (fun L : (Proto ep E).State => NoProposerAppend nd.st L) _ _ _ _
    (fun L o ds _ hL => hL.trans (NoProposerAppend.recordOwn L o ds)) (.refl _)

omit [DecidableEq V] in
private theorem state_time_recordOwn (L : Family.Local ep (pubOf E))
    (o : Wire.Object (Fintype.card V)) (ds : List (Wire.Item (Fintype.card V) × Nat)) :
    (Family.recordOwn L o ds).time = L.time := (samples_recordOwn L o ds).2

omit [DecidableEq V] in
private theorem proposal_act (L : Family.Local ep (pubOf E)) (s : Nat)
    (it : Wire.Item (Fintype.card V)) (cs : List (Wire.Object (Fintype.card V)))
    (hm : (Model.Msg.item it, cs) ∈ (Family.act L (.propose s)).2) :
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let w := AC.walk sp A Φ L.time true
    (Family.act L (.propose s)).1.node.ac.tallies = w.1.tallies ∧
    it.slot = s ∧ Wire.parentRoot ep.genesisRoot it.parent = w.2.2.head.root ∧
    it.header.parentPayload = (if w.2.1.status = .full then
      some w.2.2.head.acPayload.bid.digest else none) := by
  classical
  let a := AC.proposal (Family.params L) (eraseState L.node.ac)
    (eraseFrame (Goldilocks.Node.frame L.node)) L.time
  have hr : (Goldilocks.Node.acProposal L.node L.time).2.2 = a.2 := rfl
  have ha : (Goldilocks.Node.acProposal L.node L.time).1.ac = a.1 := rfl
  have hact : (Family.act L (.propose s)).1.node.ac = a.1 := by
    rw [← ha]
    simp only [Family.act]
    split <;> rfl
  simp only [Family.act, hr] at hm
  have hjoined : AC.joined (Family.params L) (eraseState L.node.ac) L.time := by
    by_contra hn
    have he : a.2 = none := by simp only [a, AC.proposal, hn, not_false_eq_true, ↓reduceIte]
    rw [he] at hm
    exact List.not_mem_nil hm
  dsimp only [a] at hm
  simp only [AC.proposal, hjoined, not_true_eq_false, ↓reduceIte,
    List.mem_singleton, Prod.mk.injEq, Model.Msg.item.injEq] at hm
  rcases hm with ⟨rfl, _⟩
  refine ⟨?_,rfl,parentRoot_parentRef _ _,rfl⟩
  have h : a.1.tallies = (AC.walk (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) L.time true).1.tallies := by
    simp only [a, AC.proposal, hjoined, not_true_eq_false, ↓reduceIte]
  exact (congrArg State.tallies hact).trans h

omit [DecidableEq V] in
private theorem duties_at_slot (s : Nat) (hs : 0 < s) :
    (Proto ep E).duties (4 * E.ΔAC * s) =
      [.tick (4 * E.ΔAC * s), .propose s, .receive (4 * E.ΔAC * s), .release, .attest, .retry] := by
  have hΔ : 0 < 4 * E.ΔAC := Int.mul_pos (by decide) E.ΔAC_pos
  have ht := Int.mul_pos hΔ (show 0 < (s : Int) by omega)
  have h₂ : (0 : Int) ≠ 2 * E.ΔAC := ne_of_lt (Int.mul_pos (by decide) E.ΔAC_pos)
  change [.tick (4 * E.ΔAC * s)] ++
      (if 4 * E.ΔAC * s > 0 ∧ (4 * E.ΔAC * s) % (4 * E.ΔAC) = 0 then
        [Duty.propose ((4 * E.ΔAC * s) / (4 * E.ΔAC)).toNat] else []) ++
      (if (4 * E.ΔAC * s) % (4 * E.ΔAC) = 2 * E.ΔAC then
        [Duty.offer (((4 * E.ΔAC * s) / (4 * E.ΔAC)).toNat + 1)] else []) ++ _ = _
  simp [Int.mul_emod_right, Int.mul_ediv_cancel_left _ hΔ.ne', ht, h₂]
  rfl

omit [DecidableEq V] in
private theorem noItems_duties (ρ : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (Proto ep E)) (ds : List (Proto ep E).Duty) (h : NoItems nd.st) :
    NoItems (ρ.runDuties v nd ds).1.st :=
  ρ.runDuties_invariant (fun L => NoItems L) v ds nd
    (fun _ d _ hL => (noItems_act hL d).1) (fun _ o es _ hL => noItems_recordOwn hL o es) h

omit [DecidableEq V] in
private theorem noItem_gossip (ρ : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (Proto ep E)) (t : Time) {o : Wire.Object (Fintype.card V)}
    (ho : o ∈ (releaseAll (Proto ep E) ρ.hash (ρ.ownKey v) nd
      (gossipCandidates (Proto ep E) nd.st t)).2) (it : Wire.Item (Fintype.card V)) :
    o.msg ≠ .item it := by
  have hc := releaseAll_subset (P := Proto ep E) ρ.hash (ρ.ownKey v) _ _ o ho
  change o ∈ gossipCandidates (Proto ep E) nd.st t at hc
  intro he
  obtain ⟨mc, hm, rfl⟩ := mem_gossipCandidates.mp hc
  change mc ∈ (if nd.st.relay.isEmpty then [] else
    [(Model.Msg.data Wire.Body.forwarded, nd.st.relay)] :
      List (Family.Candidate (Fintype.card V))) at hm
  split at hm
  · cases hm
  · obtain rfl := List.mem_singleton.mp hm
    cases he

omit [DecidableEq V] in
private theorem tick_start_append (ρ : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (Proto ep E)) (s : Nat) (t : Time) (ht : t = 4 * E.ΔAC * s) :
    NoProposerAppend nd.st (ρ.dutyStep v nd (.tick t)).1.st ∧
    (ρ.dutyStep v nd (.tick t)).1.st.time = nd.st.time := by
  rw [ρ.dutyStep_eq v nd (Duty.tick t)]
  split
  · have h := act_tick_start nd.st t s ht
    change NoProposerAppend nd.st (releaseAll (Proto ep E) ρ.hash (ρ.ownKey v)
      ⟨(Family.act nd.st (.tick t)).1, nd.seen⟩ _).1.st ∧ _
    refine ⟨(NoProposerAppend.of_eq (by rw [h]; rfl)).trans
      (NoProposerAppend.emissions ρ v _ _), ?_⟩
    apply releaseAll_invariant (fun L : (Proto ep E).State => L.time = nd.st.time)
    · intro L o es _ hL
      exact (state_time_recordOwn L o es).trans hL
    · change (Family.act nd.st (.tick t)).1.time = nd.st.time
      rw [h]
  · exact ⟨.refl _, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- An item released by a tick at the proposal time of slot `s > 0` is released by that tick's
`.propose s` duty, run after the clock and the `.tick` duty. -/
private theorem tick_item_proposal (ρ : Run (epbsFamily ep) E) {i : Nat} {v : V} {s : Nat}
    (hpos : 0 < s) (htick : ρ.events[i]? = some (.tick v (4 * E.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ ρ.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    o ∈ (ρ.dutyStep v (ρ.dutyStep v ⟨(Proto ep E).clock (ρ.stateBefore i v).st
      (4 * E.ΔAC * s) (mempool ρ.inbox v (4 * E.ΔAC * s)), (ρ.stateBefore i v).seen⟩
      (.tick (4 * E.ΔAC * s))).1 (.propose s)).2 := by
  classical
  let t : Time := 4 * E.ΔAC * s
  change ρ.events[i]? = some (.tick v t) at htick
  let nd := ρ.stateBefore i v
  let pre : Model.Node (Proto ep E) := ⟨(Proto ep E).clock nd.st t
    (mempool ρ.inbox v t), nd.seen⟩
  have ho' : o ∈ (ρ.tick nd v t).2 := by
    change o ∈ ρ.releasesAt i at ho
    simpa only [Run.releasesAt, htick] using ho
  have hawake : E.awake v t = true := by
    cases h : E.awake v t
    · rw [ρ.tick_of_asleep nd v t h] at ho'
      cases ho'
    · rfl
  let tail : List (Proto ep E).Duty := [.receive t, .release, .attest, .retry]
  let d : (Proto ep E).Duty := .propose s
  let mid := (ρ.dutyStep v pre (.tick t)).1
  let next := (ρ.dutyStep v mid d).1
  let fin := (ρ.runDuties v next tail).1
  let cs := gossipCandidates (Proto ep E) fin.st t
  have hds : (Proto ep E).duties t = .tick t :: d :: tail := duties_at_slot s hpos
  have hrun : ρ.tick nd v t = ((releaseAll (Proto ep E) ρ.hash (ρ.ownKey v) fin cs).1,
      (ρ.dutyStep v pre (.tick t)).2 ++ ((ρ.dutyStep v mid d).2 ++
        (ρ.runDuties v next tail).2) ++
        (releaseAll (Proto ep E) ρ.hash (ρ.ownKey v) fin cs).2) := by
    rw [ρ.tick_of_awake nd v t hawake, hds, ρ.runDuties_cons v pre (.tick t) (d :: tail),
      ρ.runDuties_cons v mid d tail]
  have hNo : NoItems pre.st := run_noItems ρ i v
  have hmid : NoItems mid.st := by
    have h := noItems_duties ρ v pre [.tick t] hNo
    rw [ρ.runDuties_cons v pre (.tick t) [], ρ.runDuties_nil] at h
    exact h
  have hnext : NoItems next.st := by
    have h := noItems_duties ρ v mid [d] hmid
    rw [ρ.runDuties_cons v mid d [], ρ.runDuties_nil] at h
    exact h
  change o ∈ (ρ.dutyStep v mid d).2
  rw [hrun] at ho'
  rcases List.mem_append.mp ho' with ho' | ho'
  · rcases List.mem_append.mp ho' with ho' | ho'
    · have ho'' : o ∈ (ρ.runDuties v pre [.tick t]).2 := by
        rw [ρ.runDuties_cons v pre (.tick t) [], ρ.runDuties_nil, List.append_nil]; exact ho'
      exact (noItem_duties ρ v pre hNo (by
        intro e he s
        obtain rfl := List.mem_singleton.mp he
        exact Duty.noConfusion) ho'' it hm).elim
    · rcases List.mem_append.mp ho' with ho' | ho'
      · exact ho'
      · exact (noItem_duties ρ v next hnext (by
          intro e he s
          change e ∈ [Duty.receive t, .release, .attest, .retry] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;> exact Duty.noConfusion) ho' it hm).elim
  · exact (noItem_gossip ρ v fin t ho' it hm).elim

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq V] in
private theorem recordOwn_input (L : Family.Local ep (pubOf E)) (o : Wire.Object (Fintype.card V))
    (ds : List (Wire.Item (Fintype.card V) × Nat)) (ht : L.atTick = true) :
    (Family.recordOwn L o ds).atTick = true ∧
      (Family.recordOwn L o ds).node.ac.input = L.node.ac.input := by
  classical
  have opt (U : Family.Local ep (pubOf E)) (A : State (Fintype.card V))
      (Φ : Frame (Fintype.card V)) :
      (AC.optimistic (Family.params U) A Φ U.time).input = A.input := by
    simp only [AC.optimistic]
    split <;> split_ifs <;> first | rfl | (unfold AC.record; split <;> rfl)
  have recv (U : Family.Local ep (pubOf E)) (A : State (Fintype.card V))
      (m : Message (Fintype.card V)) :
      (AC.receive (Family.params U) A U.time m).input = A.input := by
    cases m <;> simp only [AC.receive] <;> (try split) <;> rfl
  have head (U : Family.Local ep (pubOf E)) (A : State (Fintype.card V))
      (Φ : Frame (Fintype.card V)) :
      (AC.tryHead (Family.params U) A Φ U.time U.key).1.input = A.input := by
    simp only [AC.tryHead]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    · rw [opt U, recv U]
      rfl
  have message (U : Family.Local ep (pubOf E)) (m : Message (Fintype.card V)) :
      (Family.transition U (Goldilocks.Node.onMessage U.key U.node U.time m)).node.ac.input =
        U.node.ac.input := by
    change (AC.tryHead (Family.params U) (AC.optimistic (Family.params U)
      (AC.receive (Family.params U) (eraseState U.node.ac) U.time m) _ U.time)
      _ U.time U.key).1.input = _
    rw [head U, opt U, recv U]
    rfl
  have block (U : Family.Local ep (pubOf E))
      (st : Goldilocks.NodeState (epbsAC (Family.params U))) (B : Beacon (Fintype.card V)) :
      (Goldilocks.Node.onBlock U.key st U.time B).1.ac.input = st.ac.input := by
    simp only [Goldilocks.Node.onBlock]
    split
    · rfl
    split
    · rfl
    · change (AC.tryHead (Family.params U) (AC.optimistic (Family.params U) _ _ U.time)
        _ U.time U.key).1.input = _
      rw [head U, opt U]
      split <;> rfl
  let Stable (U : Family.Local ep (pubOf E)) := U.atTick = true ∧ U.node.ac.input = L.node.ac.input
  have stable_ite {P : Prop} {d : Decidable P} {U W} (hU : Stable U) (hW : Stable W) :
      Stable (@ite _ P d U W) := by
    by_cases h : P
    · rw [ite_eq_left h]; exact hU
    · rw [ite_eq_right h]; exact hW
  have release (U : Family.Local ep (pubOf E)) (h : Stable U) : Stable (Family.release U) := by
    simp only [Family.release]; split <;> exact h
  have publish (U : Family.Local ep (pubOf E)) (src) (res)
      (hp : U.atTick = true) (hi : res.1.ac.input = L.node.ac.input) :
      Stable (Family.publish U src res) := ⟨hp, hi⟩
  have ingest : Stable (Family.ingest (Family.noteProposals L [o] ds) o ds) := by
    have h : Stable L := ⟨ht, rfl⟩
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
    next =>
      split
      · exact publish _ _ _ ht ((message _ _).trans rfl)
      · exact h
    next => split <;> exact h
    next => exact h
    next =>
      split
      next k slot digest hk hd =>
        split
        · apply stable_ite
          · exact ⟨ht, (block (Family.noteProposals L [o] ds) _ _).trans rfl⟩
          · exact publish _ _ _ ht ((block (Family.noteProposals L [o] ds) _ _).trans rfl)
        · exact h
      next => exact h
  let U := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have h : Stable U := release _ ingest
  change Stable (Family.recordOwn L o ds)
  unfold Family.recordOwn
  dsimp only
  generalize he : Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds) = W
  have hW : Stable W := he ▸ h
  have retry (Y : Family.Local ep (pubOf E)) (d : Decidable (L.atTick = true)) :
      Family.retry (@ite Nat (L.atTick = true) d 0 Y.pending.length) Y = Y := by
    rw [ite_eq_left ht, Family.retry]
  simp only [retry]
  exact hW

set_option backward.isDefEq.respectTransparency false in
/-- A released proposal carries the mempool encoded by the clock of its own tick. -/
theorem released_item_input {r : (epbsSystem ep V).Run} {i : Nat} {v : V} {s : Nat}
    (hpos : 0 < s) (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    it.input = Blocks.encodeTxs (mempool r.2.inbox v (4 * r.1.ΔAC * s)) := by
  classical
  let t : Time := 4 * r.1.ΔAC * s
  let ρ := r.2
  let nd := ρ.stateBefore i v
  let tx := mempool ρ.inbox v t
  let pre : Model.Node (Proto ep r.1) := ⟨(Proto ep r.1).clock nd.st t tx, nd.seen⟩
  let mid := (ρ.dutyStep v pre (.tick t)).1
  let Stable (U : (Proto ep r.1).State) := U.atTick = true ∧ U.node.ac.input = Blocks.encodeTxs tx
  have hmid : Stable mid.st := by
    change Stable (ρ.dutyStep v pre (.tick t)).1.st
    rw [ρ.dutyStep_eq]
    split
    · apply releaseAll_invariant Stable
      · intro U x ds _ hU
        obtain ⟨htick, hin⟩ := recordOwn_input U x ds hU.1
        exact ⟨htick, hin.trans hU.2⟩
      · change (Family.act pre.st (.tick t)).1.atTick = true ∧
          (Family.act pre.st (.tick t)).1.node.ac.input = Blocks.encodeTxs tx
        rw [act_tick_start pre.st t s rfl]
        exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hproposal : o ∈ (ρ.dutyStep v mid (.propose s)).2 := tick_item_proposal ρ hpos htick ho hm
  rw [ρ.dutyStep_eq] at hproposal
  split at hproposal
  · have hc := releaseAll_subset (P := Proto ep r.1) ρ.hash (ρ.ownKey v) _ _ o hproposal
    obtain ⟨msg, args, hmem, _, _, hobj⟩ := (ρ.mem_signedCandidate (d := .propose s)).mp hc
    have hmsg : msg = .item it := (congrArg Model.Obj.msg hobj).symm.trans hm
    subst msg
    change (.item it, args) ∈ (Family.act mid.st (.propose s)).2 at hmem
    simp only [Family.act] at hmem
    split at hmem
    · cases hmem
    · simp only [List.mem_singleton, Prod.mk.injEq, Model.Msg.item.injEq] at hmem
      obtain ⟨rfl, _⟩ := hmem
      exact hmid.2
  · cases hproposal

set_option backward.isDefEq.respectTransparency false in
/-- A tick at the proposal time of slot `s > 0` that releases an item ran its duties: the node
was awake, its duty list starts with `.tick` then `.propose s`, and it holds the propose role. -/
theorem released_item_propose_selected {r : (epbsSystem ep V).Run} {i : Nat} {v : V} {s : Nat}
    (hpos : 0 < s) (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    r.1.awake v (4 * r.1.ΔAC * s) = true ∧
      (protoOf (epbsFamily ep) r.1).duties (4 * r.1.ΔAC * s) =
        [.tick (4 * r.1.ΔAC * s), .propose s, .receive (4 * r.1.ΔAC * s), .release, .attest,
          .retry] ∧
      r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.propose s)) := by
  let ρ := r.2
  have htick' : ρ.events[i]? = some (.tick v (4 * r.1.ΔAC * s)) := htick
  have ho' : o ∈ (ρ.tick (ρ.stateBefore i v) v (4 * r.1.ΔAC * s)).2 := by
    change o ∈ ρ.releasesAt i at ho
    simpa only [Run.releasesAt, htick'] using ho
  refine ⟨?_, duties_at_slot s hpos, ?_⟩
  · cases h : r.1.awake v (4 * r.1.ΔAC * s)
    · rw [ρ.tick_of_asleep _ v _ h] at ho'
      cases ho'
    · rfl
  · have hproposal := tick_item_proposal ρ hpos htick ho hm
    by_contra hn
    rw [ρ.dutyStep_eq, ite_eq_right hn] at hproposal
    cases hproposal

set_option backward.isDefEq.respectTransparency false in
/-- **A released item comes from the event's propose duty.** An item released by node `v`'s
tick at the proposal time `4 ΔAC s` of slot `s > 0` is a signed candidate of that tick's
`.propose s` duty, run on the local state `L` after the tick's clock and `.tick` duty, at time
`4 ΔAC s`. That duty appends exactly one proposer tally `q` to `L`'s tallies; `q` is the only
proposer tally among the tallies recorded at the event (`Reads.talliesAt`). `L`'s observations
persist to the next cut, and every property preserved by the duties, own recording and the clock
holds at `L` once it holds at the event's cut. -/
theorem released_item_propose_read {r : (epbsSystem ep V).Run} {i : Nat} {v : V} {s : Nat}
    (hpos : 0 < s) (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    let L : Family.Local ep (pubOf r.1) := (r.2.dutyStep v
      ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st (4 * r.1.ΔAC * s)
        (mempool r.2.inbox v (4 * r.1.ΔAC * s)), (r.2.stateBefore i v).seen⟩
      (.tick (4 * r.1.ΔAC * s))).1.st
    L.time = 4 * r.1.ΔAC * s ∧
      (∃ args, (Model.Msg.item it, args) ∈ (Family.act L (.propose s)).2 ∧
        o = .mk (.signed (r.2.ownKey v)
          ((protoOf (epbsFamily ep) r.1).candidateRole (.propose s) (.item it))) (.item it) args) ∧
      (∃ q ∈ Reads.talliesAt r v i,
        (Family.act L (.propose s)).1.node.ac.tallies = q :: L.node.ac.tallies ∧
        q.kind = .proposer ∧
        ∀ q' ∈ Reads.talliesAt r v i, q'.kind = .proposer → q' = q) ∧
      (L.node.ac.observations ⊆ (Reads.atCut r v (i + 1)).node.ac.observations ∧
        L.node.ac.envelopes ⊆ (Reads.atCut r v (i + 1)).node.ac.envelopes) ∧
      ∀ Q : Family.Local ep (pubOf r.1) → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
        (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
        (∀ U u tx, Q U → Q ((protoOf (epbsFamily ep) r.1).clock U u tx)) →
        Q (Reads.atCut r v i) → Q L := by
  intro L₀
  classical
  let t : Time := 4 * r.1.ΔAC * s
  let ρ := r.2
  change ρ.events[i]? = some (.tick v t) at htick
  let nd := ρ.stateBefore i v
  let pre : Model.Node (Proto ep r.1) := ⟨(Proto ep r.1).clock nd.st t
    (mempool ρ.inbox v t), nd.seen⟩
  have ho' : o ∈ (ρ.tick nd v t).2 := by
    change o ∈ ρ.releasesAt i at ho
    simpa only [Run.releasesAt, htick] using ho
  have hawake : r.1.awake v t = true := by
    cases h : r.1.awake v t
    · rw [ρ.tick_of_asleep nd v t h] at ho'
      cases ho'
    · rfl
  let tail : List (Proto ep r.1).Duty := [.receive t, .release, .attest, .retry]
  let d : (Proto ep r.1).Duty := .propose s
  let mid := (ρ.dutyStep v pre (.tick t)).1
  let next := (ρ.dutyStep v mid d).1
  let fin := (ρ.runDuties v next tail).1
  let cs := gossipCandidates (Proto ep r.1) fin.st t
  have hds : (Proto ep r.1).duties t = .tick t :: d :: tail := duties_at_slot s hpos
  have hrun : ρ.tick nd v t = ((releaseAll (Proto ep r.1) ρ.hash (ρ.ownKey v) fin cs).1,
      (ρ.dutyStep v pre (.tick t)).2 ++ ((ρ.dutyStep v mid d).2 ++
        (ρ.runDuties v next tail).2) ++
        (releaseAll (Proto ep r.1) ρ.hash (ρ.ownKey v) fin cs).2) := by
    rw [ρ.tick_of_awake nd v t hawake, hds, ρ.runDuties_cons v pre (.tick t) (d :: tail),
      ρ.runDuties_cons v mid d tail]
  have hproposal : o ∈ (ρ.dutyStep v mid d).2 := tick_item_proposal ρ hpos htick ho hm
  have hsel : ρ.ownKey v ∈ ρ.sel ((Proto ep r.1).role d) := by
    by_contra hn
    rw [ρ.dutyStep_eq, ite_eq_right hn] at hproposal
    cases hproposal
  have hstep := ρ.dutyStep_eq v mid d
  rw [ite_eq_left hsel] at hstep
  rw [hstep] at hproposal
  have hcan := releaseAll_subset (P := Proto ep r.1) ρ.hash (ρ.ownKey v) _ _ o hproposal
  obtain ⟨msg, args, hmem, _, _, hobj⟩ := (ρ.mem_signedCandidate (d := d)).mp hcan
  have hmsg : msg = .item it := (congrArg Model.Obj.msg hobj).symm.trans hm
  subst msg
  have hact := proposal_act mid.st s it args hmem
  let L := mid.st
  have hpre := tick_start_append ρ v pre s t rfl
  have htime : L.time = t := hpre.2
  let w := AC.walk (Family.params L) (eraseState L.node.ac)
    (eraseFrame (Goldilocks.Node.frame L.node)) t true
  have hwalk : (Family.act L (.propose s)).1.node.ac.tallies = w.1.tallies := by
    dsimp only [w]
    rw [← htime]; exact hact.1
  have ⟨q, hq, hk⟩ : ∃ q, w.1.tallies = q :: L.node.ac.tallies ∧ q.kind = .proposer :=
    ⟨_, rfl, rfl⟩
  let postAct : Model.Node (Proto ep r.1) := ⟨(Family.act L (.propose s)).1, mid.seen⟩
  have hafter : NoProposerAppend postAct.st next.st := by
    change NoProposerAppend postAct.st (ρ.dutyStep v mid d).1.st
    rw [hstep]
    exact NoProposerAppend.emissions ρ v postAct _
  have htail : NoProposerAppend next.st fin.st := by
    apply NoProposerAppend.duties
    intro e he
    change e ∈ [Duty.receive t, .release, .attest, .retry] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      exact ⟨fun _ => Duty.noConfusion, fun _ => Duty.noConfusion⟩
  have hpost := hafter.trans (htail.trans (NoProposerAppend.emissions ρ v fin cs))
  obtain ⟨ys,hy,hys⟩ := hpost
  obtain ⟨xs,hx,hxs⟩ := hpre.1
  have happ : postAct.st.node.ac.tallies = q :: (xs ++ nd.st.node.ac.tallies) :=
    hwalk.trans (hq.trans (congrArg (List.cons q) hx))
  have hts : Reads.talliesAt r v i = (ys ++ q :: xs).reverse := by
    unfold Reads.talliesAt Reads.atCut
    let ps := (ρ.stateBefore (i + 1) v).st.node.ac.tallies
    change (ps.take (ps.length - nd.st.node.ac.tallies.length)).reverse = _
    dsimp only [ps]
    have hcut : ρ.stateBefore (i + 1) v = (ρ.tick nd v t).1 := by
      rw [ρ.stateBefore_succ htick]
      exact Function.update_self v _ _
    rw [hcut]
    change ((ρ.tick nd v t).1.st.node.ac.tallies.take
      ((ρ.tick nd v t).1.st.node.ac.tallies.length - nd.st.node.ac.tallies.length)).reverse = _
    have H : (ρ.tick nd v t).1.st.node.ac.tallies = (ys ++ q :: xs) ++ nd.st.node.ac.tallies := by
      rw [hrun]
      change (releaseAll (Proto ep r.1) ρ.hash (ρ.ownKey v) fin cs).1.st.node.ac.tallies = _
      rw [hy, happ, List.append_assoc]
      rfl
    rw [H]
    have hlen : ((ys ++ q :: xs) ++ nd.st.node.ac.tallies).length =
        (ys ++ q :: xs).length + nd.st.node.ac.tallies.length := List.length_append
    rw [hlen, Nat.add_sub_cancel]
    exact congrArg List.reverse (List.take_left (l₁ := ys ++ q :: xs))
  refine ⟨htime, ⟨args, hmem, hobj⟩, ⟨q, ?_, hwalk.trans hq, hk, ?_⟩, ?_, ?_⟩
  · rw [hts, List.mem_reverse]
    exact List.mem_append_right _ List.mem_cons_self
  · intro q' hq' hk'
    rw [hts, List.mem_reverse, List.mem_append, List.mem_cons] at hq'
    rcases hq' with hq' | rfl | hq'
    · exact (hys _ hq' hk').elim
    · rfl
    · exact (hxs _ hq' hk').elim
  · have hcut : ρ.stateBefore (i + 1) v = (ρ.tick nd v t).1 := by
      rw [ρ.stateBefore_succ htick]
      exact Function.update_self v _ _
    change L.node.ac.observations ⊆ (ρ.stateBefore (i + 1) v).st.node.ac.observations ∧
      L.node.ac.envelopes ⊆ (ρ.stateBefore (i + 1) v).st.node.ac.envelopes
    rw [hcut, hrun]
    have duties (U : Model.Node (Proto ep r.1)) (ds : List (Proto ep r.1).Duty) :
        U.st.node.ac.observations ⊆ (ρ.runDuties v U ds).1.st.node.ac.observations ∧
          U.st.node.ac.envelopes ⊆ (ρ.runDuties v U ds).1.st.node.ac.envelopes :=
      ρ.runDuties_invariant (fun X => U.st.node.ac.observations ⊆ X.node.ac.observations ∧
          U.st.node.ac.envelopes ⊆ X.node.ac.envelopes) v ds U
        (fun X x _ h => ⟨List.Subset.trans h.1 (samples_act X x).1.1,
          List.Subset.trans h.2 (act_envelopes_mono X x)⟩)
        (fun X o xs _ h => ⟨List.Subset.trans h.1 (samples_recordOwn X o xs).1.1,
          List.Subset.trans h.2 (recordOwn_envelopes_mono X o xs)⟩)
        ⟨List.Subset.refl _, List.Subset.refl _⟩
    have hn := duties mid [d]
    rw [ρ.runDuties_cons v mid d [], ρ.runDuties_nil] at hn
    have hf := releaseAll_invariant
      (fun X : (Proto ep r.1).State => fin.st.node.ac.observations ⊆ X.node.ac.observations ∧
        fin.st.node.ac.envelopes ⊆ X.node.ac.envelopes)
      ρ.hash (ρ.ownKey v) fin cs (fun X o xs _ h =>
        ⟨List.Subset.trans h.1 (samples_recordOwn X o xs).1.1,
          List.Subset.trans h.2 (recordOwn_envelopes_mono X o xs)⟩)
      ⟨List.Subset.refl _, List.Subset.refl _⟩
    have ht := duties next tail
    exact ⟨List.Subset.trans hn.1 (List.Subset.trans ht.1 hf.1),
      List.Subset.trans hn.2 (List.Subset.trans ht.2 hf.2)⟩
  · intro Q hact hrec hclock h0
    have h := ρ.runDuties_invariant Q v [.tick t] pre (fun U d _ hU => hact U d hU)
      (fun U o ds _ hU => hrec U o ds hU) (hclock _ _ _ h0)
    rw [ρ.runDuties_cons v pre (.tick t) [], ρ.runDuties_nil] at h
    exact h


/-- `released_item_propose_read` without naming the read state. -/
theorem released_item_propose {r : (epbsSystem ep V).Run} {i : Nat} {v : V} {s : Nat}
    (hpos : 0 < s) (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    ∃ L : Family.Local ep (pubOf r.1), L.time = 4 * r.1.ΔAC * s ∧
      (∃ args, (Model.Msg.item it, args) ∈ (Family.act L (.propose s)).2 ∧
        o = .mk (.signed (r.2.ownKey v)
          ((protoOf (epbsFamily ep) r.1).candidateRole (.propose s) (.item it))) (.item it) args) ∧
      (∃ q ∈ Reads.talliesAt r v i,
        (Family.act L (.propose s)).1.node.ac.tallies = q :: L.node.ac.tallies ∧
        q.kind = .proposer ∧
        ∀ q' ∈ Reads.talliesAt r v i, q'.kind = .proposer → q' = q) ∧
      (L.node.ac.observations ⊆ (Reads.atCut r v (i + 1)).node.ac.observations ∧
        L.node.ac.envelopes ⊆ (Reads.atCut r v (i + 1)).node.ac.envelopes) ∧
      ∀ Q : Family.Local ep (pubOf r.1) → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
        (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
        (∀ U u tx, Q U → Q ((protoOf (epbsFamily ep) r.1).clock U u tx)) →
        Q (Reads.atCut r v i) → Q L :=
  ⟨_, released_item_propose_read hpos htick ho hm⟩

omit [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
private theorem walk_of_propose_act {C : Beacon (Fintype.card V)}
    (L : Family.Local ep (pubOf E)) {t : Time} (htime : L.time = t)
    {it : Wire.Item (Fintype.card V)} {args : List (Wire.Object (Fintype.card V))}
    (hmem : (Model.Msg.item it, args) ∈ (Family.act L (.propose C.slot)).2)
    {q : Tally (Fintype.card V)}
    (happ : (Family.act L (.propose C.slot)).1.node.ac.tallies = q :: L.node.ac.tallies)
    {k : Fin (Fintype.card V)} {d : Nat} (hbeacon : C = it.beacon ep.genesisRoot d k) :
    let w := AC.walk (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t true
    w.1.tallies = q :: (eraseState L.node.ac).tallies ∧ C.parent = some w.2.2.head.root ∧
      C.acPayload.parentPayload = (if w.2.1.status = .full then
        some w.2.2.head.acPayload.bid.digest else none) := by
  subst htime
  have hact := proposal_act L C.slot it args hmem
  refine ⟨hact.1.symm.trans happ, ?_, ?_⟩
  · exact (congrArg Goldilocks.Block.parent hbeacon).trans (congrArg some hact.2.2.1)
  · exact (congrArg (fun B => B.acPayload.parentPayload) hbeacon).trans hact.2.2.2

set_option backward.isDefEq.respectTransparency false in
/-- The unique new proposer tally comes from the same walk as the signed header, run on the
local state the proposal duty reads: the tick's clock and `.tick` duty applied to the cut. -/
theorem proposed_walk_read {r : (epbsSystem ep V).Run} {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) :
    let t : Time := 4 * r.1.ΔAC * C.slot
    let v := r.2.key C.proposer
    let L : Family.Local ep (pubOf r.1) := (r.2.dutyStep v
      ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
        (mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩ (.tick t)).1.st
    L.time = t ∧
      let sp := Family.params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      let w := AC.walk sp A Φ t true
      ∃ q ∈ Reads.talliesAt r v i,
        w.1.tallies = q :: A.tallies ∧ q.kind = .proposer ∧
        (∀ q' ∈ Reads.talliesAt r v i, q'.kind = .proposer → q' = q) ∧
        C.parent = some w.2.2.head.root ∧
        (C.acPayload.parentPayload = (if w.2.1.status = .full then
          some w.2.2.head.acPayload.bid.digest else none)) ∧
      (L.node.ac.observations ⊆ (Reads.atCut r v (i + 1)).node.ac.observations ∧
        L.node.ac.envelopes ⊆ (Reads.atCut r v (i + 1)).node.ac.envelopes) ∧
      ∀ Q : Family.Local ep (pubOf r.1) → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
        (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
        (∀ U u tx, Q U → Q ((protoOf (epbsFamily ep) r.1).clock U u tx)) →
        Q (Reads.atCut r v i) → Q L := by
  intro t v L
  classical
  obtain ⟨htick, o, ho, it, hm, _, hbeacon⟩ := hC
  obtain ⟨htime, ⟨args, hmem, -⟩, ⟨q, hq, happ, hk, huniq⟩, hobs, hreach⟩ :=
    released_item_propose_read hpos htick ho hm
  obtain ⟨h1, h2, h3⟩ := walk_of_propose_act L htime hmem happ hbeacon
  exact ⟨htime, q, hq, h1, hk, huniq, h2, h3, hobs, hreach⟩

set_option backward.isDefEq.respectTransparency false in
/-- `proposed_walk_read` without naming the read state. -/
theorem proposed_walk {r : (epbsSystem ep V).Run} {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) :
    let t : Time := 4 * r.1.ΔAC * C.slot
    let v := r.2.key C.proposer
    ∃ L : Family.Local ep (pubOf r.1), L.time = t ∧
      let sp := Family.params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      let w := AC.walk sp A Φ t true
      ∃ q ∈ Reads.talliesAt r v i,
        w.1.tallies = q :: A.tallies ∧ q.kind = .proposer ∧
        (∀ q' ∈ Reads.talliesAt r v i, q'.kind = .proposer → q' = q) ∧
        C.parent = some w.2.2.head.root ∧
        (C.acPayload.parentPayload = (if w.2.1.status = .full then
          some w.2.2.head.acPayload.bid.digest else none)) ∧
      (L.node.ac.observations ⊆ (Reads.atCut r v (i + 1)).node.ac.observations ∧
        L.node.ac.envelopes ⊆ (Reads.atCut r v (i + 1)).node.ac.envelopes) ∧
      ∀ Q : Family.Local ep (pubOf r.1) → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
        (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
        (∀ U u tx, Q U → Q ((protoOf (epbsFamily ep) r.1).clock U u tx)) →
        Q (Reads.atCut r v i) → Q L :=
  ⟨_, proposed_walk_read hC hpos⟩

omit [DecidableEq V] in
/-- A proposal duty releases at most one candidate. -/
private theorem act_propose_eq (L : Family.Local ep (pubOf E)) (s : Nat)
    {x y : Family.Candidate (Fintype.card V)}
    (hx : x ∈ (Family.act L (.propose s)).2) (hy : y ∈ (Family.act L (.propose s)).2) :
    x = y := by
  revert hx hy
  simp only [Family.act]
  split
  · intro hx; cases hx
  · intro hx hy
    rw [List.mem_singleton] at hx hy
    rw [hx, hy]

omit [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
/-- An item released by a `.propose s` duty is its signed candidate, of slot `s`. -/
private theorem propose_step_item (ρ : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (Proto ep E)) (s : Nat) {o : Wire.Object (Fintype.card V)}
    (ho : o ∈ (ρ.dutyStep v nd (.propose s)).2) {it : Wire.Item (Fintype.card V)}
    (hm : o.msg = .item it) :
    ∃ args, (Model.Msg.item it, args) ∈ (Family.act nd.st (.propose s)).2 ∧
      o = (.mk (.signed (ρ.ownKey v) (Role.proposer s)) (.item it) args :
        Wire.Object (Fintype.card V)) := by
  by_cases hsel : ρ.ownKey v ∈ ρ.sel ((Proto ep E).role (.propose s))
  · have hstep := ρ.dutyStep_eq v nd (.propose s)
    rw [ite_eq_left hsel] at hstep
    rw [hstep] at ho
    have hcan := releaseAll_subset (P := Proto ep E) ρ.hash (ρ.ownKey v) _ _ o ho
    obtain ⟨msg, args, hmem, _, _, hobj⟩ := (ρ.mem_signedCandidate (d := .propose s)).mp hcan
    have hmsg : msg = .item it := (congrArg Model.Obj.msg hobj).symm.trans hm
    subst msg
    have hsl := (proposal_act nd.st s it args hmem).2.1
    refine ⟨args, hmem, hobj.trans ?_⟩
    change Model.Obj.mk (.signed (ρ.ownKey v) (Role.proposer it.slot)) _ _ = _
    rw [hsl]
  · rw [ρ.dutyStep_eq, ite_eq_right hsel] at ho
    cases ho

set_option backward.isDefEq.respectTransparency false in
/-- An item is released only by a tick at the proposal time of a slot `s > 0`. -/
private theorem item_release_tick (ρ : Run (epbsFamily ep) E) {i : Nat} {v : V} {t : Time}
    (hs : ρ.SendsAt v i t) {o : Wire.Object (Fintype.card V)} (ho : o ∈ ρ.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    ∃ s : Nat, 0 < s ∧ t = 4 * E.ΔAC * s ∧ ρ.events[i]? = some (.tick v t) := by
  have hNo : NoItems (ρ.stateBefore i v).st := run_noItems ρ i v
  rcases hs with he | ⟨p, he⟩
  · have ho' : o ∈ (ρ.tick (ρ.stateBefore i v) v t).2 := by
      simpa only [Run.releasesAt, he] using ho
    by_cases hc : t > 0 ∧ t % (4 * E.ΔAC) = 0
    · have hΔ : 0 < 4 * E.ΔAC := Int.mul_pos (by decide) E.ΔAC_pos
      have hq : t = 4 * E.ΔAC * (t / (4 * E.ΔAC)) :=
        (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hc.2)).symm
      obtain ⟨q, hq, hqpos⟩ : ∃ q : Int, t = 4 * E.ΔAC * q ∧ 0 < q := by
        refine ⟨_, hq, ?_⟩
        by_contra hneg
        have h0 := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp hneg) hΔ.le
        rw [Int.mul_zero, ← hq] at h0
        exact absurd hc.1 (Int.not_lt.mpr h0)
      refine ⟨q.toNat, by omega, ?_, he⟩
      rw [Int.toNat_of_nonneg hqpos.le]
      exact hq
    · exfalso
      cases hw : E.awake v t
      · rw [ρ.tick_of_asleep _ v t hw] at ho'
        cases ho'
      rw [ρ.tick_of_awake _ v t hw] at ho'
      rcases List.mem_append.mp ho' with ho' | ho'
      · refine noItem_duties ρ v _ ?_ ?_ ho' it hm
        · exact hNo
        intro d hd s' hds
        subst hds
        change Duty.propose s' ∈ [Duty.tick t] ++
          (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then
            [Duty.propose (t / (4 * E.ΔAC)).toNat] else []) ++
          (if t % (4 * E.ΔAC) = 2 * E.ΔAC then
            [Duty.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
          [.receive t, .release, .attest, .retry] at hd
        rw [ite_eq_right hc] at hd
        split at hd <;> simp at hd
      · exact noItem_gossip ρ v _ t ho' it hm
  · have ho' : o ∈ (ρ.deliver (ρ.stateBefore i v) v p t).2 := by
      simpa only [Run.releasesAt, he] using ho
    exfalso
    rw [ρ.deliver_eq] at ho'
    rcases List.mem_append.mp ho' with ho' | ho'
    · refine noItem_duties ρ v _ ?_ ?_ ho' it hm
      · exact hNo
      intro d hd s' hds
      subst hds
      change Duty.propose s' ∈ [Duty.receive t, .release] at hd
      simp at hd
    · exact noItem_gossip ρ v _ t ho' it hm

/-- A released proposer item comes from the releasing node's slot-start tick at the same event. -/
theorem released_proposer_item_tick_at {r : (epbsSystem ep V).Run} {v : V} {i : Nat}
    {o : Wire.Object (Fintype.card V)} {t : Time} (hsend : r.2.SendsAt v i t)
    (ho : o ∈ r.2.releasesAt i)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) {k : Fin (Fintype.card V)}
    {s : Nat} (ha : o.auth = .signed k (Role.proposer s)) :
    0 < s ∧ t = 4 * r.1.ΔAC * s ∧ r.2.events[i]? = some (.tick v t) := by
  obtain ⟨s', hs', ht, he⟩ := item_release_tick r.2 hsend ho hm
  subst ht
  obtain ⟨args, -, rfl⟩ := propose_step_item r.2 v _ s' (tick_item_proposal r.2 hs' he ho hm) hm
  cases ha
  exact ⟨hs', rfl, he⟩

/-- **A released proposer item is the slot's proposal.** If node `v` releases an item signed in
the proposer role of slot `s`, then `s > 0`, the release time is the proposal time `4 ΔAC s`, and
the releasing event is `v`'s tick at that time. -/
theorem released_proposer_item_tick {r : (epbsSystem ep V).Run} {v : V}
    {o : Wire.Object (Fintype.card V)} {t : Time} (hr : r.2.releases v o t)
    {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) {k : Fin (Fintype.card V)}
    {s : Nat} (ha : o.auth = .signed k (Role.proposer s)) :
    0 < s ∧ t = 4 * r.1.ΔAC * s ∧
      ∃ i, r.2.events[i]? = some (.tick v t) ∧ o ∈ r.2.releasesAt i := by
  obtain ⟨i, hs, ho⟩ := hr
  obtain ⟨hs', rfl, he⟩ := released_proposer_item_tick_at hs ho hm ha
  exact ⟨hs', rfl, i, he, ho⟩

/-- **One proposer item per node and slot.** In a run without repeated events, two items that
node `v` releases, each signed in the proposer role of slot `s`, are the same object: both are
the single candidate of `v`'s one `.propose s` duty, at its tick at `4 ΔAC s`. -/
theorem released_proposer_item_unique {r : (epbsSystem ep V).Run} (hnd : r.2.events.Nodup)
    {v : V} {s : Nat} {o o' : Wire.Object (Fintype.card V)} {t t' : Time}
    (hr : r.2.releases v o t) (hr' : r.2.releases v o' t')
    {it it' : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) (hm' : o'.msg = .item it')
    {k k' : Fin (Fintype.card V)} (ha : o.auth = .signed k (Role.proposer s))
    (ha' : o'.auth = .signed k' (Role.proposer s)) : o = o' := by
  obtain ⟨hs, rfl, i, he, ho⟩ := released_proposer_item_tick hr hm ha
  obtain ⟨-, rfl, i', he', ho'⟩ := released_proposer_item_tick hr' hm' ha'
  obtain rfl : i = i' :=
    (hnd.getElem?_inj (List.getElem?_eq_some_iff.mp he).1).mp (he.trans he'.symm)
  obtain ⟨args, hmem, rfl⟩ :=
    propose_step_item r.2 v _ s (tick_item_proposal r.2 hs he ho hm) hm
  obtain ⟨args', hmem', rfl⟩ :=
    propose_step_item r.2 v _ s (tick_item_proposal r.2 hs he ho' hm') hm'
  cases act_propose_eq _ s hmem hmem'
  rfl

/-- A sample carried through the proposal event is available by that event's time, if
the availability service recognizes the recorded receipt. -/
theorem proposal_sample_available {r : (epbsSystem ep V).Run} {i : Nat}
    {C : Beacon (Fintype.card V)} {b : PayloadId} {τ : Time} {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (hC : Proposed ep r i C) (hAdm : Relayed r avail)
    (honest : r.2.point.HonestAt (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot))
    (hs : (b, τ) ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.observations) :
    avail b (4 * r.1.ΔAC * C.slot) := by
  let t : Time := 4 * r.1.ΔAC * C.slot
  let v := r.2.key C.proposer
  have he : r.2.events[i]? = some (.tick v t) := hC.1
  have hi : i + 1 ≤ r.2.events.length := by
    by_contra hn
    rw [List.getElem?_eq_none_iff.mpr (by omega)] at he
    cases he
  have hcut : r.2.cutTime (i + 1) = t := by simp only [Run.cutTime, he, Event.time]
  have ht := (run_samples_bounded r.2 hv (i + 1) hi v).2 _ hs
  have hτ := hAdm.2 v (i + 1) hi (hcut.symm ▸ honest) b τ hs
  exact hAdm.1.1 b τ t hτ (ht.trans_eq hcut)
    (hv.in_horizon _ (List.mem_of_getElem? he)).2

/-- An honest read recognizes a sample at its last event cut; service keeps it available
through the read time, even if the run has no event at that time. -/
theorem read_sample_available {r : (epbsSystem ep V).Run} {v : V} {t τ : Time}
    {b : PayloadId} {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (hAdm : Relayed r avail) (hr : HonestRead r v t)
    (hs : (b, τ) ∈ (localAt ep r v t).node.ac.observations) : avail b t := by
  let i := ((epbsSystem ep V).trace r).endCut t
  have hi : i ≤ r.2.events.length := Nat.findGreatest_le _
  have htime : r.2.cutTime i ≤ t :=
    Nat.findGreatest_spec (P := fun j => r.2.cutTime j ≤ t) (Nat.zero_le _) hr.1
  have hHonest : r.2.point.HonestAt v (r.2.cutTime i) :=
    fun hf => hr.2.2.1 (r.2.faultyAt_mono htime hf)
  have hτ := (run_samples_bounded r.2 hv i hi v).2 _ hs
  exact hAdm.1.1 b τ t (hAdm.2 v i hi hHonest b τ hs) (hτ.trans htime) hr.2.1

variable {r : (epbsSystem ep V).Run} {i : Nat} {B C : Beacon (Fintype.card V)}

private theorem ready_of_full_domain {p : Model.Public} (L : Family.Local ep p) (D : Beacon p.n)
    (h : AC.domain (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) (eraseFrame (Goldilocks.Node.frame L.node)).tree
      ⟨D.root, .full⟩)
    (identify : ∀ X ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, X.root = D.root → X = D) :
    ReadyPayload D L.node.ac.holds L.node.ac.sampled id := by
  obtain ⟨X, hX, hr, hstatus | hReady⟩ := h
  · cases hstatus
  · exact identify X hX.1 hr ▸ hReady.1 rfl

/-- The exact FULL parent in an honest proposal's signed header had its payload ready at the
proposer: a held binding envelope and its payload stamp, kept to the cut after the proposal. -/
theorem proposed_parent_ready (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer)
    (hB : B = AC.beacon (Family.params (Reads.atCut r (r.2.key C.proposer) i)) q.frame
      ⟨B.root, .pending⟩)
    (hb : ChildBinds B C .full) :
    let A := (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac
    ReadyPayload B A.holds A.sampled id := by
  obtain ⟨L, _, q', _, hwalk, _, huniq, hparent, hheader, hobs, -⟩ := proposed_walk hC hpos
  have he := huniq q hq hk
  subst q
  have hd := proposer_tally_domain _ _ _ _ hwalk
  rw [hd.1] at hB
  have hD := full_header_parent_domain (erased_frame_root_unique L) hparent hheader hb
  exact ready_mono hobs.2 hobs.1 (ready_of_full_domain L B hD fun X hX hroot =>
    (beacon_of_mem (erased_frame_root_unique L) hX hroot).symm.trans hB.symm)

theorem proposed_parent_sample (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer)
    (hB : B = AC.beacon (Family.params (Reads.atCut r (r.2.key C.proposer) i)) q.frame
      ⟨B.root, .pending⟩)
    (hb : ChildBinds B C .full) :
    ∃ τ, (payloadId B, τ) ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.observations :=
  sample_of_ready (proposed_parent_ready hC hpos q hq hk hB hb)

/-- A FULL node that the recorded domain permits has the exact beacon's payload ready at the
proposer, not merely some envelope with the same digest. -/
theorem proposed_domain_ready (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (a : Node) (dom : Node → Prop) (hd : q.walkDomain = some (a, dom))
    (hB : B ∈ q.frame.viableTree q.frame.tree) (hf : dom ⟨B.root, .full⟩) :
    let A := (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac
    ReadyPayload B A.holds A.sampled id := by
  obtain ⟨L, _, q', _, hwalk, _, huniq, _, _, hobs, -⟩ := proposed_walk hC hpos
  have he := huniq q hq hk
  subst q
  have h := proposer_tally_domain _ _ _ _ hwalk
  rw [h.1] at hB
  exact ready_mono hobs.2 hobs.1 (ready_of_full_domain L B (h.2 a dom hd _ hf) fun X hX hroot =>
    erased_frame_root_unique L X hX B hB.1 hroot)

/-- `proposed_domain_ready`, as the payload stamp. -/
theorem proposed_domain_sample (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (a : Node) (dom : Node → Prop) (hd : q.walkDomain = some (a, dom))
    (hB : B ∈ q.frame.viableTree q.frame.tree) (hf : dom ⟨B.root, .full⟩) :
    ∃ τ, (payloadId B, τ) ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.observations :=
  sample_of_ready (proposed_domain_ready hC hpos q hq hk a dom hd hB hf)

end Run

end Consensus.EpbsGoldilocks

end
