module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

private theorem present_full {x : Node} {k : Bool} (h : (AC.present x k).status = .full) :
    AC.present x k = x := by
  obtain ⟨r,s⟩ := x
  unfold AC.present at h ⊢
  cases s <;> cases k <;> first | rfl | cases h

/-- A HEAD naming a FULL tip requires a verified envelope and a sample,
including when the walk retreats to an eligible ancestor. For a reflexive FULL vote
the wire presentation must also have preserved the chosen status. -/
theorem tryHead_full_ready (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (ht : a.target = ⟨B.root,.full⟩) :
    ReadyPayload B A.holds (fun P => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨P.slot, P.root, P.payload⟩, u) ∈ A.observations) id := by
  classical
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  let observed := fun (P : Envelope sp.n) => ∃ u < sp.ts (sp.slot t) + sp.Δ,
    (⟨P.slot, P.root, P.payload⟩, u) ∈ A.observations
  let ready := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root,.full⟩ x →
    ReadyPayload C A.holds observed id
  let H := (AC.walk sp A Φ t false).2.1
  let pick := Confirmation.deepest Φ fun x => Extends Φ ⟨Φ.F.root,.pending⟩ x ∧
    Extends Φ x H ∧ ready x
  let x := if ready H then H else pick.getD ⟨Φ.F.root,.pending⟩
  have hm := congrArg (fun z : AC.Em sp => z.msg) (List.mem_singleton.mp he)
  have htarget : AC.present x ((AC.beacon sp Φ x).slot == sp.slot t) = ⟨B.root,.full⟩ :=
    (congrArg Ballot.target (Message.head.inj (hm.symm.trans ha))).trans ht
  have hx : x = ⟨B.root,.full⟩ :=
    (present_full (congrArg Node.status htarget)).symm.trans htarget
  have hr : ready x := by
    by_cases h : ready H
    · simpa only [x, ite_eq_left h] using h
    · have hnot : pick ≠ none := by
        intro hnone
        simp only [x, ite_eq_right h, hnone, Option.getD_none] at hx
        cases congrArg Node.status hx
      unfold x
      rw [ite_eq_right h]
      unfold pick Confirmation.deepest at hnot ⊢
      split
      · rename_i hchoice
        exact hchoice.choose_spec.1.2.2
      · rename_i hchoice
        exact (hnot (dite_eq_right hchoice)).elim
  exact hr B hB (hx.symm ▸ Relation.ReflTransGen.refl)

/-- A HEAD naming a FULL tip carries evidence of a verified binding envelope. -/
theorem tryHead_full_envelope (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (ht : a.target = ⟨B.root,.full⟩) : ∃ P, A.holds P ∧ P.Binds B id := by
  obtain ⟨P, hh, hb, _⟩ := tryHead_full_ready sp A Φ t k e he ha hB ht
  exact ⟨P, hh, hb⟩

/-- A FULL endpoint of a walk has a block in its frame, even when the initial
anchor's beacon lookup fell back to the finalized block. -/
private theorem headWalk_full_block {n : Nat} (Φ : Frame n) (a : Node) (s : Nat)
    (heads votes : Declaration n Node) (ptc : PtcDeclaration n) (dom : Node → Prop)
    (signed : Envelope n → Prop) (hdom : ∀ x, dom x → ∃ B ∈ Φ.tree, B.root = x.root)
    (fuel : Nat) (B : Beacon n) (initial : Status)
    (hstart : initial = .full → B ∈ Φ.tree) :
    let x := headWalk Φ a s heads ptc votes dom signed id fuel B initial
    x.status = .full → ∃ C ∈ Φ.tree, C.root = x.root := by
  classical
  have localTip (D : Beacon n) (i : Status) (hD : i = .full → D ∈ Φ.tree) :
      let u := if i = .pending then chooseStatus Φ a s D heads ptc dom signed id votes else i
      u = .full → ∃ C ∈ Φ.tree, C.root = D.root := by
    dsimp only
    split
    · intro he
      exact hdom _ (chooseStatus_full_mem_domain he)
    · exact fun he => ⟨D, hD he, rfl⟩
  induction fuel generalizing B initial with
  | zero => exact localTip B initial hstart
  | succ k ih =>
    rw [headWalk]
    dsimp only
    generalize hu : (if initial = .pending then
      chooseStatus Φ a s B heads ptc dom signed id votes else initial) = u
    split
    · exact ih _ .pending Status.noConfusion
    · exact hu ▸ localTip B initial hstart

private theorem walk_full_block (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (h : (AC.walk sp A Φ t false).2.1.status = .full) :
    ∃ B ∈ Φ.tree, B.root = (AC.walk sp A Φ t false).2.1.root := by
  classical
  unfold AC.walk at h ⊢
  dsimp only at h ⊢
  apply headWalk_full_block _ _ _ _ _ _ _ _ ?_ _ _ _ ?_ h
  · intro x hx
    obtain ⟨B,hB,hr,_⟩ := hx.1
    refine ⟨B, ?_, hr⟩
    have hb := hB.1
    split at hb
    · exact hb
    · exact hb.1
  · intro hs
    simp only [Bool.false_eq_true, ite_false] at hs ⊢
    generalize AC.unlock sp A Φ t (AC.views sp A Φ t false).1 = U at hs ⊢
    unfold AC.anchor at hs ⊢
    cases hd : Confirmation.deepest Φ (fun x => ∃ l ∈ AC.live sp U Φ t, l.target = x) with
    | none => rw [hd] at hs; cases hs
    | some x =>
      unfold Confirmation.deepest at hd
      split at hd
      · rename_i hchoice
        obtain ⟨l,hl,hx⟩ := hchoice.choose_spec.1
        have he : x = l.target := (Option.some.inj hd).symm.trans hx.symm
        unfold AC.live at hl
        obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hl
        split at hk
        · cases hh : Confirmation.deepest Φ
            (fun y => AC.domain sp U Φ Φ.tree y ∧ Extends Φ y k.target) with
          | none => rw [hh] at hk; cases hk
          | some y =>
            rw [hh] at hk
            have hy : y = x := congrArg Lock.target (Option.some.inj hk) |>.trans he.symm
            unfold Confirmation.deepest at hh
            split at hh
            · rename_i hdom
              obtain ⟨B,hB,hbr,_⟩ := hdom.choose_spec.1.1
              have hroot := hbr.trans (congrArg Node.root ((Option.some.inj hh).trans hy))
              unfold AC.beacon
              split
              · rename_i hp; exact hp.choose_spec.1
              · rename_i hn; exact (hn ⟨B,hB.1,hroot⟩).elim
            · cases hh
        · cases hk
      · cases hd

/-- A locally emitted FULL vote identifies a header in its sender's frame and a
binding envelope the sender has already received. -/
theorem tryHead_full_source (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) (hf : a.target.status = .full) :
    ∃ B ∈ Φ.tree, a.target = ⟨B.root,.full⟩ ∧ ∃ P, A.holds P ∧ P.Binds B id := by
  classical
  have he' := he
  unfold AC.tryHead at he'
  dsimp only at he'
  split at he'
  · cases he'
  split at he'
  · cases he'
  split at he'
  · cases he'
  let observed := fun (P : Envelope sp.n) => ∃ u < sp.ts (sp.slot t) + sp.Δ,
    (⟨P.slot, P.root, P.payload⟩, u) ∈ A.observations
  let ready := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root,.full⟩ x →
    ReadyPayload C A.holds observed id
  let H := (AC.walk sp A Φ t false).2.1
  let pick := Confirmation.deepest Φ fun x => Extends Φ ⟨Φ.F.root,.pending⟩ x ∧
    Extends Φ x H ∧ ready x
  let x := if ready H then H else pick.getD ⟨Φ.F.root,.pending⟩
  have hm := congrArg (fun z : AC.Em sp => z.msg) (List.mem_singleton.mp he')
  have ht : AC.present x ((AC.beacon sp Φ x).slot == sp.slot t) = a.target :=
    congrArg Ballot.target (Message.head.inj (hm.symm.trans ha))
  have hx : x = a.target := (present_full (ht ▸ hf)).symm.trans ht
  have hfull : x.status = .full := hx.symm ▸ hf
  have hblock : ∃ B ∈ Φ.tree, B.root = x.root := by
    by_cases hr : ready H
    · have hEq : x = H := ite_eq_left hr
      rw [hEq] at hfull ⊢
      exact walk_full_block sp A Φ t hfull
    · unfold x at hfull ⊢
      rw [ite_eq_right hr] at hfull ⊢
      unfold pick Confirmation.deepest at hfull ⊢
      split_ifs at hfull ⊢
      · rename_i hchoice
        simp only [Option.getD_some] at hfull ⊢
        rcases hchoice.choose_spec.1.1.cases_tail with heq | ⟨_, _, B, hB, hroot, hedge⟩
        · have hb := congrArg Node.status heq
          rw [hfull] at hb
          cases hb
        · rcases hedge with hedge | ⟨hpend, _⟩
          · exact ⟨B,hB,hedge.2.1.symm⟩
          · cases hpend.symm.trans hfull
      · cases hfull
  obtain ⟨B,hB,hroot⟩ := hblock
  have htarget : a.target = ⟨B.root,.full⟩ := by
    have hroot' := (congrArg Node.root hx).symm.trans hroot.symm
    exact (Node.mk.injEq ..).mpr ⟨hroot',hf⟩
  exact ⟨B, hB, htarget, tryHead_full_envelope sp A Φ t k e he ha hB htarget⟩

/-- Held votes include unresolved entries; extract their pool origins without using stamps. -/
theorem headView_held_source (A : State n) (Φ : Frame n) (s : Nat)
    (cut : Goldilocks.AC.ETime) {a : HeadVote n} (ha : a ∈ (A.headView Φ s cut).held) :
    ∃ t, (a,t) ∈ A.heads := by
  unfold State.headView Pool.read at ha
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at ha
  obtain ⟨⟨b,t⟩, ⟨hb,_⟩, rfl⟩ := ha
  exact ⟨t,hb⟩

/-- In a voter walk, new held entries can only come from the screened declarations. -/
theorem views_held_source (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (proposer : Bool) {a : HeadVote sp.n}
    (ha : a ∈ (AC.views sp A Φ t proposer).1.held) :
    (∃ u, (a,u) ∈ A.heads) ∨ ∃ root, a ∈ (A.declarations root).1.held := by
  classical
  have hr (s : Nat) (cut : Goldilocks.AC.ETime) :
      ∀ a ∈ (A.headView Φ s cut).held,
        (∃ u, (a,u) ∈ A.heads) ∨ ∃ root, a ∈ (A.declarations root).1.held :=
    fun _ h => Or.inl (headView_held_source A Φ s cut h)
  unfold AC.views at ha
  dsimp only at ha
  by_cases hz : sp.slot t = 0
  · simp only [hz, ↓reduceDIte, Finset.notMem_empty] at ha
  · simp only [hz, ↓reduceDIte] at ha
    cases proposer
    · revert ha
      unfold Declaration.merge
      apply List.foldlRecOn (motive := fun d : Declaration sp.n Node =>
        a ∈ d.held → (∃ u, (a,u) ∈ A.heads) ∨ ∃ root, a ∈ (A.declarations root).1.held)
      · exact hr _ _ a
      · intro d hd e he ha
        simp only [Finset.mem_union, Finset.mem_filter] at ha
        rcases ha with ha | ha
        · exact hd ha
        · obtain ⟨B, _, rfl⟩ := List.mem_map.mp he
          exact Or.inr ⟨B.root, ha.1⟩
    · exact hr _ _ a ha

/-- Separate actual extending signatures into a vote for this exact FULL node or a
path whose first edge witnesses a FULL-binding child. This does not assume support. -/
theorem head_full_actual_or_child {n : Nat} {Φ : Frame n} {V : Declaration n Node}
    {B : Beacon n} (unique : ∀ D ∈ Φ.tree, D.root = B.root → D = B)
    (h : V.participants.card < 2 * (Confirmation.actual Φ V ⟨B.root,.full⟩).card) :
    (∃ a ∈ V.held, a.target = ⟨B.root,.full⟩) ∨ ∃ C ∈ Φ.tree, ChildBinds B C .full := by
  classical
  have hcard : 0 < (Confirmation.actual Φ V ⟨B.root,.full⟩).card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hk
  obtain ⟨ha', hpath, _⟩ := Finset.mem_filter.mp ha
  rcases hpath.cases_head with hEq | ⟨_, ⟨D, hD, hroot, hstep⟩, _⟩
  · exact Or.inl ⟨a, ha', hEq.symm⟩
  · rcases hstep with hstep | ⟨_, C, hC, _, hbc⟩
    · cases hstep.1
    · exact Or.inr ⟨C, hC, unique D hD hroot ▸ hbc⟩

/-- A FULL-binding edge among the tallying node's retained blocks has a local sample.
Erasing payment evidence preserves both the binding and the sampled payload ID. -/
theorem head_child_sample {ep : EpbsParams} {p : Model.Public} {L : Family.Local ep p}
    (hs : FullParentsSampled L) {B C : Beacon p.n}
    (hB : B ∈ eraseBlock '' L.node.fg.tree)
    (hC : C ∈ eraseBlock '' L.node.fg.tree)
    (hbind : ChildBinds B C .full) : ∃ t, (payloadId B, t) ∈ L.node.ac.observations := by
  obtain ⟨B', hB', rfl⟩ := hB
  obtain ⟨C', hC', rfl⟩ := hC
  exact hs.sampled_of_binding (B := B') (C := C') hB' hC' hbind

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Separate the HEAD obligation at an event cut. Non-reflexive evidence is
certified by the receiver's sample of the first FULL-binding parent; only a
reflexive held signature still needs its sender's evidence. -/
theorem injected_head_of_reflexive (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    (reflexive : let r := base.injectGST g envelopeObservations
      ∀ v i, i < r.events.length → ∀ q ∈ Reads.talliesAt ⟨E, r⟩ v i,
        r.point.HonestAt v q.time → ∀ B ∈ q.frame.tree,
        ∀ a ∈ q.heads.held, a.target = ⟨B.root,.full⟩ →
          ReleasedPayload ⟨E, r⟩ (payloadId B) q.time) :
    let r : (epbsSystem ep V).Run := ⟨E, base.injectGST g envelopeObservations⟩
    HeadOracle r (ReleasedPayload r) := by
  intro r v i hi q hq hon B hB a hm
  let L := Reads.atCut r v (i+1)
  obtain ⟨ht, htree⟩ := tally_frame_retained (base.injectGST g envelopeObservations) hv v i hi q hq
  have unique (D : Beacon (Fintype.card V)) (hD : D ∈ q.frame.tree)
      (hr : D.root = B.root) : D = B := by
    obtain ⟨D', hD', rfl⟩ := htree hD
    obtain ⟨B', hB', rfl⟩ := htree hB
    change D'.root = B'.root at hr
    change L.node.fg.blocks D'.root = some D' at hD'
    change L.node.fg.blocks B'.root = some B' at hB'
    rw [hr] at hD'
    exact congrArg eraseBlock (Option.some.inj (hD'.symm.trans hB'))
  rcases head_full_actual_or_child unique hm with ⟨a, ha, htarget⟩ | ⟨C, hC, hbind⟩
  · exact reflexive v i hi q hq hon B hB a ha htarget
  · have hs : FullParentsSampled L := run_fullParentsSampled r.2 (i+1) v
    obtain ⟨u, hu⟩ := head_child_sample hs (htree hB) (htree hC) hbind
    have hlen : i + 1 ≤ r.2.events.length := hi
    have ha := injected_sampleSound base g hv v (i+1) hlen (ht ▸ hon) (payloadId B) u hu
    exact ha.mono ((sample_time_le_cut r.2 hv v hlen hu).trans_eq ht.symm)

end Consensus.EpbsGoldilocks

end
