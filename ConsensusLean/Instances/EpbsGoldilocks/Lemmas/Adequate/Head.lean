module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Canonical.Events
import ConsensusLean.Lemmas.Model.Laws

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

private theorem present_full {x : Node} {k : Bool} (h : (AC.present x k).status = .full) :
    AC.present x k = x := by
  obtain ⟨r,s⟩ := x
  unfold AC.present at h ⊢
  cases s <;> cases k <;> first | rfl | cases h

private theorem cast_full {x y : Node} {k : Bool}
    (hy : y = AC.present x k ∨ y = ⟨(AC.present x k).root, .pending⟩)
    (h : y.status = .full) : y = x := by
  rcases hy with rfl | rfl
  · exact present_full h
  · cases h

/-- A HEAD naming a FULL tip requires a verified envelope and a sample,
including when the walk retreats to an eligible ancestor. For a reflexive FULL vote
the wire presentation must also have preserved the chosen status. -/
theorem tryHead_full_ready (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (ht : a.target = ⟨B.root, .full⟩) :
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
  have htarget := (congrArg Ballot.target (Message.head.inj (hm.symm.trans ha))).trans ht
  have hx : x = ⟨B.root,.full⟩ :=
    (cast_full (ite_eq_or_eq _ _ _).symm (congrArg Node.status htarget)).symm.trans htarget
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
    (ht : a.target = ⟨B.root, .full⟩) : ∃ P, A.holds P ∧ P.Binds B id := by
  obtain ⟨P, hh, hb, _⟩ := tryHead_full_ready sp A Φ t k e he ha hB ht
  exact ⟨P, hh, hb⟩

/-- A FULL endpoint of a walk has a block in its frame, even when the initial
anchor's beacon lookup fell back to the finalized block. -/
private theorem headWalk_full_block {n : Nat} (Φ : Frame n) (a : Node) (s : Nat)
    (heads votes : Declaration n Node) (ptc : Beacon n → PtcCount n) (dom : Node → Prop)
    (signed : Envelope n → Prop) (hdom : ∀ x, dom x → ∃ B ∈ Φ.tree, B.root = x.root)
    (fuel : Nat) (B : Beacon n) (initial : Status)
    (hstart : initial = .full → B ∈ Φ.tree) :
    let x := headWalk Φ a s heads ptc votes dom signed id fuel B initial
    x.status = .full → ∃ C ∈ Φ.tree, C.root = x.root := by
  classical
  have localTip (D : Beacon n) (i : Status) (hD : i = .full → D ∈ Φ.tree) :
      let u := if i = .pending then chooseStatus Φ a s D heads (ptc D) dom signed id votes else i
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
      chooseStatus Φ a s B heads (ptc B) dom signed id votes else initial) = u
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
    generalize AC.unlock sp A Φ t (AC.views sp A Φ t false) = U at hs ⊢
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
  have ht := congrArg Ballot.target (Message.head.inj (hm.symm.trans ha))
  have hx : x = a.target :=
    (cast_full (ite_eq_or_eq _ _ _).symm ((congrArg Node.status ht).trans hf)).symm.trans ht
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

/-- In a voter walk, a non-frozen entry comes from a declaration and must be
backed by an exact ballot or an equivocation pair in the reader's pool. -/
theorem views_held_source (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (proposer : Bool) {a : HeadVote sp.n}
    (ha : a ∈ (AC.views sp A Φ t proposer).held) :
    (∃ u, (a,u) ∈ A.heads) ∨ (∃ root, a ∈ (A.declarations root).held) ∧ A.heads.counts a := by
  classical
  have hr (s : Nat) (cut : Goldilocks.AC.ETime) :
      ∀ a ∈ (A.headView Φ s cut).held,
        (∃ u, (a,u) ∈ A.heads) ∨
          (∃ root, a ∈ (A.declarations root).held) ∧ A.heads.counts a :=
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
        a ∈ d.held → (∃ u, (a,u) ∈ A.heads) ∨
          (∃ root, a ∈ (A.declarations root).held) ∧ A.heads.counts a)
      · exact hr _ _ a
      · intro d hd e he ha
        simp only [Finset.mem_union, Finset.mem_filter] at ha
        rcases ha with ha | ha
        · exact hd ha
        · obtain ⟨B, _, rfl⟩ := List.mem_map.mp he
          exact Or.inr ⟨⟨B.root, ha.1⟩, ha.2.2⟩
    · exact hr _ _ a ha

/-- Provenance in the canonical injected run. A counted declaration can have only
pair backing at the reader. Its exact ballot is certified at the stock proposer,
not by admission or by either witness of a reader's equivocation pair. -/
def HeadInputs (ok : HeadVote n → Prop) (A : State n) : Prop :=
  (∀ a u, (a,u) ∈ A.heads → ok a) ∧
    (∀ root a, a ∈ (A.declarations root).held → ok a) ∧
    ∀ q ∈ A.tallies, ∀ a ∈ q.heads.held, ok a

theorem HeadInputs.headView {ok : HeadVote n → Prop} {A : State n} (h : HeadInputs ok A)
    {Φ : Frame n} {s : Nat} {cut : Goldilocks.AC.ETime} {a : HeadVote n}
    (ha : a ∈ (A.headView Φ s cut).held) : ok a := by
  obtain ⟨u, hu⟩ := headView_held_source A Φ s cut ha
  exact h.1 a u hu

theorem HeadInputs.views {sp : Goldilocks.AC.ACParams} {ok : HeadVote sp.n → Prop}
    {A : State sp.n} (h : HeadInputs ok A) {Φ : Frame sp.n} {t : Time} {proposer : Bool}
    {a : HeadVote sp.n} (ha : a ∈ (AC.views sp A Φ t proposer).held) : ok a := by
  rcases views_held_source sp A Φ t proposer ha with ⟨u, hu⟩ | ⟨⟨root, hr⟩, hc⟩
  · exact h.1 a u hu
  · rcases hc with he | _
    · obtain ⟨⟨b, u⟩, hu, rfl⟩ := List.mem_map.mp he
      exact h.1 b u hu
    · exact h.2.1 root a hr

private theorem HeadInputs.withTallies {ok : HeadVote n → Prop} {A U : State n}
    (h : HeadInputs ok A) (hh : U.heads = A.heads) (hd : U.declarations = A.declarations)
    (ht : ∀ q ∈ U.tallies, ∀ a ∈ q.heads.held, ok a) : HeadInputs ok U :=
  ⟨fun a u ha => h.1 a u (hh ▸ ha), fun root a ha => h.2.1 root a (hd ▸ ha), ht⟩

theorem HeadInputs.keep {ok : HeadVote n → Prop} {A U : State n}
    (h : HeadInputs ok A) (hh : U.heads = A.heads) (hd : U.declarations = A.declarations)
    (ht : U.tallies = A.tallies) : HeadInputs ok U :=
  h.withTallies hh hd (fun q hq => h.2.2 q (ht ▸ hq))

private theorem HeadInputs.walk {sp : Goldilocks.AC.ACParams} {ok : HeadVote sp.n → Prop}
    {A : State sp.n} (h : HeadInputs ok A) (Φ : Frame sp.n) (t : Time) (proposer atPtc : Bool) :
    HeadInputs ok (AC.walk sp A Φ t proposer atPtc).1 := by
  refine h.withTallies (U := _) rfl rfl ?_
  intro q hq a ha
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h.views ha
  · exact h.2.2 q hq a ha

private theorem HeadInputs.proposal {sp : Goldilocks.AC.ACParams} {ok : HeadVote sp.n → Prop}
    {A : State sp.n} (h : HeadInputs ok A) (Φ : Frame sp.n) (t : Time) :
    HeadInputs ok (AC.proposal sp A Φ t).1 := by
  unfold AC.proposal
  dsimp only
  split
  · exact h
  · exact h.withTallies rfl rfl (h.walk Φ t true false).2.2

theorem HeadInputs.receive {sp : Goldilocks.AC.ACParams} {ok : HeadVote sp.n → Prop}
    {A : State sp.n} (h : HeadInputs ok A) (t : Time) (m : Message sp.n)
    (hm : ∀ a, m = .head a → ok a) : HeadInputs ok (AC.receive sp A t m) := by
  classical
  cases m with
  | head a =>
    refine ⟨?_, h.2⟩
    intro b u hb
    change (b,u) ∈ A.heads.receive sp t (fun _ => True) a at hb
    unfold Pool.receive at hb
    dsimp only at hb
    split at hb
    · rcases List.mem_cons.mp hb with he | he
      · cases he
        exact hm a rfl
      · exact h.1 b u he
    · exact h.1 b u hb
  | ptc _ => exact h.keep rfl rfl rfl
  | envelope _ | bid _ | observation _ =>
    simp only [AC.receive]
    split <;> exact h.keep rfl rfl rfl

theorem HeadInputs.optimistic {sp : Goldilocks.AC.ACParams} {ok : HeadVote sp.n → Prop}
    {A : State sp.n} (h : HeadInputs ok A) (Φ : Frame sp.n) (t : Time) :
    HeadInputs ok (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic
  dsimp only
  let U := if AC.joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
    {A with tallies := ⟨.optimistic,Φ,t,sp.slot t,A.headView Φ (sp.slot t) ⊤,
      none,none,none⟩ :: A.tallies} else A
  have hU : HeadInputs ok U := by
    dsimp only [U]
    split
    · refine h.withTallies (U := _) rfl rfl ?_
      intro q hq a ha
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h.headView ha
      · exact h.2.2 q hq a ha
    · exact h
  change HeadInputs ok (match _ with
    | none => U
    | some x => {AC.record sp U Φ x with
        locks := ⟨x, sp.slot t, true, AC.fastExpiry sp U Φ t (sp.slot t)⟩ :: AC.live sp U Φ t})
  split
  · exact hU
  · unfold AC.record
    split <;> exact hU.keep rfl rfl rfl

theorem HeadInputs.regular {sp : Goldilocks.AC.ACParams} {ok : HeadVote sp.n → Prop}
    {A : State sp.n} (h : HeadInputs ok A) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    HeadInputs ok (AC.regular sp A Φ t s) := by
  unfold AC.regular
  dsimp only
  have hnew {q : Tally sp.n}
      (hq : q.heads.held = (A.headView Φ s ⊤).held) :
      ∀ a ∈ q.heads.held, ok a := fun a ha => h.headView (hq ▸ ha)
  split <;> (try split_ifs) <;> first
    | (refine h.withTallies (U := _) rfl rfl ?_; intro q hq a ha
       rcases List.mem_cons.mp hq with rfl | hq
       · exact hnew rfl a ha
       · exact h.2.2 q hq a ha)
    | (unfold AC.record; split <;> refine h.withTallies (U := _) rfl rfl ?_ <;>
       intro q hq a ha <;> rcases List.mem_cons.mp hq with rfl | hq <;>
       first | exact hnew rfl a ha | exact h.2.2 q hq a ha)

theorem HeadInputs.tryHead {sp : Goldilocks.AC.ACParams} {ok : HeadVote sp.n → Prop}
    {A : State sp.n} (h : HeadInputs ok A) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n)
    (new : ∀ a, (∃ e ∈ (AC.tryHead sp A Φ t k).2, e.msg = .head a) → ok a) :
    HeadInputs ok (AC.tryHead sp A Φ t k).1 := by
  unfold AC.tryHead at new ⊢
  dsimp only at new ⊢
  split
  · exact h
  rename_i hreadyTime
  split
  · exact h
  rename_i hdelay
  let W := (AC.walk sp A Φ t false).1
  have hW : HeadInputs ok W := h.walk Φ t false false
  split
  · exact hW.keep rfl rfl rfl
  · rename_i hseat
    apply HeadInputs.optimistic
    apply HeadInputs.receive (sp := sp)
    · refine hW.withTallies (U := _) rfl rfl ?_
      intro q hq a ha
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h.views ha
      · exact h.2.2 q hq a ha
    · intro a ha
      apply new a
      simp only [ite_eq_right hreadyTime, ite_eq_right hdelay, ite_eq_right hseat]
      refine ⟨_, List.mem_singleton_self _, ha⟩

theorem head_tick_source (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tick sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) : e ∈ (AC.tryHead sp A Φ t k).2 := by
  unfold AC.tick at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · exact he
  split at he
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at he
    split at he
    · obtain rfl := List.mem_singleton.mp he; cases ha
    · cases he
  · cases he

theorem HeadInputs.tick {sp : Goldilocks.AC.ACParams} {ok : HeadVote sp.n → Prop}
    {A : State sp.n} (h : HeadInputs ok A) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n)
    (new : ∀ a, (∃ e ∈ (AC.tryHead sp A Φ t k).2, e.msg = .head a) → ok a) :
    HeadInputs ok (AC.tick sp A Φ t k).1 := by
  unfold AC.tick
  dsimp only
  split
  · exact h
  split
  · exact h.tryHead Φ t k new
  split
  · let U := if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)
    have hU : HeadInputs ok U := by unfold U; split <;> first | exact h | exact h.regular ..
    have hW : HeadInputs ok (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := hU
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = W at hW ⊢
    split
    · exact hW.withTallies rfl rfl (hW.walk Φ t false true).2.2
    · exact hW
  · exact h

/-- A FULL vote certifies the availability of some payload at its target root.
Root uniqueness will identify it with the payload in the tallying node's frame. -/
def FullVote (ok : Envelope n → Prop) (a : HeadVote n) : Prop :=
  a.target.status = .full → ∃ P, P.root = a.target.root ∧ ok P

theorem tryHead_certify (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) {a : HeadVote sp.n} {ok : Envelope sp.n → Prop}
    (h : ∀ P, A.holds P → ok P)
    (ha : ∃ e ∈ (AC.tryHead sp A Φ t k).2, e.msg = .head a) : FullVote ok a := by
  intro hf
  obtain ⟨e, he, hm⟩ := ha
  obtain ⟨B, _, ht, P, hh, hb⟩ := tryHead_full_source sp A Φ t k e he hm hf
  exact ⟨P, hb.2.2.1.trans (congrArg Node.root ht).symm, h P hh⟩

namespace Family

open Wire Model

variable {ep : EpbsParams} {p : Public}

/-- Certify the names on stock proposals at production, before they can be read
by anyone else. Carried parts are irrelevant to these names. -/
private def HeadMessage (ok : HeadVote p.n → Prop) : Model.Msg (Item p.n) (Body p.n) → Prop
  | .data (.ac (.head a)) => ok a
  | .item i => ∀ a ∈ i.header.heads.held, ok a
  | _ => True

private def HeadQueue (ok : HeadVote p.n → Prop) (L : Local ep p) : Prop :=
  ∀ m cs, (m, cs) ∈ L.outbox → HeadMessage (p := p) ok m

private theorem headQueue_transition {ok : HeadVote p.n → Prop} {L : Local ep p}
    (h : HeadQueue ok L)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (new : ∀ l, .ac l ∈ r.2 → ∀ e ∈ l.emits, ∀ a : HeadVote p.n, e.msg = .head a → ok a) :
    HeadQueue ok (transition L r) := by
  intro m cs hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h m cs hm
  · obtain ⟨cut, hcut, hc⟩ := List.mem_flatMap.mp hm
    cases cut with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hc
      have hm := congrArg Prod.fst heq
      dsimp only at hm
      rw [← hm]
      cases hemsg : e.msg with
      | head a => exact new l hcut e he a hemsg
      | ptc _ | envelope _ | bid _ | observation _ => trivial

/-- Drained forwarding wrappers carry no HEAD obligation. -/
private theorem headQueue_forwards {ok : HeadVote p.n → Prop} {L : Local ep p}
    {fs : List (Forward p.n)} (h : L.outbox = fs.map forwardCandidate) : HeadQueue ok L := by
  intro m cs hm
  rw [h] at hm
  obtain ⟨⟨t, _ | x, cs'⟩, -, he⟩ := List.mem_map.mp hm <;> cases he <;> trivial

private theorem headQueue_drain {ok : HeadVote p.n → Prop} {L U : Local ep p}
    (h : HeadQueue ok U) :
    HeadQueue ok {L with outbox := U.outbox ++ U.forwards.map forwardCandidate} := by
  intro m cs hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h m cs hm
  · exact headQueue_forwards (L := {L with outbox := U.forwards.map forwardCandidate}) rfl m cs hm

private def HeadState (ok : Envelope p.n → Prop) (L : Local ep p) : Prop :=
  HeadInputs (FullVote ok) L.node.ac ∧ HeadQueue (FullVote ok) L

private theorem headState_message (L : Local ep p) (origin : Option (Object p.n))
    (m : Message p.n) {ok : Envelope p.n → Prop} (h : HeadState ok L)
    (henv : ∀ P, L.node.ac.holds P → ok P)
    (hm : ∀ a, m = .head a → FullVote ok a)
    (hp : ∀ P, m = .envelope P → ok P) :
    HeadState ok (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  classical
  change HeadState ok (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
  let r := Goldilocks.Node.onMessage L.key L.node L.time m
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  let U := AC.optimistic sp A Φ L.time
  have envA (P : Envelope p.n) (hP : A.holds P) : ok P := by
    cases m with
    | envelope Q =>
      obtain ⟨u, hu⟩ := hP
      dsimp only [A, AC.receive] at hu
      split at hu
      · exact henv P ⟨u, hu⟩
      · rcases List.mem_cons.mp hu with he | he
        · cases he; exact hp _ rfl
        · exact henv P ⟨u, he⟩
    | head _ | ptc _ => exact henv P hP
    | observation _ | bid _ =>
      obtain ⟨u, hu⟩ := hP
      dsimp only [A, AC.receive] at hu
      split at hu <;> exact henv P ⟨u, hu⟩
  have hnew (a : HeadVote p.n) (ha : ∃ e ∈ (AC.tryHead sp U Φ L.time L.key).2,
      e.msg = .head a) : FullVote ok a :=
    tryHead_certify sp U Φ L.time L.key
      (fun P ⟨u, hu⟩ => envA P ⟨u, (optimistic_envelopes sp A Φ L.time) ▸ hu⟩) ha
  have hA : HeadInputs (FullVote ok) A := HeadInputs.receive (sp := sp)
    (A := eraseState L.node.ac) (h.1.keep rfl rfl rfl) L.time m hm
  refine ⟨(hA.optimistic Φ L.time).tryHead Φ L.time L.key hnew,
    headQueue_transition h.2 r ?_⟩
  intro l hl e he a hm
  obtain rfl := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
  exact hnew a ⟨e, he, hm⟩

private theorem headState_block (L : Local ep p) (B : Beacon p.n)
    {ok : Envelope p.n → Prop} (h : HeadState ok L)
    (henv : ∀ P, L.node.ac.holds P → ok P) :
    HeadState ok (transition L (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · simpa only [transition, List.flatMap_nil, List.append_nil] using h
  split
  · simpa only [transition, List.flatMap_cons, List.flatMap_nil, List.nil_append,
      List.append_nil] using h
  · rename_i fg hfg
    let M := {L.node with fg := fg}
    let r := Goldilocks.Node.acCall L.key M L.time (.block B)
    let sp := params L
    let Φ := eraseFrame (Goldilocks.Node.frame M)
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let W := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C, L.time) :: A.blocks}
    let U := AC.optimistic sp W Φ L.time
    have hW : HeadInputs (FullVote ok) W := by
      dsimp only [W]
      split <;> exact h.1.keep rfl rfl rfl
    have heq : W.envelopes = L.node.ac.envelopes := by
      dsimp only [W]; split <;> rfl
    have hnew (a : HeadVote p.n) (ha : ∃ e ∈ (AC.tryHead sp U Φ L.time L.key).2,
        e.msg = .head a) : FullVote ok a :=
      tryHead_certify sp U Φ L.time L.key
        (fun P ⟨u, hu⟩ => henv P ⟨u, heq ▸ (optimistic_envelopes sp W Φ L.time ▸ hu)⟩) ha
    refine ⟨(hW.optimistic Φ L.time).tryHead Φ L.time L.key hnew,
      headQueue_transition h.2 (r.1, [.fg (.block B true), r.2]) ?_⟩
    intro l hl e he a hm
    rcases List.mem_cons.mp hl with ha | ha
    · cases ha
    · obtain rfl := Goldilocks.Cut.ac.inj (List.mem_singleton.mp ha)
      exact hnew a ⟨e, he, hm⟩

private theorem headState_tick (L : Local ep p) (t : Time)
    {ok : Envelope p.n → Prop} (h : HeadState ok L)
    (henv : ∀ P, L.node.ac.holds P → ok P) :
    HeadState ok (Family.act L (.tick t)).1 ∧ HeadQueue (FullVote ok)
      {L with outbox := (Family.act L (.tick t)).2} := by
  let r := Goldilocks.Node.acCall L.key L.node t .tick
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := eraseState L.node.ac
  have hnew (a : HeadVote p.n) (ha : ∃ e ∈ (AC.tryHead sp A Φ t L.key).2,
      e.msg = .head a) : FullVote ok a := tryHead_certify sp A Φ t L.key henv ha
  refine ⟨⟨HeadInputs.tick (h.1.keep rfl rfl rfl) Φ t L.key hnew, by intro _ _ hm; cases hm⟩,
    headQueue_drain (U := publish L none (r.1,[r.2])) (headQueue_transition h.2 (r.1,[r.2]) ?_)⟩
  intro l hl e he a hm
  obtain rfl := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
  exact hnew a ⟨e, head_tick_source sp A Φ t L.key e he hm, hm⟩

private def HeadObject (ok : Envelope p.n → Prop) (o : Object p.n) : Prop :=
  HeadMessage (p := p) (FullVote ok) o.msg ∧
  ∀ P, o.msg = .data (.ac (.envelope P)) → ok P

private theorem headState_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    {ok : Envelope p.n → Prop} (h : HeadState ok L)
    (henv : ∀ P, L.node.ac.holds P → ok P) (ho : ∀ x ∈ o.parts, HeadObject ok x) :
    HeadState ok (ingest L o ds) := by
  classical
  have hr := ho o (Obj.Contains.refl o)
  unfold ingest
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
    · exact headState_message _ (some o) m h henv
        (fun a ha => by
          have hmsg := hr.1
          rw [hm, ha] at hmsg
          exact hmsg)
        (fun P ha => hr.2 P (hm.trans (congrArg (fun m => Msg.data (Body.ac m)) ha)))
    · exact h
  · split
    · refine ⟨h.1, ?_⟩
      simpa only [HeadQueue, transition, Goldilocks.Node.onAttestation, List.flatMap_cons,
        List.flatMap_nil, List.nil_append, List.append_nil] using h.2
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg hak hd
      split
      · let held := i.header.heads.held.filter fun v => v.slot+1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        have hU : HeadState ok U := by
          refine ⟨⟨h.1.1, ?_, h.1.2.2⟩, h.2⟩
          intro root a ha
          change a ∈ (decl root).held at ha
          by_cases he : root = B.root
          · subst root
            rw [show decl B.root = _ from Function.update_self ..] at ha
            exact (show HeadMessage (p := p) (FullVote ok) (.item i) from hi ▸ hr.1)
              a (Finset.filter_subset _ _ ha)
          · rw [show decl root = L.node.ac.declarations root from Function.update_of_ne he ..] at ha
            exact h.1.2.1 root a ha
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hW : HeadState ok W := headState_block U B hU henv
        change HeadState ok (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact hW
      · exact h
    · exact h

private def HeadTrace (ok : Envelope p.n → Prop) (L : Local ep p) : Prop :=
  HeadState ok L ∧ (∀ P, L.node.ac.holds P → ok P) ∧
    ∀ e ∈ L.pending ++ L.inbox, ∀ x ∈ e.1.parts, HeadObject ok x

private theorem HeadTrace.ingest {L : Local ep p} {ok : Envelope p.n → Prop}
    (h : HeadTrace ok L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, HeadObject ok x) : HeadTrace ok (ingest L o ds) := by
  refine ⟨headState_ingest L o ds h.1 h.2.1 ho, ?_, ?_⟩
  · intro P hP
    by_cases hold : L.node.ac.holds P
    · exact h.2.1 P hold
    · obtain ⟨u, hu⟩ := hP
      obtain ⟨hm, _⟩ := new_envelope_ingest L o ds hu (fun hu => hold ⟨u, hu⟩)
      exact (ho _ (Obj.Contains.refl _)).2 P hm
  · intro e he
    obtain he | he := List.mem_append.mp he
    · obtain he | he := List.mem_append.mp (pending_ingest L o ds he)
      · exact h.2.2 e (List.mem_append_left _ he)
      · obtain rfl := List.mem_singleton.mp he
        exact ho
    · exact h.2.2 e (List.mem_append_right _ (ingest_inbox L o ds ▸ he))

private theorem HeadTrace.release {L : Local ep p} {ok : Envelope p.n → Prop}
    (h : HeadTrace ok L) : HeadTrace ok (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · refine ⟨⟨h.1.1, ?_⟩, h.2⟩
    intro m cs hm
    rcases List.mem_append.mp hm with hm | hm
    · exact h.1.2 m cs hm
    · have he := congrArg Prod.fst (List.mem_singleton.mp hm)
      dsimp only at he
      rw [he]
      trivial

private theorem HeadTrace.retry {L : Local ep p} {ok : Envelope p.n → Prop}
    (h : HeadTrace ok L) (k : Nat) : HeadTrace ok (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : HeadTrace ok {L with pending := L.pending.erase e} :=
        ⟨h.1, h.2.1, fun x hx => h.2.2 x (List.mem_append.mpr
          ((List.mem_append.mp hx).imp List.mem_of_mem_erase id))⟩
      exact ih (h'.ingest e.1 e.2
        (h.2.2 e (List.mem_append_left _ (List.mem_of_find?_eq_some he)))).release

private theorem HeadTrace.process {L : Local ep p} {ok : Envelope p.n → Prop}
    (h : HeadTrace ok L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, HeadObject ok x) : HeadTrace ok (Family.process L o ds) := by
  unfold Family.process
  have hr : HeadTrace ok (Family.noteProposals L o.parts ds) := h
  refine List.foldlRecOn (motive := HeadTrace ok) _ _ hr ?_
  intro W hW x hx
  have hi := hW.ingest x ds (fun y hy => ho y (Obj.Contains.trans (List.mem_reverse.mp hx) hy))
  exact hi.release.retry _

private theorem HeadTrace.recordOwn {L : Local ep p} {ok : Envelope p.n → Prop}
    (h : HeadTrace ok L) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, HeadObject ok x) : HeadTrace ok (Family.recordOwn L o ds) := by
  classical
  let L' := Family.noteProposals L [o] ds
  let R := Family.release (Family.ingest L' o ds)
  have hr : HeadTrace ok L' := h
  have hU : HeadTrace ok (Family.retry (if L.atTick then 0 else R.pending.length) R) :=
    (hr.ingest o ds ho).release.retry _
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else R.pending.length) R = U at hU ⊢
    split
    · rename_i e hm hg
      let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      let W := publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hW : HeadTrace ok W := by
        refine ⟨headState_message U none m hU.1 hU.2.1 (fun _ hm => nomatch hm)
          (fun _ hm => nomatch hm), ?_, hU.2.2⟩
        intro P ⟨u, hu⟩
        have he : W.node.ac.envelopes = U.node.ac.envelopes := by
          refine (onMessage_envelopes U m).trans ?_
          simp only [m, AC.receive]
          split <;> rfl
        exact hU.2.1 P ⟨u, he ▸ hu⟩
      exact hW.retry _
    · exact hU
  · exact hU

set_option backward.isDefEq.respectTransparency false in
private theorem HeadTrace.act {L : Local ep p} {ok : Envelope p.n → Prop}
    (h : HeadTrace ok L) (d : Duty) :
    HeadTrace ok (Family.act L d).1 ∧ HeadQueue (FullVote ok)
      {L with outbox := (Family.act L d).2} := by
  have empty : HeadQueue (FullVote ok) {L with outbox := []} := by intro _ _ hm; cases hm
  have empty' (U : Local ep p) :
      HeadQueue (FullVote ok) {U with outbox := [], forwards := []} := by intro _ _ hm; cases hm
  cases d with
  | release =>
    exact ⟨⟨⟨h.release.1.1, empty' _⟩, h.release.2⟩, headQueue_drain h.release.1.2⟩
  | retry =>
    have hR := h.retry L.pending.length
    exact ⟨⟨⟨hR.1.1, empty' _⟩, hR.2⟩, headQueue_drain hR.1.2⟩
  | receive t =>
    let U : Local ep p := {L with time := t, inbox := []}
    have hU : HeadTrace ok U := ⟨h.1, h.2.1, fun e he => h.2.2 e
      (List.mem_append_left _ ((List.mem_append.mp he).resolve_right List.not_mem_nil))⟩
    have hR := List.foldlRecOn (motive := HeadTrace ok) L.inbox
      (fun W (o, ds) => Family.process W o ds) hU (fun W hw e he =>
        hw.process e.1 e.2 (h.2.2 e (List.mem_append_right _ he)))
    exact ⟨⟨⟨hR.1.1, empty' _⟩, hR.2⟩, headQueue_drain hR.1.2⟩
  | tick t =>
    have ht := headState_tick L t h.1 h.2.1
    have he : (Family.act L (.tick t)).1.node.ac.envelopes = L.node.ac.envelopes :=
      tick_envelopes (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) t L.key
    exact ⟨⟨ht.1, fun P ⟨u, hu⟩ => h.2.1 P ⟨u, he ▸ hu⟩, h.2.2⟩,
      ht.2⟩
  | propose s =>
    let sp := params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    have hu : HeadInputs (FullVote ok) A := h.1.1.keep rfl rfl rfl
    have hs : HeadTrace ok {L with node := (Goldilocks.Node.acProposal L.node L.time).1} := by
      have he : (AC.proposal sp A Φ L.time).1.envelopes = L.node.ac.envelopes := by
        unfold AC.proposal
        dsimp only
        split <;> rfl
      exact ⟨⟨hu.proposal Φ L.time, h.1.2⟩, fun P ⟨u, hu⟩ => h.2.1 P ⟨u, he ▸ hu⟩, h.2.2⟩
    unfold Family.act
    dsimp only
    split
    · exact ⟨hs, empty⟩
    · rename_i d hdr heq
      refine ⟨hs, fun m cs hm => ?_⟩
      have he := congrArg Prod.fst (List.mem_singleton.mp hm)
      dsimp only at he
      rw [he]
      intro a ha
      apply hu.views (sp := sp) (Φ := Φ) (t := L.time) (proposer := true)
      change (AC.proposal sp A Φ L.time).2 = some (d, hdr) at heq
      unfold AC.proposal at heq
      dsimp only at heq
      split at heq
      · cases heq
      · cases heq
        exact ha
  | offer s =>
    unfold Family.act
    dsimp only
    split
    · refine ⟨h, fun _ _ hm => ?_⟩
      have he := congrArg Prod.fst (List.mem_singleton.mp hm)
      dsimp only at he
      rw [he]
      trivial
    · exact ⟨h, empty⟩
  | attest =>
    unfold Family.act
    dsimp only
    split
    · exact ⟨h, empty⟩
    split
    · exact ⟨h, empty⟩
    split
    · exact ⟨h, empty⟩
    · refine ⟨h, fun _ _ hm => ?_⟩
      have he := congrArg Prod.fst (List.mem_singleton.mp hm)
      dsimp only at he
      rw [he]
      trivial

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

omit [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
private theorem headReleaseAll (r : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (protoOf (epbsFamily ep) E)) (cs : List (protoOf (epbsFamily ep) E).Object)
    (ok : Envelope (Fintype.card V) → Prop) (h : HeadTrace ok nd.st)
    (hseen : ∀ o ∈ closure nd.seen, HeadObject (p := pubOf E) ok o)
    (hroot : ∀ o ∈ (releaseAll (protoOf (epbsFamily ep) E) r.hash (r.ownKey v) nd cs).2,
      HeadObject (p := pubOf E) ok o) :
    let res := releaseAll (protoOf (epbsFamily ep) E) r.hash (r.ownKey v) nd cs
    HeadTrace ok res.1.st ∧ (∀ o ∈ closure res.1.seen, HeadObject (p := pubOf E) ok o) ∧
      ∀ o ∈ res.2, ∀ x ∈ o.parts, HeadObject (p := pubOf E) ok x := by
  classical
  induction cs generalizing nd with
  | nil => exact ⟨h, hseen, fun _ hm => nomatch hm⟩
  | cons c cs ih =>
    simp only [releaseAll] at hroot ⊢
    split
    · rename_i hfire
      simp only [hfire, ↓reduceIte] at hroot
      have hcar : ∀ x ∈ c.carried, x ∈ closure nd.seen := by
        have hf := (Bool.and_eq_true_iff.mp hfire).1
        intro x hx
        exact of_decide_eq_true (List.all_eq_true.mp hf x hx)
      have hp (x) (hx : x ∈ c.parts) : HeadObject (p := pubOf E) ok x := by
        rcases (show Obj.Contains c x from hx).cases with he | ⟨z, hz, hx⟩
        · exact he ▸ hroot c List.mem_cons_self
        · apply hseen x
          obtain ⟨o, ho, hc⟩ := (mem_closure_iff nd.seen z).mp (hcar z hz)
          exact (mem_closure_iff nd.seen x).mpr ⟨o, ho, hc.trans hx⟩
      let ds := digests (P := protoOf (epbsFamily ep) E) r.hash c
      let U : Model.Node (protoOf (epbsFamily ep) E) :=
        ⟨(protoOf (epbsFamily ep) E).recordOwn nd.st c ds, nd.seen ++ [c]⟩
      have ht := ih U (h.recordOwn c ds hp) (by
        intro o ho
        obtain ⟨x, hx, hor⟩ := (mem_closure_iff U.seen o).mp ho
        rcases List.mem_append.mp hx with hx | hx
        · exact hseen o ((mem_closure_iff nd.seen o).mpr ⟨x, hx, hor⟩)
        · obtain rfl := List.mem_singleton.mp hx
          exact hp o hor) (fun o ho => hroot o (List.mem_cons_of_mem _ ho))
      exact ⟨ht.1, ht.2.1, fun o ho => (List.mem_cons.mp ho).elim (· ▸ hp) (ht.2.2 o)⟩
    · rename_i hfire
      simp only [hfire] at hroot
      exact ih nd h hseen hroot

omit [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
private theorem headRunDuties (r : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (protoOf (epbsFamily ep) E)) (ds : List (protoOf (epbsFamily ep) E).Duty)
    (ok : Envelope (Fintype.card V) → Prop) (h : HeadTrace ok nd.st)
    (hseen : ∀ o ∈ closure nd.seen, HeadObject (p := pubOf E) ok o)
    (henv : ∀ o ∈ (r.runDuties v nd ds).2, ∀ P,
      o.msg = .data (.ac (.envelope P)) → ok P) :
    let res := r.runDuties v nd ds
    HeadTrace ok res.1.st ∧ (∀ o ∈ closure res.1.seen, HeadObject (p := pubOf E) ok o) ∧
      ∀ o ∈ res.2, ∀ x ∈ o.parts, HeadObject (p := pubOf E) ok x := by
  classical
  induction ds generalizing nd with
  | nil => exact ⟨h, hseen, fun _ hm => nomatch hm⟩
  | cons d ds ih =>
    dsimp only
    rw [r.runDuties_cons] at henv ⊢
    let U := (r.dutyStep v nd d).1
    have hs : HeadTrace ok U.st ∧ (∀ o ∈ closure U.seen, HeadObject (p := pubOf E) ok o) ∧
        ∀ o ∈ (r.dutyStep v nd d).2, ∀ x ∈ o.parts, HeadObject (p := pubOf E) ok x := by
      dsimp only [U]
      rw [r.dutyStep_eq]
      split
      · let Q : Model.Node (protoOf (epbsFamily ep) E) := ⟨(Family.act nd.st d).1, nd.seen⟩
        let cs := r.signedCandidate v d (Family.act nd.st d).2
        have ha := h.act d
        exact headReleaseAll r v Q cs ok ha.1 hseen (fun o ho => by
          refine ⟨?_, ?_⟩
          · change HeadMessage (p := pubOf E) (FullVote ok) o.msg
            have hc := releaseAll_subset (P := protoOf (epbsFamily ep) E)
              r.hash (r.ownKey v) Q cs o ho
            obtain ⟨msg, parts, hmem, _, _, rfl⟩ := r.mem_signedCandidate.mp hc
            exact ha.2 msg parts hmem
          · intro P hm
            apply henv o (List.mem_append_left _ ?_) P hm
            rw [r.dutyStep_eq]
            split
            · exact ho
            · contradiction)
      · exact ⟨h, hseen, fun _ hm => nomatch hm⟩
    have ht := ih U hs.1 hs.2.1 (fun o ho => henv o (List.mem_append_right _ ho))
    exact ⟨ht.1, ht.2.1, fun o ho => (List.mem_append.mp ho).elim (hs.2.2 o) (ht.2.2 o)⟩

omit [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
private theorem headDutiesGossip (r : Run (epbsFamily ep) E) (v : V)
    (nd : Model.Node (protoOf (epbsFamily ep) E)) (ds : List (protoOf (epbsFamily ep) E).Duty)
    (t : Time) (ok : Envelope (Fintype.card V) → Prop) (h : HeadTrace ok nd.st)
    (hseen : ∀ o ∈ closure nd.seen, HeadObject (p := pubOf E) ok o)
    (henv : ∀ o ∈ (r.runDuties v nd ds).2, ∀ P,
      o.msg = .data (.ac (.envelope P)) → ok P) :
    let R := r.runDuties v nd ds
    let G := releaseAll (protoOf (epbsFamily ep) E) r.hash (r.ownKey v) R.1
      (gossipCandidates (protoOf (epbsFamily ep) E) R.1.st t)
    HeadTrace ok G.1.st ∧ (∀ o ∈ closure G.1.seen, HeadObject (p := pubOf E) ok o) ∧
      ∀ o ∈ R.2 ++ G.2, ∀ x ∈ o.parts, HeadObject (p := pubOf E) ok x := by
  let R := r.runDuties v nd ds
  let cs := gossipCandidates (protoOf (epbsFamily ep) E) R.1.st t
  have hr := headRunDuties r v nd ds ok h hseen henv
  have hg := headReleaseAll r v R.1 cs ok hr.1 hr.2.1 (fun o ho => by
    obtain ⟨mc, hc, rfl⟩ := mem_gossipCandidates.mp (releaseAll_subset _ _ _ _ _ ho)
    change mc ∈ (if R.1.st.relay.isEmpty then [] else [(.data .forwarded, R.1.st.relay)]) at hc
    split at hc
    · cases hc
    · cases List.mem_singleton.mp hc
      exact ⟨trivial, fun _ hm => nomatch hm⟩)
  exact ⟨hg.1, hg.2.1, fun o ho => (List.mem_append.mp ho).elim (hr.2.2 o) (hg.2.2 o)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem injected_headTrace (base : Run (epbsFamily ep) E) (g T : Time) :
    let r := base.injectGST g envelopeObservations
    let ok := fun (P : Envelope (Fintype.card V)) =>
      ReleasedPayload (ep := ep) ⟨E, r⟩ (envelopePayload P) T
    ∀ i, (∀ j < i, ∀ e, r.events[j]? = some e → e.time ≤ T) →
      (∀ v, HeadTrace ok (r.stateBefore i v).st ∧
        ∀ x ∈ closure (r.stateBefore i v).seen, HeadObject (p := pubOf E) ok x) ∧
      ∀ j < i, ∀ o ∈ r.releasesAt j, ∀ x ∈ o.parts, HeadObject (p := pubOf E) ok x := by
  classical
  let r := base.injectGST g envelopeObservations
  let ok := fun (P : Envelope (Fintype.card V)) =>
    ReleasedPayload (ep := ep) ⟨E, r⟩ (envelopePayload P) T
  dsimp only
  intro i ht
  induction i with
  | zero =>
    refine ⟨fun v => ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro _ _ hm; cases hm
    · intro _ _ hm; exact (Finset.notMem_empty _ hm).elim
    · intro _ hm; cases hm
    · intro _ _ hm; cases hm
    · rintro _ ⟨_, hm⟩; cases hm
    · intro _ hm; cases hm
    · intro x hx
      obtain ⟨_, hm, _⟩ := (mem_closure_iff _ x).mp hx
      cases hm
    · intro j hj; omega
  | succ i ih =>
    obtain ⟨hs, hp⟩ := ih (fun j hj => ht j (by omega))
    have hstep : (∀ v, HeadTrace ok (r.stateBefore (i+1) v).st ∧
          ∀ x ∈ closure (r.stateBefore (i+1) v).seen, HeadObject (p := pubOf E) ok x) ∧
        ∀ o ∈ r.releasesAt i, ∀ x ∈ o.parts, HeadObject (p := pubOf E) ok x := by
      cases he : r.events[i]? with
      | none =>
        refine ⟨?_, fun o ho => ?_⟩
        · intro v
          simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
            using hs v
        · simp only [Run.releasesAt, he] at ho
          cases ho
      | some e =>
        have henv (v) (o) (ho : o ∈ r.releasesAt i) (hsend : r.SendsAt v i e.time)
            (P) (hm : o.msg = .data (.ac (.envelope P))) : ok P :=
          ReleasedPayload.intro_release ⟨i, hsend, ho⟩ hm rfl (ht i (Nat.lt_succ_self i) e he)
        have hn : HeadTrace ok (r.stateBefore (i+1) e.node).st ∧
            (∀ x ∈ closure (r.stateBefore (i+1) e.node).seen, HeadObject (p := pubOf E) ok x) ∧
            ∀ o ∈ r.releasesAt i, ∀ x ∈ o.parts, HeadObject (p := pubOf E) ok x := by
          have h := hs e.node
          rw [r.stateBefore_succ he]
          cases e with
          | tick v t =>
            simp only [Event.node, Run.step, Function.update_self] at h ⊢
            let nd := r.stateBefore i v
            let start : Model.Node (protoOf (epbsFamily ep) E) :=
              ⟨(protoOf (epbsFamily ep) E).clock nd.st t (mempool r.inbox v t), nd.seen⟩
            have hc : HeadTrace ok start.st := h.1
            cases ha : E.awake v t
            · rw [r.tick_of_asleep _ _ _ ha]
              refine ⟨hc, h.2, fun o ho => ?_⟩
              simp only [Run.releasesAt, he, r.tick_of_asleep _ _ _ ha] at ho
              cases ho
            · rw [r.tick_of_awake _ _ _ ha]
              have H := headDutiesGossip r v start _ t ok hc h.2 (by
                intro o ho P hm
                exact henv v o (by
                  simp only [Run.releasesAt, he, r.tick_of_awake _ _ _ ha]
                  exact List.mem_append_left _ ho) (Or.inl he) P hm)
              exact ⟨H.1, H.2.1, by
                simpa only [Run.releasesAt, he, r.tick_of_awake _ _ _ ha] using H.2.2⟩
          | deliver v o t =>
            simp only [Event.node, Run.step, Function.update_self] at h ⊢
            have hparts : ∀ x ∈ o.parts, HeadObject (p := pubOf E) ok x := by
              intro x hx
              obtain ⟨_, j, hj, w, y, u, _, hr, hy, ho⟩ :=
                base.injectGST_sourceAt g envelopeObservations he
              rcases ho with h | h
              · exact hp j hj y hy x (h ▸ hx)
              · obtain ⟨P, hm, ho⟩ := mem_envelopeObservations h
                subst o
                rcases (show Obj.Contains (observationObject (envelopePayload P)) x from hx).cases
                  with he | ⟨z, hz, _⟩
                · subst x
                  rw [observationObject_eq]
                  exact ⟨trivial, fun _ h => nomatch h⟩
                · rw [observationObject_eq] at hz
                  exact (List.not_mem_nil hz).elim
            let nd := r.stateBefore i v
            let d : Object (pubOf E).n := o
            let ds : List (Item (pubOf E).n × Nat) :=
              digests (P := protoOf (epbsFamily ep) E) r.hash o
            let start : Model.Node (protoOf (epbsFamily ep) E) :=
              ⟨(protoOf (epbsFamily ep) E).process nd.st o ds, nd.seen ++ [o]⟩
            have hc : HeadTrace ok start.st := by
              refine ⟨h.1.1, h.1.2.1, fun a ha => ?_⟩
              change a ∈ nd.st.pending ++ (nd.st.inbox ++ [(d,ds)]) at ha
              rw [← List.append_assoc] at ha
              rcases List.mem_append.mp ha with ha | ha
              · exact h.1.2.2 a ha
              · cases List.mem_singleton.mp ha
                exact hparts
            have hs' : ∀ x ∈ closure start.seen, HeadObject (p := pubOf E) ok x := by
              intro x hx
              obtain ⟨y, hy, hc⟩ := (mem_closure_iff start.seen x).mp hx
              rcases List.mem_append.mp hy with hy | hy
              · exact h.2 x ((mem_closure_iff nd.seen x).mpr ⟨y, hy, hc⟩)
              · exact hparts x (List.mem_singleton.mp hy ▸ hc)
            rw [r.deliver_eq]
            have H := headDutiesGossip r v start _ t ok hc hs' (by
              intro y hy P hm
              exact henv v y (by
                simp only [Run.releasesAt, he, r.deliver_eq]
                exact List.mem_append_left _ hy) (Or.inr ⟨o,he⟩) P hm)
            exact ⟨H.1, H.2.1, by simpa only [Run.releasesAt, he, r.deliver_eq] using H.2.2⟩
          | restart v t =>
            simp only [Event.node, Run.step, Function.update_self] at h ⊢
            refine ⟨⟨⟨⟨?_, h.1.1.1.2⟩, ?_⟩, h.1.2.1, ?_⟩, h.2, ?_⟩
            · intro _ _ hm; cases hm
            · intro _ _ hm; cases hm
            · intro _ hm; cases hm
            · intro o ho
              simp only [Run.releasesAt, he] at ho
              cases ho
        refine ⟨fun v => ?_, hn.2.2⟩
        by_cases hv : e.node = v
        · subst v; exact ⟨hn.1, hn.2.1⟩
        · rw [r.stateBefore_succ he]
          cases e <;> simp only [Event.node] at hv <;>
            simpa only [Run.step, Function.update_of_ne (Ne.symm hv)] using hs v
    exact ⟨hstep.1, fun j hj => if h : j = i then h ▸ hstep.2 else hp j (by omega)⟩

end Family

/-- Separate actual extending signatures into a vote for this exact FULL node or a
path whose first edge witnesses a FULL-binding child. This does not assume support. -/
theorem head_full_actual_or_child {n : Nat} {Φ : Frame n} {V : Declaration n Node}
    {B : Beacon n} (unique : ∀ D ∈ Φ.tree, D.root = B.root → D = B)
    (h : V.participants.card < 2 * (Confirmation.actual Φ V ⟨B.root, .full⟩).card) :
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
        ∀ a ∈ q.heads.held, a.target = ⟨B.root, .full⟩ →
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

/-- A tally using actual FULL support has a release of the binding payload by its cut. -/
theorem injected_headOracle (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    (hn : ¬(base.injectGST g envelopeObservations).HashCollision) :
    let r : (epbsSystem ep V).Run := ⟨E, base.injectGST g envelopeObservations⟩
    HeadOracle r (ReleasedPayload r) := by
  apply injected_head_of_reflexive base g hv
  dsimp only
  intro v i hi q hq _ B hB a ha htarget
  let r := base.injectGST g envelopeObservations
  obtain ⟨ht, htree⟩ := tally_frame_retained r hv v i hi q hq
  have hbound : i+1 ≤ r.events.length := hi
  have htime (j : Nat) (hj : j < i+1) (e : Event V (protoOf (epbsFamily ep) E).Object)
      (he : r.events[j]? = some e) : e.time ≤ q.time := by
    have h := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, r⟩ hv).cutTime_mono
      (j+1) (i+1) (by omega) hbound
    change r.cutTime (j+1) ≤ r.cutTime (i+1) at h
    rw [← ht] at h
    simpa only [Run.cutTime, he] using h
  have H := (Family.injected_headTrace base g q.time (i+1) htime).1 v
  have hq' : q ∈ (r.stateBefore (i+1) v).st.node.ac.tallies :=
    List.mem_of_mem_take (List.mem_reverse.mp hq)
  have hfull := H.1.1.1.2.2 q hq' a ha
  obtain ⟨P, hp, hr⟩ := hfull (congrArg Node.status htarget)
  exact injected_released_at_root base g hv hn v (i+1) B (htree hB) _ q.time
    (by simpa only [envelopePayload_eq] using hp.trans (congrArg Node.root htarget)) hr

end Consensus.EpbsGoldilocks

end
