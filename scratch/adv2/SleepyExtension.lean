import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

/-! # adv2: Sleepy `Extension` across stored-clock changes (scratch)

Copied from `scratch/sk-cinv/SleepyBoundaries.lean` on `work/epbs-m4-sk-cinv` at `20f532e9d`
(its leaf-frame machinery is private), with the slot-3 vote status made a parameter. Added at the
end, section `Adv2`:

* `honest_current_keeps_full` (56): the same state and clock as `stored_clock_cutoff`, except that
  the sole slot-3 seat's vote extends the record (`⟨B, FULL⟩`). The head and the tip stay FULL.
* `honest_late_keeps_full` (80): the same state and clock as `stored_clock_expiry`, except that the
  slot-4 vote is FULL. After the lock expires, the head and the tip stay FULL.
* `unresolved_vote_drops`, `headStamp_top_of_absent`: the residual mechanism. A held vote whose
  target block is not in the reader's frame has stamp `⊤`, so it counts as a participant but not
  as support. With a viable parent and no resolved support the older split returns EMPTY. -/

namespace Consensus.EpbsGoldilocks.Scratch

set_option linter.style.longLine false
set_option linter.deprecated false
open Goldilocks.AC (ACParams ETime freeze)

noncomputable def FrozenTree (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (s : Nat) : Set (Beacon sp.n) :=
  {B ∈ Φ.tree | A.targetStamp ⟨B.root,.pending⟩ < ETime.of (freeze sp s) ∨
    ∃ C ∈ Φ.tree, C.slot = s ∧ Φ.Anc B C}

/-- A currently held viable witness suffices if both the path node and the witness pass the freeze filter. -/
theorem early_viable_witness {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {s : Nat}
    {B W : Beacon sp.n} (hB : B ∈ FrozenTree sp A Φ s) (hFB : Φ.Anc Φ.F B)
    (hW : W ∈ FrozenTree sp A Φ s) (hV : W ∈ Φ.viableHeads) (hBW : Φ.Anc B W) :
    B ∈ Φ.viableTree (FrozenTree sp A Φ s) :=
  ⟨hB, hFB, W, hW, hV, hBW⟩

/-- On-run input needed by C-inv for the full-tree-to-frozen-tree step. Not part of `AnchoredFrames`. -/
def FrozenViableWitnessObligation {sp : ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (s : Nat) (B : Beacon sp.n) : Prop :=
  B ∈ Φ.viableTree Φ.tree →
    B ∈ FrozenTree sp A Φ s ∧ ∃ W ∈ FrozenTree sp A Φ s, W ∈ Φ.viableHeads ∧ Φ.Anc B W

theorem frozen_viability_iff {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {s : Nat}
    {B : Beacon sp.n} (hFull : B ∈ Φ.viableTree Φ.tree) :
    B ∈ Φ.viableTree (FrozenTree sp A Φ s) ↔ FrozenViableWitnessObligation A Φ s B := by
  constructor
  · intro h _
    exact ⟨h.1, h.2.2⟩
  · intro h
    obtain ⟨hB, W, hW, hV, hBW⟩ := h hFull
    exact early_viable_witness hB hFull.2.1 hW hV hBW

theorem full_not_frozen_without_witness {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {s : Nat} {B : Beacon sp.n} (hFull : B ∈ Φ.viableTree Φ.tree)
    (hLate : ∀ W ∈ Φ.viableHeads, Φ.Anc B W → W ∉ FrozenTree sp A Φ s) :
    B ∈ Φ.viableTree Φ.tree ∧ B ∉ Φ.viableTree (FrozenTree sp A Φ s) := by
  exact ⟨hFull, fun ⟨_, _, W, hW, hV, hBW⟩ => hLate W hV hBW hW⟩

/-- Timing input needed by C-inv at a fresh FULL edge. Use only in the no-waiver case. -/
def FreshFullReceiptObligation {sp : ACParams} (A : State sp.n) (B : Beacon sp.n) : Prop :=
  let d := freeze sp (B.slot + 1)
  (∃ u < d, (B,u) ∈ A.blocks) ∧
    ∃ (P : Envelope sp.n) (e : Time), (P,e) ∈ A.envelopes ∧ P.Binds B id ∧ e < d ∧
      ∃ o < d, (payloadId B,o) ∈ A.observations

theorem early_receipt {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {B : Beacon sp.n}
    (hB : B ∈ Φ.tree) (hn : Set.InjOn (fun X => X.root) Φ.tree)
    (h : FreshFullReceiptObligation A B) :
    AC.freshFullReady sp A Φ (B.slot+1) ⟨B.root,.full⟩ := by
  intro C hC _ he
  have hr : C.root = B.root := congrArg Node.root he.symm
  have hcb : C = B := hn hC hB hr
  subst C
  obtain ⟨⟨u, hu, hb⟩, P, e, hp, hbnd, hearly, o, ho, hob⟩ := h
  exact Or.inr ⟨⟨(B,u), hb, rfl, hu⟩, (P,e), hp, hbnd, hearly, (payloadId B,o), hob, rfl, ho⟩

theorem fresh_cut_rejects_late_sample {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hn : ¬AC.fullBound sp A Φ (B.slot+1) B)
    (hLate : ∀ o ∈ A.observations, o.1 = payloadId B → freeze sp (B.slot+1) ≤ o.2) :
    ¬ AC.freshFullReady sp A Φ (B.slot+1) ⟨B.root,.full⟩ := by
  intro h
  rcases h B hB rfl rfl with hw | h
  · exact hn hw
  · obtain ⟨e, he⟩ := h.2
    obtain ⟨o, ho, hid, ht⟩ := he.2.2.2
    exact (not_lt_of_ge (hLate o ho hid)) ht

theorem service_r_allows_sample_at_freeze_28 :
    let d := if (27 : Time) < max 26 0 + 4 then max 26 0 + 4 else 27 + 4
    max (max 26 0) 27 ≤ (28 : Time) ∧ 28 < d ∧ ¬((28 : Time) < 28) ∧ (28 : Time) < 36 := by decide

section Read

variable {sp : ACParams}

private def leaf (B : Beacon sp.n) : Frame sp.n := ⟨{B}, B, {B}⟩

private theorem leafInj (B : Beacon sp.n) : Set.InjOn (fun X => X.root) (leaf B).tree := by
  intro X hx Y hy _
  have hx' : X = B := hx
  have hy' : Y = B := hy
  exact hx'.trans hy'.symm

private theorem leafBeacon (B : Beacon sp.n) (st : Status) :
    AC.beacon sp (leaf B) ⟨B.root,st⟩ = B := by
  have h : ∃ C ∈ (leaf B).tree, C.root = B.root := ⟨B,rfl,rfl⟩
  exact (AC.beacon_spec (sp := sp) (x := ⟨B.root,st⟩) h).1

private theorem outputLeaf (A : State sp.n) (B : Beacon sp.n)
    (t : Time) (st : Status) (ha : AC.anchor sp A (leaf B) t = ⟨B.root,st⟩) :
    AC.outputHead sp A (leaf B) t = ⟨B.root, if st = .pending then
      chooseStatus (leaf B) ⟨B.root,st⟩ (sp.slot t) B (AC.views sp A (leaf B) t false)
        (AC.splitCount sp A (leaf B) (sp.slot t) false B) (AC.domain sp A (leaf B) (leaf B).tree)
        A.holds id (if sp.ts (sp.slot t) + 2*sp.Δ ≤ t then A.headView (leaf B) (sp.slot t) ⊤
          else AC.views sp A (leaf B) t true) else st⟩ := by
  unfold AC.outputHead
  dsimp only
  rw [ha, leafBeacon]
  cases (leaf B).tree.ncard with
  | zero => rw [headWalk]
  | succ k =>
    rw [headWalk]
    dsimp only
    rw [dite_eq_right]
    rintro ⟨C, ⟨hC, _, hc, _⟩, _⟩
    obtain rfl : C = B := hC
    exact (lt_irrefl _) hc.2.1

private theorem leafDomain (A : State sp.n) (B : Beacon sp.n) (st : Status)
    (h : st = .full → ReadyPayload B A.holds A.sampled id) :
    AC.domain sp A (leaf B) (leaf B).tree ⟨B.root,st⟩ :=
  ⟨B, ⟨rfl, .refl, B, rfl, rfl, .refl⟩, rfl, Or.inr ⟨h, Or.inl rfl⟩⟩

private theorem leafLiveBefore (A : State sp.n) (B : Beacon sp.n) (t : Time) (l : Lock)
    (st : Status) (hl : A.locks = [l]) (hr : l.target = ⟨B.root,st⟩)
    (hs : sp.slot t ≤ l.expiry) (h : st = .full → ReadyPayload B A.holds A.sampled id) :
    AC.live sp A (leaf B) t = [l] := by
  classical
  let Φ := leaf B
  have ht : ∃ C ∈ Φ.tree, C.root = l.target.root := ⟨B, rfl, by rw [hr]⟩
  have ht' : AC.domain sp A Φ Φ.tree l.target := hr ▸ leafDomain A B st h
  have hd := Confirmation.deepest_eq_of_top (Set.finite_singleton B) (leafInj B)
    (p := fun x => AC.domain sp A Φ Φ.tree x ∧ Extends Φ x l.target) ⟨ht', .refl⟩
    (fun _ hx => hx.2) (fun _ ⟨⟨C,hC,hCr,_⟩,_⟩ => ⟨C,hC.1,hCr⟩)
  change Confirmation.deepest Φ _ = some l.target at hd
  unfold AC.live
  simp only [hl, List.filterMap_cons, hs, ht, and_self, ↓reduceIte, ← show Φ = leaf B from rfl, hd,
    Option.map_some, List.filterMap_nil]

private theorem anchorLeafLive (A : State sp.n) (B : Beacon sp.n) (t : Time) (l : Lock)
    (hl : AC.live sp A (leaf B) t = [l]) (hr : l.target.root = B.root) :
    AC.anchor sp A (leaf B) t = l.target := by
  classical
  let p := fun x => ∃ k ∈ AC.live sp A (leaf B) t, k.target = x
  have he (x) : p x ↔ l.target = x := by simp [p, hl]
  have hd := Confirmation.deepest_eq_of_top (Set.finite_singleton B) (leafInj B)
    ((he l.target).2 rfl) (fun x hx => (he x).1 hx ▸ .refl)
    (fun x hx => ⟨B,rfl,hr.symm.trans (congrArg Node.root ((he x).1 hx))⟩)
  change (Confirmation.deepest (leaf B) p).getD _ = _
  rw [hd]; rfl

private theorem leafAnchorExpired (A : State sp.n) (B : Beacon sp.n) (t : Time) (l : Lock)
    (h : A.locks = [l]) (ht : l.expiry < sp.slot t) :
    AC.live sp A (leaf B) t = [] ∧ AC.anchor sp A (leaf B) t = ⟨B.root,.pending⟩ := by
  classical
  have hn : AC.live sp A (leaf B) t = [] := by simp [AC.live, h, ht.not_ge]
  refine ⟨hn, ?_⟩
  simp [AC.anchor, hn, Confirmation.deepest]
  rfl

private theorem leafFromStatus (B : Beacon sp.n) (st : Status) (h : st ≠ .pending)
    {x : Node} (hx : Extends (leaf B) ⟨B.root,st⟩ x) : x = ⟨B.root,st⟩ := by
  rcases hx.cases_head with h | ⟨C, ⟨D, hD, _, he | ⟨_, E, hE, _, he⟩⟩, _⟩
  · exact h.symm
  · exact (h he.1).elim
  · have heq : E = B := hE
    have hdq : D = B := hD
    subst E D
    exact ((lt_irrefl _) he.2.1).elim

open Classical in
private theorem scoreSingleton {n : Nat} (a : HeadVote n) (p : Node → Prop) (h : p a.target) :
    let D : Declaration n Node := ⟨{a},{a}⟩
    D.participants.card = 1 ∧ D.score p true = 1 := by
  simp [Declaration.participants, Declaration.score, Finset.filter_singleton, h]

open Classical in
private theorem scoreSingletonNo {n : Nat} (a : HeadVote n) (p : Node → Prop) (h : ¬p a.target) :
    (⟨{a},{a}⟩ : Declaration n Node).score p true = 0 := by
  simp [Declaration.participants, Declaration.score, Finset.filter_singleton, h]

open Classical in
private theorem singletonSplit (A : State sp.n) (B : Beacon sp.n) (s : Nat)
    (hOld : B.slot + 1 < s) {a : HeadVote sp.n} (st : Status) (hst : st ≠ .pending)
    (ht : a.target = ⟨B.root,st⟩) (hr : ReadyPayload B A.holds A.sampled id)
    (H : Declaration sp.n Node) (P : PtcCount sp.n) :
    let V : Declaration sp.n Node := ⟨{a},{a}⟩
    V.participants.card = 1 ∧ V.score (Extends (leaf B) ⟨B.root,.full⟩) true =
      (if st = .full then 1 else 0) ∧
    V.score (Extends (leaf B) ⟨B.root,.empty⟩) true = (if st = .empty then 1 else 0) ∧
    chooseStatus (leaf B) ⟨B.root,.pending⟩ s B H P
      (AC.domain sp A (leaf B) (leaf B).tree) A.holds id V = st := by
  dsimp only
  have hDfull := leafDomain A B .full (fun _ => hr)
  have hDempty := leafDomain A B .empty (by simp)
  have hF : Extends (leaf B) ⟨B.root,.full⟩ a.target ↔ st = .full := by
    rw [ht]
    exact ⟨fun h => congrArg Node.status (leafFromStatus B .full (by decide) h),
      fun h => h ▸ .refl⟩
  have hE : Extends (leaf B) ⟨B.root,.empty⟩ a.target ↔ st = .empty := by
    rw [ht]
    exact ⟨fun h => congrArg Node.status (leafFromStatus B .empty (by decide) h),
      fun h => h ▸ .refl⟩
  have hscore (p : Node → Prop) : (⟨{a},{a}⟩ : Declaration sp.n Node).score p true =
      if p a.target then 1 else 0 := by
    by_cases h : p a.target
    · simpa only [h, ↓reduceIte] using (scoreSingleton a p h).2
    · simpa only [h, ↓reduceIte] using scoreSingletonNo a p h
  have hFscore := hscore (Extends (leaf B) ⟨B.root,.full⟩)
  have hEscore := hscore (Extends (leaf B) ⟨B.root,.empty⟩)
  rw [hF] at hFscore
  rw [hE] at hEscore
  have hcard := (scoreSingleton a (fun _ => True) trivial).1
  have hs : ¬s ≤ B.slot := by omega
  have hs' : s ≠ B.slot + 1 := by omega
  cases st <;> simp_all [chooseStatus, ForkChoice.olderStatus]

private def vote (B : Beacon sp.n) (s : Nat) (st : Status) : HeadVote sp.n :=
  ⟨B.proposer,s,⟨B.root,st⟩⟩

open Classical in
private noncomputable def votes (a : HeadVote sp.n) : Declaration sp.n Node := ⟨{a},{a}⟩

private def fixture (B : Beacon sp.n) (P : Envelope sp.n) (l : Lock) (extra : List (HeadVote sp.n × Time) := []) (st3 : Status := .empty) : State sp.n where
  latestConfirmed := ⟨B.root,.full⟩
  proposerKey := B.proposer
  locks := [l]
  blocks := [(B,16)]
  envelopes := [(P,17)]
  observations := [(⟨P.slot,P.root,P.payload⟩,18)]
  heads := [(vote B 2 .full,36), (vote B 3 st3,52)] ++ extra

private theorem fixtureReady (B : Beacon sp.n) (P : Envelope sp.n) (l : Lock) (h : P.Binds B id)
    (extra : List (HeadVote sp.n × Time) := []) :
    ReadyPayload B (fixture B P l extra).holds (fixture B P l extra).sampled id :=
  ⟨P,⟨17,by simp [fixture]⟩,h,⟨18,by simp [fixture]⟩⟩

private theorem fixtureResolves {B : Beacon sp.n} {P : Envelope sp.n} {l : Lock}
    (hB : B.slot = 1) (hP : P.Binds B id) (s : Nat) (hs : 1 < s) (st : Status) :
    (fixture B P l).headStamp (leaf B) (vote B s st) < ⊤ := by
  classical
  have hroot : ∃ C ∈ (leaf B).tree, C.root = (vote B s st).target.root ∧ C.slot ≤ s ∧
      (C.slot = s → (vote B s st).target.status = .pending) :=
    ⟨B,rfl,rfl, hB ▸ hs.le, fun h => ((hB ▸ hs.ne) h).elim⟩
  have ht (t : Time) : ETime.of t < ⊤ := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top t)
  unfold State.headStamp
  split
  · by_cases hf : st = .full <;> simp [State.targetStamp, fixture, vote, State.stamp, hP, hf, ht]
  · rename_i h
    exact (h hroot).elim

private theorem fixtureView {B : Beacon sp.n} {P : Envelope sp.n} {l : Lock}
    (hB : B.slot = 1) (hP : P.Binds B id) :
    let A := fixture B P l
    A.headView (leaf B) 2 ⊤ = votes (vote B 2 .full) ∧
    A.headView (leaf B) 3 ⊤ = votes (vote B 3 .empty) := by
  classical
  have hf := fixtureResolves (l := l) hB hP 2 (by decide) .full
  have he := fixtureResolves (l := l) hB hP 3 (by decide) .empty
  have ht (t : Time) : ETime.of t < ⊤ := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top t)
  simp [State.headView, Pool.read, fixture, votes, vote, ht] at hf he ⊢
  simp [hf,he]

private theorem fixtureExpiryView {B : Beacon sp.n} {P : Envelope sp.n} {l : Lock}
    (hB : B.slot = 1) (hP : P.Binds B id) :
    let A := fixture B P l [(vote B 4 .empty,68)]
    A.headView (leaf B) 4 ⊤ = votes (vote B 4 .empty) := by
  classical
  have he : (fixture B P l [(vote B 4 .empty,68)]).headStamp (leaf B) (vote B 4 .empty) < ⊤ :=
    fixtureResolves (l := l) hB hP 4 (by decide) .empty
  have ht (t : Time) : ETime.of t < ⊤ := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top t)
  simp [State.headView, Pool.read, fixture, votes, vote, ht] at he ⊢
  simp [he]

private theorem oldViews {A : State sp.n} {Φ : Frame sp.n} {t : Time} {s : Nat}
    (hs : sp.slot t = s) (hn : s ≠ 0) : AC.views sp A Φ t true = A.headView Φ (s-1) ⊤ := by
  simp [AC.views, hs, hn]

private theorem tipOfHead {A : State sp.n} {B : Beacon sp.n} {t : Time} {st : Status}
    (hh : AC.outputHead sp A (leaf B) t = ⟨B.root,st⟩) (hn : st ≠ .pending)
    (hr : A.latestConfirmed = ⟨B.root,.full⟩) :
    AC.refinedTip sp A (leaf B) t = ⟨B.root, if st = .full then .full else .pending⟩ := by
  classical
  let g : Node := ⟨B.root,.pending⟩
  let f : Node := ⟨B.root,.full⟩
  let p := fun x => Extends (leaf B) g x ∧ Extends (leaf B) x f ∧
    Extends (leaf B) x ⟨B.root,st⟩
  change (Confirmation.deepest (leaf B) (fun x => Extends (leaf B) g x ∧
    Extends (leaf B) x A.latestConfirmed ∧ Extends (leaf B) x (AC.outputHead sp A (leaf B) t))).getD g = _
  rw [hh,hr]
  change (Confirmation.deepest (leaf B) p).getD g = _
  have hb : B ∈ (leaf B).tree := rfl
  have hs (v : Status) (hv : v ≠ .pending) : Extends (leaf B) g ⟨B.root,v⟩ :=
    .single ⟨B,hb,rfl,Or.inl ⟨rfl,rfl,hv⟩⟩
  have hp (x) (hx : p x) : ∃ C ∈ (leaf B).tree, C.root = x.root :=
    root_of_extends ⟨B,hb,rfl⟩ hx.1
  have hf : Extends (leaf B) g f := hs .full (by decide)
  by_cases hst : st = .full
  · subst st
    rw [Confirmation.deepest_eq_of_top (Set.finite_singleton B) (leafInj B)
      (p := p) ⟨hf,.refl,.refl⟩ (fun _ hx => hx.2.1) hp]
    rfl
  · have hbelow (x : Node) (hx : p x) : Extends (leaf B) x g := by
      obtain ⟨C,hC,hCr⟩ := hp x hx
      have hB : C = B := hC
      have he : x = ⟨B.root,x.status⟩ := by cases x; simp_all
      by_cases h : x.status = .pending
      · rw [he,h]
      · have h1 := leafFromStatus B x.status h (he ▸ hx.2.1)
        have h2 := leafFromStatus B x.status h (he ▸ hx.2.2)
        exact (hst (congrArg Node.status (h2.trans h1.symm))).elim
    rw [Confirmation.deepest_eq_of_top (Set.finite_singleton B) (leafInj B)
      (p := p) ⟨.refl,hf,hs st hn⟩ hbelow hp]
    simp [hst,g]

private theorem splitAt {A : State sp.n} {B : Beacon sp.n} {t : Time} {a : HeadVote sp.n} {st : Status}
    (ha : AC.anchor sp A (leaf B) t = ⟨B.root,.pending⟩) (hs : B.slot + 1 < sp.slot t)
    (hv : (if sp.ts (sp.slot t) + 2*sp.Δ ≤ t then A.headView (leaf B) (sp.slot t) ⊤
      else AC.views sp A (leaf B) t true) = votes a) (hn : st ≠ .pending)
    (ht : a.target = ⟨B.root,st⟩) (hr : ReadyPayload B A.holds A.sampled id) :
    AC.outputHead sp A (leaf B) t = ⟨B.root,st⟩ := by
  rw [outputLeaf A B t .pending ha, hv]
  simp only [↓reduceIte]
  exact congrArg (Node.mk B.root) (singletonSplit A B _ hs st hn ht hr _ _).2.2.2

private def ep : EpbsParams where
  k := 2
  two_le_k := by decide
  fgSlots := 2
  two_le_fgSlots := by decide
  timeout := 0
  genesisRoot := 0
  headSeats := 1
  headSeats_pos := by decide
  ptcSeats := 1
  ptcSeats_pos := by decide
private def pub : Model.Public := ⟨1,4,by decide,4,by decide⟩
private def params : ACParams := clock ep pub (by decide)
private def key : Fin params.n := ⟨0,params.toParams.hn⟩
private def block : Beacon params.n := ⟨1,some 0,1,key,0,[],⟨none,⟨1,key,7,0⟩,⟨∅,∅⟩,[]⟩⟩
private def envelope : Envelope params.n := ⟨key,1,1,7⟩

theorem full_tree_viability_does_not_imply_frozen :
    let Φ := leaf block
    let A : State params.n := {fixture block envelope ⟨⟨1,.pending⟩,1,true,3⟩ with blocks := [(block,28)]}
    block ∈ Φ.viableTree Φ.tree ∧ block ∉ Φ.viableTree (FrozenTree params A Φ 2) := by
  dsimp only
  refine full_not_frozen_without_witness ⟨rfl,.refl,block,rfl,rfl,.refl⟩ ?_
  intro W hW _ h
  have he : W = block := hW
  subst W
  rcases h.2 with he | ⟨C,hC,hslot,_⟩
  · classical
    have hf : freeze params 2 = 28 := by decide
    rw [hf] at he
    simp [State.targetStamp,State.stamp] at he
  · have he : C = block := hC
    subst C
    exact (by decide : block.slot ≠ 2) hslot

theorem fresh_cut_rejects_sample_at_28 :
    let A : State params.n := {fixture block envelope ⟨⟨1,.pending⟩,1,true,3⟩ with
      envelopes := [(envelope,27)], observations := [(payloadId block,28)]}
    freeze params 2 = 28 ∧ ¬ AC.freshFullReady params A (leaf block) 2 ⟨1,.full⟩ := by
  dsimp only
  refine ⟨by decide, fresh_cut_rejects_late_sample (B := block) rfl ?_ ?_⟩
  · rintro ⟨C,⟨hC,hslot,_⟩,_⟩
    have he : C = block := hC
    subst C
    exact (by decide : block.slot ≠ 2) hslot
  · intro o ho _
    have he : o = (payloadId block, (28 : Time)) := List.mem_singleton.mp ho
    subst o
    decide

theorem stored_clock_cutoff :
    let l : Lock := ⟨⟨block.root,.pending⟩,1,true,3⟩
    let A := fixture block envelope l
    let Φ := leaf block
    AC.live params A Φ 55 = [l] ∧ AC.live params A Φ 56 = [l] ∧
    AC.anchor params A Φ 55 = ⟨block.root,.pending⟩ ∧ AC.anchor params A Φ 56 = ⟨block.root,.pending⟩ ∧
    AC.outputHead params A Φ 55 = ⟨block.root,.full⟩ ∧ AC.outputHead params A Φ 56 = ⟨block.root,.empty⟩ ∧
    AC.refinedTip params A Φ 55 = ⟨block.root,.full⟩ ∧
    AC.refinedTip params A Φ 56 = ⟨block.root,.pending⟩ := by
  dsimp only
  let l : Lock := ⟨⟨block.root,.pending⟩,1,true,3⟩
  let A := fixture block envelope l
  have h55 : params.slot 55 = 3 := by decide
  have h56 : params.slot 56 = 3 := by decide
  have hp : envelope.Binds block id := ⟨rfl,rfl,rfl,rfl⟩
  have hr := fixtureReady block envelope l hp
  have h := fixtureView (l := l) (B := block) rfl hp
  have hL55 := leafLiveBefore A block 55 l .pending rfl rfl (by rw [h55]) (by simp)
  have hL56 := leafLiveBefore A block 56 l .pending rfl rfl (by rw [h56]) (by simp)
  have ha55 := anchorLeafLive A block 55 l hL55 rfl
  have ha56 := anchorLeafLive A block 56 l hL56 rfl
  have ht55 : ¬ params.ts (params.slot 55) + 2*params.Δ ≤ 55 := by rw [h55]; decide
  have ht56 : params.ts (params.slot 56) + 2*params.Δ ≤ 56 := by rw [h56]; decide
  have ho55 := splitAt ha55 (by rw [h55]; decide) (by rw [ite_eq_right ht55, oldViews h55 (by decide)]; exact h.1)
    (st := .full) (by decide) rfl hr
  have ho56 := splitAt ha56 (by rw [h56]; decide) (by rw [ite_eq_left ht56, h56]; exact h.2)
    (st := .empty) (by decide) rfl hr
  exact ⟨hL55,hL56,ha55,ha56,ho55,ho56,tipOfHead ho55 (by decide) rfl,tipOfHead ho56 (by decide) rfl⟩

theorem stored_clock_expiry :
    let l : Lock := ⟨⟨block.root,.full⟩,2,true,4⟩
    let A := fixture block envelope l [(vote block 4 .empty,68)]
    let Φ := leaf block
    AC.live params A Φ 79 = [l] ∧ AC.live params A Φ 80 = [] ∧
    AC.anchor params A Φ 79 = ⟨block.root,.full⟩ ∧ AC.anchor params A Φ 80 = ⟨block.root,.pending⟩ ∧
    AC.outputHead params A Φ 79 = ⟨block.root,.full⟩ ∧ AC.outputHead params A Φ 80 = ⟨block.root,.empty⟩ ∧
    AC.refinedTip params A Φ 79 = ⟨block.root,.full⟩ ∧
    AC.refinedTip params A Φ 80 = ⟨block.root,.pending⟩ := by
  dsimp only
  let l : Lock := ⟨⟨block.root,.full⟩,2,true,4⟩
  let A := fixture block envelope l [(vote block 4 .empty,68)]
  have h79 : params.slot 79 = 4 := by decide
  have h80 : params.slot 80 = 5 := by decide
  have hp : envelope.Binds block id := ⟨rfl,rfl,rfl,rfl⟩
  have hr := fixtureReady block envelope l hp [(vote block 4 .empty,68)]
  have h := fixtureExpiryView (l := l) (B := block) rfl hp
  have hL79 := leafLiveBefore A block 79 l .full rfl rfl (by rw [h79]) (fun _ => hr)
  obtain ⟨hL80,ha80⟩ := leafAnchorExpired A block 80 l rfl (by rw [h80]; decide)
  have ha79 := anchorLeafLive A block 79 l hL79 rfl
  have ht80 : ¬ params.ts (params.slot 80) + 2*params.Δ ≤ 80 := by rw [h80]; decide
  have ho79 : AC.outputHead params A (leaf block) 79 = ⟨block.root,.full⟩ := by
    rw [outputLeaf A block 79 .full ha79]; rfl
  have ho80 := splitAt ha80 (by rw [h80]; decide) (by rw [ite_eq_right ht80, oldViews h80 (by decide)]; exact h)
    (st := .empty) (by decide) rfl hr
  exact ⟨hL79,hL80,ha79,ha80,ho79,ho80,tipOfHead ho79 (by decide) rfl,tipOfHead ho80 (by decide) rfl⟩

end Read

section Adv2

variable {sp : ACParams}

private theorem resolves' {B : Beacon sp.n} {P : Envelope sp.n} {l : Lock}
    (extra : List (HeadVote sp.n × Time)) (st3 : Status)
    (hB : B.slot = 1) (hP : P.Binds B id) (s : Nat) (hs : 1 < s) (st : Status) :
    (fixture B P l extra st3).headStamp (leaf B) (vote B s st) < ⊤ := by
  classical
  have hroot : ∃ C ∈ (leaf B).tree, C.root = (vote B s st).target.root ∧ C.slot ≤ s ∧
      (C.slot = s → (vote B s st).target.status = .pending) :=
    ⟨B,rfl,rfl, hB ▸ hs.le, fun h => ((hB ▸ hs.ne) h).elim⟩
  have ht (t : Time) : ETime.of t < ⊤ := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top t)
  unfold State.headStamp
  split
  · by_cases hf : st = .full <;> simp [State.targetStamp, fixture, vote, State.stamp, hP, hf, ht]
  · rename_i h
    exact (h hroot).elim

private theorem viewFull3 {B : Beacon sp.n} {P : Envelope sp.n} {l : Lock}
    (hB : B.slot = 1) (hP : P.Binds B id) :
    (fixture B P l [] .full).headView (leaf B) 3 ⊤ = votes (vote B 3 .full) := by
  classical
  have hf := resolves' (l := l) [] .full hB hP 3 (by decide) .full
  have ht (t : Time) : ETime.of t < ⊤ := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top t)
  simp [State.headView, Pool.read, fixture, votes, vote, ht] at hf ⊢
  simp [hf]

private theorem viewFull4 {B : Beacon sp.n} {P : Envelope sp.n} {l : Lock}
    (hB : B.slot = 1) (hP : P.Binds B id) :
    (fixture B P l [(vote B 4 .full,68)]).headView (leaf B) 4 ⊤ = votes (vote B 4 .full) := by
  classical
  have hf := resolves' (l := l) [(vote B 4 .full,68)] .empty hB hP 4 (by decide) .full
  have ht (t : Time) : ETime.of t < ⊤ := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top t)
  simp [State.headView, Pool.read, fixture, votes, vote, ht] at hf ⊢
  simp [hf]

/-- **Control for `stored_clock_cutoff`.** Same state and clock 56; the slot-3 seat's vote extends
the FULL record. The head and the confirmed tip stay FULL. -/
theorem honest_current_keeps_full :
    let l : Lock := ⟨⟨block.root,.pending⟩,1,true,3⟩
    let A := fixture block envelope l [] .full
    AC.outputHead params A (leaf block) 56 = ⟨block.root,.full⟩ ∧
    AC.refinedTip params A (leaf block) 56 = ⟨block.root,.full⟩ := by
  dsimp only
  let l : Lock := ⟨⟨block.root,.pending⟩,1,true,3⟩
  let A := fixture block envelope l [] .full
  have h56 : params.slot 56 = 3 := by decide
  have hp : envelope.Binds block id := ⟨rfl,rfl,rfl,rfl⟩
  have hr : ReadyPayload block A.holds A.sampled id :=
    ⟨envelope,⟨17,by simp [A, fixture]⟩,hp,⟨18,by simp [A, fixture]⟩⟩
  have hL56 := leafLiveBefore A block 56 l .pending rfl rfl (by rw [h56]) (by simp)
  have ha56 := anchorLeafLive A block 56 l hL56 rfl
  have ht56 : params.ts (params.slot 56) + 2*params.Δ ≤ 56 := by rw [h56]; decide
  have ho56 := splitAt ha56 (by rw [h56]; decide)
    (by rw [ite_eq_left ht56, h56]; exact viewFull3 rfl hp) (st := .full) (by decide) rfl hr
  exact ⟨ho56, tipOfHead ho56 (by decide) rfl⟩

/-- **Control for `stored_clock_expiry`.** Same state and clock 80 after the FULL lock expires;
the slot-4 vote extends the FULL record. The head and the tip stay FULL. -/
theorem honest_late_keeps_full :
    let l : Lock := ⟨⟨block.root,.full⟩,2,true,4⟩
    let A := fixture block envelope l [(vote block 4 .full,68)]
    AC.anchor params A (leaf block) 80 = ⟨block.root,.pending⟩ ∧
    AC.outputHead params A (leaf block) 80 = ⟨block.root,.full⟩ ∧
    AC.refinedTip params A (leaf block) 80 = ⟨block.root,.full⟩ := by
  dsimp only
  let l : Lock := ⟨⟨block.root,.full⟩,2,true,4⟩
  let A := fixture block envelope l [(vote block 4 .full,68)]
  have h80 : params.slot 80 = 5 := by decide
  have hp : envelope.Binds block id := ⟨rfl,rfl,rfl,rfl⟩
  have hr : ReadyPayload block A.holds A.sampled id :=
    ⟨envelope,⟨17,by simp [A, fixture]⟩,hp,⟨18,by simp [A, fixture]⟩⟩
  obtain ⟨-,ha80⟩ := leafAnchorExpired A block 80 l rfl (by rw [h80]; decide)
  have ht80 : ¬ params.ts (params.slot 80) + 2*params.Δ ≤ 80 := by rw [h80]; decide
  have ho80 := splitAt ha80 (by rw [h80]; decide)
    (by rw [ite_eq_right ht80, oldViews h80 (by decide)]; exact viewFull4 rfl hp)
    (st := .full) (by decide) rfl hr
  exact ⟨ha80, ho80, tipOfHead ho80 (by decide) rfl⟩

/-- A held vote whose target root is not in the reader's frame has stamp `⊤`: it is a
participant of the head view but never support. -/
theorem headStamp_top_of_absent {n : Nat} (A : State n) (Φ : Frame n) (v : HeadVote n)
    (h : ∀ C ∈ Φ.tree, C.root ≠ v.target.root) : A.headStamp Φ v = ⊤ := by
  unfold State.headStamp
  rw [if_neg]
  rintro ⟨C, hC, hr, -⟩
  exact h C hC hr

/-- **The residual mechanism.** At an older split of a beacon whose parent is a viable head,
a view whose only vote is held but unresolved (no support) returns EMPTY when EMPTY is viable,
even with no faulty vote: FULL is not eligible without a strict support majority. -/
theorem unresolved_vote_drops {n : Nat} (Φ : Frame n) (B : Beacon n) (v : HeadVote n)
    (viable : Node → Prop) (hpar : ForkChoice.parentViable Φ B) (hE : viable ⟨B.root,.empty⟩) :
    ForkChoice.olderStatus Φ ⟨{v}, ∅⟩ B viable = .empty := by
  classical
  unfold ForkChoice.olderStatus
  have h0 (p : Node → Prop) : (⟨{v}, ∅⟩ : Declaration n Node).score p true = 0 := by
    simp [Declaration.score, Declaration.participants, Finset.filter_singleton]
  simp only [h0]
  rw [if_neg, if_pos hE]
  rintro ⟨⟨-, h | h⟩, -⟩
  · exact h hpar
  · omega

end Adv2

end Consensus.EpbsGoldilocks.Scratch
