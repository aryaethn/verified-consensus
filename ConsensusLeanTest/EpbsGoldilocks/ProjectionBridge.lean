module
public import ConsensusLeanTest.EpbsGoldilocks.Projection

@[expose] public section

/-! # Raw projection boundary for an all-self-built FULL frame

* `older_full_walk_diverges`: an older PENDING ballot supports a beacon but not its FULL edge.
* `late_full_regular_diverges`: a late envelope excludes an otherwise early FULL ballot.
* `carried_pending_walk_diverges`: a stock current-slot descent can lack older FULL support.

The comparison scope is `StatusVotes`, `FullVotesHeld`, `NextSlotFullMajority` and
`FullDescentSupported`. The regressions check raw inputs, not honest-run reachability.
`HeadWalkBridge` states the open positive walk comparison. No raw bridge for `deepest`,
`getConfirmation` or `optimisticSelect` is proved here; the prepared comparisons still stand. -/

namespace Consensus.EpbsGoldilocks.Test

open Goldilocks (Block FrameOK ParentIn)
open Goldilocks.AC (ACParams ACState ETime)

/-- Vote targets are in the frame and are PENDING at origin, FULL when strictly older. -/
def StatusVotes {n : Nat} (Φ : Frame n) (votes : Set (HeadVote n)) : Prop :=
  ∀ v ∈ votes, ∃ B ∈ Φ.tree, B.root = v.target.root ∧
    B.slot ≤ v.slot ∧ v.target.status = (if B.slot = v.slot then .pending else .full)

/-- At the receiving node, a FULL vote's target already has a binding envelope and a
matching sample by the time the vote is received. This is stronger than sender readiness. -/
def FullVotesHeld {n : Nat} (Φ : Frame n) (A : State n) : Prop :=
  ∀ v t, (v, t) ∈ A.heads → v.target.status = .full →
    ∃ B ∈ Φ.tree, B.root = v.target.root ∧
      ReadyPayload B (fun P => ∃ u ≤ t, (P, u) ∈ A.envelopes)
        (fun P => ∃ u ≤ t, (⟨P.slot, P.root, P.payload⟩, u) ∈ A.observations) id

/-- When a next-slot FULL split could precede in-domain beacon descent, it has a strict
PTC YES majority. Older splits do not read this certificate. -/
def NextSlotFullMajority {n : Nat} (Φ : Frame n) (slot : Nat) (ptc : Beacon n → PtcCount n)
    (domain : Node → Prop) : Prop :=
  ∀ B ∈ Φ.tree, slot = B.slot + 1 →
    (∃ C ∈ Φ.tree, ChildBinds B C .full ∧ domain ⟨C.root, .pending⟩) →
    directMajority B (ptc B)

/-- At an older beacon that the stock walk descends from through a FULL-binding child,
the FULL edge must have a strict HEAD majority unless EMPTY is outside the walk domain.
`carried_pending_walk_diverges` shows why a current-slot child's stock eligibility
does not itself give this support. -/
def FullDescentSupported {n : Nat} (Φ : Frame n) (slot : Nat) (V : Declaration n Node)
    (D : Node → Prop) (fullDescentParents : Set (Beacon n)) : Prop :=
  ∀ B ∈ fullDescentParents, B.slot + 2 ≤ slot →
    ¬ D ⟨B.root,.empty⟩ ∨
      V.participants.card < 2 * V.score (Extends Φ ⟨B.root, .full⟩) true

open Goldilocks.AC in
/-- Open comparison at matching anchors. The stock frame and view erase payload status;
`S` supplies a common beacon domain containing the starting beacon. The walk reads a
single batch backed by the local HEAD pool; the stock view is projected, not reconstructed
from stock receipts. A proof still needs to transport held and resolved scores through
erasure and show that the FULL split preserves each stock child step. -/
def HeadWalkBridge : Prop :=
  ∀ (sp : ACParams) (Φ : Frame sp.n) (A : State sp.n) (stock : ACState sp.n)
    (t : Time) (batch : Nat) (V : Declaration sp.n Node) (ptc : Beacon sp.n → PtcCount sp.n)
    (S : Set (Beacon sp.n)) (B : Beacon sp.n) (initial : Status),
  let project : Beacon sp.n → Blk sp.n Unit := fun C =>
    ⟨C.root, C.parent, C.slot, C.proposer, C.input, (), ([], [])⟩
  let Ψ : Frm sp.n Unit := ⟨project '' Φ.tree, project Φ.F, project '' Φ.viableHeads⟩
  let T := project '' (Φ.viableTree S)
  let erase : HeadVote sp.n → Vote sp.n := fun v => ⟨v.signer, v.slot, v.target.root⟩
  let W : View sp.n := ⟨erase '' ↑V.held, erase '' ↑V.support⟩
  let D := AC.domain sp A Φ S
  let slot := sp.slot t
  let step := fun k =>
    ghost sp T (headScore sp Ψ W batch) (headEligible sp Ψ t W batch) k (project B)
  let fullDescentParents := {C ∈ Φ.tree | ∃ k < Φ.tree.ncard, project C = step k ∧
    ∃ E ∈ Φ.tree, project E = step (k + 1) ∧ ChildBinds C E .full}
  FrameOK Φ → S ⊆ Φ.tree → (∀ C ∈ Φ.tree, C.slot ≤ slot) → B ∈ Φ.viableTree S →
  initial ≠ .empty → project B = getAnchor sp stock Ψ t →
  (∀ C ∈ Φ.tree, C.acPayload.bid.builder = C.proposer ∧ ReadyPayload C A.holds A.sampled id) →
  (∀ C E, ParentIn Φ.tree C E → ChildBinds C E .full) →
  V.support ⊆ V.held →
  (∀ v ∈ V.held, v.slot = batch ∧ ∃ u, (v, u) ∈ A.heads) →
  StatusVotes Φ (↑V.held : Set (HeadVote sp.n)) → FullVotesHeld Φ A →
  NextSlotFullMajority Φ slot ptc D → FullDescentSupported Φ slot V D fullDescentParents →
  (headWalk Φ ⟨B.root, initial⟩ slot V ptc V D A.holds id Φ.tree.ncard B initial).root =
    (getHead sp stock Ψ t T W batch).root

private abbrev params : ACParams where
  toParams := ⟨1, by decide, 1, by decide, fun s => 4 * (s : Int), rfl,
    fun _ _ h => Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr h) (by decide),
    fun _ => one_dvd _, 0, 6⟩
  slotTime_eq _ := rfl
  k := 2
  two_le_k := le_rfl
  c := 2
  two_le_c := le_rfl

private abbrev p := beacon 1 0 0 0 0 10
private abbrev b := beacon 1 1 1 0 0 11 (some 0) (some 10)
private abbrev c := beacon 1 2 3 0 0 12 (some 1) (some 11)

private def frame : Frame 1 := ⟨{p, b, c}, p, {p, b, c}⟩

private theorem mem_frame {B : Beacon 1} : B ∈ frame.tree ↔ B = p ∨ B = b ∨ B = c := by
  simp [frame]

private theorem frame_ok : FrameOK frame where
  finite := by simp [frame]
  coherent := ⟨by
    intro B hB C hC h
    rcases mem_frame.mp hB with rfl | rfl | rfl <;>
      rcases mem_frame.mp hC with rfl | rfl | rfl <;> first | rfl | contradiction,
    by
      intro B hB C hC h
      rcases mem_frame.mp hB with rfl | rfl | rfl <;>
        rcases mem_frame.mp hC with rfl | rfl | rfl <;> first | decide | contradiction⟩
  rooted := by
    refine ⟨mem_frame.mpr (.inl rfl), fun C hC => ?_⟩
    have pb : ParentIn frame.tree p b := ⟨by simp [frame], by simp [frame], rfl⟩
    have bc : ParentIn frame.tree b c := ⟨by simp [frame], by simp [frame], rfl⟩
    rcases mem_frame.mp hC with rfl | rfl | rfl
    · exact .refl
    · exact .single pb
    · exact (Relation.ReflTransGen.single pb).tail bc
  viableHeads_subset := fun _ h => h

private def vote : HeadVote 1 := ⟨0, 2, ⟨1, .pending⟩⟩

private def state : State 1 where
  latestConfirmed := ⟨0, .pending⟩
  proposerKey := 0
  heads := [(vote, 8)]
  blocks := [(p, 0), (b, 4), (c, 12)]
  envelopes := [(⟨0, 0, 0, 10⟩, 0), (⟨0, 1, 1, 11⟩, 4), (⟨0, 3, 2, 12⟩, 12)]
  observations := [(⟨0, 0, 10⟩, 0), (⟨1, 1, 11⟩, 4), (⟨3, 2, 12⟩, 12)]

private theorem ready {B : Beacon 1} (hB : B ∈ frame.tree) :
    ReadyPayload B state.holds state.sampled id := by
  rcases mem_frame.mp hB with rfl | rfl | rfl
  · exact ⟨⟨0,0,0,10⟩, ⟨0, by simp [state]⟩, ⟨rfl,rfl,rfl,rfl⟩, ⟨0, by simp [state]⟩⟩
  · exact ⟨⟨0,1,1,11⟩, ⟨4, by simp [state]⟩, ⟨rfl,rfl,rfl,rfl⟩, ⟨4, by simp [state]⟩⟩
  · exact ⟨⟨0,3,2,12⟩, ⟨12, by simp [state]⟩, ⟨rfl,rfl,rfl,rfl⟩, ⟨12, by simp [state]⟩⟩

private abbrev domain := AC.domain params state frame frame.tree

private theorem in_domain {B : Beacon 1} (hB : B ∈ frame.tree) (s : Status) :
    domain ⟨B.root, s⟩ :=
  ⟨B, ⟨hB, frame_ok.rooted.2 B hB, B, hB, hB, .refl⟩, rfl,
    .inr ⟨fun _ => ready hB, .inl hB⟩⟩

private noncomputable abbrev view := state.headView frame 2 ⊤

private theorem view_eq : view = ⟨{vote}, {vote}⟩ := by
  have valid : ∃ B ∈ frame.tree, B.root = vote.target.root ∧ B.slot ≤ vote.slot ∧
      (B.slot = vote.slot → vote.target.status = .pending) :=
    ⟨b, by simp [frame], rfl, by decide, fun _ => rfl⟩
  have hr : state.headStamp frame vote < ⊤ := by
    rw [State.headStamp, ite_eq_left valid]
    have hn : ETime.of 4 < (⊤ : ETime) := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 4)
    simpa [State.targetStamp, State.stamp, state, vote, beacon] using hn
  have hv : vote.slot = 2 ∧ ETime.of 8 < ⊤ :=
    ⟨rfl, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 8)⟩
  have hheld : view.held = {vote} := by
    change (([(vote, 8)].filter (fun x => decide (x.1.slot = 2 ∧ ETime.of x.2 < ⊤))).map
      Prod.fst).toFinset = {vote}
    simp [hv]
  have hsupport : view.support = {vote} := by
    change view.held.filter _ = _
    simp [hheld, hr]
  exact Declaration.mk.injEq .. |>.mpr ⟨hheld, hsupport⟩

private theorem full_binds {B C : Beacon 1} (h : ParentIn frame.tree B C) :
    ChildBinds B C .full := by
  rcases h with ⟨hB, hC, h⟩
  rcases mem_frame.mp hB with rfl | rfl | rfl <;>
    rcases mem_frame.mp hC with rfl | rfl | rfl <;>
      first | exact ⟨rfl, by decide, rfl⟩ | contradiction

private theorem no_empty_child {B C : Beacon 1} (hB : B ∈ frame.tree) (hC : C ∈ frame.tree) :
    ¬ ChildBinds B C .empty := by
  intro h
  have hf := (full_binds ⟨hB, hC, h.1⟩).2.2
  rw [show C.acPayload.parentPayload = none from h.2.2] at hf
  contradiction

private theorem slot_le_of_anc {B C : Beacon 1} (h : frame.Anc B C) : B.slot ≤ C.slot := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (frame_ok.coherent.2 _ h.1 _ h.2.1 h.2.2).le

private theorem not_full_b : ¬ Extends frame ⟨b.root, .full⟩ vote.target := by
  intro h
  rcases h.cases_head with he | ⟨_, ⟨B, hB, hr, he⟩, tail⟩
  · contradiction
  · have hb : b ∈ frame.tree := by simp [frame]
    obtain rfl := frame_ok.coherent.1 hB hb hr
    rcases he with ⟨hn, _⟩ | ⟨_, C, hC, ht, hc⟩
    · contradiction
    · have hanc := ancestor_of_refined_path frame frame_ok.coherent.1 tail hC hb ht rfl
      exact (not_lt_of_ge (slot_le_of_anc hanc)) hc.2.1

private theorem participants_view : view.participants.card = 1 := by
  rw [view_eq]
  simp [Declaration.participants]

open Classical in
private theorem score_view (x : Node) :
    view.score (Extends frame x) true = if Extends frame x vote.target then 1 else 0 := by
  classical
  rw [view_eq]
  simp only [Declaration.participants, Declaration.score, Finset.image_singleton,
    Finset.filter_singleton, ↓reduceIte, Finset.card_singleton, Nat.lt_irrefl, Finset.mem_singleton,
    exists_eq_left, true_and]
  split <;> simp

private theorem older_b_empty : ForkChoice.olderStatus frame view b domain = .empty := by
  have hp : ForkChoice.parentViable frame b := ⟨p, by simp [frame], rfl⟩
  have hb : b ∈ frame.tree := by simp [frame]
  simp [ForkChoice.olderStatus, hp, in_domain hb, participants_view, score_view, not_full_b]

private theorem frame_card : frame.tree.ncard = 3 := by
  have h : p ∉ ({b, c} : Set (Beacon 1)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;> have he := congrArg Block.root h <;> contradiction
  rw [show frame.tree = {p, b, c} from rfl, Set.ncard_insert_of_notMem h,
    Set.ncard_insert_of_notMem (show b ∉ ({c} : Set (Beacon 1)) by
      intro h; have he := congrArg Block.root (Set.mem_singleton_iff.mp h); contradiction)]
  simp

private theorem epbs_walk :
    headWalk frame ⟨0, .pending⟩ 3 view emptyCount view domain state.holds id
      frame.tree.ncard p .pending = ⟨1, .empty⟩ := by
  classical
  have hp : p ∈ frame.tree := by simp [frame]
  have hb : b ∈ frame.tree := by simp [frame]
  have hno : ¬ ForkChoice.parentViable frame p := by simp [ForkChoice.parentViable, beacon]
  have pp : Extends frame ⟨p.root, .full⟩ vote.target :=
    .single ⟨p, hp, rfl, .inr ⟨rfl, b, hb, rfl, rfl, by decide, rfl⟩⟩
  have pe : ¬ Extends frame ⟨p.root, .empty⟩ vote.target := by
    intro h
    rcases h.cases_head with he | ⟨_, ⟨B, hB, hr, he⟩, _⟩
    · contradiction
    · obtain rfl := frame_ok.coherent.1 hB hp hr
      rcases he with ⟨hn, _⟩ | ⟨_, C, hC, _, hc⟩
      · contradiction
      · exact no_empty_child hp hC hc
  have splitP : chooseStatus frame ⟨0, .pending⟩ 3 p view (emptyCount p) domain
      state.holds id view = .full := by
    rw [chooseStatus_of_two_le (by decide)]
    simp [ForkChoice.olderStatus, hno, in_domain hp, score_view, pp, pe]
  have splitB : chooseStatus frame ⟨0, .pending⟩ 3 b view (emptyCount b) domain
      state.holds id view = .empty :=
    (chooseStatus_of_two_le (by decide)).trans older_b_empty
  have only {C : Beacon 1} (hC : Child frame 3 view domain p .full C) : C = b := by
    have h := hC.2.2.1.1
    rcases mem_frame.mp hC.1 with rfl | rfl | rfl
    · contradiction
    · rfl
    · contradiction
  have eligible : Child frame 3 view domain p .full b :=
    ⟨hb, in_domain hb _, ⟨rfl, by decide, rfl⟩, .inr (.inr (by
      have h : Extends frame ⟨b.root, .pending⟩ vote.target := .refl
      rw [participants_view, score_view, ite_eq_left h]
      decide))⟩
  rw [frame_card, headWalk]
  simp only [↓reduceIte, splitP]
  split
  · rename_i h
    have he := only h.choose_spec.1
    rw [he, headWalk]
    simp only [↓reduceIte, splitB]
    split
    · rename_i he
      exact (no_empty_child hb he.choose_spec.1.1 he.choose_spec.1.2.2.1).elim
    · rfl
  · rename_i h
    exact (h ⟨b, eligible, fun C hC => by rw [only hC]; exact .inr ⟨rfl, le_rfl⟩⟩).elim

private def stockBlock (B : Beacon 1) : Goldilocks.AC.Blk 1 Unit :=
  ⟨B.root, B.parent, B.slot, B.proposer, B.input, (), ([], [])⟩

private def stockFrame : Goldilocks.AC.Frm 1 Unit :=
  ⟨stockBlock '' frame.tree, stockBlock p, stockBlock '' frame.viableHeads⟩

private def stockState : ACState 1 :=
  { (ACState.initial 0 : ACState 1) with
    entries := fun s => (state.heads.filter fun e => e.1.slot = s).map
      fun (v, t) => (⟨v.signer, v.slot, v.target.root⟩, t)
    blockStamp := fun r => if r = 0 then ETime.of 0 else if r = 1 then ETime.of 4
      else if r = 2 then ETime.of 12 else ⊤ }

private theorem stock_mem {B : Goldilocks.AC.Blk 1 Unit} :
    B ∈ stockFrame.tree ↔ B = stockBlock p ∨ B = stockBlock b ∨ B = stockBlock c := by
  simp [stockFrame, frame]

private theorem stock_viable (B : Goldilocks.AC.Blk 1 Unit) :
    B ∈ stockFrame.viableTree stockFrame.tree ↔ B ∈ stockFrame.tree := by
  refine ⟨fun h => h.1, fun h => ?_⟩
  have pb : ParentIn stockFrame.tree (stockBlock p) (stockBlock b) :=
    ⟨stock_mem.mpr (.inl rfl), stock_mem.mpr (.inr (.inl rfl)), rfl⟩
  have bc : ParentIn stockFrame.tree (stockBlock b) (stockBlock c) :=
    ⟨pb.2.1, stock_mem.mpr (.inr (.inr rfl)), rfl⟩
  refine ⟨h, ?_, B, h, h, .refl⟩
  rcases stock_mem.mp h with rfl | rfl | rfl
  · exact .refl
  · exact .single pb
  · exact (Relation.ReflTransGen.single pb).tail bc

private theorem stock_frame_ok : FrameOK stockFrame := by
  refine ⟨frame_ok.finite.image _, ⟨?_, ?_⟩,
    ⟨stock_mem.mpr (.inl rfl), fun D hD => ((stock_viable D).mpr hD).2.1⟩, fun _ h => h⟩
  · intro B hB D hD h
    rcases stock_mem.mp hB with rfl | rfl | rfl <;>
      rcases stock_mem.mp hD with rfl | rfl | rfl <;> first | rfl | contradiction
  · intro B hB D hD h
    rcases stock_mem.mp hB with rfl | rfl | rfl <;>
      rcases stock_mem.mp hD with rfl | rfl | rfl <;> first | decide | contradiction

private theorem stockLookup : Goldilocks.AC.lookup stockFrame 1 = some (stockBlock b) := by
  have h : Goldilocks.AC.InTree stockFrame 1 := ⟨stockBlock b, stock_mem.mpr (.inr (.inl rfl)), rfl⟩
  rw [Goldilocks.AC.lookup, dite_eq_left h]
  congr 1
  have hr := h.choose_spec.2
  rcases stock_mem.mp h.choose_spec.1 with hP | hB | hC
  · rw [hP] at hr; contradiction
  · exact hB
  · rw [hC] at hr; contradiction

private abbrev stockVote : Goldilocks.AC.Vote 1 := ⟨0, 2, 1⟩

private theorem stock_view : Goldilocks.AC.voteView stockState stockFrame 2 ⊤ =
    ⟨{stockVote}, {stockVote}⟩ := by
  have hs : Goldilocks.AC.resolutionTime stockState stockFrame stockVote < ⊤ := by
    rw [Goldilocks.AC.resolutionTime, stockLookup]
    have h (t : Time) : ETime.of t < ⊤ := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top t)
    change max (ETime.of 8) (ETime.of 4) < ⊤
    exact max_lt (h _) (h _)
  have ht : stockState.voteStamp stockVote < ⊤ := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 8)
  have hp : stockState.poolAt 2 = [stockVote] := by decide
  rw [Goldilocks.AC.voteView, Goldilocks.AC.voteViewList, hp]
  simp [Goldilocks.AC.View.ofLists, ht, hs]

private theorem stock_walk : (Goldilocks.AC.acHead params stockState stockFrame 12).root = 2 := by
  open Goldilocks.AC in
  have slot : params.slot 12 = 3 := by decide
  have latest : latestView params stockState stockFrame 12 = (⟨{stockVote}, {stockVote}⟩, 2) := by
    rw [latestView, slot]
    exact congrArg (·, (2 : Int)) stock_view
  have anchor : getAnchor params stockState stockFrame 12 = stockBlock p := by
    simp [getAnchor, highestLiveLock, deepest, IsDeepest, liveLockBlocks, liveLocks,
      stockState, ACState.initial, stockFrame]
  have ncard : stockFrame.tree.ncard = 3 := by
    have inj : frame.tree.InjOn stockBlock := by
      intro B hB C hC he
      have hr := congrArg (Block.root : Blk 1 Unit → Nat) he
      exact frame_ok.coherent.1 hB hC hr
    exact inj.ncard_image.trans frame_card
  let V : View 1 := ⟨{stockVote}, {stockVote}⟩
  have score : headScore params stockFrame V 2 (stockBlock b) = 1 := by
    have he : equivocators V.votes = ∅ := by
      ext i; simp [V, equivocators]
    have hb : AncR stockFrame (stockBlock b) stockVote.head :=
      ⟨_, stock_mem.mpr (.inr (.inl rfl)), rfl, .refl⟩
    have hs : supporters stockFrame V 2 (stockBlock b) = {0} := by
      ext i
      simp [V, supporters, he, hb]
    simp [headScore, he, hs]
  have bv : (stockBlock b) ∈ stockFrame.viableTree stockFrame.tree :=
    (stock_viable _).mpr (stock_mem.mpr (.inr (.inl rfl)))
  have cv : (stockBlock c) ∈ stockFrame.viableTree stockFrame.tree :=
    (stock_viable _).mpr (stock_mem.mpr (.inr (.inr rfl)))
  have eb : headEligible params stockFrame 12 V 2 (stockBlock b) := .inr (.inr (by
    have hv : voters V.votes = {0} := by ext i; simp [V, voters]
    rw [score, hv, Set.ncard_singleton]; decide))
  have ec : headEligible params stockFrame 12 V 2 (stockBlock c) := .inr (.inl slot.symm)
  have only {B D : Blk 1 Unit} (hD : D ∈ stockFrame.tree) (h : D.parent = some B.root) :
      B.root = 0 ∧ D = stockBlock b ∨ B.root = 1 ∧ D = stockBlock c := by
    rcases stock_mem.mp hD with rfl | rfl | rfl
    · contradiction
    · exact .inl ⟨(Option.some.inj h).symm, rfl⟩
    · exact .inr ⟨(Option.some.inj h).symm, rfl⟩
  have chooseChild (B D : Blk 1 Unit) (H : D ∈ stockFrame.viableTree stockFrame.tree ∧
      D.parent = some B.root ∧ headEligible params stockFrame 12 V 2 D)
      (uniq : ∀ X ∈ stockFrame.tree, X.parent = some B.root → X = D) (fuel : Nat) :
      ghost params (stockFrame.viableTree stockFrame.tree) (headScore params stockFrame V 2)
        (headEligible params stockFrame 12 V 2) (fuel + 1) B =
      ghost params (stockFrame.viableTree stockFrame.tree) (headScore params stockFrame V 2)
        (headEligible params stockFrame 12 V 2) fuel D := by
    have h : ∃ X, IsBest params (headScore params stockFrame V 2)
        {Y | Y ∈ stockFrame.viableTree stockFrame.tree ∧ Y.parent = some B.root ∧
          headEligible params stockFrame 12 V 2 Y} X :=
      ⟨D, H, fun X hx ne => (ne (uniq _ hx.1.1 hx.2.1)).elim⟩
    rw [ghost, dite_eq_left h, uniq _ h.choose_spec.1.1.1 h.choose_spec.1.2.1]
  rw [acHead, getHead, latest, anchor, ncard]
  change (ghost params _ (headScore params stockFrame V 2) _ 3 (stockBlock p)).root = 2
  rw [chooseChild _ _ ⟨bv, rfl, eb⟩ (fun X hX h => by
        rcases only hX h with ⟨_, he⟩ | ⟨hn, _⟩
        · exact he
        · contradiction) 2,
      chooseChild _ _ ⟨cv, rfl, ec⟩ (fun X hX h => by
        rcases only hX h with ⟨hn, _⟩ | ⟨_, he⟩
        · contradiction
        · exact he) 1, ghost]
  have none : ¬ ∃ X, IsBest params (headScore params stockFrame V 2)
      {Y | Y ∈ stockFrame.viableTree stockFrame.tree ∧ Y.parent = some (stockBlock c).root ∧
        headEligible params stockFrame 12 V 2 Y} X := by
    rintro ⟨X, hX, _⟩
    rcases stock_mem.mp hX.1.1 with h | h | h <;>
      have he := hX.2.1 <;> rw [h] at he <;> contradiction
  rw [dite_eq_right none]
  rfl

/-- Kind (r): even with no locks and all payloads locally ready, a slot-2 vote on the
older beacon need not support its FULL edge. At slot 3 the ePBS walk then stops at EMPTY,
whereas the root-only stock walk takes the current-slot child binding FULL. The stock
pool is precisely the stamped HEAD pool with target statuses erased. This motivates
`StatusVotes`: this older-target vote is PENDING rather than FULL. -/
theorem older_full_walk_diverges :
    ∃ (sp : ACParams) (Φ : Frame sp.n) (A : State sp.n) (S : ACState sp.n)
      (project : Beacon sp.n → Goldilocks.AC.Blk sp.n Unit),
    let Ψ : Goldilocks.AC.Frm sp.n Unit :=
      ⟨project '' Φ.tree, project Φ.F, project '' Φ.viableHeads⟩
    let V := A.headView Φ 2 ⊤
    sp.slot 12 = 3 ∧ FrameOK Φ ∧ (∀ B, (project B).root = B.root ∧
      (project B).parent = B.parent ∧ (project B).slot = B.slot) ∧
    (∀ B ∈ Φ.tree, B.acPayload.bid.builder = B.proposer ∧ ReadyPayload B A.holds A.sampled id) ∧
    (∀ B C, ParentIn Φ.tree B C → ChildBinds B C .full) ∧
    A.locks = [] ∧ S.locks = ∅ ∧
    (∀ s, S.entries s = (A.heads.filter fun e => e.1.slot = s).map
      fun (v, t) => (⟨v.signer, v.slot, v.target.root⟩, t)) ∧
    headWalk Φ ⟨Φ.F.root, .pending⟩ 3 V emptyCount V (AC.domain sp A Φ Φ.tree) A.holds id
      Φ.tree.ncard Φ.F .pending = ⟨1, .empty⟩ ∧
    (Goldilocks.AC.acHead sp S Ψ 12).root = 2 := by
  refine ⟨params, frame, state, stockState, stockBlock, by decide, frame_ok,
    fun _ => ⟨rfl, rfl, rfl⟩, fun B hB => ⟨?_, ready hB⟩, fun _ _ => full_binds,
    rfl, rfl, fun _ => rfl, epbs_walk, stock_walk⟩
  rcases mem_frame.mp hB with rfl | rfl | rfl <;> rfl

private abbrev fullVote : HeadVote 1 := ⟨0, 2, ⟨1, .full⟩⟩

private def lateState : State 1 :=
  { state with
    heads := [(fullVote, 9)]
    envelopes := [(⟨0, 0, 0, 10⟩, 0), (⟨0, 1, 1, 11⟩, 11), (⟨0, 3, 2, 12⟩, 12)]
    observations := [(⟨0, 0, 10⟩, 0), (⟨1, 1, 11⟩, 11), (⟨3, 2, 12⟩, 12)] }

private def lateStock : ACState 1 :=
  { stockState with
    entries := fun s => (lateState.heads.filter fun e => e.1.slot = s).map
      fun (v, t) => (⟨v.signer, v.slot, v.target.root⟩, t) }

private noncomputable def regularView {n : Nat} (A : State n) (Φ : Frame n) (s : Nat)
    (cut : ETime) : Declaration n Node :=
  ⟨(A.headView Φ s ⊤).held, (A.headView Φ s cut).support⟩

private theorem late_ready {B : Beacon 1} (hB : B ∈ frame.tree) :
    ReadyPayload B lateState.holds lateState.sampled id := by
  rcases mem_frame.mp hB with rfl | rfl | rfl
  · exact ⟨⟨0, 0, 0, 10⟩, ⟨0, by simp [lateState]⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨0, by simp [lateState]⟩⟩
  · exact ⟨⟨0, 1, 1, 11⟩, ⟨11, by simp [lateState]⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨11, by simp [lateState]⟩⟩
  · exact ⟨⟨0, 3, 2, 12⟩, ⟨12, by simp [lateState]⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨12, by simp [lateState]⟩⟩

private theorem late_headStamp : lateState.headStamp frame fullVote = ETime.of 11 := by
  have valid : ∃ B ∈ frame.tree, B.root = fullVote.target.root ∧ B.slot ≤ fullVote.slot ∧
      (B.slot = fullVote.slot → fullVote.target.status = .pending) :=
    ⟨b, by simp [frame], rfl, by decide, by intro h; contradiction⟩
  rw [State.headStamp, ite_eq_left valid]
  have binds (P : Envelope 1) :
      (∃ B t, (B, t) ∈ lateState.blocks ∧ B.root = fullVote.target.root ∧ P.Binds B id) ↔
        P.Binds b id := by
    constructor
    · rintro ⟨B, t, hB, hr, hP⟩
      simp only [lateState, state, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hB
      rcases hB with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · contradiction
      · exact hP
      · contradiction
    · exact fun h => ⟨b, 4, by simp [lateState, state], rfl, h⟩
  have hr : max (ETime.of 4) (ETime.of 11) = ETime.of 11 := max_eq_right (by decide)
  rw [State.targetStamp, ite_eq_left (show fullVote.target.status = .full from rfl)]
  rw [show (fun P => ∃ B t, (B, t) ∈ lateState.blocks ∧ B.root = fullVote.target.root ∧
      P.Binds B id) = (fun P => P.Binds b id) from funext fun P => propext (binds P)]
  simpa [State.stamp, lateState, state, beacon, Envelope.Binds] using hr

private theorem late_regular :
    Confirmation.getConfirmation frame 2 (regularView lateState frame 2 (ETime.of 10)) = none := by
  have held : (lateState.headView frame 2 ⊤).held = {fullVote} := by
    change (([(fullVote, 9)].filter (fun x => decide (x.1.slot = 2 ∧ ETime.of x.2 < ⊤))).map
      Prod.fst).toFinset = {fullVote}
    have h : fullVote.slot = 2 ∧ ETime.of 9 < ⊤ :=
      ⟨rfl, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 9)⟩
    simp [h]
  have ontime : (lateState.headView frame 2 (ETime.of 10)).held = {fullVote} := by
    change (([(fullVote, 9)].filter fun x => decide (x.1.slot = 2 ∧ ETime.of x.2 < ETime.of 10)).map
      Prod.fst).toFinset = {fullVote}
    have h : fullVote.slot = 2 ∧ ETime.of 9 < ETime.of 10 := ⟨rfl, by decide⟩
    simp [h]
  have early : (lateState.headView frame 2 (ETime.of 10)).support = ∅ := by
    change (lateState.headView frame 2 (ETime.of 10)).held.filter _ = _
    have h : ¬ ETime.of 11 < ETime.of 10 := by decide
    simp [ontime, Finset.filter_singleton, late_headStamp, h]
  simp [regularView, held, early, Confirmation.getConfirmation, Confirmation.deepest,
    Declaration.score]

open Goldilocks.AC in
private theorem late_stock_regular : getConfirmation params lateStock stockFrame 2 =
    some (stockBlock b) := by
  classical
  have hr : resolutionTime lateStock stockFrame stockVote < ETime.of 10 := by
    rw [resolutionTime, stockLookup]
    change max (ETime.of 9) (ETime.of 4) < ETime.of 10
    decide
  have hp : lateStock.pool 2 = [stockVote] := by decide
  have hv : {v | v ∈ lateStock.pool 2} = {stockVote} := by simp [hp]
  have early : {v | v ∈ lateStock.pool 2 ∧
      resolutionTime lateStock stockFrame v < ETime.of (params.ts (↑(2 : Nat)) + 2 * params.Δ)} =
      {stockVote} := by
    ext v
    change (v ∈ lateStock.pool 2 ∧ resolutionTime lateStock stockFrame v < ETime.of 10) ↔ _
    simp only [hp, List.mem_singleton, Set.mem_singleton_iff]
    exact ⟨And.left, fun h => ⟨h, h ▸ hr⟩⟩
  have denom : (voters {v | v ∈ lateStock.pool 2}).ncard = 1 := by
    rw [hv, show voters ({stockVote} : Set (Vote 1)) = {0} by ext i; simp [voters],
      Set.ncard_singleton]
  have score (B : Blk 1 Unit) : confirmationScore params lateStock stockFrame 2 B =
      (if AncR stockFrame B stockVote.head then 1 else 0) := by
    classical
    unfold confirmationScore
    dsimp only
    rw [hv, early]
    have he : equivocators ({stockVote} : Set (Vote 1)) = ∅ := by
      ext i; simp [equivocators]
    have hs : supporters stockFrame ⟨{stockVote}, {stockVote}⟩ (↑(2 : Nat)) B =
        {i | i = 0 ∧ AncR stockFrame B stockVote.head} := by
      ext i
      simp [supporters, he, eq_comm]
    rw [hs]
    split <;> simp_all
  have hB : stockBlock b ∈ stockFrame.tree := stock_mem.mpr (.inr (.inl rfl))
  have hP : stockBlock p ∈ stockFrame.tree := stock_mem.mpr (.inl rfl)
  have pb : stockFrame.Anc stockFrame.F (stockBlock b) := .single ⟨hP, hB, rfl⟩
  have noC : ¬ AncR stockFrame (stockBlock c) stockVote.head := by
    rintro ⟨D, hD, hroot, hanc⟩
    rcases stock_mem.mp hD with rfl | rfl | rfl
    · contradiction
    · rcases hanc.cases_head with h | ⟨X, he, _⟩
      · have := congrArg (Block.root : Blk 1 Unit → Nat) h
        contradiction
      · obtain ⟨_, hX, hparent⟩ := he
        rcases stock_mem.mp hX with rfl | rfl | rfl <;> contradiction
    · contradiction
  have hPB := depth_lt_of_anc stock_frame_ok pb
    (by intro h; have hr := congrArg Block.root h; contradiction) hB
  let candidates := {B | B ∈ stockFrame.tree ∧ stockFrame.Anc stockFrame.F B ∧
    (voters {v | v ∈ lateStock.pool 2}).ncard <
      2 * confirmationScore params lateStock stockFrame 2 B}
  have best : IsDeepest stockFrame candidates (stockBlock b) := by
    refine ⟨⟨hB, pb, ?_⟩, ?_⟩
    · rw [denom, score, ite_eq_left (show AncR stockFrame (stockBlock b) stockVote.head
        from ⟨_, hB, rfl, .refl⟩)]
      decide
    · intro D hD hn
      rcases stock_mem.mp hD.1 with rfl | rfl | rfl
      · exact .inl hPB
      · contradiction
      · have h := hD.2.2
        rw [denom, score, ite_eq_right noC] at h
        omega
  have hex : ∃ B, IsDeepest stockFrame candidates B := ⟨_, best⟩
  change deepest stockFrame candidates = _
  rw [deepest, dite_eq_left hex]
  by_contra hn
  have ne : hex.choose ≠ stockBlock b := fun he => hn (congrArg some he)
  have h₁ := best.2 _ hex.choose_spec.1 ne
  have h₂ := hex.choose_spec.2 _ best.1 (Ne.symm ne)
  omega

/-- A correctly shaped, non-equivocating older FULL vote arrives before the regular
cutoff, but its envelope arrives after it. Both states hold the same stamped ballot
after status erasure, and all payloads are locally ready at the read. Stock confirms
root 1; ePBS confirms nothing. This motivates `FullVotesHeld`, which constrains receipt
order at the reader, not just readiness at the sender. -/
theorem late_full_regular_diverges :
    ∃ (sp : ACParams) (Φ : Frame sp.n) (A : State sp.n) (S : ACState sp.n)
      (project : Beacon sp.n → Goldilocks.AC.Blk sp.n Unit),
    let Ψ : Goldilocks.AC.Frm sp.n Unit :=
      ⟨project '' Φ.tree, project Φ.F, project '' Φ.viableHeads⟩
    let cut := ETime.of (sp.ts 2 + 2 * sp.Δ)
    FrameOK Φ ∧ (∀ B, (project B).root = B.root ∧ (project B).parent = B.parent ∧
      (project B).slot = B.slot) ∧
    (∀ B ∈ Φ.tree, B.acPayload.bid.builder = B.proposer ∧ ReadyPayload B A.holds A.sampled id) ∧
    (∀ B C, ParentIn Φ.tree B C → ChildBinds B C .full) ∧
    StatusVotes Φ {v | ∃ t, (v, t) ∈ A.heads} ∧
    (∃ v : HeadVote sp.n, A.heads = [(v, 9)] ∧ v.slot = 2 ∧ v.target = ⟨1, .full⟩ ∧
      ETime.of 9 < cut ∧ cut < A.headStamp Φ v) ∧
    (∀ s, S.entries s = (A.heads.filter fun e => e.1.slot = s).map
      fun (v, t) => (⟨v.signer, v.slot, v.target.root⟩, t)) ∧
    Confirmation.getConfirmation Φ 2 ⟨(A.headView Φ 2 ⊤).held, (A.headView Φ 2 cut).support⟩ =
      none ∧
    (Goldilocks.AC.getConfirmation sp S Ψ 2).map Block.root = some 1 := by
  refine ⟨params, frame, lateState, lateStock, stockBlock, frame_ok, fun _ => ⟨rfl, rfl, rfl⟩,
    fun B hB => ⟨?_, late_ready hB⟩, fun _ _ => full_binds, ?_, ?_, fun _ => rfl,
    late_regular, ?_⟩
  · rcases mem_frame.mp hB with rfl | rfl | rfl <;> rfl
  · rintro v ⟨t, h⟩
    have he : v = fullVote := congrArg Prod.fst (List.mem_singleton.mp h)
    subst v
    exact ⟨b, by simp [frame], rfl, by decide, rfl⟩
  · refine ⟨fullVote, rfl, rfl, rfl, by decide, ?_⟩
    rw [late_headStamp]
    decide
  · change (Goldilocks.AC.getConfirmation params lateStock stockFrame 2).map Block.root = _
    rw [late_stock_regular]
    rfl

private abbrev originVote : HeadVote 1 := ⟨0, 1, ⟨1, .pending⟩⟩

private def carriedState : State 1 :=
  {state with heads := [(originVote, 5)], locks := [⟨⟨1, .pending⟩, 1, true, 3⟩]}

private def carriedStock : ACState 1 :=
  {stockState with
    entries := fun s => (carriedState.heads.filter fun e => e.1.slot = s).map
      fun (v, t) => (⟨v.signer, v.slot, v.target.root⟩, t)
    locks := {⟨1, 1, true, 3⟩}}

private abbrev carriedDomain := AC.domain params carriedState frame frame.tree

private theorem carried_epbs_walk :
    headWalk frame ⟨1, .pending⟩ 3 (carriedState.headView frame 2 ⊤) emptyCount
      (carriedState.headView frame 2 ⊤) carriedDomain carriedState.holds id
      frame.tree.ncard b .pending = ⟨1, .empty⟩ := by
  classical
  have hb : b ∈ frame.tree := by simp [frame]
  have hp : ForkChoice.parentViable frame b := ⟨p, by simp [frame], rfl⟩
  have hd : carriedDomain ⟨b.root, .empty⟩ :=
    ⟨b, ⟨hb, frame_ok.rooted.2 b hb, b, hb, hb, .refl⟩, rfl,
      .inr ⟨by simp, .inl hb⟩⟩
  let V := carriedState.headView frame 2 ⊤
  have hV : V = ⟨∅, ∅⟩ := by
    simp [V, State.headView, Pool.read, carriedState, show originVote.slot ≠ 2 by decide]
  have hs : chooseStatus frame ⟨1, .pending⟩ 3 b V (emptyCount b) carriedDomain
      carriedState.holds id = .empty := by
    rw [chooseStatus_of_two_le (by decide), hV]
    simp [ForkChoice.olderStatus, hp, hd, Declaration.participants, Declaration.score]
  change headWalk frame ⟨1, .pending⟩ 3 V emptyCount V carriedDomain carriedState.holds id
    frame.tree.ncard b .pending = _
  rw [frame_card, headWalk]
  simp only [↓reduceIte, hs]
  split
  · rename_i h
    exact (no_empty_child hb h.choose_spec.1.1 h.choose_spec.1.2.2.1).elim
  · rfl

open Goldilocks.AC in
private theorem carried_stock_anchor :
    getAnchor params carriedStock stockFrame 12 = stockBlock b := by
  have hb : stockBlock b ∈ stockFrame.tree := stock_mem.mpr (.inr (.inl rfl))
  have hv := (stock_viable _).mpr hb
  have self : stockFrame.viableAncestor (stockBlock b) = stockBlock b := by
    unfold Goldilocks.Frame.viableAncestor
    have hex : ∃ D, stockFrame.IsViableAncestor (stockBlock b) D :=
      ⟨_, .refl, .inr hv, fun _ h _ => h⟩
    rw [dite_eq_left hex]
    exact Goldilocks.Anc.antisymm stock_frame_ok.coherent hex.choose_spec.1
      (hex.choose_spec.2.2 _ .refl (.inr hv))
  have hblocks : liveLockBlocks params carriedStock.locks stockFrame 12 = {stockBlock b} := by
    ext D
    constructor
    · rintro ⟨hD, l, ⟨l₀, hl₀, B, hB, hroot, _, rfl⟩, hr⟩
      have he : l₀ = ⟨1, 1, true, 3⟩ := Set.mem_singleton_iff.mp hl₀
      subst l₀
      have hB' := stock_frame_ok.coherent.1 hB hb hroot
      subst B
      rw [self] at hr
      exact Set.mem_singleton_iff.mpr (stock_frame_ok.coherent.1 hb hD hr).symm
    · intro h
      obtain rfl := Set.mem_singleton_iff.mp h
      refine ⟨hb, ⟨1, 1, true, 3⟩, ⟨⟨1, 1, true, 3⟩, rfl, _, hb, rfl, by decide, ?_⟩, rfl⟩
      rw [self]
      rfl
  have hex : ∃ D, IsDeepest stockFrame ({stockBlock b} : Set _) D :=
    ⟨_, rfl, fun _ h ne => (ne (Set.mem_singleton_iff.mp h)).elim⟩
  rw [getAnchor, highestLiveLock, hblocks, deepest, dite_eq_left hex]
  exact Set.mem_singleton_iff.mp hex.choose_spec.1

open Goldilocks.AC in
private theorem carried_stock_walk : (acHead params carriedStock stockFrame 12).root = 2 := by
  rw [acHead, getHead, carried_stock_anchor]
  have hcard : stockFrame.tree.ncard = 3 := by
    have hinj : frame.tree.InjOn stockBlock := fun B hB C hC he =>
      frame_ok.coherent.1 hB hC (congrArg (Block.root : Blk 1 Unit → Nat) he)
    exact hinj.ncard_image.trans frame_card
  rw [hcard]
  let eligible := headEligible params stockFrame 12 (latestView params carriedStock stockFrame 12).1
    (latestView params carriedStock stockFrame 12).2
  let score := headScore params stockFrame (latestView params carriedStock stockFrame 12).1
    (latestView params carriedStock stockFrame 12).2
  let tree := stockFrame.viableTree stockFrame.tree
  let kids (B : Blk 1 Unit) := {D | D ∈ tree ∧ D.parent = some B.root ∧ eligible D}
  change (ghost params tree score eligible 3 (stockBlock b)).root = _
  have only {D : Blk 1 Unit} (h : D ∈ kids (stockBlock b)) : D = stockBlock c := by
    have hp := h.2.1
    rcases stock_mem.mp h.1.1 with rfl | rfl | rfl <;> first | rfl | contradiction
  have hex : ∃ D, IsBest params score (kids (stockBlock b)) D :=
    ⟨stockBlock c, ⟨(stock_viable _).mpr (stock_mem.mpr (.inr (.inr rfl))), rfl,
      .inr (.inl (by decide))⟩, fun D h ne => (ne (only h)).elim⟩
  have none : ¬ ∃ D, IsBest params score (kids (stockBlock c)) D := by
    rintro ⟨D, h, _⟩
    have hp := h.2.1
    rcases stock_mem.mp h.1.1 with rfl | rfl | rfl <;> contradiction
  rw [ghost, dite_eq_left hex, only hex.choose_spec.1, ghost, dite_eq_right none]
  rfl

/-- A PENDING anchor from an earlier slot need not have support in the new batch.
All three vote/split hypotheses hold, but older FULL eligibility still fails at that
anchor, motivating `FullDescentSupported`. Stock admits its current-slot child without
a quorum. This tests matching walk anchors, not reachability of the supplied refined
anchor from a run. -/
theorem carried_pending_walk_diverges :
    ∃ (sp : ACParams) (Φ : Frame sp.n) (A : State sp.n) (S : ACState sp.n)
      (project : Beacon sp.n → Goldilocks.AC.Blk sp.n Unit) (B : Beacon sp.n),
    let Ψ : Goldilocks.AC.Frm sp.n Unit :=
      ⟨project '' Φ.tree, project Φ.F, project '' Φ.viableHeads⟩
    let D := AC.domain sp A Φ Φ.tree
    let V := A.headView Φ 2 ⊤
    let P : Beacon sp.n → PtcCount sp.n := emptyCount
    sp.slot 12 = 3 ∧ FrameOK Φ ∧ FrameOK Ψ ∧ B ∈ Φ.tree ∧ B.slot = 1 ∧
    (∀ C, (project C).root = C.root ∧ (project C).parent = C.parent ∧
      (project C).slot = C.slot) ∧
    (∀ C ∈ Φ.tree, C.acPayload.bid.builder = C.proposer ∧ ReadyPayload C A.holds A.sampled id) ∧
    (∀ C E, ParentIn Φ.tree C E → ChildBinds C E .full) ∧
    StatusVotes Φ {v | ∃ t, (v, t) ∈ A.heads} ∧ FullVotesHeld Φ A ∧
    NextSlotFullMajority Φ 3 P D ∧
    (∀ s, S.entries s = (A.heads.filter fun e => e.1.slot = s).map
      fun (v, t) => (⟨v.signer, v.slot, v.target.root⟩, t)) ∧
    (⟨⟨B.root, .pending⟩, 1, true, 3⟩ : Lock) ∈ A.locks ∧
    D ⟨B.root, .pending⟩ ∧ Goldilocks.AC.getAnchor sp S Ψ 12 = project B ∧
    headWalk Φ ⟨B.root, .pending⟩ 3 V P V D A.holds id Φ.tree.ncard B .pending = ⟨1, .empty⟩ ∧
    (Goldilocks.AC.acHead sp S Ψ 12).root = 2 := by
  have hb : b ∈ frame.tree := by simp [frame]
  refine ⟨params, frame, carriedState, carriedStock, stockBlock, b, by decide, frame_ok,
    stock_frame_ok, hb, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_, fun _ _ => full_binds,
    ?_, ?_, ?_, fun _ => rfl, List.mem_singleton_self _, ?_, carried_stock_anchor,
    carried_epbs_walk, carried_stock_walk⟩
  · intro C hC
    refine ⟨?_, ready hC⟩
    rcases mem_frame.mp hC with rfl | rfl | rfl <;> rfl
  · rintro v ⟨t, h⟩
    have he : v = originVote := congrArg Prod.fst (List.mem_singleton.mp h)
    subst v
    exact ⟨b, hb, rfl, le_rfl, rfl⟩
  · intro v t h hf
    have he : v = originVote := congrArg Prod.fst (List.mem_singleton.mp h)
    subst v
    contradiction
  · intro C hC hs _
    rcases mem_frame.mp hC with rfl | rfl | rfl <;> contradiction
  · exact ⟨b, ⟨hb, frame_ok.rooted.2 b hb, b, hb, hb, .refl⟩, rfl, .inl rfl⟩

end Consensus.EpbsGoldilocks.Test

end
