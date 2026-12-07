module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

public section

/-! # The parent of a proposal is held and, if FULL, ready

The proposal's parent is the beacon of the head walk's result. The walk starts at the anchor,
which is the frame's finalized tip (PENDING) or the deepest live lock target, and `live`
re-targets every lock to a node of the current domain. Every later step of the walk takes a status
only in the walk's domain. A FULL node of a domain has a ready payload. So a FULL parent is a block
of the frame with a ready payload (`proposal_parent_ready`), and the node's own proposal item is
never deferred for a missing dependency (`own_item_ready`). -/

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {n : Nat}

private theorem deepest_mem {Φ : Frame n} {p : Node → Prop} {x : Node}
    (h : Confirmation.deepest Φ p = some x) : p x := by
  classical
  unfold Confirmation.deepest at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec.1
  · contradiction

/-- A FULL status chosen by `chooseStatus` is in the domain. -/
theorem chooseStatus_full {Φ : Frame n} {a : Node} {slot : Nat} {B : Beacon n}
    {heads : Declaration n Node} {ptc : PtcCount n} {viable : Node → Prop}
    {signed : Envelope n → Prop} {digest : Nat → Nat} {votes : Declaration n Node}
    (h : chooseStatus Φ a slot B heads ptc viable signed digest votes = .full) :
    viable ⟨B.root, .full⟩ := by
  classical
  unfold chooseStatus ForkChoice.olderStatus at h
  dsimp only at h
  split_ifs at h <;> (try cases h) <;> tauto

/-- A FULL result of the head walk is a domain node, or the FULL start. -/
theorem headWalk_full {Φ : Frame n} {a : Node} {slot : Nat} {heads : Declaration n Node}
    {ptc : Beacon n → PtcCount n} {votes : Declaration n Node} {D : Node → Prop}
    {signed : Envelope n → Prop} {digest : Nat → Nat} (Q : Nat → Prop)
    (hD : ∀ r, D ⟨r, .full⟩ → Q r) (fuel : Nat) (B : Beacon n) (initial : Status)
    (hi : initial = .full → Q B.root)
    (h : (headWalk Φ a slot heads ptc votes D signed digest fuel B initial).status = .full) :
    Q (headWalk Φ a slot heads ptc votes D signed digest fuel B initial).root := by
  classical
  induction fuel generalizing B initial with
  | zero =>
    unfold headWalk at h ⊢
    dsimp only at h ⊢
    split_ifs at h <;> first
      | exact hD _ (chooseStatus_full h)
      | exact hi h
  | succ k ih =>
    unfold headWalk at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ <;> (try dsimp only at h) <;> first
      | exact ih _ _ (fun h => by cases h) h
      | exact hD _ (chooseStatus_full h)
      | exact hi h

variable (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)

/-- A FULL live lock target, hence a FULL anchor, is a frame block with a ready payload. -/
theorem anchor_full (h : (anchor sp A Φ t).status = .full) :
    ∃ B ∈ Φ.tree, B.root = (anchor sp A Φ t).root ∧ ReadyPayload B A.holds A.sampled id := by
  classical
  unfold anchor at h ⊢
  rcases hd : Confirmation.deepest Φ (fun x => ∃ l ∈ live sp A Φ t, l.target = x) with _ | x
  · rw [hd] at h; cases h
  simp only [hd, Option.getD_some] at h ⊢
  obtain ⟨l, hl, rfl⟩ := deepest_mem hd
  unfold live at hl
  obtain ⟨l₀, -, hl₀⟩ := List.mem_filterMap.mp hl
  split at hl₀
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hl₀
    obtain ⟨⟨B, hB, hr, hs⟩, -⟩ := deepest_mem hx
    rcases hs with hs | ⟨hs, -⟩
    · rw [hs] at h; cases h
    · exact ⟨B, hB.1, hr, hs h⟩
  · cases hl₀

theorem unlock_holds (V : Declaration sp.n Node) (b : Nat) :
    (unlock sp A Φ t V b).holds = A.holds ∧ (unlock sp A Φ t V b).sampled = A.sampled := by
  unfold unlock
  exact ⟨rfl, rfl⟩

/-- A FULL result of the walk is a frame block with a ready payload. -/
theorem walk_full (proposer atPtc : Bool) (h : (walk sp A Φ t proposer atPtc).2.1.status = .full) :
    ∃ B ∈ Φ.tree, B.root = (walk sp A Φ t proposer atPtc).2.1.root ∧
      ReadyPayload B A.holds A.sampled id := by
  classical
  let Q : Nat → Prop := fun r => ∃ B ∈ Φ.tree, B.root = r ∧ ReadyPayload B A.holds A.sampled id
  change Q _
  unfold walk at h ⊢
  dsimp only at h ⊢
  refine headWalk_full Q (fun r hr => ?_) _ _ _ (fun hf => ?_) h
  · rcases hr.1 with ⟨⟨B, hB, hrt, hs⟩, -⟩ | ⟨-, -, -, ⟨B, hB, hrt, hs⟩⟩
    · rcases hs with hs | ⟨hs, -⟩
      · cases hs
      · refine ⟨B, ?_, hrt, hs rfl⟩
        have hB' := hB.1
        split at hB'
        · exact hB'
        · exact hB'.1
    · rcases hs with hs | ⟨hs, -⟩
      · cases hs
      · exact ⟨B, hB.1, hrt, hs rfl⟩
  · obtain ⟨B, hB, hr, hready⟩ := anchor_full sp _ Φ t hf
    obtain ⟨h1, h2⟩ := unlock_holds sp A Φ t _ _
    rw [h1, h2] at hready
    refine ⟨B, hB, ?_, hready⟩
    unfold beacon
    rw [dite_eq_left_of_eq_true (eq_true ⟨B, hB, hr⟩)]
    exact hr.trans (Exists.choose_spec (p := fun C => C ∈ Φ.tree ∧ C.root = _)
      ⟨B, hB, hr⟩).2.symm

theorem walk_head (proposer atPtc : Bool) :
    (walk sp A Φ t proposer atPtc).2.2.head = beacon sp Φ (walk sp A Φ t proposer atPtc).2.1 := by
  rfl

theorem beacon_mem (x : Node) : beacon sp Φ x ∈ Φ.tree ∨ beacon sp Φ x = Φ.F := by
  classical
  unfold beacon
  split
  · rename_i h; exact Or.inl h.choose_spec.1
  · exact Or.inr rfl

theorem beacon_spec {x : Node} (h : ∃ B ∈ Φ.tree, B.root = x.root) :
    beacon sp Φ x ∈ Φ.tree ∧ (beacon sp Φ x).root = x.root := by
  classical
  unfold beacon
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- **The proposal's parent.** The returned duty head is the frame's finalized tip or a frame
block; if the header binds the parent's payload, the head is a frame block with a ready payload
(roots being injective on the frame tree). -/
theorem proposal_parent_ready (hinj : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C)
    {A' : State sp.n} {d : Goldilocks.DutyHead sp.n (List (Goldilocks.FG.Att sp.n)) (Header sp.n)}
    {h : Header sp.n} (hp : proposal sp A Φ t = (A', some (d, h))) :
    A'.envelopes = A.envelopes ∧ A'.observations = A.observations ∧
    (d.head ∈ Φ.tree ∨ d.head = Φ.F) ∧
      ∀ p, h.parentPayload = some p → d.head ∈ Φ.tree ∧ ReadyPayload d.head A.holds A.sampled id ∧
        p = d.head.acPayload.bid.digest := by
  classical
  unfold proposal at hp
  split at hp
  · cases hp
  have hw := walk_full sp A Φ t true false
  have hhead := walk_head sp A Φ t true false
  rcases hW : walk sp A Φ t true false with ⟨U, H, d₀⟩
  rw [hW] at hp hw hhead
  dsimp only at hp hw hhead
  simp only [Prod.mk.injEq, Option.some.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  rw [hhead]
  refine ⟨rfl, rfl, beacon_mem sp Φ H, fun p hp => ?_⟩
  dsimp only at hp
  split at hp
  · rename_i hf
    obtain ⟨B, hB, hr, hready⟩ := hw hf
    have hb : beacon sp Φ H = B := by
      have hm := beacon_spec sp Φ ⟨B, hB, hr⟩
      exact hinj _ hm.1 _ hB (hm.2.trans hr.symm)
    obtain rfl := Option.some.inj hp
    rw [hb]
    exact ⟨hB, hready, rfl⟩
  · cases hp

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public}

theorem parentRoot_parentRef (g r : Nat) : parentRoot g (parentRef g r) = r := by
  unfold parentRef parentRoot rawRoot taggedRoot
  by_cases h : r = g
  · subst h; simp
  · simp only [h, ↓reduceIte, Option.elim_some]
    split <;> (try split) <;> first | rfl | omega

/-- **The own proposal is never deferred.** The item that `.propose` outputs names a parent the
node holds, and if it binds the parent's payload, that payload is ready: admitting the item finds
no missing dependency. -/
theorem own_item_ready (L : Local ep p) (hF : L.node.fg.F ∈ L.node.fg.tree) (s : Nat) :
    ∀ c ∈ (act L (.propose s)).2, ∀ i, c.1 = .item i → ∀ (o : Object p.n), o.msg = .item i →
      ∀ ds, ¬ missingDependency (noteProposals (act L (.propose s)).1 [o] ds) o := by
  classical
  intro c hc i hi o ho ds hmd
  generalize hX : act L (.propose s) = X at hc hmd
  unfold act at hX
  dsimp only at hX
  split at hX
  · subst hX; cases hc
  rename_i d h hr
  subst hX
  obtain rfl := List.mem_singleton.mp hc
  cases hi
  -- the proposal of the erased frame
  let sp := params L
  have hp : AC.proposal sp (eraseState L.node.ac) (eraseFrame L.node.fg.toFrame) L.time =
      ((AC.proposal sp (eraseState L.node.ac) (eraseFrame L.node.fg.toFrame) L.time).1,
        some (d, h)) := Prod.ext rfl hr
  have hinj : ∀ B ∈ (eraseFrame L.node.fg.toFrame).tree, ∀ C ∈ (eraseFrame L.node.fg.toFrame).tree,
      B.root = C.root → B = C := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    have hB' : L.node.fg.blocks B.root = some B := hB.1
    have hC' : L.node.fg.blocks C.root = some C := hC.1
    change B.root = C.root at he
    rw [he, hC'] at hB'
    rw [Option.some.inj hB']
  obtain ⟨hen, hob, hmem, hready⟩ := AC.proposal_parent_ready sp _ _ L.time hinj hp
  -- the parent is an erased block of the store
  obtain ⟨B, hB, hdB⟩ : ∃ B, L.node.fg.blocks B.root = some B ∧ d.head = eraseBlock B := by
    rcases hmem with ⟨B, hB, he⟩ | he
    · exact ⟨B, hB.1, he.symm⟩
    · exact ⟨L.node.fg.F, hF, he⟩
  obtain ⟨i', hm, hmd⟩ := hmd
  rw [ho] at hm
  cases hm
  simp only [noteProposals, Goldilocks.Node.acProposal, parentRoot_parentRef, hdB] at hmd
  rw [show (eraseBlock B).root = B.root from rfl, hB] at hmd
  obtain ⟨hpp, hnr⟩ := hmd
  obtain ⟨-, ⟨P, hs, hbind, hsam⟩, -⟩ := hready _ hpp
  apply hnr
  refine ⟨P, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hs
    refine ⟨t, ?_⟩
    change _ ∈
      (AC.proposal sp (eraseState L.node.ac) (eraseFrame L.node.fg.toFrame) L.time).1.envelopes
    rw [hen]; exact ht
  · rw [hdB] at hbind; exact hbind
  · obtain ⟨t, ht⟩ := hsam
    refine ⟨t, ?_⟩
    change _ ∈
      (AC.proposal sp (eraseState L.node.ac) (eraseFrame L.node.fg.toFrame) L.time).1.observations
    rw [hob]; exact ht

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
