module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTargetLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadReceipts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety

/-! # The head walk ends at a viable head, or at a parent of a viable current-slot child

Part (b) of `HonestHeadWalkHead` (adv6 §48 step 3, §49, §50), its walk-local core
(`headWalk_viable_or_gate`). For a walk domain `dom` over a selected set `S`:
* the PENDING members of `dom` are exactly the blocks of `viableTree S`;
* a non-PENDING status in `dom` at a non-viable beacon has a binding child in `viableTree S`
  (`hdomBind`, the shape of `AC.domain`);
* at an older split of a non-viable beacon of `viableTree S`, FULL or EMPTY is in `dom`
  (`havail`).

Then a walk from a beacon of `viableTree S`, with a PENDING or in-domain initial status, ends at a
beacon that is a viable head or has a viable child of the walk's slot. The second case is the
fresh-FULL gate: at a fresh split with neither status in `dom` the walk stops at PENDING, and
the viable witness above the non-viable beacon is then a current-slot child (adv6 §50). A
current-slot beacon of the viable tree has no descendant, so it is itself viable. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {n : Nat}

open Classical in
/-- At an older split, a status in `dom` cannot lose to PENDING, and the chosen status is in
`dom`. -/
private theorem olderStatus_in_dom {Φ : Frame n} {B : Beacon n} {votes : Declaration n Node}
    {dom : Node → Prop} (havail : dom ⟨B.root, .full⟩ ∨ dom ⟨B.root, .empty⟩) :
    ForkChoice.olderStatus Φ votes B dom ≠ .pending ∧
      dom ⟨B.root, ForkChoice.olderStatus Φ votes B dom⟩ := by
  unfold ForkChoice.olderStatus
  dsimp only
  split
  · rename_i h
    exact ⟨by decide, h.1.1⟩
  · rename_i h
    split
    · rename_i he
      exact ⟨by decide, he⟩
    · rename_i he
      exact (h ⟨⟨havail.resolve_right he, Or.inl he⟩, Or.inl he⟩).elim

open Classical in
/-- **The head walk ends at a viable head, or at a parent of a viable current-slot child.** -/
theorem headWalk_viable_or_gate {Φ : Frame n} {a : Node} {s : Nat} {V : Declaration n Node}
    {P : Beacon n → PtcCount n} {dom : Node → Prop} {held : Envelope n → Prop}
    {S : Set (Beacon n)} (hTree : Φ.tree.Finite) (hco : Coherent Φ.tree)
    (hS : S ⊆ Φ.tree) (hslots : ∀ X ∈ Φ.tree, X.slot ≤ s)
    (hdomP : ∀ C ∈ Φ.viableTree S, dom ⟨C.root, .pending⟩)
    (hdomTree : ∀ C ∈ Φ.tree, dom ⟨C.root, .pending⟩ → C ∈ Φ.viableTree S)
    (hdomBind : ∀ B ∈ Φ.tree, ∀ st, st ≠ .pending → dom ⟨B.root, st⟩ → B ∉ Φ.viableHeads →
      ∃ C ∈ Φ.viableTree S, ChildBinds B C st)
    (havail : ∀ B ∈ Φ.viableTree S, B ∉ Φ.viableHeads → B.slot + 1 < s →
      dom ⟨B.root, .full⟩ ∨ dom ⟨B.root, .empty⟩)
    {B : Beacon n} {initial : Status} {fuel : Nat} (hB : B ∈ Φ.viableTree S)
    (hinit : initial = .pending ∨ dom ⟨B.root, initial⟩)
    (hf : {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard ≤ fuel) :
    ∃ X ∈ Φ.tree, X.root = (headWalk Φ a s V P V dom held id fuel B initial).root ∧
      (X ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableHeads, C.parent = some X.root ∧ C.slot = s) := by
  have hFin (b : Beacon n) : {D ∈ Φ.tree | b.slot ≤ D.slot}.Finite :=
    hTree.subset (fun _ h => h.1)
  induction fuel generalizing B initial with
  | zero =>
    have hpos := (Set.ncard_pos (hFin B)).2 ⟨B, hS hB.1, le_rfl⟩
    omega
  | succ k ih =>
    have hBt : B ∈ Φ.tree := hS hB.1
    let st := if initial = .pending then
      chooseStatus Φ a s B V (P B) dom held id V else initial
    let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    let ok (D : Beacon n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds B D st ∧
      (B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D)
    let Best := ∃ D, ok D ∧ ∀ E, ok E → score E < score D ∨
      (score E = score D ∧ D.root ≤ E.root)
    by_cases h : Best
    · have hD := h.choose_spec.1
      have hDv := hdomTree h.choose hD.1 hD.2.1
      have hlt : {D ∈ Φ.tree | h.choose.slot ≤ D.slot}.ncard <
          {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard := by
        apply Set.ncard_lt_ncard _ (hFin B)
        refine lt_of_le_not_ge (fun _ h' => ⟨h'.1, hD.2.2.1.2.1.le.trans h'.2⟩) ?_
        exact fun hsub => hD.2.2.1.2.1.not_ge (hsub ⟨hBt, le_rfl⟩).2
      change ∃ X ∈ Φ.tree, X.root = (if h' : Best then
        headWalk Φ a s V P V dom held id k h'.choose .pending
        else (⟨B.root, st⟩ : Node)).root ∧ _
      rw [dite_eq_left h]
      exact ih hDv (Or.inl rfl) (by omega)
    · have hwalk : headWalk Φ a s V P V dom held id (k + 1) B initial = ⟨B.root, st⟩ := by
        change (if h' : Best then
          headWalk Φ a s V P V dom held id k h'.choose .pending
          else (⟨B.root, st⟩ : Node)) = _
        exact dite_eq_right h
      refine ⟨B, hBt, by rw [hwalk], ?_⟩
      by_cases hv : B ∈ Φ.viableHeads
      · exact Or.inl hv
      right
      -- the viable witness above `B`
      obtain ⟨W, hWS, hWv, hBW⟩ := Goldilocks.Frame.viableTree_witness hB
      -- a binding child in the viable tree would be eligible
      have noBind : ∀ C ∈ Φ.viableTree S, ¬ ChildBinds B C st := fun C hC hBC =>
        headWalk_tip_has_no_eligible_child hTree hco.1 hBt hf hBt (hS hC.1)
          (congrArg Node.root hwalk) (by rw [hwalk]; exact hBC) (hdomP C hC) (Or.inl hv)
      rcases Nat.lt_trichotomy (B.slot + 1) s with hold | hfresh | hcur
      · -- older split: a status in the domain binds a child of the viable tree
        exfalso
        have hst : st ≠ .pending ∧ dom ⟨B.root, st⟩ := by
          by_cases hp : initial = .pending
          · have hc : chooseStatus Φ a s B V (P B) dom held id V =
                ForkChoice.olderStatus Φ V B dom := by
              simp only [chooseStatus, show ¬ s ≤ B.slot by omega,
                show s ≠ B.slot + 1 by omega, ite_false]
            simp only [st, hp, ite_true, hc]
            exact olderStatus_in_dom (havail B hB hv hold)
          · simp only [st, hp, ite_false]
            exact ⟨hp, hinit.resolve_left hp⟩
        obtain ⟨C, hC, hBC⟩ := hdomBind B hBt st hst.1 hst.2 hv
        exact noBind C hC hBC
      · -- At a fresh split the first child is already in slot `s`, so it is the witness.
        rcases hBW.cases_head with rfl | ⟨C, hBC, hCW⟩
        · exact (hv hWv).elim
        · have hstep := hco.2 B hBt C hBC.2.1 hBC.2.2
          have hCWslot := Anc.slot_le hco hCW
          have hWs := hslots W (hS hWS)
          have he : C = W := by
            by_contra hn
            have := hCWslot.2 hn
            omega
          subst C
          exact ⟨W, hWv, hBC.2.2, by omega⟩
      · -- A current-slot beacon cannot have a strict viable descendant.
        exfalso
        by_cases he : B = W
        · exact hv (he ▸ hWv)
        · have hlt := (Anc.slot_le hco hBW).2 he
          have := hslots W (hS hWS)
          omega

open Classical in
/-- Instantiate the walk-local result on a recorded voter domain. The only domain obligations
left are the selected-tree anchor and availability at nonviable older splits. The latter two
premises can be proved using a different replay state for the same recorded tally. -/
theorem walk_beacon_viable_or_gate {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) (hTree : q.frame.tree.Finite)
    (hco : Coherent q.frame.tree) (hslots : ∀ X ∈ q.frame.tree, X.slot ≤ sp.slot q.time)
    (hstart : dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq))
    (havail : ∀ B ∈ q.frame.tree, dq ⟨B.root, .pending⟩ → B ∉ q.frame.viableHeads →
      B.slot + 1 < sp.slot q.time → dq ⟨B.root, .full⟩ ∨ dq ⟨B.root, .empty⟩) :
    let H := AC.beacon sp q.frame (AC.walk sp A q.frame q.time false).2.1
    H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
      C.parent = some H.root ∧ C.slot = sp.slot q.time := by
  let S := voterDomainSet sp A q.frame q.time
  have hS : S ⊆ q.frame.tree := by
    dsimp only [S]
    rw [voterDomainSet_eq]
    split
    · exact Set.Subset.rfl
    · exact fun _ h => (voterSet_iff.mp h).1
  have hdomP : ∀ C ∈ q.frame.viableTree S, dq ⟨C.root, .pending⟩ := by
    intro C hC
    refine (walkDomain_voter_iff hA hq _).mpr ⟨⟨C, hC, rfl, Or.inl rfl⟩,
      Or.inr (Or.inl (by change Status.pending ≠ .full; decide)), ?_⟩
    intro B _ _ he
    cases (congrArg Node.status he)
  have hdomTree : ∀ C ∈ q.frame.tree, dq ⟨C.root, .pending⟩ → C ∈ q.frame.viableTree S := by
    intro C hC hd
    obtain ⟨D, hD, hr, -⟩ := ((walkDomain_voter_iff hA hq _).mp hd).1
    rwa [hco.1 (hS hD.1) hC hr] at hD
  have hdomBind : ∀ B ∈ q.frame.tree, ∀ st, st ≠ .pending → dq ⟨B.root, st⟩ →
      B ∉ q.frame.viableHeads → ∃ C ∈ q.frame.viableTree S, ChildBinds B C st := by
    intro B hB st hn hd hv
    obtain ⟨D, hD, hr, hs⟩ := ((walkDomain_voter_iff hA hq _).mp hd).1
    obtain rfl : D = B := hco.1 (hS hD.1) hB hr
    exact ((hs.resolve_left hn).2).resolve_left hv
  obtain ⟨B, hB, hBr, -⟩ := ((walkDomain_voter_iff hA hq _).mp hstart.1).1
  have hBe : AC.beacon sp q.frame aq = B := beacon_of_root sp hco.1 (hS hB.1) hBr
  have hi : aq.status = .pending ∨ dq ⟨B.root, aq.status⟩ := by
    rw [hBr, show (⟨aq.root, aq.status⟩ : Node) = aq by cases aq; rfl]
    exact hstart.2
  have hf : {D ∈ q.frame.tree | B.slot ≤ D.slot}.ncard ≤ q.frame.tree.ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hTree
  obtain ⟨X, hX, hr, hv⟩ := headWalk_viable_or_gate (a := aq) (V := q.heads)
    (P := AC.splitCount sp A q.frame (sp.slot q.time) false) (held := A.holds)
    hTree hco hS hslots hdomP hdomTree hdomBind
    (fun C hC => havail C (hS hC.1) (hdomP C hC)) hB hi hf
  dsimp only
  rw [(walk_head_eq hA hq).2.2, hBe, beacon_of_root sp hco.1 hX hr]
  exact hv

open Goldilocks.AC (ACParams ETime) in
/-- The finalized floor is in the recorded voter domain. If the restricted tree is nonempty,
its viable witness has either an early receipt inherited by the floor or a current-slot
descendant that also selects the floor. Otherwise the voter uses the whole frame. -/
theorem floor_in_voter_domain {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) (hΦ : FrameOK q.frame)
    (hV : q.frame.viableHeads.Nonempty)
    (hEarly : ∀ W ∈ q.frame.tree, A.targetStamp ⟨W.root, .pending⟩ <
      ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) →
      A.targetStamp ⟨q.frame.F.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time))) :
    dq ⟨q.frame.F.root, .pending⟩ := by
  classical
  let S := voterSet sp A q.frame q.time
  have hFloor : q.frame.F ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) := by
    rw [voterDomainSet_eq]
    by_cases h : q.frame.viableTree S = ∅
    · rw [ite_eq_left h]
      obtain ⟨W, hW⟩ := hV
      have hWt := hΦ.viableHeads_subset hW
      exact Frame.mem_viableTree_iff.mpr ⟨hΦ.rooted.1, .refl, W, hWt, hW, hΦ.rooted.2 W hWt⟩
    · rw [ite_eq_right h]
      obtain ⟨X, hX⟩ := Set.nonempty_iff_ne_empty.mpr h
      obtain ⟨W, hWS, hWV, hXW⟩ := Frame.viableTree_witness hX
      have hFW := (Frame.mem_viableTree_iff.mp hX).2.1.trans hXW
      have hF : q.frame.F ∈ S := by
        obtain ⟨hWt, hWtime | ⟨C, hCt, hCs, hWC⟩⟩ := voterSet_iff.mp hWS
        · exact voterSet_iff.mpr ⟨hΦ.rooted.1, Or.inl (hEarly W hWt hWtime)⟩
        · exact voterSet_iff.mpr ⟨hΦ.rooted.1, Or.inr ⟨C, hCt, hCs, hFW.trans hWC⟩⟩
      exact Frame.mem_viableTree_iff.mpr ⟨hF, .refl, W, hWS, hWV, hFW⟩
  refine (walkDomain_voter_iff hA hq _).mpr
    ⟨⟨q.frame.F, hFloor, rfl, Or.inl rfl⟩, Or.inr (Or.inl (by simp)), ?_⟩
  intro _ _ _ h
  cases (congrArg Node.status h)

open Goldilocks.AC (ACParams) in
/-- The recorded anchor is the floor or comes from an unexpired stored lock. In the lock case
the anchor is below its unlocked target and inherits unlock's comparison to any line with
support from at least half the committee when the lock predates the batch. -/
theorem voter_anchor_lock {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq))
    (hΦ : FrameOK q.frame) (hBound : BoundTree q.frame.tree) :
    let s := sp.slot q.time
    let U := AC.unlock sp A q.frame q.time q.heads (s - 1)
    aq = ⟨q.frame.F.root, .pending⟩ ∨ ∃ l ∈ U.locks, Extends q.frame aq l.target ∧
      (∃ B ∈ q.frame.tree, B.root = aq.root) ∧
      ∃ L ∈ A.locks, s ≤ L.expiry ∧ l.slot = L.slot ∧
        Extends q.frame aq L.target ∧
        ∀ b : Node, Extends q.frame ⟨q.frame.F.root, .pending⟩ b →
          ∀ H : Finset (Fin sp.n), sp.committeeSize ≤ 2 * H.card →
            (∀ k ∈ H, ∃ v ∈ q.heads.support, v ∈ q.heads.held ∧ v.signer = k ∧
              Extends q.frame b v.target) → L.slot < s - 1 →
            Extends q.frame b aq ∨ Extends q.frame aq b := by
  intro s U
  have ha := walk_head_eq hA hq
  have ha' : aq = AC.anchor sp U q.frame q.time := by rw [ha.2.1, ← ha.1]
  rcases AC.anchor_cases (A := U) (sp := sp) (Φ := q.frame) (t := q.time) with hf | ⟨m, hm, hma⟩
  · exact Or.inl (ha'.trans hf)
  have hr : ∃ B ∈ q.frame.tree, B.root = aq.root := (hma.trans ha'.symm) ▸ AC.live_root hm
  obtain ⟨l, hl, -, -, -, -, -, -, hml⟩ := AC.mem_live hm
  obtain ⟨k, hk, hlk, -, -, hkeep, hmove⟩ := AC.unlock_locks hl
  obtain ⟨L, hL, he, -, hkL, -, -, -, hkT⟩ := AC.mem_live hk
  have hal : Extends q.frame aq l.target := (hma.trans ha'.symm) ▸ hml
  have hRoot := hΦ.coherent.1
  refine Or.inr ⟨l, hl, hal, hr, L, hL, he, hlk.trans hkL, ?_, ?_⟩
  · rcases lt_or_ge k.slot (s - 1) with hb | hb
    · rcases hmove hb with hf | ⟨_, rfl, _, h, _⟩
      · have haq := extends_antisymm hΦ.finite hRoot (hf ▸ hal)
          (anchored_of_bound hΦ.rooted.2 hBound hr)
        rw [haq]
        exact (anchored_of_bound hΦ.rooted.2 hBound (AC.live_root hk)).trans hkT
      · exact hal.trans (h.trans hkT)
    · exact hal.trans (hkeep hb ▸ hkT)
  · intro b hFb H hH hVotes hLt
    have hls : l.slot < s - 1 := (hlk.trans hkL).symm ▸ hLt
    exact comparable_of_extends hRoot (AC.unlock_comparable hRoot hFb H hH hVotes hl hls) hal

open Goldilocks.AC (ACParams) in
/-- For a non-floor anchor, it suffices to cover the line of its stored lock. When the lock
names EMPTY and predates a batch with half-committee FULL support, coverage needs to reach
only PENDING: an anchor below EMPTY cannot stay there and be comparable with FULL. -/
theorem voter_anchor_in_domain_of_lock_lines {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) (hΦ : FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hne : aq ≠ ⟨q.frame.F.root, .pending⟩)
    (hLines : ∀ L ∈ A.locks, sp.slot q.time ≤ L.expiry → Extends q.frame aq L.target →
      (∀ x, Extends q.frame x L.target → dq x) ∨
        ∃ B ∈ q.frame.tree, L.target = ⟨B.root, .empty⟩ ∧ L.slot < sp.slot q.time - 1 ∧
          (∃ H : Finset (Fin sp.n), sp.committeeSize ≤ 2 * H.card ∧
            ∀ k ∈ H, ∃ v ∈ q.heads.support, v ∈ q.heads.held ∧ v.signer = k ∧
              Extends q.frame ⟨B.root, .full⟩ v.target) ∧
          (∀ x, Extends q.frame x ⟨B.root, .pending⟩ → dq x)) :
    dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq) := by
  obtain ⟨l, -, -, ⟨C, hC, hCr⟩, L, hL, he, -, haL, hCmp⟩ :=
    (voter_anchor_lock hA hq hΦ hBound).resolve_left hne
  have hp : Extends q.frame ⟨aq.root, .pending⟩ aq := by
    cases aq with
    | mk u s =>
      change C.root = u at hCr
      rw [← hCr]
      exact split_extends hC .pending s (fun h => (h rfl).elim)
  rcases hLines L hL he haL with h | ⟨B, hB, hT, hS, ⟨H, hH, hVotes⟩, h⟩
  · exact ⟨h _ (hp.trans haL), Or.inr (h _ haL)⟩
  have hBelow : Extends q.frame aq ⟨B.root, .pending⟩ := by
    rcases extends_split_cases (by decide) (hT ▸ haL) with hEq | hBelow
    · have hF := anchored_of_bound hΦ.rooted.2 hBound (y := ⟨B.root, .full⟩) ⟨B, hB, rfl⟩
      rcases hCmp _ hF H hH hVotes hS with hC | hC <;> rw [hEq] at hC
      · cases split_exclusive hΦ.coherent.1 hB (by decide) hC .refl (by decide)
      · cases split_exclusive hΦ.coherent.1 hB (by decide) hC .refl (by decide)
    · exact hBelow
  exact ⟨h _ (hp.trans hBelow), Or.inr (h _ hBelow)⟩

open Goldilocks.AC (ACParams ETime) in
open Classical in
/-- An older nonviable split has a usable binding status. Follow the first edge towards a
selected viable witness. A current-slot continuation supplies the stamp waiver; otherwise
admission of the pre-freeze witness supplies its ancestors' receipts. -/
theorem older_binding_in_voter_domain {sp : ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) (hco : Coherent q.frame.tree)
    (hbind : BoundTree q.frame.tree)
    (hready : ∀ B ∈ q.frame.tree, ∀ C ∈ q.frame.tree, ChildBinds B C .full →
      ReadyPayload B A.holds A.sampled id)
    (hEarly : ∀ W ∈ q.frame.tree, A.targetStamp ⟨W.root, .pending⟩ <
      ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) →
      (∀ C ∈ q.frame.tree, q.frame.Anc C W → A.targetStamp ⟨C.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time))) ∧
      (∀ B ∈ q.frame.tree, ∀ C ∈ q.frame.tree, q.frame.Anc C W → ChildBinds B C .full →
        A.targetStamp ⟨B.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time))))
    {B : Beacon sp.n} (hB : B ∈ q.frame.tree) (hd : dq ⟨B.root, .pending⟩)
    (hv : B ∉ q.frame.viableHeads) (hold : B.slot + 1 < sp.slot q.time) :
    dq ⟨B.root, .full⟩ ∨ dq ⟨B.root, .empty⟩ := by
  let S := voterDomainSet sp A q.frame q.time
  let cut := ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time))
  have hS : S ⊆ q.frame.tree := by
    dsimp only [S]
    rw [voterDomainSet_eq]
    split
    · exact Set.Subset.rfl
    · exact fun _ h => (voterSet_iff.mp h).1
  obtain ⟨X, hX, hr, -⟩ := ((walkDomain_voter_iff hA hq _).mp hd).1
  have hXB : X = B := hco.1 (hS hX.1) hB hr
  subst X
  change B ∈ q.frame.viableTree S at hX
  obtain ⟨hBS, hFB, W, hWS, hWv, hBW⟩ := Goldilocks.Frame.mem_viableTree_iff.mp hX
  rcases hBW.cases_head with he | ⟨C, hBC, hCW⟩
  · exact (hv (he ▸ hWv)).elim
  have hCt := hBC.2.1
  obtain ⟨st, hs⟩ := (boundTree_iff.mp hbind) C hCt B hB hBC.2.2
  have hSelected : C ∈ S ∧ (st = .full →
      q.frame.viableTree (voterSet sp A q.frame q.time) = ∅ ∨
        A.targetStamp ⟨B.root, .full⟩ < cut ∨
        ∃ D ∈ q.frame.tree, D.slot = sp.slot q.time ∧
          Extends q.frame ⟨B.root, .full⟩ ⟨D.root, .pending⟩) := by
    by_cases h : q.frame.viableTree (voterSet sp A q.frame q.time) = ∅
    · exact ⟨by simpa only [S, voterDomainSet_eq, h, ite_true] using hCt, fun _ => Or.inl h⟩
    have hSR : S = voterSet sp A q.frame q.time := by simp only [S, voterDomainSet_eq, h, ite_false]
    rcases (voterSet_iff.mp (hSR ▸ hWS)).2 with he | ⟨D, hD, hDs, hWD⟩
    · obtain ⟨hP, hF⟩ := hEarly W (hS hWS) he
      exact ⟨hSR.symm ▸ voterSet_iff.mpr ⟨hCt, Or.inl (hP C hCt hCW)⟩,
        fun hst => Or.inr (Or.inl (hF B hB C hCt hCW (hst ▸ hs)))⟩
    · have hCD := hCW.trans hWD
      refine ⟨hSR.symm ▸ voterSet_iff.mpr ⟨hCt, Or.inr ⟨D, hD, hDs, hCD⟩⟩, ?_⟩
      intro hst
      exact Or.inr (Or.inr ⟨D, hD, hDs,
        (Relation.ReflTransGen.single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hCt, rfl, hst ▸ hs⟩⟩).trans
          (extends_pending_of_anc_sub Set.Subset.rfl hbind hCD)⟩)
  have hCv : C ∈ q.frame.viableTree S :=
    Goldilocks.Frame.mem_viableTree_iff.mpr ⟨hSelected.1, hFB.tail hBC, W, hWS, hWv, hCW⟩
  have hsDomain : dq ⟨B.root, st⟩ := by
    refine (walkDomain_voter_iff hA hq _).mpr ⟨⟨B, hX, rfl,
      Or.inr ⟨fun hst => hready B hB C hCt (hst ▸ hs), Or.inr ⟨C, hCv, hs⟩⟩⟩, ?_, ?_⟩
    · by_cases hst : st = .full
      · rcases hSelected.2 hst with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl (hst.symm ▸ h)))
        · exact Or.inr (Or.inr (Or.inr (hst.symm ▸ h)))
      · exact Or.inr (Or.inl hst)
    · intro D hDt hDs hEq
      have hDB : D = B := hco.1 hDt hB (congrArg Node.root hEq).symm
      subst D
      omega
  cases st with
  | pending => exact hs.2.2.elim
  | full => exact Or.inl hsDomain
  | empty => exact Or.inr hsDomain

open Goldilocks.AC (freeze) in
/-- A pre-freeze viable head supplies its entire line to the recorded voter domain. -/
theorem voter_domain_below_early_head {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j k : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (ha : q.emittedHead = some a) (hs : 0 < a.slot)
    {A : State (Fintype.card V)} (hA : CastState r y j q a A) (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    {W : Beacon (Fintype.card V)} (hW : eraseBlock W ∈ q.frame.viableHeads) (hWs : W.slot < a.slot)
    (hkj : k ≤ j) (hWk : W ∈ (Reads.atCut r y k).node.fg.tree)
    (hkf : let sp := Family.params (Reads.atCut r y j)
      r.2.cutTime k < freeze sp (sp.slot q.time)) :
    ∀ x, Extends q.frame x ⟨W.root, .pending⟩ → dq x := by
  classical
  let sp := Family.params (Reads.atCut r y j)
  obtain ⟨⟨-, hKeep, hEnv, hObs⟩, -, -, -, -, -, hInput, -⟩ := castState_iff.mp hA
  have hjl := (head_cast_sends hv hq ha).1.2.1
  have hWt := hΦ.viableHeads_subset hW
  have hAnc : ∀ B ∈ q.frame.tree, q.frame.Anc B (eraseBlock W) →
      B ∈ voterSet sp A q.frame q.time := by
    intro B hB hBW
    have hKeepFrame := (tally_frame_retained r.2 hv y j hjl q hq).2
    let st := (Reads.atCut r y (j + 1)).node.fg
    have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1
    have hRoot := (Store.accepted_tree _ _ _ _ hr).2.1.1
    obtain ⟨B₀, hB₀, rfl⟩ := hKeepFrame hB
    let Φ : Frame (Fintype.card V) := ⟨st.tree, st.F, ∅⟩
    have hBW' : (eraseFrame Φ).Anc (eraseBlock B₀) (eraseBlock W) := hBW.mono hKeepFrame
    obtain ⟨W₀, hW₀, hEq, hPath⟩ := anc_of_anc_erase (Φ := Φ) hRoot hB₀ hBW'
    have hWpost : W ∈ st.tree := Family.fg_blocks_mono hv y (by omega) hWk
    obtain rfl : W₀ = W := hRoot hW₀ hWpost (root_of_erase hEq)
    have hBk := Family.anc_stored hv y (by omega : k ≤ j + 1) hWk hPath
    exact voterSet_iff.mpr ⟨hB, Or.inl (cast_pending_stamp_of_early_cut hv hjl hkj hBk hkf hKeep)⟩
  have hSub : voterSet sp A q.frame q.time ⊆ voterDomainSet sp A q.frame q.time := by
    rw [voterDomainSet_eq (sp := sp) (A := A) (Φ := q.frame) (t := q.time)]
    split
    · exact fun _ h => (voterSet_iff.mp h).1
    · exact Set.Subset.rfl
  have hV : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ ⟨W.root, .pending⟩ →
      B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) := by
    intro B hB hx
    obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends hΦ.coherent.1 hB hx
    have he : C = eraseBlock W := hΦ.coherent.1 hC hWt hCr
    subst C
    exact ⟨hSub (hAnc B hB hBC), hΦ.rooted.2 B hB,
      eraseBlock W, hSub (hAnc _ hWt .refl), hW, hBC⟩
  have hFull := cast_full_checks_of_early_cut hv hq ha hs hkj hWk hWs
    hKeep hEnv hObs hkf hΦ.coherent.1
  apply dq_on_line hInput hd hΦ.coherent.1 ⟨eraseBlock W, hWt, rfl⟩ hV
  · exact fun B hB h => (hFull B hB h).1
  · exact fun h => (h rfl).elim
  · intro x hx hf
    obtain ⟨B, hB, hBr⟩ := root_of_extends_left ⟨eraseBlock W, hWt, rfl⟩ hx
    have he : x = ⟨B.root, .full⟩ := by cases x; simp_all
    subst x
    exact Or.inr (Or.inl (hFull B hB hx).2.1)
  · intro x hx B hB hb he
    subst x
    exact (hFull B hB hx).2.2 B hB hb rfl

open Goldilocks.AC (ACParams) in
/-- A selected viable beacon needs no binding child to witness its terminal EMPTY node. -/
theorem voter_domain_below_viable_empty {sp : ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    {W : Beacon sp.n} (hW : W ∈ q.frame.viableHeads)
    (hPending : ∀ x, Extends q.frame x ⟨W.root, .pending⟩ → dq x) :
    ∀ x, Extends q.frame x ⟨W.root, .empty⟩ → dq x := by
  intro x hx
  rcases extends_split_cases (by decide : Status.empty ≠ .pending) hx with rfl | hx
  · have hP := (walkDomain_voter_iff hA hd ⟨W.root, .pending⟩).mp (hPending _ .refl)
    obtain ⟨B, hB, hBr, _⟩ := hP.1
    have hBt : B ∈ q.frame.tree := by
      have h := hB.1
      rw [voterDomainSet_eq] at h
      split at h
      · exact h
      · exact (voterSet_iff.mp h).1
    have hBW := hΦ.coherent.1 hBt (hΦ.viableHeads_subset hW) hBr
    subst B
    have hne : Status.empty ≠ .full := by decide
    refine (walkDomain_voter_iff hA hd _).mpr ⟨⟨W, hB, rfl,
      Or.inr ⟨fun h => (hne h).elim, Or.inl hW⟩⟩, Or.inr (Or.inl hne), ?_⟩
    intro _ _ _ h
    cases congrArg Node.status h
  · exact hPending _ hx

open Goldilocks.AC (ACParams) in
/-- A viable block of the cast slot selects its line without pre-freeze block admission.
The FULL receipts are still required at a fresh split. -/
theorem voter_domain_below_current_head {sp : ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    {W : Beacon sp.n} (hW : W ∈ q.frame.viableHeads) (hWs : W.slot = sp.slot q.time)
    (hReady : ∀ B ∈ q.frame.tree, ∀ C ∈ q.frame.tree, ChildBinds B C .full →
      ReadyPayload B A.holds A.sampled id)
    (hFresh : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨W.root, .pending⟩ →
      AC.freshFullReady sp A q.frame (sp.slot q.time) ⟨B.root, .full⟩) :
    ∀ x, Extends q.frame x ⟨W.root, .pending⟩ → dq x := by
  classical
  have hWt := hΦ.viableHeads_subset hW
  have hSelected : ∀ B ∈ q.frame.tree, q.frame.Anc B W →
      B ∈ voterDomainSet sp A q.frame q.time := by
    intro B hB hBW
    rw [voterDomainSet_eq (sp := sp) (A := A) (Φ := q.frame) (t := q.time)]
    split
    · exact hB
    · exact voterSet_iff.mpr ⟨hB, Or.inr ⟨W, hWt, hWs, hBW⟩⟩
  apply dq_on_line hA hd hΦ.coherent.1 ⟨W, hWt, rfl⟩
  · intro B hB hBW
    obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends hΦ.coherent.1 hB hBW
    rw [hΦ.coherent.1 hC hWt hCr] at hBC
    exact ⟨hSelected B hB hBC, hΦ.rooted.2 B hB, W, hSelected W hWt .refl, hW, hBC⟩
  · intro B hB hBW
    have hne : W.root ≠ B.root := by
      intro he
      have hEq := hΦ.coherent.1 hWt hB he
      subst W
      have hb := split_extends (Φ := q.frame) hB .pending .full (fun hn => (hn rfl).elim)
      cases congrArg Node.status (extends_antisymm hΦ.finite hΦ.coherent.1 hBW hb)
    obtain ⟨st, C, hC, hBC, hs, _⟩ := extends_child hΦ.coherent.1 hB hBW hne
    exact hReady B hB C hC ((hs.resolve_left (by decide)).symm ▸ hBC)
  · exact fun h => (h rfl).elim
  · exact fun _ hx _ => Or.inr (Or.inr ⟨W, hWt, hWs, hx⟩)
  · intro x hx B hB hBs he
    subst x
    exact hFresh B hB hx B hB hBs rfl

open FGProjection.RunCuts in
/-- The cast frame has a viable head: an attained maximum-height block is viable and FG
attestation safety places it above the frame's finalized block. -/
theorem cast_viableHeads_nonempty {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hc : CleanRun r)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (ha : q.emittedHead = some a) :
    q.frame.viableHeads.Nonempty := by
  obtain ⟨p, -, -, -, -, -, hf⟩ := cast_call_store hc.1 hq ha
  let st := fgBeforeCall r y j p
  have hr := reachable_fgBeforeCall (r := r) y j p
  obtain ⟨-, -, -, -, -, ⟨W, hW, hWh⟩, -⟩ := Store.cache_invariants _ _ _ _ hr
  have hsub : st.tree ⊆ HeldBlocks r := fun _ h =>
    mem_heldBlocks.mpr ⟨y, j + 1, (fgBeforeCall_tree_bounds (r := r) y j p).2 h⟩
  have hco := held_coherent r hc.1 hc.2 (S := HeldBlocks r) subset_rfl
  have hFW := ProtocolBlocks.F_anc_of_hmax_le_of_safe hr hr hco hsub hsub hmargin
    (fun _ _ ha hb hk => held_atts_not_slashable r hc.1 hsub ha hb hk) hW hWh.ge
  rw [hf]
  exact ⟨eraseBlock W, W, ⟨hW, hFW, Store.isViable_of_hmax_le hWh.ge⟩, rfl⟩

/-- **Cast viability from covered lock lines.** The logged receipt state supplies availability
and the finalized-floor case. The lock trace supplies non-floor anchor coverage in the recorded
domain. The walk itself may be replayed on the presentation state, without identifying its
receipt pools or locks with those of either replay. -/
theorem walk_beacon_viable_or_gate_of_receipts {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hc : CleanRun r)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a) (hs : 0 < a.slot)
    (hLines : let sp := Family.params (Reads.atCut r y j)
      ∃ U, WalkInput sp q false U ∧ ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ U.locks, sp.slot q.time ≤ L.expiry → Extends q.frame aq L.target →
          (∀ x, Extends q.frame x L.target → dq x) ∨
            ∃ B ∈ q.frame.tree, L.target = ⟨B.root, .empty⟩ ∧ L.slot < sp.slot q.time - 1 ∧
              (∃ H : Finset (Fin sp.n), sp.committeeSize ≤ 2 * H.card ∧
                ∀ k ∈ H, ∃ v ∈ q.heads.support, v ∈ q.heads.held ∧ v.signer = k ∧
                  Extends q.frame ⟨B.root, .full⟩ v.target) ∧
              (∀ x, Extends q.frame x ⟨B.root, .pending⟩ → dq x)) :
    let sp := Family.params (Reads.atCut r y j)
    ∀ A, WalkInput sp q false A →
      let H := AC.beacon sp q.frame (AC.walk sp A q.frame q.time false).2.1
      H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
        C.parent = some H.root ∧ C.slot = sp.slot q.time := by
  intro sp A hA
  have hv := hc.1
  have hV := cast_viableHeads_nonempty hc hmargin hq hqa
  obtain ⟨U, hU, hLines⟩ := hLines
  have hD : ∃ aq dq, (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (aq, dq) := ⟨_, _, rfl⟩
  rw [hA] at hD
  obtain ⟨aq, dq, hD⟩ : ∃ aq dq, q.walkDomain = some (aq, dq) := hD
  obtain ⟨R, hR, -, hready, hEarly⟩ := walkHeadReceipts hv hq hqa hs
  have hΦ := deadline_cast_frame_ok hv hq hqa
  obtain ⟨-, -, hslot, -, _⟩ := walkInput_of_head_cast r hv hq hqa
  have hslots : ∀ B ∈ q.frame.tree, B.slot ≤ sp.slot q.time :=
    hslot ▸ cast_frame_slot_le hv hq hqa
  obtain ⟨e, he, -⟩ := cast_event r hv hq hqa
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hKeep := (tally_frame_retained r.2 hv y j hj q hq).2
  have hBind : BoundTree q.frame.tree := by
    have hB := boundTree_erase
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    exact boundTree_iff.mpr fun B hB' C hC => boundTree_iff.mp hB B (hKeep hB') C (hKeep hC)
  apply walk_beacon_viable_or_gate hA hD hΦ.finite hΦ.coherent hslots
  · by_cases hf : aq = ⟨q.frame.F.root, .pending⟩
    · subst aq
      exact ⟨floor_in_voter_domain hR hD hΦ hV
        (fun W hW hw => (hEarly W hW hw).1 _ hΦ.rooted.1 (hΦ.rooted.2 W hW)), Or.inl rfl⟩
    · exact voter_anchor_in_domain_of_lock_lines hU hD hΦ hBind hf (hLines aq dq hD)
  · exact fun _ hB hd hnv hold =>
      older_binding_in_voter_domain hR hD hΦ.coherent hBind hready hEarly hB hd hnv hold

end Consensus.EpbsGoldilocks

end
