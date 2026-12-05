module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.EarlierHead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitReady
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Carrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # Refined ancestry transport and pre-retreat walk replay -/

set_option linter.style.longFile 3200

public section

namespace Consensus.EpbsGoldilocks

open Model

/-- Enlarging the frame tree keeps every binding and status step of a refined path. -/
theorem extends_of_tree_subset {n : Nat} {Φ Ψ : Frame n} (hTree : Φ.tree ⊆ Ψ.tree)
    {x y : Node} (h : Extends Φ x y) : Extends Ψ x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hRoot, hSplit | ⟨hPending, C, hC, hChild, hBind⟩⟩ := he
    · exact ih.tail ⟨B, hTree hB, hRoot, Or.inl hSplit⟩
    · exact ih.tail ⟨B, hTree hB, hRoot, Or.inr ⟨hPending, C, hTree hC, hChild, hBind⟩⟩

/-- A path in an honest cut's FG frame witnesses run ancestry with the same refined endpoints.
It remains a witness even if a later frame prunes the blocks on that path. -/
theorem runExtends_of_honestCut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : HonestCut r v i) {x y : Node}
    (h : Extends (Goldilocks.Node.frame (Reads.atCut r v i).node) x y) : RunExtends r x y := by
  let L := Reads.atCut r v i
  have hmono := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hSeen : ∀ B ∈ L.node.fg.tree, B ∈ HonestBlocks r := by
    intro B hB
    exact ⟨v, i, r.2.cutTime i, hi.1, hmono 0 i (Nat.zero_le _) hi.1,
      fun k hk => hmono (k + 1) i hk hi.1, hi.2, hB⟩
  have hFrame : (Goldilocks.Node.frame L.node).tree ⊆ HonestBlocks r :=
    fun _ hB => hSeen _ hB.1
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hF : L.node.fg.F ∈ L.node.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  exact ⟨L.node.fg.F, hSeen _ hF, extends_of_tree_subset hFrame h⟩

private theorem headWalk_tip {n : Nat} {Φ : Frame n} (a : Node) (s : Nat)
    (H V : Declaration n Node) (P : Beacon n → PtcCount n) (dom : Node → Prop)
    (held : Envelope n → Prop) (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree)
    (hi : s ≤ B.slot → i = .pending) :
    let x := headWalk Φ a s H P V dom held id fuel B i
    ∃ C ∈ Φ.tree, C.root = x.root ∧ (s ≤ C.slot → x.status = .pending) := by
  classical
  have stop (B : Beacon n) (i : Status) (hs : s ≤ B.slot) (hi : i = .pending) :
      (if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i) = .pending := by
    rw [ite_eq_left hi, chooseStatus, ite_eq_left hs]
  induction fuel generalizing B i with
  | zero =>
    rw [headWalk]
    exact ⟨B, hB, rfl, fun hs => stop B i hs (hi hs)⟩
  | succ k ih =>
    have hstop := fun hs => stop B i hs (hi hs)
    rw [headWalk]
    dsimp only
    generalize (if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i) = st
      at hstop ⊢
    split
    · rename_i h
      exact ih h.choose .pending h.choose_spec.1.1 (fun _ => rfl)
    · exact ⟨B, hB, rfl, hstop⟩

/-- A voter walk that reaches a current-slot beacon stops at its PENDING node if its
anchor is on the path to the beacon and the frame has no later-slot beacons. This is
about the raw walk result, not the HEAD target after sampling retreat. -/
theorem walk_eq_pending_of_reaches {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {Q : Beacon sp.n} (hQ : Q ∈ Φ.tree) (hs : Q.slot = sp.slot t)
    (hSlots : ∀ B ∈ Φ.tree, B.slot ≤ Q.slot)
    (hAnchor : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → Extends Φ a ⟨Q.root, .pending⟩)
    (hReach : Extends Φ ⟨Q.root, .pending⟩ (AC.walk sp A Φ t false).2.1) :
    (AC.walk sp A Φ t false).2.1 = ⟨Q.root, .pending⟩ := by
  classical
  unfold AC.walk at hAnchor hReach ⊢
  dsimp only at hAnchor hReach ⊢
  obtain ha := hAnchor _ _ rfl
  generalize AC.unlock sp A Φ t _ _ = U at ha hReach ⊢
  let a := AC.anchor sp U Φ t
  let B := AC.beacon sp Φ a
  have ⟨hB, hBa⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) (h := AC.anchor_root (A := U) (t := t) hF)
  have ha' : Extends Φ ⟨B.root, a.status⟩ ⟨Q.root, .pending⟩ := by
    rw [hBa]; exact ha
  have same {C : Beacon sp.n} (hC : C ∈ Φ.tree) {x : Node} (hx : x.root = C.root)
      (hpath : Extends Φ ⟨Q.root, .pending⟩ x) : C.root = Q.root := by
    by_contra hCQ
    obtain ⟨_, D, hD, hQD, -, hDx⟩ := extends_child hRoot hQ hpath (hx ▸ hCQ)
    obtain ⟨E, hE, -, hDE⟩ := slot_le_of_extends hRoot hDx hD rfl
    exact (hQD.2.1.trans_le hDE).not_ge (hSlots E hE)
  have hi : sp.slot t ≤ B.slot → a.status = .pending := by
    intro hBs
    have hBQ : Q.root = B.root := by
      by_contra hne
      obtain ⟨_, D, hD, hBD, -, hDQ⟩ := extends_child hRoot hB ha' hne
      obtain ⟨E, hE, -, hDE⟩ := slot_le_of_extends hRoot hDQ hD rfl
      exact (hBD.2.1.trans_le hDE).not_ge ((hSlots E hE).trans (hs.le.trans hBs))
    by_contra hp
    have he : Extends Φ ⟨Q.root, .pending⟩ ⟨B.root, a.status⟩ :=
      .single ⟨Q, hQ, rfl, Or.inl ⟨rfl, hBQ.symm, hp⟩⟩
    exact hp (congrArg Node.status (extends_antisymm hTree hRoot ha' he))
  obtain ⟨C, hC, hCx, hPending⟩ := headWalk_tip a _ _ _ _ _ _ _ B a.status hB hi
  have hCQ := same hC hCx.symm hReach
  have hCeq := hRoot hC hQ hCQ
  subst C
  exact (Node.mk.injEq ..).mpr ⟨hCx.symm, hPending hs.ge⟩

private theorem headWalk_reaches_best {n : Nat} {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a : Node} {s : Nat}
    {V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {Q : Beacon n} (hQ : Q ∈ Φ.tree)
    {checkpoint : Node} (hCheckpoint : Extends Φ checkpoint ⟨Q.root, .pending⟩)
    (hStep : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ a ⟨B.root, st⟩ →
      Extends Φ checkpoint ⟨B.root, st⟩ →
      Extends Φ ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
      let gate (D : Beacon n) := B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D
      (a ≠ ⟨B.root, st⟩ → chooseStatus Φ a s B V (P B) dom held id V = st) ∧
      (dom ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → dom ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ C.root ≤ D.root))
    (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree)
    (hPrefix : Extends Φ a ⟨B.root, i⟩)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨Q.root, .pending⟩)
    (hfuel : Confirmation.rank Φ ⟨Q.root, .pending⟩ ≤ Confirmation.rank Φ ⟨B.root, i⟩ + 2*fuel)
    (hReach : Extends Φ checkpoint (headWalk Φ a s V P V dom held id fuel B i)) :
    Extends Φ ⟨Q.root, .pending⟩ (headWalk Φ a s V P V dom held id fuel B i) := by
  classical
  induction fuel generalizing B i with
  | zero =>
    have he : (⟨B.root, i⟩ : Node) = ⟨Q.root, .pending⟩ := by
      by_contra hn
      have := rank_lt_of_extends hTree hRoot hpath hn
      omega
    rw [← he]
    exact headWalk_extends a s V V P dom held 0 B i hB
  | succ k ih =>
    by_cases hr : Q.root = B.root
    · have he : (⟨B.root, i⟩ : Node) = ⟨Q.root, .pending⟩ := by
        by_cases hi : i = .pending
        · exact (Node.mk.injEq ..).mpr ⟨hr.symm, hi⟩
        · exact extends_antisymm hTree hRoot hpath
            (.single ⟨Q, hQ, rfl, Or.inl ⟨rfl, hr.symm, hi⟩⟩)
      rw [← he]
      exact headWalk_extends a s V V P dom held _ B i hB
    obtain ⟨st, C, hC, hbind, hist, hCQ⟩ := extends_child hRoot hB hpath hr
    have hBi : Extends Φ ⟨B.root, i⟩ ⟨B.root, st⟩ :=
      split_extends hB _ _ (fun h => hist.resolve_left h |>.symm)
    have hBC : Extends Φ ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
      .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩
    have next := ih C .pending hC (hPrefix.trans (hBi.trans hBC)) hCQ (by
      have hne : (⟨B.root, st⟩ : Node) ≠ ⟨C.root, .pending⟩ := by
        intro h
        rw [((Node.mk.injEq ..).mp h).2] at hbind
        exact hbind.2.2
      have h₁ := rank_lt_of_extends hTree hRoot hBC hne
      have h₂ : Confirmation.rank Φ ⟨B.root, i⟩ ≤ Confirmation.rank Φ ⟨B.root, st⟩ := by
        by_cases h : (⟨B.root, i⟩ : Node) = ⟨B.root, st⟩
        · rw [h]
        · exact (rank_lt_of_extends hTree hRoot hBi h).le
      have h₃ := rank_pending_even (Φ := Φ) Q
      have h₄ := rank_pending_even (Φ := Φ) C
      omega)
    by_cases hReplay : Extends Φ checkpoint ⟨B.root, st⟩
    swap
    -- Before the checkpoint, the actual walk must take its binding child.
    · have hCr : Extends Φ ⟨C.root, .pending⟩ checkpoint := by
        have hBr := (extends_total hRoot hCheckpoint (hBC.trans hCQ)).resolve_left hReplay
        rcases hBr.cases_head with he | ⟨x, ⟨D, hD, hDr, hs | ⟨hx, E, hE, hEr, hDE⟩⟩, hxr⟩
        · exact (hReplay (he ▸ .refl)).elim
        · have hb := hbind.2.2
          have hp : st = .pending := hs.1
          rw [hp] at hb
          exact hb.elim
        · obtain rfl := hRoot hD hB hDr
          have he : x = ⟨E.root, .pending⟩ := (Node.mk.injEq ..).mpr ⟨hEr.symm, hx⟩
          subst x
          obtain rfl := child_unique hRoot hB hE hC hDE hbind (hxr.trans hCheckpoint) hCQ
          exact hxr
      revert hReach
      rw [headWalk]
      dsimp only
      generalize (if i = .pending then chooseStatus Φ a s B V (P B) dom held id V else i) = actual
      split
      · rename_i h
        intro hReach
        have hE := h.choose_spec.1
        have hEt := headWalk_extends a s V V P dom held k h.choose .pending hE.1
        obtain he := child_unique hRoot hB hE.1 hC hE.2.2.1 hbind hEt (hCr.trans hReach)
        rw [he] at hReach ⊢
        exact next hReach
      · intro hReach
        obtain ⟨D, hD, hDr, hCD⟩ := slot_le_of_extends hRoot (hCr.trans hReach) hC rfl
        exact (hbind.2.1.not_ge ((hRoot hD hB hDr) ▸ hCD)).elim
    obtain ⟨hStatus, ⟨hDom, hGate⟩, hBest⟩ :=
      hStep B C st hB hC hbind (hPrefix.trans hBi) hReplay hCQ
    have hst : (if i = .pending then chooseStatus Φ a s B V (P B) dom held id V else i) = st := by
      rcases hist with hi | hi
      · rw [ite_eq_left hi]
        apply hStatus
        intro he
        have hI := extends_antisymm hTree hRoot hBi (he ▸ hPrefix)
        have hb := hbind.2.2
        rw [← ((Node.mk.injEq ..).mp hI).2, hi] at hb
        exact hb
      · have hn : i ≠ .pending := by
          intro hp
          rw [← hi, hp] at hbind
          exact hbind.2.2
        rw [ite_eq_right hn, hi]
    let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    let eligible (D : Beacon n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds B D st ∧
      (B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D)
    have hCe : eligible C := ⟨hC, hDom, hbind, hGate⟩
    have hex : ∃ X, eligible X ∧ ∀ D, eligible D → score D < score X ∨
        (score D = score X ∧ X.root ≤ D.root) :=
      ⟨C, hCe, fun D hD => hBest D hD.1 hD.2.2.1 hD.2.1 hD.2.2.2⟩
    revert hReach
    rw [headWalk]
    simp only [hst]
    let tail := if h : ∃ X, eligible X ∧ ∀ D, eligible D → score D < score X ∨
        (score D = score X ∧ X.root ≤ D.root) then
      headWalk Φ a s V P V dom held id k h.choose .pending else ⟨B.root, st⟩
    change Extends Φ checkpoint tail → Extends Φ ⟨Q.root, .pending⟩ tail
    dsimp only [tail]
    rw [dite_eq_left hex]
    have hXe := hex.choose_spec.1
    have hCX : score hex.choose < score C ∨
        (score hex.choose = score C ∧ C.root ≤ hex.choose.root) :=
      hBest _ hXe.1 hXe.2.2.1 hXe.2.1 hXe.2.2.2
    have hXC : hex.choose = C := by
      rcases hex.choose_spec.2 C hCe with hlt | ⟨heq, hle⟩ <;>
        rcases hCX with hh | ⟨hh, hroot⟩
      · exact (lt_asymm hlt hh).elim
      · exact (hlt.ne hh.symm).elim
      · exact (hh.ne heq.symm).elim
      · exact hRoot hXe.1 hC (le_antisymm hle hroot)
    rw [hXC]
    exact next

theorem walk_eq_pending_of_checkpoint {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {Q : Beacon sp.n} (hQ : Q ∈ Φ.tree) (hs : Q.slot = sp.slot t)
    (hSlots : ∀ B ∈ Φ.tree, B.slot ≤ Q.slot)
    (hAnchor : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → Extends Φ a ⟨Q.root, .pending⟩)
    (checkpoint : Node → Node)
    (hCheckpoint : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → Extends Φ (checkpoint a) ⟨Q.root, .pending⟩ ∧
        Extends Φ (checkpoint a) (AC.walk sp A Φ t false).2.1)
    (hStep : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
        Extends Φ a ⟨B.root, st⟩ → Extends Φ (checkpoint a) ⟨B.root, st⟩ →
        Extends Φ ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
        let V := AC.views sp A Φ t false
        let score (D : Beacon sp.n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
        let gate (D : Beacon sp.n) := B ∉ Φ.viableHeads ∨ D.slot = Q.slot ∨
          V.participants.card < 2 * score D
        (a ≠ ⟨B.root, st⟩ →
          chooseStatus Φ a Q.slot B V (AC.splitCount sp A Φ Q.slot false B) d A.holds id V = st) ∧
        (d ⟨C.root, .pending⟩ ∧ gate C) ∧
        ∀ D ∈ Φ.tree, ChildBinds B D st → d ⟨D.root, .pending⟩ → gate D →
          score D < score C ∨ (score D = score C ∧ C.root ≤ D.root)) :
    (AC.walk sp A Φ t false).2.1 = ⟨Q.root, .pending⟩ := by
  refine walk_eq_pending_of_reaches hTree hRoot hF hQ hs hSlots hAnchor ?_
  classical
  unfold AC.walk at hAnchor hCheckpoint hStep ⊢
  dsimp only at hAnchor hCheckpoint hStep ⊢
  obtain ha := hAnchor _ _ rfl
  obtain ⟨hc, hr⟩ := hCheckpoint _ _ rfl
  obtain hstep := hStep _ _ rfl
  generalize AC.unlock sp A Φ t _ _ = U at ha hc hr hstep ⊢
  rw [← hs] at hr hstep ⊢
  have ⟨hB, hBa⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) (h := AC.anchor_root (A := U) (t := t) hF)
  refine headWalk_reaches_best hTree hRoot hQ hc hstep _ _ _ hB ?_ ?_ ?_ hr
  · rw [hBa]
  · rw [hBa]; exact ha
  · have hc : {B ∈ Φ.tree | Extends Φ ⟨B.root, .pending⟩ ⟨Q.root, .pending⟩}.ncard ≤ Φ.tree.ncard :=
      Set.ncard_le_ncard Set.inter_subset_left hTree
    simp only [Confirmation.rank, ↓reduceIte] at hc ⊢
    omega

theorem recorded_anchor_extends {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {mode : Bool} (hF : Φ.F ∈ Φ.tree) {a d}
    (hd : (AC.walk sp A Φ t mode).1.tallies.head?.bind Tally.walkDomain = some (a, d)) :
    Extends Φ a (AC.walk sp A Φ t mode).2.1 := by
  classical
  unfold AC.walk at hd ⊢
  dsimp only at hd ⊢
  simp only [Bool.false_eq_true, ite_false] at hd ⊢
  obtain rfl := (Prod.mk.inj (Option.some.inj hd)).1.symm
  generalize AC.unlock sp A Φ t (AC.views sp A Φ t mode) = U
  have ⟨hB, hBa⟩ := AC.beacon_spec (h := AC.anchor_root (A := U) (t := t) hF)
  have he : (⟨(AC.beacon sp Φ (AC.anchor sp U Φ t)).root, (AC.anchor sp U Φ t).status⟩ : Node) =
      AC.anchor sp U Φ t := by rw [hBa]
  nth_rw 1 [← he]
  exact headWalk_extends _ _ _ _ _ _ _ _ _ _ hB

/-- Replay the raw cast walk from its recorded anchor along the proposal's refined line. -/
theorem walk_eq_pending_of_line {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {Q : Beacon sp.n} (hQ : Q ∈ Φ.tree) (hs : Q.slot = sp.slot t)
    (hSlots : ∀ B ∈ Φ.tree, B.slot ≤ Q.slot)
    (hAnchor : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → Extends Φ a ⟨Q.root, .pending⟩)
    (hStep : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
        Extends Φ a ⟨B.root, st⟩ →
        Extends Φ ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
        let V := AC.views sp A Φ t false
        let score (D : Beacon sp.n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
        let gate (D : Beacon sp.n) := B ∉ Φ.viableHeads ∨ D.slot = Q.slot ∨
          V.participants.card < 2 * score D
        chooseStatus Φ a Q.slot B V (AC.splitCount sp A Φ Q.slot false B) d A.holds id V = st ∧
        (d ⟨C.root, .pending⟩ ∧ gate C) ∧
        ∀ D ∈ Φ.tree, ChildBinds B D st → d ⟨D.root, .pending⟩ → gate D →
          score D < score C ∨ (score D = score C ∧ C.root ≤ D.root)) :
    (AC.walk sp A Φ t false).2.1 = ⟨Q.root, .pending⟩ := by
  refine walk_eq_pending_of_checkpoint hTree hRoot hF hQ hs hSlots hAnchor id ?_ ?_
  · intro a d hd
    exact ⟨hAnchor a d hd, recorded_anchor_extends hF hd⟩
  · intro a d hd B C st hB hC hb ha _ hc
    obtain ⟨hsplit, hchild⟩ := hStep a d hd B C st hB hC hb ha hc
    exact ⟨fun _ => hsplit, hchild⟩

/-- A FULL node on the line to the unique current proposal passes the fresh gate. If it
is fresh, the proposal must be its first binding child; no receipt must predate freeze. -/
theorem freshFullReady_of_uniqueProposal_line {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {B Q : Beacon sp.n}
    (hRoot : Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree) (hB : B ∈ Φ.tree)
    (hQ : AC.uniqueProposal sp A Φ s Q)
    (hpath : Extends Φ ⟨B.root, .full⟩ ⟨Q.root, .pending⟩) :
    AC.freshFullReady sp A Φ s ⟨B.root, .full⟩ := by
  intro D hD hDs hEq
  have hBD : B = D := hRoot hB hD ((Node.mk.injEq ..).mp hEq).1
  subst D
  have hQs := hQ.2.1
  have hne : Q.root ≠ B.root := by
    intro he
    have := congrArg Goldilocks.Block.slot (hRoot hQ.1 hB he)
    omega
  obtain ⟨st, C, hC, hBC, hst, hCQ⟩ := extends_child hRoot hB hpath hne
  have hst' : Status.full = st := hst.resolve_left (by decide)
  subst st
  have hCs : s ≤ C.slot := by
    have := hBC.2.1
    omega
  have hCQ' : Q.root = C.root := by
    by_contra hn
    obtain ⟨_, E, hE, hCE, -, hEQ⟩ := extends_child hRoot hC hCQ hn
    obtain ⟨X, hX, hx, hEX⟩ := slot_le_of_extends hRoot hEQ hE rfl
    have hXQ := congrArg Goldilocks.Block.slot (hRoot hX hQ.1 hx)
    have := hCE.2.1
    omega
  obtain rfl := hRoot hQ.1 hC hCQ'
  exact Or.inl ⟨Q, hQ, hBC⟩

/-- A frozen viable witness and local FULL readiness put the proposal line in the
recorded domain of the same cast input. -/
theorem cast_domain_of_proposal_line {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {aq dq} (hd : q.walkDomain = some (aq, dq))
    (hTree : q.frame.tree.Finite) (hRoot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    (hF : q.frame.F ∈ q.frame.tree) {Q : Beacon sp.n}
    (hQ : AC.uniqueProposal sp A q.frame (sp.slot q.time) Q)
    (hReady : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id)
    (hViable : ∃ W ∈ q.frame.viableHeads, W ∈ q.frame.tree ∧ q.frame.Anc Q W ∧
      (A.targetStamp ⟨W.root, .pending⟩ < Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc W C)) :
    ∀ x, Extends q.frame ⟨q.frame.F.root, .pending⟩ x →
      Extends q.frame x ⟨Q.root, .pending⟩ → dq x := by
  obtain ⟨W, hWV, hW, hQW, hStamp⟩ := hViable
  refine AC.walkDomain_of_line (A := A) (t := q.time) (b := Q) hTree hRoot hF hQ.1 ?_ ?_ aq dq ?_
  · intro B hB hFB hBQ
    exact Goldilocks.Frame.mem_viableTree_iff.mpr
      ⟨⟨hB, Or.inr ⟨Q, hQ.1, hQ.2.1, hBQ⟩⟩, hFB, W, ⟨hW, hStamp⟩, hWV, hBQ.trans hQW⟩
  · intro B hB hPath
    exact ⟨hReady B hB hPath, Or.inr ⟨Q, hQ.1, hQ.2.1, hPath⟩,
      freshFullReady_of_uniqueProposal_line hRoot hB hQ hPath⟩
  · unfold WalkInput at hA
    simpa only [hA, List.head?_cons, Option.bind_some] using hd

/-- A FULL ancestor sampled by the honest proposer is available at the proposal time.
Apply the service at that time, not at the original sample time or at the last wake. -/
theorem sample_before_deadline_of_proposed_full_ancestor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} (hr : HealthyRun r g)
    {i : Nat} {B Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hk : q.kind = .proposer) (hB : B ∈ q.frame.tree)
    (hpath : Extends q.frame ⟨B.root, .full⟩ ⟨Q.parent.getD ep.genesisRoot,
      if Q.acPayload.parentPayload.isSome then .full else .empty⟩)
    {y : V} {P : Envelope (Fintype.card V)} (hP : P.Binds B id) {w e₀ : Time} (hw : 0 ≤ w)
    (hwT : w ≤ slotStart r Q.slot)
    (hheld : (P, e₀) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes)
    (hfirst : ∀ τ, (P, τ) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes → e₀ ≤ τ)
    (he₀ : e₀ ≤ slotStart r Q.slot + r.1.ΔAC - 1)
    (hH : slotStart r Q.slot + r.1.ΔAC ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (slotStart r Q.slot + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed y w (slotStart r Q.slot + r.1.ΔAC)) :
    ∃ j ≤ r.2.events.length, r.2.cutTime j < slotStart r Q.slot + r.1.ΔAC ∧
      (P, e₀) ∈ (Reads.atCut r y j).node.ac.envelopes ∧
      ∃ receipt ≤ r.2.cutTime j,
        (payloadId B, receipt) ∈ Reads.samples (Reads.atCut r y j).node.ac := by
  obtain ⟨avail, hadm⟩ := hr.2.1
  obtain ⟨τ, hτ⟩ := proposed_full_ancestor_sample hQ.1 hpos q hq hk hB hpath
  have hon : r.2.point.HonestAt (r.2.key Q.proposer) (slotStart r Q.slot) := by
    intro hf
    exact hQ.2 (r.2.point.faultyAt_mono (le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have hav : avail (payloadId B) (slotStart r Q.slot) :=
    proposal_sample_available hr.1.1 hQ.1 hadm hon hτ
  have hmax := max_eq_left hwT
  obtain ⟨j, hj, -, hjd, hjP, hsample⟩ := sample_before_of_service hadm.2.2.1 hP hav hw
    hheld hfirst (hmax.symm ▸ he₀) (hmax.symm ▸ hH) (hmax.symm ▸ hy) (hmax.symm ▸ hAwake)
  exact ⟨j, hj, hmax ▸ hjd, hjP, hsample⟩

/-- A binding envelope received before the deadline enables sampling of the proposer's
FULL ancestor. Both witnesses are in the cut before the deadline cast, not just its post-state. -/
theorem fullAncestor_ready_before_deadline {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} (hr : HealthyRun r g)
    {i k : Nat} {B Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hk : q.kind = .proposer) (hB : B ∈ q.frame.tree)
    (hpath : Extends q.frame ⟨B.root, .full⟩ ⟨Q.parent.getD ep.genesisRoot,
      if Q.acPayload.parentPayload.isSome then .full else .empty⟩)
    {y : V} {P : Envelope (Fintype.card V)} (hP : P.Binds B id) {w u : Time} (hw : 0 ≤ w)
    (hwT : w ≤ slotStart r Q.slot)
    (hlen : k < r.2.events.length) (ht : evtTime r k = slotStart r Q.slot + r.1.ΔAC)
    (hu : u < evtTime r k) (hEnv : (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes)
    (hH : slotStart r Q.slot + r.1.ΔAC ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (slotStart r Q.slot + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed y w (slotStart r Q.slot + r.1.ΔAC)) :
    let A := (Reads.atCut r y k).node.ac
    ReadyPayload B A.holds (fun E => ∃ τ < evtTime r k,
      (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  have hv := hr.1.1
  let es := (Reads.atCut r y r.2.events.length).node.ac.envelopes
  have hu' : (P, u) ∈ es := envelope_mono r.2 hv y hlen.le le_rfl hEnv
  let candidates := es.toFinset.filter (fun e : Envelope (Fintype.card V) × Time => e.1 = P)
  obtain ⟨⟨E, e₀⟩, he, hmin⟩ := candidates.exists_min_image Prod.snd
    ⟨(P, u), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu', rfl⟩⟩
  obtain ⟨hheld, rfl⟩ := Finset.mem_filter.mp he
  have hfirst : ∀ τ, (E, τ) ∈ es → e₀ ≤ τ := fun τ hτ =>
    hmin (E, τ) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, rfl⟩)
  have he₀ : e₀ ≤ slotStart r Q.slot + r.1.ΔAC - 1 := by
    rw [ht] at hu
    exact (hfirst u hu').trans (Int.le_sub_one_of_lt hu)
  obtain ⟨j, hj, hjt, -, τ, hτ, hobs⟩ := sample_before_deadline_of_proposed_full_ancestor
    hr hQ hpos hq hk hB hpath hP hw hwT (List.mem_toFinset.mp hheld) hfirst he₀ hH hy hAwake
  have hcut : r.2.cutTime (k + 1) = evtTime r k := by
    have hevent := List.getElem?_eq_getElem hlen
    simp only [Run.cutTime, evtTime, hevent]
  have hjk : j ≤ k := by
    by_contra hn
    have hle := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (k + 1) j (by omega) hj
    change r.2.cutTime (k + 1) ≤ r.2.cutTime j at hle
    rw [hcut, ht] at hle
    exact hjt.not_ge hle
  have ⟨_, hs, hroot, hp⟩ := hP
  refine ⟨E, ⟨u, hEnv⟩, hP, τ, ht.symm ▸ hτ.trans_lt hjt, ?_⟩
  have hm : (payloadId B, τ) ∈ (Reads.atCut r y k).node.ac.observations :=
    samples_mono r.2 y hjk hobs
  simpa only [Reads.samples, payloadId, ← hs, ← hroot, ← hp, id_eq] using hm

set_option backward.isDefEq.respectTransparency false in
private theorem recordOwn_tick_fg {ep : EpbsParams} {p : Model.Public}
    (L : Family.Local ep p) (hTick : L.atTick = true) (o : Wire.Object p.n) (ds)
    (ho : (∃ m, o.msg = .data (.ac m)) ∨ Wire.Forwarding o) :
    (Family.recordOwn L o ds).node.fg = L.node.fg ∧ (Family.recordOwn L o ds).atTick = true := by
  classical
  let R := Family.noteProposals L [o] ds
  let U := Family.ingest R o ds
  have hi : U.node.fg = L.node.fg ∧ U.atTick = true := by
    rcases ho with ⟨m, hm⟩ | hf
    · unfold U Family.ingest
      by_cases h₁ : Wire.Forwarding o
      · rw [ite_eq_left h₁]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₁]
      by_cases h₂ : o ∈ R.seen
      · rw [ite_eq_left h₂]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₂]
      by_cases h₃ : Family.futureSlot R o
      · rw [ite_eq_left h₃]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₃]
      by_cases h₄ : Family.missingDependency R o
      · rw [ite_eq_left h₄]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₄, hm]
      dsimp only
      by_cases ha : Wire.authentic o m
      · rw [ite_eq_left ha]; exact ⟨rfl, hTick⟩
      · rw [ite_eq_right ha]; exact ⟨rfl, hTick⟩
    · unfold U Family.ingest
      rw [ite_eq_left hf]
      exact ⟨rfl, hTick⟩
  have hU : (Family.release U).node.fg = L.node.fg ∧ (Family.release U).atTick = true := by
    unfold Family.release
    constructor <;> dsimp only <;> split
    all_goals first | exact hi.1 | exact hi.2
  let S := Family.release U
  have hretry : Family.retry (if L.atTick then 0 else S.pending.length) S = S := by
    rw [hTick]; rfl
  unfold Family.recordOwn
  dsimp only
  rw [hretry]
  by_cases hx : ∃ e, o.msg = .data (.ac (.envelope e))
  · obtain ⟨e, he⟩ := hx
    rw [he]
    dsimp only
    by_cases h : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
        (∃ B u, (B, u) ∈ S.node.ac.blocks ∧ e.Binds B id)
    · rw [ite_eq_left h, hTick]
      exact hU
    · rw [ite_eq_right h]
      exact hU
  · obtain ⟨m, hm⟩ | ⟨t, hm | ⟨m, hm⟩⟩ := ho
    · rw [hm]
      cases m <;> first | exact hU | exact (hx ⟨_, hm⟩).elim
    · rw [hm]; exact hU
    · rw [hm]; exact hU

set_option backward.isDefEq.respectTransparency false in
/-- The proposal reads the FG store at the pre-event cut: the first tick duty only
flushes AC messages and wrappers, and recording those does not admit a block. -/
theorem proposalRead_fg_eq_atCut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} (r : (epbsSystem ep V).Run) (v : V) (i s : Nat) :
    (proposalRead ep r i v (slotStart r (s + 1))).node.fg =
      (Reads.atCut r v i).node.fg := by
  let t := slotStart r (s + 1)
  let nd := r.2.stateBefore i v
  let P := (protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t)
  have hs : (Family.params P).slot t = s + 1 := Family.slot_slotStart P s
  have hts : t = (Family.params P).ts ((Family.params P).slot t) := by rw [hs]; rfl
  have hem := AC.tick_slotStart (eraseState P.node.ac)
    (eraseFrame (Goldilocks.Node.frame P.node)) P.key hts
  change (r.2.dutyStep v ⟨P, nd.seen⟩ (.tick t)).1.st.node.fg = nd.st.node.fg
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  by_cases hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role (.tick t))
  · rw [ite_eq_left hsel]
    suffices h : (let U := (releaseAll (RunProto r) r.2.hash (r.2.ownKey v)
          ⟨(Family.act P (.tick t)).1, nd.seen⟩
          (r.2.signedCandidate v (.tick t) (Family.act P (.tick t)).2)).1.st
        U.node.fg = nd.st.node.fg ∧ U.atTick = true) from h.1
    refine releaseAll_invariant (P := RunProto r) (fun U : Family.Local ep (pubOf r.1) =>
      U.node.fg = nd.st.node.fg ∧ U.atTick = true) _ _ _ _ ?_ ?_
    · intro L o ds ho hL
      have ho' := releaseAll_subset (P := RunProto r) _ _ _ _ o ho
      unfold Run.signedCandidate at ho'
      split at ho' <;> try contradiction
      obtain ⟨⟨m, parts⟩, hc, he⟩ := List.mem_filterMap.mp ho'
      dsimp only at he
      split at he <;> try contradiction
      cases he
      let x : Wire.Object (Fintype.card V) :=
        .mk (.signed (r.2.ownKey v) ((RunProto r).candidateRole (.tick t) m)) m parts
      have hm : (∃ a, x.msg = .data (.ac a)) ∨ Wire.Forwarding x := by
        rcases List.mem_append.mp hc with hc | hc
        · left
          change (m, parts) ∈ P.outbox ++ _ at hc
          rcases List.mem_append.mp hc with hc | hc
          · exact (Family.outboxAC_iff _).mp (Family.outboxAC_atCut r v i) _ hc
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
            change (m, parts) ∈ List.map _ (AC.tick (Family.params P) (eraseState P.node.ac)
              (eraseFrame (Goldilocks.Node.frame P.node)) t P.key).2 at hc
            rw [hem] at hc
            cases hc
        · right
          obtain ⟨f, -, hf⟩ := List.mem_map.mp hc
          obtain ⟨tm, hf'⟩ := Family.forwardCandidate_msg f
          exact ⟨tm, hf'.imp ((congrArg Prod.fst hf).symm.trans) fun ⟨a, ha⟩ =>
            ⟨a, (congrArg Prod.fst hf).symm.trans ha⟩⟩
      have h := recordOwn_tick_fg L hL.2 x ds hm
      exact ⟨h.1.trans hL.1, h.2⟩
    · exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hsel]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- A FULL ancestor of the proposed parent has an exact binding envelope at the proposal
duty, so the carrier theorem backs it in the released proposal. For a strict ancestor,
the first refined edge is a stored FULL-binding child; its admission supplies the envelope. -/
theorem proposal_carries_fullAncestor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {i : Nat} {C B : Beacon (Fintype.card V)}
    (hv : (epbsSystem ep V).Valid r) (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (hB : B ∈ q.frame.tree)
    (hext : Extends q.frame ⟨B.root, .full⟩ ⟨C.parent.getD ep.genesisRoot,
      if C.acPayload.parentPayload.isSome then .full else .empty⟩) :
    ∃ o ∈ r.2.releasesAt i, SignedProposal ep r o C ∧
      ∃ E, Wire.backed o.parts (.envelope E) ∧ E.Binds B id ∧
        (proposalRead ep r i (r.2.key C.proposer) (slotStart r C.slot)).node.ac.holds E := by
  let L := proposalRead ep r i (r.2.key C.proposer) (slotStart r C.slot)
  obtain ⟨_, q', _, hwalk, _, huniq, hparent, hheader, _, hreach⟩ := proposed_walk_read hC hpos
  let w := AC.walk (Family.params L) (eraseState L.node.ac)
    (eraseFrame (Goldilocks.Node.frame L.node)) (slotStart r C.slot) true
  change C.parent = some w.2.2.head.root at hparent
  change C.acPayload.parentPayload =
    (if w.2.1.status = .full then some w.2.2.head.acPayload.bid.digest else none) at hheader
  have he := huniq q hq hk
  subst q
  have hd := proposer_tally_domain _ _ _ _ hwalk
  rw [hd.1] at hB hext
  have unique := erased_frame_root_unique L
  obtain ⟨o, ho, hs, hback⟩ := proposal_carries_held hv hC hpos
  refine ⟨o, ho, hs, ?_⟩
  suffices h : ∃ E, L.node.ac.holds E ∧ E.Binds B id by
    obtain ⟨E, hE, hbind⟩ := h
    exact ⟨E, hback E hE, hbind, hE⟩
  rcases hext.cases_head with heq | ⟨c, hedge, -⟩
  · have hroot := congrArg Node.root heq
    have hstat := congrArg Node.status heq
    dsimp only at hroot hstat
    have hsome : C.acPayload.parentPayload.isSome := by
      by_contra hn
      rw [ite_eq_right hn] at hstat
      cases hstat
    rw [hheader] at hsome
    have hfull : w.2.1.status = .full := by
      by_contra hn
      rw [ite_eq_right hn] at hsome
      cases hsome
    have hdom : AC.domain (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (eraseFrame (Goldilocks.Node.frame L.node)).tree
        w.2.1 := proposal_full_in_domain _ _ _ _ hfull
    obtain ⟨X, hX, hXr, hrest⟩ := hdom
    obtain ⟨E, hE, hb, -⟩ := (hrest.resolve_left (by rw [hfull]; exact Status.noConfusion)).1 hfull
    have hhead : w.2.2.head = X := by
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      change AC.beacon (Family.params L) Φ w.2.1 = X
      have h : ∃ D ∈ Φ.tree, D.root = w.2.1.root := ⟨X, hX.1, hXr⟩
      rw [AC.beacon, dite_eq_left h]
      exact unique _ h.choose_spec.1 X hX.1 (h.choose_spec.2.trans hXr.symm)
    have hXB : X = B := by
      refine unique X hX.1 B hB ?_
      rw [hroot, hparent]
      exact (congrArg Goldilocks.Block.root hhead).symm
    exact ⟨E, hE, hXB ▸ hb⟩
  · obtain ⟨B', hB', hBr, hcase⟩ := hedge
    have hBB : B' = B := unique B' hB' B hB hBr
    subst hBB
    rcases hcase with ⟨hn, -⟩ | ⟨-, D, hD, -, hbind⟩
    · cases hn
    obtain ⟨D0, ⟨hD0, -⟩, rfl⟩ := hD
    obtain ⟨B0, ⟨hB0, -⟩, rfl⟩ := hB'
    have hfg : L.node.fg = (Reads.atCut r (r.2.key C.proposer) i).node.fg := by
      have he : C.slot - 1 + 1 = C.slot := by omega
      have hfg := proposalRead_fg_eq_atCut r (r.2.key C.proposer) i (C.slot - 1)
      rw [he] at hfg
      exact hfg
    change D0 ∈ L.node.fg.tree at hD0
    change L.node.fg.blocks B0.root = some B0 at hB0
    rw [hfg] at hD0 hB0
    have hi := (List.getElem?_eq_some_iff.mp hC.1).1.le
    obtain ⟨E, hE, hb, -⟩ := full_parent_ready hv hi hD0 hbind.1 hB0 hbind.2.2
    refine ⟨E, ?_, hb⟩
    exact hreach (fun U => U.node.ac.holds E)
      (fun U d ⟨t, ht⟩ => ⟨t, act_envelopes_subset U d ht⟩)
      (fun U x ds ⟨t, ht⟩ => ⟨t, recordOwn_envelopes_subset U x ds ht⟩)
      (fun _ _ _ h => h) hE

set_option backward.isDefEq.respectTransparency false in
/-- The accepted item is the exact honest proposal object, including its carried parts.
The acceptance source may come from a wrapped delivery or from the reader's own release. -/
private theorem proposal_carrier_of_accept {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hA : AcceptAt r y k Q)
    (hQ : Proposed ep r i Q) (hh : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime (k + 1)))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i) (hs : SignedProposal ep r o Q) :
    (∃ j ≤ k, ∃ O τ, r.2.events[j]? = some (.deliver y O τ) ∧ o ∈ O.parts) ∨
      ∃ j ≤ k, ∃ τ, r.2.SendsAt y j τ ∧ o ∈ r.2.releasesAt j := by
  obtain ⟨x, -, it, key, s, digest, hm, ha, hb, hsrc⟩ := Family.accept_source hv hA
  have hview : x ∈ r.2.ViewIdx y (k + 1) := (r.2.mem_viewIdx_iff).mpr (by
    rcases hsrc with ⟨j, hj, O, τ, he, hx⟩ | ⟨j, hj, τ, he, hx⟩
    · exact ⟨j, O, by omega, Or.inr ⟨τ, he⟩, hx⟩
    · exact ⟨j, x, by omega, Or.inl ⟨τ, he, hx⟩, Obj.Contains.refl x⟩)
  have hkey : key = Q.proposer := congrArg Goldilocks.Block.proposer hb
  subst key
  have hsign : r.2.signerOf x = some (r.2.key Q.proposer) := by
    cases x with
    | mk auth msg args => cases ha; rfl
  obtain ⟨j, _, τ, he, hx⟩ := r.2.signed_seen_released hv hA.1 hview hh hsign
  have hrel : r.2.releases (r.2.key Q.proposer) x τ := ⟨j, he, hx⟩
  obtain ⟨hpos, rfl, j', htick, hj'⟩ := released_proposer_item_tick hrel hm ha
  obtain ⟨_, _, ⟨args, _, hobj⟩, -⟩ := released_item_propose hpos htick hj' hm
  have hslot : s = Q.slot := by
    have h₁ : s = it.slot := by
      have h := ha.symm.trans (congrArg Model.Obj.auth hobj)
      exact Role.proposer.inj (Auth.signed.inj h).2
    exact h₁.trans (congrArg Goldilocks.Block.slot hb)
  obtain ⟨it', hm', ha', -⟩ := hs
  have hxo := released_proposer_item_unique hv.nodup hrel ⟨i, Or.inl hQ.1, ho⟩
    hm hm' (hslot ▸ ha) ha'
  exact hxo ▸ hsrc

/-- In a Healthy run after GST, the block relay row gives acceptance strictly
before the slot's first AC deadline. An honest recipient's restarts are at or before GST. -/
theorem proposal_accepted_before_deadline {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time} (hr : HealthyRun r g)
    (hnet : NetService r g z)
    {i k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hLocal : AcceptAt r (r.2.key Q.proposer) i Q ∨ OwnBlockAt r (r.2.key Q.proposer) i Q)
    (hg : max g 0 ≤ slotStart r Q.slot)
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (ht : slotStart r Q.slot + r.1.ΔAC ≤ evtTime r k)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F Q) :
    ∃ a ≤ k, AcceptAt r y a Q ∧ evtTime r a < slotStart r Q.slot + r.1.ΔAC := by
  classical
  have hstart : evtTime r i = slotStart r Q.slot := by
    have he := hQ.1.1
    simp only [evtTime, Run.cutTime, he, Event.time, slotStart]
  have hhonest : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := by
    intro hf
    apply hQ.2
    exact r.2.point.faultyAt_mono (hstart ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf
  have hdeadline (a : Nat) : deadline r y a (max (evtTime r i) g) r.1.ΔAC =
      slotStart r Q.slot + r.1.ΔAC := by
    rw [hstart, max_eq_left ((le_max_left g 0).trans hg)]
    unfold deadline
    cases hlast : lastRestart r y a with
    | none => rfl
    | some w =>
      unfold lastRestart at hlast
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hlast
      have hjr := (List.mem_filter.mp (List.mem_of_getLast? hj)).2
      obtain ⟨u, hu⟩ := Family.restart_event hr.1.1 (of_decide_eq_true hjr)
      have htime : evtTime r j = u := by simp only [evtTime, Run.cutTime, hu, Event.time]
      have huG := restart_event_le_gst_of_healthy hr.1.1 hr.2.2 (List.mem_of_getElem? hu)
      have hjt : evtTime r j ≤ slotStart r Q.slot := htime.symm ▸ (huG.trans hg)
      simp only [Option.elim_some, max_eq_left hjt]
  obtain ⟨a, hak, hA, hat⟩ := hnet.block _ i Q hhonest hLocal y k hy hc hz
    (by rw [hdeadline k]; exact ht) ha
  exact ⟨a, hak, hA, (hdeadline a) ▸ hat⟩

/-- A binding envelope in the accepted proposal either really arrived before the
deadline or was carried in a local release before the deadline. The latter is not
a loopback delivery. -/
theorem proposal_envelope_before_deadline {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i a : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (ha : AcceptAt r y a Q) (ht : evtTime r a < slotStart r Q.slot + r.1.ΔAC)
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i) (hs : SignedProposal ep r o Q)
    {E : Envelope (Fintype.card V)} (hE : Wire.backed o.parts (.envelope E)) :
    (∃ O τ, r.2.receives y O τ ∧ τ < slotStart r Q.slot + r.1.ΔAC ∧
      Wire.backed O.parts (.envelope E)) ∨
      ∃ τ < slotStart r Q.slot + r.1.ΔAC, r.2.releases y o τ := by
  have hh : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime (a + 1)) :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono ht.le hf)
  have ht' {j : Nat} (hj : j ≤ a) : evtTime r j < slotStart r Q.slot + r.1.ΔAC :=
    (show r.2.cutTime (j + 1) ≤ r.2.cutTime (a + 1) from
      ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        (j + 1) (a + 1) (Nat.succ_le_succ hj) ha.1).trans_lt ht
  rcases proposal_carrier_of_accept hv ha hQ.1 hh ho hs with
    ⟨j, hj, O, τ, he, hx⟩ | ⟨j, hj, τ, he, hx⟩
  · have htime : evtTime r j = τ := by simp only [evtTime, Run.cutTime, he, Event.time]
    obtain ⟨x, hxo, hm, hxa⟩ := hE
    exact Or.inl ⟨O, τ, ⟨j, he⟩, htime ▸ ht' hj, x, Obj.Contains.trans hx hxo, hm, hxa⟩
  · have htime : evtTime r j = τ := by
      rcases he with he | ⟨O, he⟩ <;> simp only [evtTime, Run.cutTime, he, Event.time]
    exact Or.inr ⟨τ, htime ▸ ht' hj, j, he, hx⟩

/-- A carried envelope from a receipt strictly before the target event is held there with a
stamp no later than its receipt. Read at the first event strictly after receipt, so this
also covers a target preceded by other events at the target's own time. -/
theorem carried_envelope_at_cut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {o : Wire.Object (Fintype.card V)} {t : Time} (hr : r.2.receives y o t)
    {E : Envelope (Fintype.card V)} (hE : Wire.backed o.parts (.envelope E))
    {k : Nat} (hk : k < r.2.events.length) (ht : t < evtTime r k) :
    ∃ u ≤ t, (E, u) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  classical
  have hex : ∃ j : Nat, ∃ e : Event V (RunProto r).Object,
      r.2.events[j]? = some e ∧ t < e.time := by
    refine ⟨k, r.2.events[k], List.getElem?_eq_getElem hk, ?_⟩
    simpa only [evtTime, Run.cutTime, List.getElem?_eq_getElem hk] using ht
  let j := Nat.find hex
  obtain ⟨e, he, hjt⟩ := Nat.find_spec hex
  have hjk : j ≤ k := Nat.find_min' hex ⟨r.2.events[k], List.getElem?_eq_getElem hk,
    by simpa only [evtTime, Run.cutTime, List.getElem?_eq_getElem hk] using ht⟩
  have hjt' : r.2.cutTime j ≤ t := by
    cases hj : j with
    | zero =>
      obtain ⟨i, hi⟩ := hr
      exact (hv.in_horizon _ (List.mem_of_getElem? hi)).1
    | succ i =>
      have hlen : i < r.2.events.length := by omega
      have hi := List.getElem?_eq_getElem hlen
      simp only [Run.cutTime, hi]
      exact le_of_not_gt fun h => (Nat.find_min hex (show i < j by omega))
        ⟨r.2.events[i], hi, h⟩
  obtain ⟨u, hu⟩ := envelope_at_cut_of_earlier_receipt r hv he hr hjt hE
  obtain ⟨m, hm, hmu, -⟩ := envelope_receipt_cut r.2 hv y (hjk.trans hk.le) hu
  have hmono := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    m j hm (hjk.trans hk.le)
  change r.2.cutTime m = u at hmu
  exact ⟨u, hmu ▸ hmono.trans hjt', envelope_mono r.2 hv y hjk hk.le hu⟩

set_option backward.isDefEq.respectTransparency false in
/-- The envelope a proposer holds at its proposal duty persists to the next event cut. -/
private theorem proposal_envelope_at_postCut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : Proposed ep r i Q)
    {P : Envelope (Fintype.card V)} {u : Time}
    (hP : (P, u) ∈ (proposalRead ep r i (r.2.key Q.proposer)
      (slotStart r Q.slot)).node.ac.envelopes) :
    (P, u) ∈ (Reads.atCut r (r.2.key Q.proposer) (i + 1)).node.ac.envelopes := by
  let v := r.2.key Q.proposer
  let t := slotStart r Q.slot
  let nd := r.2.stateBefore i v
  let pre : Model.Node (RunProto r) :=
    ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  let keep (L : Family.Local ep (pubOf r.1)) := (P, u) ∈ L.node.ac.envelopes
  have he : r.2.events[i]? = some (.tick v t) := hQ.1
  have haw := hv.tick_awake v t (List.mem_of_getElem? he)
  have hds : ∃ rest, (RunProto r).duties t = .tick t :: rest := ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ := hds
  change keep (r.2.stateBefore (i + 1) v).st
  rw [r.2.stateBefore_succ he, Run.step, Function.update_self]
  rw (config := {transparency := .default}) [r.2.tick_of_awake nd v t haw, hrest,
    r.2.runDuties_cons v pre (.tick t) rest]
  refine releaseAll_invariant (P := RunProto r) keep _ _ _ _
    (fun L o ds _ hL => recordOwn_envelopes_subset L o ds hL) ?_
  exact r.2.runDuties_invariant keep v rest _
    (fun L d _ hL => act_envelopes_subset L d hL)
    (fun L o ds _ hL => recordOwn_envelopes_subset L o ds hL) hP

set_option backward.isDefEq.respectTransparency false in
/-- An own release of the signed proposal is the proposer's tick, not a received packet.
Its backing envelope was held at the proposal duty and remains stamped before the cast. -/
theorem own_proposal_envelope_at_cut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : Proposed ep r i Q)
    {o : Wire.Object (Fintype.card V)} (hs : SignedProposal ep r o Q)
    {τ : Time} (hrel : r.2.releases y o τ) (hkt : τ < evtTime r k)
    (hk : k < r.2.events.length) {P : Envelope (Fintype.card V)}
    (hP : (proposalRead ep r i (r.2.key Q.proposer) (slotStart r Q.slot)).node.ac.holds P) :
    ∃ u ≤ τ, (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  obtain ⟨it, hm, ha, -⟩ := hs
  obtain ⟨hs, rfl, j, hj, ho⟩ := released_proposer_item_tick hrel hm ha
  obtain ⟨-, ⟨args, -, hobj⟩, -⟩ := released_item_propose_read hs hj ho hm
  have hkey : r.2.ownKey y = Q.proposer := by
    rw [hobj] at ha
    exact (Auth.signed.inj ha).1
  have hy : y = r.2.key Q.proposer := by
    rw [← hkey, Run.ownKey, Equiv.apply_symm_apply]
  subst y
  have hi := (List.getElem?_eq_some_iff.mp hQ.1).1
  have hit : evtTime r i = slotStart r Q.slot := by
    simp only [evtTime, Run.cutTime, hQ.1, Event.time, slotStart]
  have hik : i + 1 ≤ k := by
    by_contra hn
    have hki : k + 1 ≤ i + 1 := by omega
    have hmono := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (k + 1) (i + 1) hki (Nat.succ_le_of_lt hi)
    exact hkt.not_ge (hmono.trans_eq hit)
  obtain ⟨v, hvP⟩ := hP
  have hp := proposal_envelope_at_postCut hv hQ hvP
  obtain ⟨m, hm, hu, -⟩ := envelope_receipt_cut r.2 hv (r.2.key Q.proposer)
    (Nat.succ_le_of_lt hi) hp
  have hmono := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    m (i + 1) hm (Nat.succ_le_of_lt hi)
  change r.2.cutTime m = v at hu
  exact ⟨v, hu ▸ hmono.trans_eq hit, envelope_mono r.2 hv _ hik hk.le hp⟩

private theorem preCut_fullAncestor_ready_of_held {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} (hr : HealthyRun r g)
    {i k : Nat} {B Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hkind : p.kind = .proposer) (hB : B ∈ p.frame.tree)
    (hpath : Extends p.frame ⟨B.root, .full⟩ ⟨Q.parent.getD ep.genesisRoot,
      if Q.acPayload.parentPayload.isSome then .full else .empty⟩)
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y k)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    {P : Envelope (Fintype.card V)} (hP : P.Binds B id)
    (hheld : ∃ u < q.time, (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes)
    {w : Time} (hw : 0 ≤ w)
    (hwT : w ≤ slotStart r Q.slot) (hy : r.2.point.HonestAt y q.time)
    (hAwake : r.2.point.AwakeOnClosed y w q.time) :
    let A := (Reads.atCut r y k).node.ac
    ReadyPayload B A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  have hv := hr.1.1
  obtain ⟨e, he, het⟩ := cast_event r hv hq hh
  have hlen := (List.getElem?_eq_some_iff.mp he).1
  have htime : evtTime r k = q.time := by simpa only [evtTime, Run.cutTime, he] using het
  have hH := (hv.in_horizon e (List.mem_of_getElem? he)).2
  obtain ⟨u, hut, hu⟩ := hheld
  obtain ⟨E, ⟨v, hvE⟩, hb, τ, hτ, hobs⟩ := fullAncestor_ready_before_deadline hr hQ hpos hp
    hkind hB hpath hP hw hwT hlen (htime.trans ht) (htime.symm ▸ hut) hu
    ((het.trans ht) ▸ hH) (ht ▸ hy) (ht ▸ hAwake)
  exact ⟨E, ⟨v, hvE⟩, hb, τ, htime ▸ hτ, hobs⟩

private theorem ready_of_payload_subset {n : Nat} {B : Beacon n} {P A : State n} {t : Time}
    (hEnv : P.envelopes ⊆ A.envelopes) (hObs : P.observations ⊆ A.observations)
    (h : ReadyPayload B P.holds (fun E => ∃ τ < t,
      (⟨E.slot, E.root, E.payload⟩, τ) ∈ P.observations) id) :
    ReadyPayload B A.holds (fun E => ∃ τ < t,
      (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  obtain ⟨E, ⟨u, hu⟩, hb, τ, hτ, ho⟩ := h
  exact ⟨E, ⟨u, hEnv hu⟩, hb, τ, hτ, hObs ho⟩

/-- Carriage followed by a strictly earlier receipt and sampling supplies readiness in
the actual deadline-cast input. Acceptance of the enclosing proposal is not needed. -/
theorem cast_fullAncestor_ready_of_carried {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} (hr : HealthyRun r g)
    {i k : Nat} {B Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hkind : p.kind = .proposer) (hB : B ∈ p.frame.tree)
    (hpath : Extends p.frame ⟨B.root, .full⟩ ⟨Q.parent.getD ep.genesisRoot,
      if Q.acPayload.parentPayload.isSome then .full else .empty⟩)
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y k)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    {o : Wire.Object (Fintype.card V)} {t : Time} (hrecv : r.2.receives y o t)
    (hlt : t < q.time) {P : Envelope (Fintype.card V)} (hP : P.Binds B id)
    (hpart : Wire.backed o.parts (.envelope P)) {w : Time} (hw : 0 ≤ w)
    (hwT : w ≤ slotStart r Q.slot) (hy : r.2.point.HonestAt y q.time)
    (hAwake : r.2.point.AwakeOnClosed y w q.time) :
    let sp := Family.params (Reads.atCut r y k)
    ∃ A, WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      ReadyPayload B A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  obtain ⟨e, he, het⟩ := cast_event r hr.1.1 hq hh
  have htime : evtTime r k = q.time := by simpa only [evtTime, Run.cutTime, he] using het
  obtain ⟨u, hut, hu⟩ := carried_envelope_at_cut hr.1.1 hrecv hpart
    (List.getElem?_eq_some_iff.mp he).1 (htime.symm ▸ hlt)
  obtain ⟨A, -, -, -, -, -, hW, -, -, -, -, hemit, -, hEnv, hObs⟩ :=
    walkInput_of_head_cast_retains_payload r hr.1.1 hq hh
  exact ⟨A, hW, hemit, ready_of_payload_subset hEnv hObs (preCut_fullAncestor_ready_of_held
    hr hQ hpos hp hkind hB hpath hq hh ht hP
    ⟨u, hut.trans_lt hlt, hu⟩ hw hwT hy hAwake)⟩

/-- Strictly earlier acceptance supplies a binding envelope at the pre-cast event cut,
whether the proposal reached the reader by network receipt or its own proposal duty. -/
private theorem proposal_fullAncestor_held_of_accepted {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} (hr : HealthyRun r g)
    {i k a : Nat} {B Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hkind : p.kind = .proposer) (hB : B ∈ p.frame.tree)
    (hpath : Extends p.frame ⟨B.root, .full⟩ ⟨Q.parent.getD ep.genesisRoot,
      if Q.acPayload.parentPayload.isSome then .full else .empty⟩)
    {y : V} (ha : AcceptAt r y a Q) (hat : evtTime r a < slotStart r Q.slot + r.1.ΔAC)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y k)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) :
    ∃ P : Envelope (Fintype.card V), P.Binds B id ∧
      ∃ u < q.time, (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  obtain ⟨o, ho, hs, P, hpart, hP, hheld⟩ := proposal_carries_fullAncestor hr.1.1 hQ.1 hpos
    hp hkind hB hpath
  obtain ⟨e, he, het⟩ := cast_event r hr.1.1 hq hh
  have htime : evtTime r k = q.time := by simpa only [evtTime, Run.cutTime, he] using het
  have hlen := (List.getElem?_eq_some_iff.mp he).1
  refine ⟨P, hP, ?_⟩
  rcases proposal_envelope_before_deadline hr.1.1 hQ ha hat ho hs hpart with
    ⟨O, τ, hrecv, hτ, hback⟩ | ⟨τ, hτ, hrel⟩
  · obtain ⟨u, hu, hcut⟩ := carried_envelope_at_cut hr.1.1 hrecv hback hlen
      ((htime.trans ht).symm ▸ hτ)
    exact ⟨u, hu.trans_lt (ht.symm ▸ hτ), hcut⟩
  · obtain ⟨u, hu, hcut⟩ := own_proposal_envelope_at_cut hr.1.1 hQ.1 hs hrel
      ((htime.trans ht).symm ▸ hτ) hlen hheld
    exact ⟨u, hu.trans_lt (ht.symm ▸ hτ), hcut⟩

/-- Strictly earlier acceptance supplies FULL readiness in the actual deadline HEAD input,
whether the proposal reached the reader by network receipt or its own proposal duty. -/
theorem cast_fullAncestor_ready_of_accepted {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} (hr : HealthyRun r g)
    {i k a : Nat} {B Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hkind : p.kind = .proposer) (hB : B ∈ p.frame.tree)
    (hpath : Extends p.frame ⟨B.root, .full⟩ ⟨Q.parent.getD ep.genesisRoot,
      if Q.acPayload.parentPayload.isSome then .full else .empty⟩)
    {y : V} (ha : AcceptAt r y a Q) (hat : evtTime r a < slotStart r Q.slot + r.1.ΔAC)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y k)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    {w : Time} (hw : 0 ≤ w) (hwT : w ≤ slotStart r Q.slot)
    (hy : r.2.point.HonestAt y q.time) (hAwake : r.2.point.AwakeOnClosed y w q.time) :
    let sp := Family.params (Reads.atCut r y k)
    ∃ A, WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      ReadyPayload B A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  obtain ⟨P, hP, hHeld⟩ := proposal_fullAncestor_held_of_accepted hr hQ hpos
    hp hkind hB hpath ha hat hq hh ht
  obtain ⟨A, -, -, -, -, -, hW, -, -, -, -, hEmit, -, hEnv, hObs⟩ :=
    walkInput_of_head_cast_retains_payload r hr.1.1 hq hh
  exact ⟨A, hW, hEmit, ready_of_payload_subset hEnv hObs (preCut_fullAncestor_ready_of_held
    hr hQ hpos hp hkind hB hpath hq hh ht hP hHeld hw hwT hy hAwake)⟩

/-- No beacon in the actual frame of an emitted HEAD is from a later slot. The frame
blocks survive at the post-event cut, whose store contains no later-slot block. -/
theorem cast_frame_slot_le {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) :
    ∀ B ∈ q.frame.tree, B.slot ≤ h.slot := by
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  obtain ⟨_, _, hs, hd, _⟩ := walkInput_of_head_cast r hv hq hh
  let sp := Family.params (Reads.atCut r y j)
  change h.slot = sp.slot q.time at hs
  change q.time ≤ sp.ts (sp.slot q.time) + sp.Δ at hd
  have hnext : q.time < 4 * r.1.ΔAC * (h.slot + 1 : Nat) := by
    rw [← hs] at hd
    change q.time ≤ 4 * r.1.ΔAC * (h.slot : Int) + r.1.ΔAC at hd
    have hΔ : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
    push_cast
    rw [Int.mul_add, Int.mul_one]
    exact hd.trans_lt (Int.add_lt_add_left (by omega) _)
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hjTime : r.2.cutTime (j + 1) = q.time := by simpa only [Run.cutTime, he] using ht
  have hb := Family.lockSlot_atCut r hv y hj h.slot fun k hk e' he' _ _ => by
    have hkTime : r.2.cutTime (k + 1) = e'.time := by simp only [Run.cutTime, he']
    have hle := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (k + 1) (j + 1) (by omega) hj
    change r.2.cutTime (k + 1) ≤ r.2.cutTime (j + 1) at hle
    rw [hkTime, hjTime] at hle
    exact hle.trans_lt hnext
  have hb' := (AC.lockSlot_iff.mp hb).1
  have hc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y (j + 1))).2.1
  intro B hB
  obtain ⟨u, hu | hu⟩ := cast_frame_blocks r hv hq hh B hB
  · obtain ⟨D, hD, rfl⟩ := hc B u hu
    exact hb' D hD
  · obtain ⟨D, hD, hDB⟩ := hc (eraseBlock B) u hu
    exact (congrArg Goldilocks.Block.slot hDB) ▸ hb' D hD

/-- A signed proposal of the honest proposer's slot in an honest voter's view has the
same content as the proposal released at the duty, even if it is still pending. -/
theorem signedProposal_eq_of_view {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j : Nat} {y : V} {Q B : Beacon (Fintype.card V)}
    {o : Wire.Object (Fintype.card V)} (hQ : Proposed ep r i Q) (hslot : B.slot = Q.slot)
    (hB : SignedProposal ep r o B) (hView : o ∈ r.2.ViewIdx y j)
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (hHonest : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime j)) : B = Q := by
  obtain ⟨hit, c, hc, q, hcm, hca, hQb⟩ := hQ
  obtain ⟨b, hom, hoa, hBb⟩ := hB
  have hcr := hc
  rw [Run.releasesAt, hit] at hcr
  have hcSel := r.2.tick_selected _ _ _ hcr hca
  have hoSel := r.2.selected_of_observed hv ⟨y, j, hj, hy, hView⟩ (Obj.Contains.refl o) hoa
    (fun d hd => by cases hom.symm.trans hd)
  have hcard : (r.2.sel (.proposer Q.slot)).card ≤ 1 := by
    have hs := hv.selValid (.proposer Q.slot)
    change (r.2.sel (.proposer Q.slot)).card = min 1 (Fintype.card V) at hs
    omega
  have hkey := Finset.card_le_one.mp hcard B.proposer (hslot ▸ hoSel) Q.proposer hcSel
  rw [hkey, hslot] at hoa
  have hsign : r.2.signerOf o = some (r.2.key Q.proposer) := by
    cases o with
    | mk auth msg args => cases hoa; rfl
  obtain ⟨k, _, u, hk, ho⟩ := r.2.signed_seen_released hv hj hView hHonest hsign
  have heq := released_proposer_item_unique hv.nodup ⟨k, hk, ho⟩ ⟨i, Or.inl hit, hc⟩
    hom hcm hoa hca
  have hbq := Model.Msg.item.inj (hom.symm.trans ((congrArg Model.Obj.msg heq).trans hcm))
  rw [hBb, hQb, hbq, hkey]

/-- Admission of the honest proposal gives walk uniqueness, including against receipts
for proposals not yet admitted to the cast frame. -/
theorem uniqueProposal_of_castReceipts {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    {A : State (Fintype.card V)} {Φ : Frame (Fintype.card V)}
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (ht : r.2.cutTime j ≤ slotStart r Q.slot + r.1.ΔAC)
    (hReceipts : A.proposalReceipts ⊆ (Reads.atCut r y j).node.ac.proposalReceipts)
    (hMem : Q ∈ Φ.tree) :
    AC.uniqueProposal (Family.params (Reads.atCut r y j)) A Φ Q.slot Q := by
  refine ⟨hMem, rfl, fun root hr => ?_⟩
  obtain ⟨o, ho, B, hB, hs, hroot⟩ := proposalReceipt_source_atCut r y j (hReceipts hr)
  have hon : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime j) :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono ht hf)
  have heq := signedProposal_eq_of_view hv hQ.1 hs hB ho hj hy hon
  exact hroot.symm.trans (congrArg Goldilocks.Block.root heq)

/-- Recover the actual walk input together with uniqueness at an honest HEAD cast. -/
theorem walkInput_uniqueProposal_of_head_cast {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hs : h.slot = Q.slot) (hy : r.2.point.HonestAt y q.time) (hMem : Q ∈ q.frame.tree) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧ AC.uniqueProposal sp A q.frame Q.slot Q := by
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Run.cutTime, he] using ht
  obtain ⟨A, -, hslot, hd, -, -, hA, -, -, -, -, -, hReceipts⟩ :=
    walkInput_of_head_cast r hv hq hh
  have hdeadline : r.2.cutTime (j + 1) ≤ slotStart r Q.slot + r.1.ΔAC := by
    rw [← hslot, hs] at hd
    rw [hcut]
    exact hd
  exact ⟨A, hA, uniqueProposal_of_castReceipts (j := j + 1) hv hQ hj (hcut.symm ▸ hy)
    hdeadline hReceipts hMem⟩

/-- Strip the proposal binding from a FULL ancestor's path; every block on the
remaining path is older than the proposal and can move to the proposer frame. -/
private theorem proposal_parent_path_of_full_line {n : Nat} {Φ Ψ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree)
    {Q B : Beacon n} (hQ : Q ∈ Φ.tree) (hB : B ∈ Φ.tree)
    (hOld : ∀ D ∈ Φ.tree, D.slot < Q.slot → ∀ s,
      Extends Φ ⟨D.root, s⟩ ⟨Q.root, .pending⟩ → D ∈ Ψ.tree)
    (hpath : Extends Φ ⟨B.root, .full⟩ ⟨Q.root, .pending⟩) (genesis : Nat) :
    B ∈ Ψ.tree ∧ Extends Ψ ⟨B.root, .full⟩ ⟨Q.parent.getD genesis,
      if Q.acPayload.parentPayload.isSome then .full else .empty⟩ := by
  classical
  rcases hpath.cases_tail with heq | ⟨x, hpre, hedge⟩
  · cases (congrArg Node.status heq)
  obtain ⟨P, hP, hPr, hedge | ⟨-, C, hC, hCr, hbind⟩⟩ := hedge
  · exact (hedge.2.2 rfl).elim
  have hCQ : C = Q := hRoot hC hQ hCr
  subst C
  have hOlder (Z : Beacon n) (hZ : Z ∈ Φ.tree) (s : Status)
      (hz : Extends Φ ⟨Z.root, s⟩ x) : Z ∈ Ψ.tree := by
    obtain ⟨Y, hY, hYr, hZY⟩ := slot_le_of_extends hRoot hz hZ rfl
    have hYP : Y = P := hRoot hY hP (hYr.trans hPr.symm)
    exact hOld Z hZ ((hYP ▸ hZY).trans_lt hbind.2.1) s
      (hz.tail ⟨P, hP, hPr, Or.inr ⟨rfl, Q, hQ, rfl, hbind⟩⟩)
  refine ⟨hOlder B hB .full hpre, ?_⟩
  have hx : x = ⟨Q.parent.getD genesis,
      if Q.acPayload.parentPayload.isSome then .full else .empty⟩ := by
    apply (Node.mk.injEq ..).mpr
    refine ⟨by rw [hbind.1]; exact hPr.symm, ?_⟩
    cases hs : x.status with
    | pending => exact False.elim (by simpa only [hs] using hbind.2.2)
    | full =>
      have hp : Q.acPayload.parentPayload = some P.acPayload.bid.digest := by
        simpa only [hs] using hbind.2.2
      simp [hp]
    | empty =>
      have hp : Q.acPayload.parentPayload = none := by simpa only [hs] using hbind.2.2
      simp [hp]
  rw [← hx]
  exact extends_transport_between (fun Z hZ s _ hz => hOlder Z hZ s hz) hpre

/-- With the older cast path reflected in the proposer frame, earlier acceptance supplies
readiness for every FULL ancestor of the unique proposal in a single actual HEAD input. -/
theorem cast_full_line_ready_of_accepted {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} (hr : HealthyRun r g)
    {i k a : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hkind : p.kind = .proposer)
    {y : V} (ha : AcceptAt r y a Q) (hat : evtTime r a < slotStart r Q.slot + r.1.ΔAC)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y k)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hs : h.slot = Q.slot) (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    (hMem : Q ∈ q.frame.tree)
    (hOld : ∀ D ∈ q.frame.tree, D.slot < Q.slot → ∀ s,
      Extends q.frame ⟨D.root, s⟩ ⟨Q.root, .pending⟩ → D ∈ p.frame.tree)
    {w : Time} (hw : 0 ≤ w) (hwT : w ≤ slotStart r Q.slot)
    (hy : r.2.point.HonestAt y q.time) (hAwake : r.2.point.AwakeOnClosed y w q.time) :
    let sp := Family.params (Reads.atCut r y k)
    ∃ A, WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      sp.slot q.time = Q.slot ∧ AC.uniqueProposal sp A q.frame Q.slot Q ∧
      A.ptc ⊆ (Reads.atCut r y (k + 1)).node.ac.ptc ∧
      (∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
        ReadyPayload B A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) ∧
      (q.frame.tree.Finite → (∃ W ∈ q.frame.viableHeads, W ∈ q.frame.tree ∧ q.frame.Anc Q W ∧
        (A.targetStamp ⟨W.root, .pending⟩ < Goldilocks.AC.ETime.of
          (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
          ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc W C)) →
        ∀ a d, q.walkDomain = some (a, d) → ∀ x,
          Extends q.frame ⟨q.frame.F.root, .pending⟩ x →
          Extends q.frame x ⟨Q.root, .pending⟩ → d x) := by
  have hv := hr.1.1
  obtain ⟨A, -, hslot, -, -, hRoot, hW, -, hPtc, -, -, hEmit, hRec, hEnv, hObs⟩ :=
    walkInput_of_head_cast_retains_payload r hv hq hh
  obtain ⟨e, he, het⟩ := cast_event r hv hq hh
  have hj : k + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (k + 1) = q.time := by simpa only [Run.cutTime, he] using het
  have hUnique := uniqueProposal_of_castReceipts (j := k + 1) hv hQ hj (hcut.symm ▸ hy)
    (hcut.trans ht).le hRec hMem
  have hqs := hslot.symm.trans hs
  have hReady (B) (hB : B ∈ q.frame.tree)
      (hpath : Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩) :
      ReadyPayload B A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
    obtain ⟨hBp, hPre⟩ := proposal_parent_path_of_full_line hRoot hMem hB hOld hpath ep.genesisRoot
    obtain ⟨P, hP, hHeld⟩ := proposal_fullAncestor_held_of_accepted hr hQ hpos
      hp hkind hBp hPre ha hat hq hh ht
    exact ready_of_payload_subset hEnv hObs (preCut_fullAncestor_ready_of_held hr hQ hpos
      hp hkind hBp hPre hq hh ht hP hHeld hw hwT hy hAwake)
  refine ⟨A, hW, hEmit, hqs, hUnique, hPtc, hReady, ?_⟩
  intro hTree hViable a d hd
  refine cast_domain_of_proposal_line hW hd hTree hRoot (cast_frame_F_mem r hv hq hh)
    (hqs.symm ▸ hUnique) ?_ hViable
  intro B hB hpath
  obtain ⟨E, hHeld, hBinds, τ, -, hObs⟩ := hReady B hB hpath
  exact ⟨E, hHeld, hBinds, τ, hObs⟩

/-- A ready current-slot walk tip is the emitted HEAD target, without retreat or
EMPTY presentation at the deadline. -/
theorem tryHead_target_of_ready_walk {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {Q : Beacon sp.n}
    (hQ : Q ∈ Φ.tree) (hs : Q.slot = sp.slot t)
    (hWalk : (AC.walk sp A Φ t false).2.1 = ⟨Q.root, .pending⟩)
    (hReady : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload B A.holds (fun E => ∃ τ < sp.ts (sp.slot t) + sp.Δ,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    {e : AC.Em sp} (he : e ∈ (AC.tryHead sp A Φ t self).2)
    {h : HeadVote sp.n} (hh : e.msg = .head h) : h.target = ⟨Q.root, .pending⟩ := by
  classical
  have hBeacon : AC.beacon sp Φ ⟨Q.root, .pending⟩ = Q := by
    unfold AC.beacon
    split
    · rename_i h
      exact hRoot h.choose_spec.1 hQ h.choose_spec.2
    · rename_i h
      exact (h ⟨Q, hQ, rfl⟩).elim
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  rw [hWalk, ite_eq_left hReady] at he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  cases hh
  simp [AC.present, hBeacon, hs]

/-- A finite proposer walk cannot stop at a beacon whose bound child passes its
domain and score gates. The claim is about the final status, including a refined anchor. -/
theorem headWalk_tip_has_no_eligible_child {n : Nat} {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a : Node} {s : Nat}
    {V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {B : Beacon n} (hB : B ∈ Φ.tree) {i : Status}
    {fuel : Nat} (hf : {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard ≤ fuel)
    {X C : Beacon n} (hX : X ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (hTip : (headWalk Φ a s V P V dom held id fuel B i).root = X.root)
    (hBind : ChildBinds X C (headWalk Φ a s V P V dom held id fuel B i).status)
    (hDom : dom ⟨C.root, .pending⟩) :
    ¬ (X ∉ Φ.viableHeads ∨ C.slot = s ∨
      V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true) := by
  classical
  have hFin (b : Beacon n) : {D ∈ Φ.tree | b.slot ≤ D.slot}.Finite :=
    hTree.subset (fun _ h => h.1)
  induction fuel generalizing B i with
  | zero =>
    have hpos := (Set.ncard_pos (hFin B)).2 ⟨B, hB, le_rfl⟩
    omega
  | succ k ih =>
    let st := if i = .pending then chooseStatus Φ a s B V (P B) dom held id V else i
    let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    let ok (D : Beacon n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds B D st ∧
      (B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D)
    let Best := ∃ D, ok D ∧ ∀ E, ok E → score E < score D ∨
      (score E = score D ∧ D.root ≤ E.root)
    let tip := if h : Best then headWalk Φ a s V P V dom held id k h.choose .pending
      else (⟨B.root, st⟩ : Node)
    change tip.root = X.root at hTip
    change ChildBinds X C tip.status at hBind
    by_cases h : Best
    · have hD := h.choose_spec.1
      have hlt : {D ∈ Φ.tree | h.choose.slot ≤ D.slot}.ncard <
          {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard := by
        apply Set.ncard_lt_ncard _ (hFin B)
        refine lt_of_le_not_ge (fun _ h' => ⟨h'.1, hD.2.2.1.2.1.le.trans h'.2⟩) ?_
        exact fun hsub => hD.2.2.1.2.1.not_ge (hsub ⟨hB, le_rfl⟩).2
      simp only [tip, dite_eq_left h] at hTip hBind
      exact ih hD.1 (by omega) hTip hBind
    · simp only [tip, dite_eq_right h] at hTip hBind
      obtain rfl : B = X := hRoot hB hX hTip
      intro hGate
      let S := hTree.toFinset.filter ok
      have hS (D : Beacon n) : D ∈ S ↔ ok D := by
        simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨And.right, fun hD => ⟨hD.1, hD⟩⟩
      obtain ⟨D, hD, hMax⟩ := Finset.exists_max_image S score
        ⟨C, (hS C).mpr ⟨hC, hDom, hBind, hGate⟩⟩
      let T := S.filter fun E => score E = score D
      obtain ⟨E, hE, hMin⟩ := Finset.exists_min_image T Goldilocks.Block.root
        ⟨D, Finset.mem_filter.mpr ⟨hD, rfl⟩⟩
      obtain ⟨hES, hEq⟩ := Finset.mem_filter.mp hE
      refine h ⟨E, (hS E).mp hES, fun F hF => ?_⟩
      rcases (hMax F ((hS F).mpr hF)).lt_or_eq with hLt | hTie
      · exact Or.inl (hLt.trans_eq hEq.symm)
      · exact Or.inr ⟨hTie.trans hEq.symm, hMin F (Finset.mem_filter.mpr ⟨(hS F).mpr hF, hTie⟩)⟩

/-- An eligible older child cannot be reflected into the domain of a proposer that
stopped at its binding parent, with unchanged previous-slot scores and a reflected waiver. -/
theorem old_child_gate_false_of_proposer_tip {sp : Goldilocks.AC.ACParams}
    {p : Tally sp.n} {P : State sp.n} (hP : WalkInput sp p true P)
    (hTree : p.frame.tree.Finite) (hRoot : Set.InjOn Goldilocks.Block.root p.frame.tree)
    (hF : p.frame.F ∈ p.frame.tree) {a d} (hd : p.walkDomain = some (a, d))
    {B C : Beacon sp.n} (hB : B ∈ p.frame.tree) (hC : C ∈ p.frame.tree)
    (hTip : (AC.walk sp P p.frame p.time true).2.1.root = B.root)
    (hBind : ChildBinds B C (AC.walk sp P p.frame p.time true).2.1.status)
    (hDom : d ⟨C.root, .pending⟩) {Ψ : Frame sp.n} {s : Nat} {V : Declaration sp.n Node}
    (hBv : B ∈ p.frame.viableHeads → B ∈ Ψ.viableHeads) (hCs : C.slot < s)
    (hCount : V.participants.card = p.heads.participants.card)
    (hScore : V.score (Extends Ψ ⟨C.root, .pending⟩) true =
      p.heads.score (Extends p.frame ⟨C.root, .pending⟩) true) :
    ¬ (B ∉ Ψ.viableHeads ∨ C.slot = s ∨
      V.participants.card < 2 * V.score (Extends Ψ ⟨C.root, .pending⟩) true) := by
  classical
  unfold WalkInput at hP
  have hT := (List.cons.inj hP).1
  have hD := congrArg Tally.walkDomain hT
  have hHeads := congrArg Tally.heads hT
  unfold AC.walk at hTip hBind
  dsimp only at hTip hBind
  change some _ = p.walkDomain at hD
  rw [hd] at hD
  obtain ⟨ha, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  change AC.views sp P p.frame p.time true = p.heads at hHeads
  rw [ha, hdom, hHeads] at hTip hBind
  simp only [Bool.false_eq_true, ite_false] at hTip hBind
  have ⟨hStart, _⟩ := AC.beacon_spec (sp := sp) (Φ := p.frame) (h := AC.anchor_root (A :=
    AC.unlock sp P p.frame p.time (AC.views sp P p.frame p.time true)) (t := p.time) hF)
  have hStart' : AC.beacon sp p.frame a ∈ p.frame.tree := ha ▸ hStart
  have hf : {D ∈ p.frame.tree | (AC.beacon sp p.frame a).slot ≤ D.slot}.ncard ≤
      p.frame.tree.ncard := Set.ncard_le_ncard Set.inter_subset_left hTree
  have hStop := headWalk_tip_has_no_eligible_child hTree hRoot hStart' hf hB hC hTip hBind hDom
  rintro (hn | hs | hMajority)
  · exact hStop (Or.inl (hn ∘ hBv))
  · exact hCs.ne hs
  · exact hStop (Or.inr (Or.inr (hCount ▸ hScore ▸ hMajority)))

/-- At the final descent, current-slot admission gives the proposal its gate;
older siblings cannot tie or outrank it because none passes the gate. -/
theorem proposal_child_best_of_old_ineligible {n : Nat} {Φ : Frame n} {s : Nat}
    {Q B : Beacon n} {st : Status} {d : Node → Prop} {V : Declaration n Node}
    (hs : Q.slot = s) (hSlots : ∀ C ∈ Φ.tree, C.slot ≤ s)
    (hUnique : ∀ C ∈ Φ.tree, C.slot = s → C = Q)
    (hDomain : d ⟨Q.root, .pending⟩)
    (hOld : ∀ C ∈ Φ.tree, C.slot < s → ChildBinds B C st → d ⟨C.root, .pending⟩ →
      ¬ (B ∉ Φ.viableHeads ∨ C.slot = s ∨
        V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true)) :
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let gate (C : Beacon n) := B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C
    (d ⟨Q.root, .pending⟩ ∧ gate Q) ∧
      ∀ C ∈ Φ.tree, ChildBinds B C st → d ⟨C.root, .pending⟩ → gate C →
        score C < score Q ∨ (score C = score Q ∧ Q.root ≤ C.root) := by
  refine ⟨⟨hDomain, Or.inr (Or.inl hs)⟩, ?_⟩
  intro C hC hBind hDom hGate
  rcases (hSlots C hC).lt_or_eq with hLt | hEq
  · exact (hOld C hC hLt hBind hDom hGate).elim
  · obtain rfl := hUnique C hC hEq
    exact Or.inr ⟨rfl, le_rfl⟩

/-- Resolved support from the previous slot is scored on the common prefix.
Current-slot beacons need not agree between the two frames. -/
theorem score_eq_of_earlier_support {n s : Nat} {Φ Ψ : Frame n}
    (hΦ : Set.InjOn Goldilocks.Block.root Φ.tree) (hΨ : Set.InjOn Goldilocks.Block.root Ψ.tree)
    (hTree : {B ∈ Φ.tree | B.slot ≤ s} = {B ∈ Ψ.tree | B.slot ≤ s})
    {d e : Declaration n Node} (hView : ScoreViewAgree d e)
    (hSupport : ∀ v ∈ d.support, ∃ B ∈ Φ.tree, B.root = v.target.root ∧ B.slot ≤ s)
    (a : Node) : d.score (Extends Φ a) true = e.score (Extends Ψ a) true := by
  classical
  have transport {F G : Frame n} (hF : Set.InjOn Goldilocks.Block.root F.tree)
      (hFG : {B ∈ F.tree | B.slot ≤ s} ⊆ {B ∈ G.tree | B.slot ≤ s})
      {b : Node} {B : Beacon n} (hB : B ∈ F.tree) (hBr : B.root = b.root) (hBs : B.slot ≤ s)
      (hab : Extends F a b) : Extends G a b := by
    refine extends_transport_between (fun C hC _ _ hCb => ?_) hab
    obtain ⟨D, hD, hDr, hCD⟩ := slot_le_of_extends hF hCb hC rfl
    obtain rfl := hF hD hB (hDr.trans hBr.symm)
    exact (hFG ⟨hC, hCD.trans hBs⟩).1
  have hGeo (v) (hv : v ∈ d.support) : Extends Φ a v.target ↔ Extends Ψ a v.target := by
    obtain ⟨B, hB, hBr, hBs⟩ := hSupport v hv
    have hB' : B ∈ Ψ.tree := (show B ∈ {C ∈ Ψ.tree | C.slot ≤ s} from hTree ▸ ⟨hB, hBs⟩).1
    exact ⟨transport hΦ hTree.le hB hBr hBs, transport hΨ hTree.ge hB' hBr hBs⟩
  unfold Declaration.score
  congr 1
  ext k
  simp only [Finset.mem_filter]
  by_cases hk : k ∈ d.participants
  · have hk' : k ∈ e.participants := hView.1 ▸ hk
    obtain ⟨hEquiv, hSingle⟩ := hView.2 k hk
    by_cases hw : 1 < (d.held.filter fun b => b.signer = k).card
    · simp [hk, hk', hw, hEquiv.mp hw]
    · simp only [hk, hk', true_and, ite_eq_right hw, ite_eq_right (not_congr hEquiv |>.mp hw)]
      let D := (d.held.filter fun b => b.signer = k) ∩ d.support
      let E := (e.held.filter fun b => b.signer = k) ∩ e.support
      have hDE : D = E := by
        ext v
        have hv := Finset.ext_iff.mp (hSingle (Nat.le_of_not_gt hw)) v
        simpa only [D, E, Finset.mem_filter, Finset.mem_inter] using hv
      have h : (∃ v, v ∈ D ∧ Extends Φ a v.target) ↔ (∃ v, v ∈ E ∧ Extends Ψ a v.target) := by
        rw [← hDE]
        exact exists_congr fun v => and_congr_right (fun hv => hGeo v (Finset.mem_inter.mp hv).2)
      simpa only [D, E, Finset.mem_inter, Finset.mem_filter, and_assoc] using h
  · simp [hk, ← hView.1]

/-- Carried ballots give the reverse held inclusion. A frozen ballot missing from
the proposer can only add to an already equivocal seat, where support is immaterial. -/
theorem headSeatsAgree_of_carried {n : Nat} {d e : Declaration n Node}
    (hBack : d.held ⊆ e.held)
    (hHeld : ∀ v ∈ e.held, v ∈ d.held ∨
      1 < (d.held.filter fun w => w.signer = v.signer).card) :
    d.participants = e.participants ∧ ∀ k ∈ d.participants,
      let dv := d.held.filter fun v => v.signer = k
      let ev := e.held.filter fun v => v.signer = k
      (1 < dv.card ↔ 1 < ev.card) ∧ (dv.card ≤ 1 → dv = ev) := by
  classical
  constructor
  · unfold Declaration.participants
    apply Finset.Subset.antisymm (Finset.image_subset_image hBack)
    intro k hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    rcases hHeld v hv with hd | heq
    · exact Finset.mem_image_of_mem Ballot.signer hd
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.zero_lt_one.trans heq)
      obtain ⟨hd, hs⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_image.mpr ⟨w, hd, hs⟩
  · intro k _
    dsimp only
    have hsub : (d.held.filter fun v => v.signer = k) ⊆ e.held.filter (fun v => v.signer = k) := by
      intro v hv
      obtain ⟨hd, hs⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hBack hd, hs⟩
    have rev (hle : (d.held.filter fun v => v.signer = k).card ≤ 1) :
        (e.held.filter fun v => v.signer = k) ⊆ d.held.filter (fun v => v.signer = k) := by
      intro v hv
      obtain ⟨he, hs⟩ := Finset.mem_filter.mp hv
      rcases hHeld v he with hd | heq
      · exact Finset.mem_filter.mpr ⟨hd, hs⟩
      · exact (Nat.not_lt_of_ge hle (hs ▸ heq)).elim
    refine ⟨⟨fun h => h.trans_le (Finset.card_le_card hsub), fun h => ?_⟩, fun hle => ?_⟩
    · by_contra! hle
      exact (Nat.not_lt_of_ge (Finset.card_le_card (rev hle) |>.trans hle)) h
    · exact Finset.Subset.antisymm hsub (rev hle)

/-- Separate the obligations of the frozen local view and the proposal carrier.
Only the latter needs complete backward admission and resolution at the cast. -/
theorem scoreViewAgree_of_merge {n s : Nat} {frozen declared : Declaration n Node}
    {verified resolved : HeadVote n → Prop}
    (hBack : ∀ v ∈ declared.held, v.slot = s ∧ verified v)
    (hResolved : ∀ v ∈ declared.support, v ∈ declared.held ∧ resolved v)
    (hHeld : ∀ v ∈ frozen.held, v ∈ declared.held ∨
      1 < (declared.held.filter fun w => w.signer = v.signer).card)
    (hSupport : ∀ v ∈ frozen.support, v ∈ declared.held → v ∈ declared.support) :
    ScoreViewAgree declared (frozen.merge s [declared] verified resolved) := by
  have hm := views_merge_declared frozen declared s verified resolved
  have hSeats := headSeatsAgree_of_carried (d := declared)
    (e := frozen.merge s [declared] verified resolved)
    (fun v hv => (hm.1 v).mpr (Or.inr ⟨hv, hBack v hv⟩))
    (fun v hv => ((hm.1 v).mp hv).elim (hHeld v) (fun h => Or.inl h.1))
  refine ⟨hSeats.1, fun k hk => ?_⟩
  obtain ⟨hEquiv, hSingle⟩ := hSeats.2 k hk
  refine ⟨hEquiv, fun hle => ?_⟩
  rw [← hSingle hle]
  ext v
  simp only [Finset.mem_inter]
  refine ⟨fun ⟨hv, hs⟩ => ⟨hv, ?_⟩, fun ⟨hv, hs⟩ => ⟨hv, ?_⟩⟩
  · obtain ⟨hvh, hr⟩ := hResolved v hs
    exact (hm.2 v).mpr (Or.inr ⟨⟨hvh, hBack v hvh⟩, hs, hr⟩)
  · exact ((hm.2 v).mp hs).elim (fun h => hSupport v h (Finset.mem_filter.mp hv).1)
      (fun h => h.2.1)

/-- Admission determines the participants and equivocation flags globally. Support
transport only needs to resolve votes that count at the node being scored. -/
theorem headMerge_restricted {n s : Nat} {frozen declared : Declaration n Node}
    {verified resolved : HeadVote n → Prop}
    (hBack : ∀ v ∈ declared.held, v.slot = s ∧ verified v)
    (hHeld : ∀ v ∈ frozen.held, v ∈ declared.held ∨
      1 < (declared.held.filter fun w => w.signer = v.signer).card) :
    let e := frozen.merge s [declared] verified resolved
    declared.participants = e.participants ∧
      ∀ k ∈ declared.participants,
        let dv := declared.held.filter fun v => v.signer = k
        let ev := e.held.filter fun v => v.signer = k
        (1 < dv.card ↔ 1 < ev.card) ∧ (dv.card ≤ 1 →
          ∀ (P Q : Node → Prop),
            (∀ v ∈ declared.support, P v.target → resolved v ∧ Q v.target) →
            (∀ v ∈ frozen.support, v ∈ declared.held → Q v.target → v ∈ declared.support) →
            (∀ v ∈ declared.support, Q v.target → P v.target) →
            ∀ v, (v ∈ dv ∧ v ∈ declared.support ∧ P v.target) ↔
              (v ∈ ev ∧ v ∈ e.support ∧ Q v.target)) := by
  classical
  let e := frozen.merge s [declared] verified resolved
  have hm := views_merge_declared frozen declared s verified resolved
  have hSeats := headSeatsAgree_of_carried (d := declared) (e := e)
    (fun v hv => (hm.1 v).mpr (Or.inr ⟨hv, hBack v hv⟩))
    (fun v hv => ((hm.1 v).mp hv).elim (hHeld v) (fun h => Or.inl h.1))
  refine ⟨hSeats.1, fun k hk => ?_⟩
  obtain ⟨hEquiv, hSingle⟩ := hSeats.2 k hk
  refine ⟨hEquiv, fun hle P Q hForward hFrozen hReverse v => ?_⟩
  rw [← hSingle hle]
  constructor
  · rintro ⟨hv, hs, hP⟩
    have hvh := (Finset.mem_filter.mp hv).1
    obtain ⟨hr, hQ⟩ := hForward v hs hP
    exact ⟨hv, (hm.2 v).mpr (Or.inr ⟨⟨hvh, hBack v hvh⟩, hs, hr⟩), hQ⟩
  · rintro ⟨hv, hs, hQ⟩
    have hs' := ((hm.2 v).mp hs).elim
      (fun hf => hFrozen v hf (Finset.mem_filter.mp hv).1 hQ) (fun hd => hd.2.1)
    exact ⟨hv, hs', hReverse v hs' hQ⟩

/-- Repeated receipts of the same screened proposal do not change the merge recorded
by the actual HEAD walk. -/
theorem cast_heads_eq_merge {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {s : Nat} (hs : sp.slot q.time = s + 1)
    {Q : Beacon sp.n} (hQ : AC.uniqueProposal sp A q.frame (s + 1) Q)
    (hBlock : Q ∈ A.blocks.map Prod.fst)
    (hUnique : ∀ C ∈ q.frame.tree, C.slot = s + 1 → C = Q)
    {decl : Declaration sp.n Node} (hDecl : A.declarations Q.root = decl) :
    let F := Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1))
    q.heads = (A.headView q.frame s F).merge s [decl] A.heads.counts
      (fun v => A.headStamp q.frame v < ⊤) := by
  dsimp only
  classical
  let screen (C : Beacon sp.n) : Bool := decide (AC.uniqueProposal sp A q.frame (s + 1) C)
  let xs := (A.blocks.map Prod.fst).filter screen
  let resolved (v : HeadVote sp.n) := A.headStamp q.frame v < ⊤
  have hAll (C) (hC : C ∈ xs) : A.declarations C.root = decl := by
    have hc := of_decide_eq_true (List.mem_filter.mp hC).2
    obtain rfl := hUnique C hc.1 hc.2.1
    exact hDecl
  have hNonempty : Q ∈ xs := List.mem_filter.mpr ⟨hBlock, decide_eq_true hQ⟩
  have merge_eq (base : Declaration sp.n Node) : ∀ ys : List (Beacon sp.n),
      (∀ C ∈ ys, A.declarations C.root = decl) → ys ≠ [] →
      base.merge s (ys.map fun C => A.declarations C.root) A.heads.counts resolved =
        base.merge s [decl] A.heads.counts resolved := by
    intro ys
    induction ys generalizing base with
    | nil => simp
    | cons C ys ih =>
      intro hall _
      rw [List.map_cons, hall C List.mem_cons_self]
      by_cases h : ys = []
      · simp only [h, List.map_nil]
      change (base.merge s [decl] A.heads.counts resolved).merge s
        (ys.map fun C => A.declarations C.root) A.heads.counts resolved = _
      rw [ih _ (fun D hD => hall D (List.mem_cons_of_mem _ hD)) h]
      simp only [Declaration.merge, List.foldl_cons, List.foldl_nil, Finset.union_assoc,
        Finset.union_idempotent]
  unfold WalkInput at hA
  have hHeads : AC.views sp A q.frame q.time false = q.heads :=
    congrArg Tally.heads (List.cons.inj hA).1
  rw [← hHeads]
  let frozen := A.headView q.frame s (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))
  have hm := merge_eq frozen xs hAll (List.ne_nil_of_mem hNonempty)
  simp only [AC.views, hs, Nat.succ_ne_zero, ite_false, dite_false, Bool.false_eq_true,
    Nat.add_sub_cancel]
  exact hm

/-- Bridge the score-merge premises to the declaration recorded by the actual HEAD walk. -/
theorem scoreViewAgree_of_castInput {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {s : Nat} (hs : sp.slot q.time = s + 1)
    {Q : Beacon sp.n} (hQ : AC.uniqueProposal sp A q.frame (s + 1) Q)
    (hBlock : Q ∈ A.blocks.map Prod.fst)
    (hUnique : ∀ C ∈ q.frame.tree, C.slot = s + 1 → C = Q)
    {decl : Declaration sp.n Node} (hDecl : A.declarations Q.root = decl)
    (hBack : ∀ v ∈ decl.held, v.slot = s ∧ A.heads.counts v)
    (hResolved : ∀ v ∈ decl.support, v ∈ decl.held ∧ A.headStamp q.frame v < ⊤)
    (hHeld : ∀ v ∈ (A.headView q.frame s
        (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))).held,
      v ∈ decl.held ∨ 1 < (decl.held.filter fun w => w.signer = v.signer).card)
    (hSupport : ∀ v ∈ (A.headView q.frame s
        (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))).support,
      v ∈ decl.held → v ∈ decl.support) : ScoreViewAgree decl q.heads := by
  rw [cast_heads_eq_merge hA hs hQ hBlock hUnique hDecl]
  exact scoreViewAgree_of_merge hBack hResolved hHeld hSupport

/-- Admission's slot and support filters leave the recorded proposer view unchanged. -/
theorem proposer_heads_admission_eq {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {P : State sp.n} (hP : WalkInput sp q true P) {s : Nat} (hs : sp.slot q.time = s + 1) :
    let held := q.heads.held.filter fun v => v.slot + 1 = s + 1
    (⟨held, q.heads.support ∩ held⟩ : Declaration sp.n Node) = q.heads := by
  classical
  unfold WalkInput at hP
  have hHeads : AC.views sp P q.frame q.time true = q.heads :=
    congrArg Tally.heads (List.cons.inj hP).1
  have hRead : q.heads = P.headView q.frame s ⊤ := by
    rw [← hHeads]
    simp only [AC.views, hs, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, dite_true, ite_true]
  rw [hRead]
  have hSlot (v) (hv : v ∈ (P.headView q.frame s ⊤).held) : v.slot = s := by
    simp only [State.headView, Pool.read, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hv
    obtain ⟨⟨b, u⟩, ⟨_, hb, _⟩, rfl⟩ := hv
    exact hb
  have hFilter : ((P.headView q.frame s ⊤).held.filter fun v => v.slot + 1 = s + 1) =
      (P.headView q.frame s ⊤).held := Finset.filter_eq_self.mpr fun v hv => by rw [hSlot v hv]
  dsimp only
  rw [hFilter]
  have hSub : (P.headView q.frame s ⊤).support ⊆ (P.headView q.frame s ⊤).held :=
    Finset.filter_subset _ _
  rw [Finset.inter_eq_left.mpr hSub]

/-- Identify the merge and frozen HEAD admission on a fixed recorded cast input. -/
theorem cast_heads_carrier_of_honestProposal {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {s i j : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hs : Q.slot = s + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hhs : h.slot = Q.slot) (hy : r.2.point.HonestAt y q.time) (hMem : Q ∈ q.frame.tree)
    (hSync : AdmissionSync ep r s State.heads p.heads)
    {A : State (Fintype.card V)} (hCast : CastState r y j q h A) :
    let sp := Family.params (Reads.atCut r y j)
    let frozen := A.headView q.frame s (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))
    A.declarations Q.root = p.heads ∧ Q.acPayload.heads = p.heads ∧
      q.heads = frozen.merge s [p.heads] A.heads.counts (fun v => A.headStamp q.frame v < ⊤) ∧
      (∀ v ∈ p.heads.held, v.slot = s) ∧ p.heads.support ⊆ p.heads.held ∧
      ∀ v ∈ frozen.held, v ∈ p.heads.held ∨
        1 < (p.heads.held.filter fun w => w.signer = v.signer).card := by
  obtain ⟨_, -, hslot, hd, -, hRoot, hA, hUpper, -, hBlocks, -, -, hRec, -, -, hDecl⟩ :=
    castState_iff.mp hCast
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Run.cutTime, he] using ht
  have hDeadline : q.time ≤ slotStart r Q.slot + r.1.ΔAC := by rw [← hslot, hhs] at hd; exact hd
  have hHon : r.2.point.HonestAt (r.2.key Q.proposer) q.time :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono hDeadline hf)
  have hUnique D (hD : D ∈ q.frame.tree) (hDs : D.slot = s + 1) : D = Q := by
    have heq := slot_succ_tree_unique r hv hs hQ.1 hq hh hHon D hD hDs
    have hr : (eraseBlock D).root = Q.root := congrArg Goldilocks.Block.root heq
    exact hRoot hD hMem hr
  have hScreen := uniqueProposal_of_castReceipts hv hQ hj (hcut.symm ▸ hy)
    (hcut.trans_le hDeadline) hRec hMem
  obtain ⟨_, _, _, hHeads⟩ := proposed_carrier_views r hQ.1 (by omega) hp hpk
  obtain ⟨_, _, hpTime, _, _, _⟩ := proposed_read_walk r hs hQ.1 hp hpk
  have hpSlot : (Family.params (Reads.atCut r (r.2.key Q.proposer) i)).slot p.time = s + 1 :=
    hpTime ▸ slot_at_start r _ (s + 1)
  have hCarrier : A.declarations Q.root = p.heads := by
    rw [hDecl Q hMem, declOf_eq, hs, hHeads]
    exact proposer_heads_admission_eq (proposed_read_walkInput r hs hQ.1 hp hpk) hpSlot
  have hFiltered := proposer_heads_admission_eq (proposed_read_walkInput r hs hQ.1 hp hpk) hpSlot
  have hBatch v (hv : v ∈ p.heads.held) : v.slot = s := by
    rw [← congrArg Declaration.held hFiltered] at hv
    exact Nat.add_right_cancel (Finset.mem_filter.mp hv).2
  have hSupportHeld : p.heads.support ⊆ p.heads.held := by
    intro v hv
    rw [← congrArg Declaration.support hFiltered] at hv
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).1
  obtain ⟨u, hu⟩ := hBlocks Q hMem
  let sp := Family.params (Reads.atCut r y j)
  let frozen := A.headView q.frame s (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s+1)))
  have hFreeze : Goldilocks.AC.freeze sp (s + 1) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    unfold Goldilocks.AC.freeze Goldilocks.AC.ACParams.ts
    rw [show ((s + 1 : Nat) : Int) - 1 = s by omega]
    rfl
  obtain ⟨-, htv, hStart, -⟩ := head_cast_sends hv hq hh
  rw [htv, hhs, hs, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hStart
  have hHeld : ∀ v ∈ frozen.held, v ∈ p.heads.held ∨
      1 < (p.heads.held.filter fun w => w.signer = v.signer).card := by
    intro v hv'
    change v ∈ (A.headView q.frame s
      (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))).held at hv'
    rw [hFreeze] at hv'
    have hΔ := r.1.ΔAC_pos
    refine admissionSync_frozen hSync hj (fun _ _ hmem => hUpper hmem) ?_ _ hv'
    intro u hu hf
    have hGap : 3 * r.1.ΔAC ≤ 4 * r.1.ΔAC :=
      Int.mul_le_mul_of_nonneg_right (by decide) hΔ.le
    have hle : u ≤ q.time := hu.le.trans ((Int.add_le_add_left hGap _).trans hStart)
    exact hy (r.2.point.faultyAt_mono hle hf)
  rw [hs] at hScreen
  exact ⟨hCarrier, hHeads, cast_heads_eq_merge hA (hslot.symm.trans (hhs.trans hs)) hScreen
    (List.mem_map.mpr ⟨(Q,u), hu, rfl⟩) hUnique hCarrier, hBatch, hSupportHeld, hHeld⟩

/-- On one recorded cast input, keep the PTC lower bound, block provenance,
and the conditional agreement of the two HEAD views. -/
theorem cast_score_carrier_of_honestProposal {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {s i j : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hs : Q.slot = s + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hhs : h.slot = Q.slot) (hy : r.2.point.HonestAt y q.time) (hMem : Q ∈ q.frame.tree)
    (hSync : AdmissionSync ep r s State.heads p.heads) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
      A.declarations Q.root = p.heads ∧ Q.acPayload.heads = p.heads ∧
      (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧
      (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j+1)).node.ac.blocks ∨
        (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j+1)).node.ac.blocks) ∧
      (EarlierHeadTransport p q A s (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s+1))) →
        ScoreViewAgree p.heads q.heads) := by
  obtain ⟨A, hPtc, hCS, hKeep⟩ := walkInput_of_head_cast_ptc_kept r hv hq hh
  have hCast : CastState r y j q h A := castState_iff.mpr hCS
  have hA := (castState_iff.mp hCast).2.2.2.2.2.2.1
  obtain ⟨hCarrier, hHeads, hMerge, hBatch, hSupportHeld, hHeld⟩ :=
    cast_heads_carrier_of_honestProposal hv hQ hs hp hpk hq hh hhs hy hMem hSync hCast
  refine ⟨A, hA, hCast, hCarrier, hHeads, hPtc, hKeep, ?_⟩
  rintro ⟨hBack, hResolved, hSupport⟩
  rw [hMerge]
  exact scoreViewAgree_of_merge (fun v hv => ⟨hBatch v hv, hBack v hv⟩)
    (fun v hv => ⟨hSupportHeld hv, hResolved v hv⟩) hHeld hSupport

/-- In a constant window, a common block above both finalized floors has the
same viability on both sides. On the top branch the justified ancestor must
be present on both sides; a common numeric height alone does not suffice. -/
theorem viableHead_iff_of_window {gp : Goldilocks.Params} {ACP : Type}
    {P Y : Goldilocks.Store gp ACP} {B : Goldilocks.NodeBlock gp ACP}
    (hBP : B ∈ P.toFrame.tree) (hBY : B ∈ Y.toFrame.tree)
    (hMax : P.hmax = Y.hmax) (hHeight : (P.σ B.root).h = (Y.σ B.root).h)
    (hTop : P.hj + 1 < P.hmax ↔ Y.hj + 1 < Y.hmax)
    (hJustified : ¬ P.hj + 1 < P.hmax → (P.Anc P.J B ↔ Y.Anc Y.J B)) :
    B ∈ P.toFrame.viableHeads ↔ B ∈ Y.toFrame.viableHeads := by
  rw [Goldilocks.Store.toFrame_tree] at hBP hBY
  rw [Goldilocks.Store.toFrame_viableHeads, Goldilocks.Store.toFrame_viableHeads]
  simp only [Set.mem_ofPred_eq, hBP.1, hBP.2, hBY.1, hBY.2, true_and,
    Goldilocks.Store.isViable_iff, hTop]
  by_cases h : P.hj + 1 < P.hmax
  · simp only [hTop.mp h, true_or, and_true, hMax, hHeight]
  · rw [hJustified h]
    conv_lhs => rw [hMax, hHeight]

/-- For a block in both actual call frames, the viability waiver agrees throughout a
constant window. Only top frames need ancestry from the common justified block. -/
theorem call_viableHead_iff_of_window {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hclean : CleanRun r)
    {lo hi : Time} {M : Nat} {top : Prop} {J B : Beacon (Fintype.card V)}
    (hWin : FrameWindow r lo hi M top J) {x y : V} {i j p q : Nat}
    (hp : p < (eventLog r x i).length) (hq : q < (eventLog r y j).length)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hy : r.2.point.HonestAt y (evtTime r j))
    (hix : lo ≤ evtTime r i) (hxi : evtTime r i ≤ hi)
    (hjy : lo ≤ evtTime r j) (hyj : evtTime r j ≤ hi)
    (hBx : B ∈ (fgBeforeCall r x i p).toFrame.tree)
    (hBy : B ∈ (fgBeforeCall r y j q).toFrame.tree) :
    B ∈ (fgBeforeCall r x i p).toFrame.viableHeads ↔
      B ∈ (fgBeforeCall r y j q).toFrame.viableHeads := by
  obtain ⟨hMx, hTx, hJx⟩ := hWin x i p hp hx hix hxi
  obtain ⟨hMy, hTy, hJy⟩ := hWin y j q hq hy hjy hyj
  let X := fgBeforeCall r x i p
  let Y := fgBeforeCall r y j q
  have hrX := reachable_fgBeforeCall (r := r) x i p
  have hrY := reachable_fgBeforeCall (r := r) y j q
  have hsubX : X.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr
      ⟨x, i+1, (fgBeforeCall_tree_bounds (r := r) x i p).2 h⟩
  have hsubY : Y.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr
      ⟨y, j+1, (fgBeforeCall_tree_bounds (r := r) y j q).2 h⟩
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2 Set.Subset.rfl
  have hσ := ProtocolBlocks.σ_eq_of_mem hrX hrY hcoh.1 hsubX hsubY hBx.1 hBy.1
  have hmaxX := ProtocolBlocks.hj_lt_hmax_of_reachable hrX
  have hmaxY := ProtocolBlocks.hj_lt_hmax_of_reachable hrY
  have hTop : X.hj + 1 < X.hmax ↔ Y.hj + 1 < Y.hmax := by
    change X.hmax = X.hj + 1 ↔ top at hTx
    change Y.hmax = Y.hj + 1 ↔ top at hTy
    change X.hj < X.hmax at hmaxX
    change Y.hj < Y.hmax at hmaxY
    constructor
    · intro h
      have hn : ¬ top := fun ht => by have := hTx.mpr ht; omega
      by_contra hn'
      exact hn (hTy.mp (by omega))
    · intro h
      have hn : ¬ top := fun ht => by have := hTy.mpr ht; omega
      by_contra hn'
      exact hn (hTx.mp (by omega))
  refine viableHead_iff_of_window hBx hBy (hMx.trans hMy.symm) (congrArg (·.h) hσ) hTop ?_
  intro hn
  change ¬ X.hj + 1 < X.hmax at hn
  change X.hj < X.hmax at hmaxX
  have hEq : X.hmax = X.hj + 1 := by omega
  have ht := hTx.mp hEq
  have hJ : X.J = Y.J := (hJx ht).trans (hJy ht).symm
  rw [hJ]
  exact ⟨fun h => ProtocolBlocks.anc_of_anc_universe hrY hcoh hsubY (h.mono hsubX) hBy.1,
    fun h => ProtocolBlocks.anc_of_anc_universe hrX hcoh hsubX (h.mono hsubY) hBx.1⟩

/-- The older FULL/EMPTY split looks up the parent of the beacon being split.
That parent is in the common earlier prefix whenever it is viable in either frame. -/
theorem parentViable_iff_of_earlier {n s : Nat} {Φ Ψ : Frame n} {B : Beacon n}
    (hΦ : Goldilocks.Coherent Φ.tree) (hΨ : Goldilocks.Coherent Ψ.tree)
    (hBΦ : B ∈ Φ.tree) (hBΨ : B ∈ Ψ.tree) (hs : B.slot ≤ s)
    (hTree : {C ∈ Φ.tree | C.slot ≤ s} = {C ∈ Ψ.tree | C.slot ≤ s})
    (hHeads : ∀ C ∈ Φ.tree, C.slot ≤ s → (C ∈ Φ.viableHeads ↔ C ∈ Ψ.viableHeads))
    (hVΦ : Φ.viableHeads ⊆ Φ.tree) (hVΨ : Ψ.viableHeads ⊆ Ψ.tree) :
    ForkChoice.parentViable Φ B ↔ ForkChoice.parentViable Ψ B := by
  constructor
  · rintro ⟨C, hC, hpar⟩
    have hCΦ := hVΦ hC
    exact ⟨C, (hHeads C hCΦ ((hΦ.2 C hCΦ B hBΦ hpar).le.trans hs)).mp hC, hpar⟩
  · rintro ⟨C, hC, hpar⟩
    have hCΨ := hVΨ hC
    have hCs := (hΨ.2 C hCΨ B hBΨ hpar).le.trans hs
    have hCΦ := (hTree.ge (show C ∈ {C ∈ Ψ.tree | C.slot ≤ s} from ⟨hCΨ, hCs⟩)).1
    exact ⟨C, (hHeads C hCΦ hCs).mpr hC, hpar⟩

/-- Unlike FULL and EMPTY, a PENDING competitor on a viable branch needs no
payload or binding witness to enter the unrestricted proposer domain. -/
theorem proposer_pending_domain_of_viableTree {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {P : State sp.n} (hP : WalkInput sp q true P) {a d} (hd : q.walkDomain = some (a, d))
    {C : Beacon sp.n} (hC : C ∈ q.frame.viableTree q.frame.tree) : d ⟨C.root, .pending⟩ := by
  unfold WalkInput at hP
  have hD := congrArg Tally.walkDomain (List.cons.inj hP).1
  change some _ = q.walkDomain at hD
  rw [hd] at hD
  obtain ⟨_, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  rw [← hdom]
  simp only [true_or, ite_true, and_true]
  exact ⟨C, hC, rfl, Or.inl rfl⟩

/-- A PENDING node in the recorded voter domain has a viable descendant in its frame.
The recorded domain may be narrower than the frame, but never wider. -/
theorem voter_pending_viableTree {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {a d} (hd : q.walkDomain = some (a, d))
    (hRoot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    {C : Beacon sp.n} (hC : C ∈ q.frame.tree) (hDom : d ⟨C.root, .pending⟩) :
    C ∈ q.frame.viableTree q.frame.tree := by
  classical
  unfold WalkInput at hA
  have hD := congrArg Tally.walkDomain (List.cons.inj hA).1
  change some _ = q.walkDomain at hD
  rw [hd] at hD
  obtain ⟨_, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  rw [← hdom] at hDom
  obtain ⟨B, hB, hBr, _⟩ := hDom.1
  have hBT : B ∈ q.frame.viableTree q.frame.tree := by
    refine viableTree_mono ?_ hB
    split
    · exact Set.Subset.rfl
    · exact fun _ h => h.1
  obtain rfl := hRoot (Goldilocks.Frame.viableTree_subset hBT) hC hBr
  exact hBT

/-- Reflect a competitor with an earlier viable witness, not necessarily a viable head
itself. A witness in the new slot is deliberately outside this transfer. -/
theorem earlier_viableTree_of_witness {n s : Nat} {Φ Ψ : Frame n}
    (hΦ : Goldilocks.Coherent Φ.tree) (hΨ : ∀ B ∈ Ψ.tree, Ψ.Anc Ψ.F B)
    (hTree : ∀ B ∈ Φ.tree, B.slot ≤ s → B ∈ Ψ.tree)
    {C W : Beacon n} (hC : C ∈ Φ.tree) (hW : W ∈ Φ.tree) (hWs : W.slot ≤ s)
    (hCW : Φ.Anc C W) (hV : W ∈ Ψ.viableHeads) : C ∈ Ψ.viableTree Ψ.tree := by
  have hC' := hTree C hC ((hCW.slot_le hΦ).1.trans hWs)
  have hW' := hTree W hW hWs
  have transport {D : Beacon n} (h : Φ.Anc C D) (hDs : D.slot ≤ s) : Ψ.Anc C D := by
    induction h with
    | refl => exact .refl
    | tail _ hEdge ih =>
      obtain ⟨hB, hD, hpar⟩ := hEdge
      have hBs := (hΦ.2 _ hB _ hD hpar).le.trans hDs
      exact (ih hBs).tail ⟨hTree _ hB hBs, hTree _ hD hDs, hpar⟩
  exact Goldilocks.Frame.mem_viableTree_iff.mpr ⟨hC', hΨ C hC', W, hW', hV, transport hCW hWs⟩

/-- A rival child of a split cannot use the proposal on the chosen child's line as its
viability witness. With no other present-slot block, its witness is earlier. -/
theorem rival_witness_earlier {n s : Nat} {Φ : Frame n}
    (hΦ : Goldilocks.Coherent Φ.tree) {B C D Q W : Beacon n}
    (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) (hD : D ∈ Φ.tree) (hW : W ∈ Φ.tree)
    (hDC : D ≠ C) (hBC : C.parent = some B.root) (hBD : D.parent = some B.root)
    (hCQ : Φ.Anc C Q) (hDW : Φ.Anc D W)
    (hSlots : ∀ X ∈ Φ.tree, X.slot ≤ s) (hUnique : ∀ X ∈ Φ.tree, X.slot = s → X = Q) :
    W.slot < s := by
  refine lt_of_le_of_ne (hSlots W hW) ?_
  intro hWs
  obtain rfl := hUnique W hW hWs
  have noDesc {X Y : Beacon n} (hXt : X ∈ Φ.tree) (hXY : X ≠ Y)
      (hX : X.parent = some B.root) (hYp : Y.parent = some B.root) (hXYa : Φ.Anc X Y) : False := by
    rcases hXYa.cases_tail with he | ⟨Z, hXZ, hZY⟩
    · exact hXY he.symm
    · obtain rfl := hΦ.1 hZY.1 hB (Option.some.inj (hZY.2.2.symm.trans hYp))
      have hXL := (Goldilocks.Anc.slot_le hΦ hXZ).1
      exact (not_lt_of_ge hXL) (hΦ.2 Z hB X hXt hX)
  rcases hDW.total hΦ hCQ with h | h
  · exact noDesc hD hDC hBD hBC h
  · exact noDesc hC hDC.symm hBC hBD h

/-- A rival in the recorded voter domain is also in the proposer domain when the
earlier prefix is shared and the viability of its earlier witness transfers. -/
theorem proposer_domain_of_voter_rival {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hp : p.walkDomain = some (ap, dp)) (hq : q.walkDomain = some (aq, dq))
    {s : Nat} {B C D Q : Beacon sp.n} (hΦ : Goldilocks.Coherent q.frame.tree)
    (hB : B ∈ q.frame.tree) (hC : C ∈ q.frame.tree) (hD : D ∈ q.frame.tree)
    (hne : D ≠ C) (hBC : C.parent = some B.root) (hBD : D.parent = some B.root)
    (hCQ : q.frame.Anc C Q) (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ s)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = s → X = Q)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : ∀ X ∈ q.frame.tree, X.slot < s → X ∈ p.frame.tree)
    (hViable : ∀ X ∈ q.frame.tree, X.slot < s → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads)
    (hDom : dq ⟨D.root, .pending⟩) : dp ⟨D.root, .pending⟩ := by
  obtain ⟨W, hW, hWv, hDW⟩ := Goldilocks.Frame.viableTree_witness
    (voter_pending_viableTree hA hq hΦ.1 hD hDom)
  have hWs := rival_witness_earlier hΦ hB hC hD hW hne hBC hBD hCQ hDW hSlots hUnique
  exact proposer_pending_domain_of_viableTree hP hp (earlier_viableTree_of_witness hΦ hRooted
    (fun X hX hXs => hTree X hX (hXs.trans_lt hWs)) hD hW le_rfl hDW (hViable W hW hWs hWv))

/-- At the final edge, no older voter rival passes the gate: reflection would
give an eligible child to the proposer at its recorded stopping point. -/
theorem final_child_best_of_proposer_tip {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hp : p.walkDomain = some (ap, dp)) (hq : q.walkDomain = some (aq, dq))
    {s : Nat} {B Q : Beacon sp.n} {st : Status} (hΦ : Goldilocks.Coherent q.frame.tree)
    (hB : B ∈ q.frame.tree) (hQ : Q ∈ q.frame.tree) (hQs : Q.slot = s)
    (hBQ : ChildBinds B Q st) (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ s)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = s → X = Q)
    (hTree : p.frame.tree.Finite) (hRoot : Set.InjOn Goldilocks.Block.root p.frame.tree)
    (hF : p.frame.F ∈ p.frame.tree) (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hEarlier : ∀ X ∈ q.frame.tree, X.slot < s → X ∈ p.frame.tree)
    (hViable : ∀ X ∈ q.frame.tree, X.slot < s → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads)
    (hTip : (AC.walk sp P p.frame p.time true).2.1 = ⟨B.root, st⟩)
    (hBv : B ∈ p.frame.viableHeads → B ∈ q.frame.viableHeads)
    (hCount : q.heads.participants.card = p.heads.participants.card)
    (hScore : ∀ D ∈ q.frame.tree, D.slot < s →
      q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true =
        p.heads.score (Extends p.frame ⟨D.root, .pending⟩) true)
    (hDom : dq ⟨Q.root, .pending⟩) :
    let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
    let gate (D : Beacon sp.n) := B ∉ q.frame.viableHeads ∨ D.slot = s ∨
      q.heads.participants.card < 2 * score D
    (dq ⟨Q.root, .pending⟩ ∧ gate Q) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → dq ⟨D.root, .pending⟩ → gate D →
        score D < score Q ∨ (score D = score Q ∧ Q.root ≤ D.root) := by
  refine proposal_child_best_of_old_ineligible hQs hSlots hUnique hDom ?_
  intro D hD hDs hBD hDdom
  have hDne : D ≠ Q := fun h => hDs.ne (h ▸ hQs)
  have hDdom' := proposer_domain_of_voter_rival hP hA hp hq hΦ hB hQ hD hDne
    hBQ.1 hBD.1 .refl hSlots hUnique hRooted hEarlier hViable hDdom
  have hBs : B.slot < s := hBQ.2.1.trans_eq hQs
  exact old_child_gate_false_of_proposer_tip hP hTree hRoot hF hp
    (hEarlier B hB hBs) (hEarlier D hD hDs) (congrArg Node.root hTip)
    (by rw [hTip]; exact hBD) hDdom' hBv hDs hCount (hScore D hD hDs)

/-- A binding edge between the start and tip of a proposer walk won the
proposer's comparison at its parent. The start may already be resolved. -/
theorem headWalk_edge_best {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a : Node} {s : Nat}
    {V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {B C : Beacon n} {st : Status}
    (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) (hBind : ChildBinds B C st)
    {fuel : Nat} {X : Beacon n} {i : Status} (hX : X ∈ Φ.tree)
    (hPrefix : Extends Φ ⟨X.root, i⟩ ⟨B.root, st⟩)
    (hTip : Extends Φ ⟨C.root, .pending⟩ (headWalk Φ a s V P V dom held id fuel X i)) :
    let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    let gate (D : Beacon n) := B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D
    (⟨X.root, i⟩ ≠ (⟨B.root, st⟩ : Node) → chooseStatus Φ a s B V (P B) dom held id V = st) ∧
    (dom ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → dom ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ C.root ≤ D.root) := by
  classical
  let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
  have hBC : Extends Φ ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
    .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBind⟩⟩
  have resolved {D : Beacon n} {u : Status} (hb : ChildBinds B D u) : u ≠ .pending := by
    rintro rfl
    exact hb.2.2
  have noStop {X : Beacon n} {i j : Status} (hX : X ∈ Φ.tree)
      (hp : Extends Φ ⟨X.root, i⟩ ⟨B.root, st⟩)
      (ht : Extends Φ ⟨C.root, .pending⟩ ⟨X.root, j⟩) : False := by
    obtain ⟨Y, hY, hYr, hCY⟩ := slot_le_of_extends hRoot ht hC rfl
    obtain ⟨Z, hZ, hZr, hXZ⟩ := slot_le_of_extends hRoot hp hX rfl
    exact hBind.2.1.not_ge ((hRoot hY hX hYr ▸ hCY).trans (hRoot hZ hB hZr ▸ hXZ))
  induction fuel generalizing X i with
  | zero =>
    rw [headWalk] at hTip
    exact (noStop hX hPrefix hTip).elim
  | succ k ih =>
    let status := if i = .pending then chooseStatus Φ a s X V (P X) dom held id V else i
    let ok (D : Beacon n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds X D status ∧
      (X ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D)
    change Extends Φ ⟨C.root, .pending⟩ (if h : ∃ D, ok D ∧ ∀ E, ok E →
      score E < score D ∨ (score E = score D ∧ D.root ≤ E.root) then
        headWalk Φ a s V P V dom held id k h.choose .pending else ⟨X.root, status⟩) at hTip
    split at hTip
    · rename_i h
      have hD := h.choose_spec.1
      have hDt := headWalk_extends a s V V P dom held k h.choose .pending hD.1
      have hXD : Extends Φ ⟨X.root, status⟩ ⟨h.choose.root, .pending⟩ :=
        .single ⟨X, hX, rfl, Or.inr ⟨rfl, h.choose, hD.1, rfl, hD.2.2.1⟩⟩
      by_cases hEq : X = B
      · subst X
        have hDC := child_unique hRoot hB hD.1 hC hD.2.2.1 hBind hDt hTip
        have hSt := split_exclusive hRoot hB (resolved hD.2.2.1) (hXD.trans hDt)
          (hBC.trans hTip) (resolved hBind)
        refine ⟨fun hne => ?_, hDC ▸ ⟨hD.2.1, hD.2.2.2⟩, fun E hE hEB hEd hEg => ?_⟩
        · by_cases hi : i = .pending
          · simpa only [status, hi, ↓reduceIte] using hSt
          · exact (hne (congrArg (Node.mk B.root) ((ite_eq_right hi).symm.trans hSt))).elim
        rw [← hDC]
        exact h.choose_spec.2 E ⟨hE, hEd, hSt.symm ▸ hEB, hEg⟩
      · have hne : B.root ≠ X.root := fun h => hEq (hRoot hX hB h.symm)
        obtain ⟨j, E, hE, hXE, _, hEB⟩ := extends_child hRoot hX hPrefix hne
        have hED := child_unique hRoot hX hE hD.1 hXE hD.2.2.1 (hEB.trans (hBC.trans hTip)) hDt
        obtain ⟨hst, hbest⟩ := ih hD.1 (hED ▸ hEB) hTip
        exact ⟨fun _ => hst (fun he => resolved hBind ((congrArg Node.status he).symm)), hbest⟩
    · exact (noStop hX hPrefix hTip).elim

/-- Read the winning edge from the proposer call attached to the logged tally. -/
theorem proposer_edge_best {sp : Goldilocks.AC.ACParams} {p : Tally sp.n}
    {P : State sp.n} (hP : WalkInput sp p true P) {a d} (hd : p.walkDomain = some (a, d))
    (hRoot : Set.InjOn Goldilocks.Block.root p.frame.tree) (hF : p.frame.F ∈ p.frame.tree)
    {B C : Beacon sp.n} {st : Status} (hB : B ∈ p.frame.tree) (hC : C ∈ p.frame.tree)
    (hBind : ChildBinds B C st) (hPrefix : Extends p.frame a ⟨B.root, st⟩)
    (hTip : Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1) :
    let score (D : Beacon sp.n) := p.heads.score (Extends p.frame ⟨D.root, .pending⟩) true
    let gate (D : Beacon sp.n) := B ∉ p.frame.viableHeads ∨ D.slot = sp.slot p.time ∨
      p.heads.participants.card < 2 * score D
    (a ≠ ⟨B.root, st⟩ → chooseStatus p.frame a (sp.slot p.time) B p.heads
      (AC.splitCount sp P p.frame (sp.slot p.time) true B) d P.holds id = st) ∧
    (d ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ p.frame.tree, ChildBinds B D st → d ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ C.root ≤ D.root) := by
  classical
  unfold WalkInput at hP
  have hT := (List.cons.inj hP).1
  have hD := congrArg Tally.walkDomain hT
  have hHeads := congrArg Tally.heads hT
  unfold AC.walk at hTip
  dsimp only at hTip
  change some _ = p.walkDomain at hD
  rw [hd] at hD
  obtain ⟨ha, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  change AC.views sp P p.frame p.time true = p.heads at hHeads
  rw [ha, hdom, hHeads] at hTip
  simp only [Bool.false_eq_true, ite_false] at hTip
  have ⟨hStart, hr⟩ := AC.beacon_spec (sp := sp) (Φ := p.frame) (h := AC.anchor_root (A :=
    AC.unlock sp P p.frame p.time (AC.views sp P p.frame p.time true)) (t := p.time) hF)
  simp only [Bool.false_eq_true, ite_false] at ha
  rw [ha] at hStart hr
  have he : (⟨(AC.beacon sp p.frame a).root, a.status⟩ : Node) = a := by rw [hr]
  have hStartPath : Extends p.frame ⟨(AC.beacon sp p.frame a).root, a.status⟩ ⟨B.root, st⟩ := by
    rwa [he]
  have hEdge := headWalk_edge_best hRoot hB hC hBind hStart hStartPath hTip
  exact ⟨fun hn => hEdge.1 (fun h => hn (he.symm.trans h)), hEdge.2⟩

/-- Replay an older winning edge against every eligible voter rival. Both scores
are computed on the common prefix; a rival's viability witness need not be the rival. -/
theorem earlier_child_best_of_proposer {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hp : p.walkDomain = some (ap, dp)) (hq : q.walkDomain = some (aq, dq))
    {k : Nat} {B C Q : Beacon sp.n} {st : Status} (hΦ : Goldilocks.Coherent q.frame.tree)
    (hRoot : Set.InjOn Goldilocks.Block.root p.frame.tree) (hF : p.frame.F ∈ p.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hB : B ∈ q.frame.tree) (hC : C ∈ q.frame.tree) (hQ : Q ∈ q.frame.tree)
    (hBind : ChildBinds B C st) (hCs : C.slot ≤ k)
    (hCQ : Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hTime : sp.slot p.time = k + 1) (hPrefix : Extends p.frame ap ⟨B.root, st⟩)
    (hTip : Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1)
    (hView : ScoreViewAgree p.heads q.heads)
    (hSupport : ∀ v ∈ p.heads.support, ∃ X ∈ p.frame.tree, X.root = v.target.root ∧ X.slot ≤ k)
    (hDom : dq ⟨C.root, .pending⟩) :
    let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
    let gate (D : Beacon sp.n) := B ∉ q.frame.viableHeads ∨ D.slot = k + 1 ∨
      q.heads.participants.card < 2 * score D
    (dq ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → dq ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ C.root ≤ D.root) := by
  have earlier : ∀ X ∈ q.frame.tree, X.slot < k + 1 → X ∈ p.frame.tree := fun X hX hXs =>
    (hTree.ge ⟨hX, Nat.lt_succ_iff.mp hXs⟩).1
  have hBs := hBind.2.1.le.trans hCs
  have hBV := hViable B hB hBs
  have hcScore (x : Node) := score_eq_of_earlier_support hRoot hΦ.1 hTree hView hSupport x
  have hCount := congrArg Finset.card hView.1
  obtain ⟨_, ⟨_, hGate⟩, hBest⟩ := proposer_edge_best hP hp hRoot hF
    (earlier B hB (Nat.lt_succ_of_le hBs)) (earlier C hC (Nat.lt_succ_of_le hCs)) hBind hPrefix hTip
  refine ⟨⟨hDom, ?_⟩, ?_⟩
  · rcases hGate with hn | hs | hm
    · exact Or.inl (hn ∘ hBV.mp)
    · exact Or.inr (Or.inl (hs.trans hTime))
    · exact Or.inr (Or.inr (by simpa only [hCount, hcScore] using hm))
  · intro D hD hBD hDdom hDgate
    by_cases hDC : D = C
    · subst D
      exact Or.inr ⟨rfl, le_rfl⟩
    have hDs : D.slot < k + 1 := by
      refine lt_of_le_of_ne (hSlots D hD) fun he => ?_
      obtain rfl := hUnique D hD he
      exact hDC (child_unique hΦ.1 hB hQ hC hBD hBind .refl hCQ)
    obtain ⟨X, hX, hXr, hCX⟩ := anc_of_extends hΦ.1 hC hCQ
    have hCQ' : q.frame.Anc C Q := hΦ.1 hX hQ hXr ▸ hCX
    have hDdom' := proposer_domain_of_voter_rival hP hA hp hq hΦ hB hC hD hDC
      hBind.1 hBD.1 hCQ' hSlots hUnique hRooted earlier
      (fun X hX hXs => (hViable X hX (Nat.lt_succ_iff.mp hXs)).mp) hDdom
    have hGate' : B ∉ p.frame.viableHeads ∨ D.slot = sp.slot p.time ∨
        p.heads.participants.card <
          2 * p.heads.score (Extends p.frame ⟨D.root, .pending⟩) true := by
      rcases hDgate with hn | hs | hm
      · exact Or.inl (hn ∘ hBV.mpr)
      · exact Or.inr (Or.inl (hs.trans hTime.symm))
      · exact Or.inr (Or.inr (by simpa only [← hCount, ← hcScore] using hm))
    simpa only [hcScore] using hBest D (earlier D hD hDs) hBD hDdom' hGate'

/-- If the recorded cast anchor is at or beyond the proposer anchor on the
common line, no earlier edge visited by the cast precedes the proposer anchor.
Only the path up to the older parent needs to be in the proposer frame. -/
theorem proposer_prefix_of_cast_prefix {n k : Nat} {Φ Ψ : Frame n} {ap aq : Node}
    (hRoot : Set.InjOn Goldilocks.Block.root Ψ.tree)
    (hTree : {X ∈ Φ.tree | X.slot ≤ k} = {X ∈ Ψ.tree | X.slot ≤ k})
    {B : Beacon n} {st : Status} (hB : B ∈ Ψ.tree) (hBs : B.slot ≤ k)
    (hAnchors : Extends Ψ ap aq) (hCast : Extends Ψ aq ⟨B.root, st⟩) :
    Extends Φ ap ⟨B.root, st⟩ := by
  refine extends_transport_between (fun X hX _ _ hXB => ?_) (hAnchors.trans hCast)
  obtain ⟨Y, hY, hYr, hXY⟩ := slot_le_of_extends hRoot hXB hX rfl
  have hXs : X.slot ≤ k := (hRoot hY hB hYr ▸ hXY).trans hBs
  exact (hTree.ge ⟨hX, hXs⟩).1

/-- On the common line, the proposer starts before the binding edge or has
already reached its child. A resolved parent has no intervening status edge. -/
theorem proposer_anchor_at_or_past_edge {n : Nat} {Φ : Frame n} {ap aq y : Node}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {B C : Beacon n} {st : Status}
    (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) (hBind : ChildBinds B C st)
    (hAp : Extends Φ ap y) (hAq : Extends Φ aq ⟨B.root, st⟩)
    (hCy : Extends Φ ⟨C.root, .pending⟩ y) :
    Extends Φ ap ⟨B.root, st⟩ ∨ Extends Φ ⟨C.root, .pending⟩ ap := by
  have hBC : Extends Φ ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
    .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBind⟩⟩
  have hy : Extends Φ ⟨B.root, st⟩ y := hBC.trans hCy
  rcases extends_total hRoot hAp (hAq.trans hy) with h | h
  · exact Or.inl (h.trans hAq)
  · rcases extends_total hRoot hAp hy with h' | h'
    · exact Or.inl h'
    · rcases h'.cases_head with he | ⟨x, hx, hxa⟩
      · exact Or.inl (he ▸ .refl)
      · obtain ⟨X, hX, hXr, hs | ⟨hxp, D, hD, hDr, hXD⟩⟩ := hx
        · exfalso
          have hst : st = .pending := hs.1
          have h := hBind.2.2
          rw [hst] at h
          exact h
        · obtain rfl := hRoot hX hB hXr
          have he : x = ⟨D.root, .pending⟩ := (Node.mk.injEq ..).mpr ⟨hDr.symm, hxp⟩
          have hDa : Extends Φ ⟨D.root, .pending⟩ ap := by
            rwa [← he]
          have hDC := child_unique hRoot hB hD hC hXD hBind (hDa.trans hAp) hCy
          exact Or.inr (hDC ▸ hDa)

/-- The recorded domains expose the actual pre-retreat cast walk, so a replay
step can use the logged HEAD declaration and domain without choosing a new call. -/
theorem walk_eq_pending_of_tally_line {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {aq dq} (hD : q.walkDomain = some (aq, dq))
    (hFin : q.frame.tree.Finite) (hRoot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    (hF : q.frame.F ∈ q.frame.tree) {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree)
    (hs : Q.slot = sp.slot q.time) (hSlots : ∀ B ∈ q.frame.tree, B.slot ≤ Q.slot)
    (hAnchor : Extends q.frame aq ⟨Q.root, .pending⟩)
    (hStep : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
      let gate (D : Beacon sp.n) := B ∉ q.frame.viableHeads ∨ D.slot = Q.slot ∨
        q.heads.participants.card < 2 * score D
      chooseStatus q.frame aq Q.slot B q.heads (AC.splitCount sp A q.frame Q.slot false B)
        dq A.holds id = st ∧ (dq ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → dq ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ C.root ≤ D.root)) :
    (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ := by
  unfold WalkInput at hA
  have hViews : AC.views sp A q.frame q.time false = q.heads :=
    congrArg Tally.heads (List.cons.inj hA).1
  have hDom : (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (aq, dq) := by rw [hA]; exact hD
  refine walk_eq_pending_of_line hFin hRoot hF hQ hs hSlots ?_ ?_
  · intro a d hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hDom))
    exact hAnchor
  · intro a d hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hDom))
    rw [hViews]
    exact hStep

theorem child_binding_unique {n : Nat} {B Q : Beacon n} {u v : Status}
    (hu : ChildBinds B Q u) (hv : ChildBinds B Q v) : u = v := by
  have hU := hu.2.2
  have hV := hv.2.2
  clear hu hv
  cases u <;> cases v <;> simp_all

/-- A nontrivial path to the proposal's PENDING node ends at its unique
binding edge. This identifies the earlier prefix in the proposer frame. -/
private theorem extends_proposer_tip_of_proposal {n k : Nat} {Φ Ψ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Ψ.tree)
    (hTree : {X ∈ Φ.tree | X.slot ≤ k} = {X ∈ Ψ.tree | X.slot ≤ k})
    {B Q : Beacon n} {st : Status} (hB : B ∈ Ψ.tree) (hQ : Q ∈ Ψ.tree)
    (hBind : ChildBinds B Q st) (hBs : B.slot ≤ k) {x : Node}
    (hX : x ≠ ⟨Q.root, .pending⟩) (hx : Extends Ψ x ⟨Q.root, .pending⟩) :
    Extends Φ x ⟨B.root, st⟩ := by
  rcases hx.cases_tail with he | ⟨z, hxz, hzQ⟩
  · exact (hX he.symm).elim
  obtain ⟨D, hD, hDz, hs | ⟨_, C, hC, hCr, hDC⟩⟩ := hzQ
  · exact (hs.2.2 rfl).elim
  have hCQ : C = Q := hRoot hC hQ hCr
  subst C
  have hDB : D = B := hRoot hD hB (Option.some.inj (hDC.1.symm.trans hBind.1))
  subst D
  have hst := child_binding_unique hDC hBind
  have hz : z = ⟨B.root, st⟩ := (Node.mk.injEq ..).mpr ⟨hDz.symm, hst⟩
  exact proposer_prefix_of_cast_prefix hRoot hTree hB hBs (hz ▸ hxz) .refl

/-- A resolved status cannot receive singleton HEAD support at its own slot. -/
theorem proposer_fresh_support_off_split {sp : Goldilocks.AC.ACParams} {P : State sp.n}
    {p : Tally sp.n} (hP : WalkInput sp p true P) {k : Nat} (ht : sp.slot p.time = k + 1)
    (hFin : p.frame.tree.Finite) (hRoot : Set.InjOn Goldilocks.Block.root p.frame.tree)
    {B : Beacon sp.n} (hB : B ∈ p.frame.tree) (hs : B.slot = k) {s : Status}
    (hne : s ≠ .pending) {v : HeadVote sp.n} (hv : v ∈ p.heads.support) :
    ¬ Extends p.frame ⟨B.root, s⟩ v.target := by
  classical
  obtain ⟨D, hD, hDr, hDs⟩ := tally_proposer_support sp P hP ht v hv
  have hViews : AC.views sp P p.frame p.time true = p.heads :=
    congrArg Tally.heads (List.cons.inj hP).1
  rw [← hViews] at hv
  have hv : v ∈ (P.headView p.frame k ⊤).support := by simpa [AC.views, ht] using hv
  obtain ⟨hheld, hstamp⟩ := Finset.mem_filter.mp hv
  have vs : v.slot = k := by
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hheld
    obtain ⟨⟨w, t⟩, ⟨_, hw, _⟩, rfl⟩ := hheld
    exact hw
  intro hpath
  obtain ⟨E, hE, hEr, hBE⟩ := slot_le_of_extends hRoot hpath hB rfl
  obtain rfl := hRoot hE hD (hEr.trans hDr.symm)
  have heq : E.slot = k := le_antisymm hDs (hs ▸ hBE)
  have hr := root_eq_of_extends_slot hRoot hB hpath hE hEr (hs.symm ▸ hDs)
  unfold State.headStamp at hstamp
  split at hstamp
  · rename_i hshape
    obtain ⟨X, hX, hXr, _, hXp⟩ := hshape
    obtain rfl := hRoot hX hE (hXr.trans hEr.symm)
    have hvEq : v.target = ⟨B.root, .pending⟩ :=
      (Node.mk.injEq ..).mpr ⟨hr, hXp (heq.trans vs.symm)⟩
    have hback := split_extends hB .pending s (fun h => (h rfl).elim)
    exact hne (congrArg Node.status (extends_antisymm hFin hRoot (hvEq ▸ hpath) hback))
  · exact (not_top_lt hstamp).elim

/-- The score gate for a viable older FULL rival against a viable EMPTY binding. -/
def OlderFullWins {n : Nat} (Φ : Frame n) (J : Declaration n Node) (B : Beacon n) : Prop :=
  let f := J.score (Extends Φ ⟨B.root, .full⟩) true
  let e := J.score (Extends Φ ⟨B.root, .empty⟩) true
  (¬ ForkChoice.parentViable Φ B ∨ J.participants.card < 2 * f) ∧ e ≤ f
theorem olderFullWins_iff {n : Nat} {Φ : Frame n} {J : Declaration n Node} {B : Beacon n} :
    OlderFullWins Φ J B ↔ (¬ ForkChoice.parentViable Φ B ∨
      J.participants.card < 2 * J.score (Extends Φ ⟨B.root, .full⟩) true) ∧
      J.score (Extends Φ ⟨B.root, .empty⟩) true ≤ J.score (Extends Φ ⟨B.root, .full⟩) true :=
  Iff.rfl

/-- Shrinking the rival's domain preserves the chosen split when the chosen
status stays eligible and the fresh PTC comparison moves toward that status. -/
theorem split_replay {n k : Nat} {Φ Ψ : Frame n} {B : Beacon n}
    {a b : Node} {H J : Declaration n Node} {p q : PtcCount n} {dp dq : Node → Prop}
    {P A : State n} {st : Status} (hs : B.slot ≤ k) (hne : st ≠ .pending)
    (hChosen : chooseStatus Φ a (k + 1) B H p dp P.holds id = st)
    (hDomain : dq ⟨B.root, st⟩)
    (hRivalF : st = .empty → dq ⟨B.root, .full⟩ →
      (B.slot = k ∧ directMajority B q ∨ B.slot < k ∧ OlderFullWins Ψ J B) → dp ⟨B.root, .full⟩)
    (hRivalE : st = .full → dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩)
    (hQHeld : st = .full → FullHeld A.holds id B)
    (hPHeld : dp ⟨B.root, .full⟩ → FullHeld P.holds id B)
    (hScore : ∀ s, H.score (Extends Φ ⟨B.root, s⟩) true =
      J.score (Extends Ψ ⟨B.root, s⟩) true)
    (hTie : B.slot = k → J.score (Extends Ψ ⟨B.root, .full⟩) true =
      J.score (Extends Ψ ⟨B.root, .empty⟩) true)
    (hSeats : H.participants.card = J.participants.card)
    (hParent : B.slot < k → (ForkChoice.parentViable Φ B ↔ ForkChoice.parentViable Ψ B))
    (hLive : B.slot = k → st = .full → directMajority B p → directMajority B q)
    (hFrozen : B.slot = k → st = .empty → directMajority B q → directMajority B p) :
    chooseStatus Ψ b (k + 1) B J q dq A.holds id = st := by
  classical
  have hlt : ¬ k + 1 ≤ B.slot := by omega
  by_cases h : B.slot = k
  · have heq : k + 1 = B.slot + 1 := by omega
    simp only [chooseStatus, heq, Nat.not_succ_le_self, ite_false, ite_true, hScore] at hChosen ⊢
    cases st with
    | pending => exact (hne rfl).elim
    | full => split_ifs at hChosen ⊢ <;> grind
    | empty =>
      have hF (hd : dq ⟨B.root, .full⟩) (hm : directMajority B q) := hRivalF rfl hd (.inl ⟨h, hm⟩)
      have := hTie h
      split_ifs at hChosen ⊢ <;> grind
  · have hlt' := lt_of_le_of_ne hs h
    have heq : k + 1 ≠ B.slot + 1 := by omega
    simp only [chooseStatus, hlt, heq, ite_false, ForkChoice.olderStatus, hScore,
      hSeats, hParent hlt'] at hChosen ⊢
    cases st with
    | pending => exact (hne rfl).elim
    | full => split_ifs at hChosen ⊢ <;> grind
    | empty =>
      have hF (hd : dq ⟨B.root, .full⟩)
          (hg : ¬ ForkChoice.parentViable Ψ B ∨
            J.participants.card < 2 * J.score (Extends Ψ ⟨B.root, .full⟩) true)
          (he : J.score (Extends Ψ ⟨B.root, .empty⟩) true ≤
            J.score (Extends Ψ ⟨B.root, .full⟩) true) :=
        hRivalF rfl hd (.inr ⟨hlt', show OlderFullWins Ψ J B from ⟨hg, he⟩⟩)
      split_ifs at hChosen ⊢ <;> grind

/-- The recorded raw cast walk has already traversed the prefix before the proposer anchor.
Only binding edges at or beyond that anchor need to replay the proposer comparison. -/
theorem walk_eq_pending_of_proposer_comparisons {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hp : p.walkDomain = some (ap, dp)) (hq : q.walkDomain = some (aq, dq))
    {k : Nat} {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree) (hQs : Q.slot = k + 1)
    (hTime : sp.slot p.time = k + 1) (hCastTime : sp.slot q.time = k + 1)
    (hΦ : Goldilocks.Coherent q.frame.tree) (hFin : q.frame.tree.Finite)
    (hFq : q.frame.F ∈ q.frame.tree) (hFp : p.frame.F ∈ p.frame.tree)
    (hΨ : Goldilocks.Coherent p.frame.tree) (hPFin : p.frame.tree.Finite)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hVq : q.frame.viableHeads ⊆ q.frame.tree) (hVp : p.frame.viableHeads ⊆ p.frame.tree)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hView : ScoreViewAgree p.heads q.heads)
    (hCastRooted : ∀ X ∈ q.frame.tree, q.frame.Anc q.frame.F X)
    (hCastBound : BoundTree q.frame.tree)
    (hLocks : ∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) → Extends q.frame l.target ⟨Q.root, .pending⟩)
    (hProposal : AC.uniqueProposal sp A q.frame (sp.slot q.time) Q)
    (hReady : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id)
    (hFrozenViable : ∃ W ∈ q.frame.viableHeads, W ∈ q.frame.tree ∧ q.frame.Anc Q W ∧
      (A.targetStamp ⟨W.root, .pending⟩ < Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc W C))
    (hPrefixStatus : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = st)
    (hPrefixChild : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ap →
      let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
      (B ∉ q.frame.viableHeads ∨ C.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score C) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → D ≠ C → score D < score C)
    (hPrefixEnd : ∀ B ∈ q.frame.tree, ap.root = B.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = ap.status)
    {R : Beacon sp.n} {u : Status} (hR : R ∈ q.frame.tree) (hBindQ : ChildBinds R Q u)
    (hTip : (AC.walk sp P p.frame p.time true).2.1 = ⟨R.root, u⟩)
    (hSplitF : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ →
      (B.slot = k ∧ directMajority B (AC.splitCount sp A q.frame (k + 1) false B) ∨ B.slot < k ∧
        OlderFullWins q.frame q.heads B) →
      dp ⟨B.root, .full⟩)
    (hSplitE : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full →
      Extends q.frame ap ⟨B.root, .full⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩)
    (hFrozenPtc : ∀ w t, (w, t) ∈ A.ptc → w.slot = k →
      t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts w)
    (hLivePtc : ∀ w t, (w, t) ∈ P.ptc → w.slot = k → A.ptc.counts w) :
    (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ := by
  have hRoot := hΨ.1
  have hpDom : (AC.walk sp P p.frame p.time true).1.tallies.head?.bind Tally.walkDomain =
      some (ap, dp) := by rw [show _ = _ from hP]; exact hp
  have hqDom : (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (aq, dq) := by rw [show _ = _ from hA]; exact hq
  have hViews := (walk_head_eq hA hq).1.symm
  have hFinalized := anchored_of_bound hCastRooted hCastBound
    (y := ⟨Q.root, .pending⟩) ⟨Q, hQ, rfl⟩
  have hAnchor := walk_anchor_below hA hq hFinalized hLocks
  have hDomain (C : Beacon sp.n) (hC : C ∈ q.frame.tree)
      {st : Status} (hCQ : Extends q.frame ⟨C.root, st⟩ ⟨Q.root, .pending⟩) : dq ⟨C.root, st⟩ :=
    cast_domain_of_proposal_line hA hq hFin hΦ.1 hFq hProposal hReady hFrozenViable _
      (anchored_of_bound hCastRooted hCastBound ⟨C, hC, rfl⟩) hCQ
  have earlier : ∀ X ∈ q.frame.tree, X.slot < k + 1 → X ∈ p.frame.tree := fun X hX hXs =>
    (hTree.ge ⟨hX, Nat.lt_succ_iff.mp hXs⟩).1
  have hRs := Nat.lt_succ_iff.mp (hBindQ.2.1.trans_eq hQs)
  have hRp := earlier R hR (Nat.lt_succ_of_le hRs)
  have hFinalStatus (hne : ap ≠ ⟨R.root, u⟩) :
      chooseStatus p.frame ap (k + 1) R p.heads (AC.splitCount sp P p.frame (k + 1) true R)
        dp P.holds id = u := by
    obtain ⟨S, hS, _, hSr, hStatus⟩ :=
      proposer_walk_tip_status sp P p.frame p.time hRoot hFp hP hp
    dsimp only at hSr hStatus
    rw [hTip] at hSr hStatus
    have hSR : S = R := hRoot hS hRp hSr.symm
    rw [hSR] at hStatus
    rcases hStatus with ⟨hAnchorBeacon, _, hu⟩ | hu
    · have hpa : ∃ X ∈ p.frame.tree, X.root = ap.root :=
        root_of_extends_left ⟨R, hRp, rfl⟩ (hTip ▸ recorded_anchor_extends hFp hpDom)
      obtain ⟨_, hr⟩ := AC.beacon_spec (sp := sp) (Φ := p.frame) (h := hpa)
      exact (hne ((Node.mk.injEq ..).mpr ⟨hr.symm.trans (congrArg Goldilocks.Block.root
        hAnchorBeacon).symm, hu.symm⟩)).elim
    · rw [← hTime]
      exact hu.symm
  have hAp := recorded_anchor_extends hFp hpDom
  rw [hTip] at hAp
  have hProposerLine : Extends q.frame ap ⟨Q.root, .pending⟩ :=
    (proposer_prefix_of_cast_prefix hRoot hTree.symm hRp
      hRs hAp .refl).tail ⟨R, hR, rfl, Or.inr ⟨rfl, Q, hQ, rfl, hBindQ⟩⟩
  have hProposerReach : Extends q.frame ap (AC.walk sp A q.frame q.time false).2.1 := by
    rcases extends_total hΦ.1 hProposerLine hAnchor with h | h
    · exact h.trans (recorded_anchor_extends hFq hqDom)
    · obtain ⟨B, hB, hBr⟩ := root_of_extends_left ⟨Q, hQ, rfl⟩ hProposerLine
      refine walk_through hA hq hFin hΦ.1 hB hBr.symm h hPrefixStatus ?_ (hPrefixEnd B hB hBr.symm)
      intro X C st hX hC hBind hCast hCap
      obtain ⟨hGate, hBest⟩ := hPrefixChild X C st hX hC hBind hCast hCap
      exact ⟨⟨hDomain C hC (hCap.trans hProposerLine), hGate⟩, hBest⟩
  refine walk_eq_pending_of_checkpoint hFin hΦ.1 hFq hQ (hQs.trans hCastTime.symm)
    (by simpa only [hQs] using hSlots) ?_ (fun _ => ap)
    (fun _ _ _ => ⟨hProposerLine, hProposerReach⟩) ?_
  · intro a d hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hqDom))
    exact hAnchor
  intro a d hd B C st hB hC hBind _ hProposer hCQ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hqDom))
  rw [hViews, hQs]
  have hCd := hDomain C hC hCQ
  have hSupport := tally_proposer_support sp P hP hTime
  have hBs : B.slot < k + 1 := hBind.2.1.trans_le (hSlots C hC)
  have hBs' := Nat.lt_succ_iff.mp hBs
  have hResolved : st ≠ .pending := by
    intro he
    rw [he] at hBind
    exact hBind.2.2
  have finalEdge (he : C.slot = k + 1) : C = Q ∧ B = R ∧ st = u := by
    obtain rfl := hUnique C hC he
    obtain rfl := hΦ.1 hB hR (Option.some.inj (hBind.1.symm.trans hBindQ.1))
    exact ⟨rfl, rfl, child_binding_unique hBind hBindQ⟩
  have hChosen (hne : ap ≠ ⟨B.root, st⟩) :
      chooseStatus p.frame ap (k + 1) B p.heads (AC.splitCount sp P p.frame (k + 1) true B)
        dp P.holds id = st := by
    rcases (hSlots C hC).lt_or_eq with hCs | hCs
    · have hPrefix := proposer_prefix_of_cast_prefix hΦ.1 hTree hB hBs' hProposer .refl
      have hEarlierTip :
          Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1 := by
        rw [hTip]
        refine extends_proposer_tip_of_proposal hΦ.1 hTree hR hQ hBindQ hRs (fun he => ?_) hCQ
        exact hCs.ne (hΦ.1 hC hQ (congrArg Node.root he) ▸ hQs)
      rw [← hTime]
      exact (proposer_edge_best hP hp hRoot hFp (earlier B hB hBs) (earlier C hC hCs)
        hBind hPrefix hEarlierTip).1 hne
    · obtain ⟨_, rfl, rfl⟩ := finalEdge hCs
      exact hFinalStatus hne
  refine ⟨?_, ?_⟩
  · intro _
    by_cases he : ap = ⟨B.root, st⟩
    · rw [← hCastTime]
      have hst : ap.status = st := congrArg Node.status he
      rw [← hst]
      exact hPrefixEnd B hB (congrArg Node.root he) (fun hn => hResolved (hst.symm.trans hn))
    have hChosen := hChosen he
    have hPath := (Relation.ReflTransGen.single (show RefinedEdge q.frame ⟨B.root, st⟩
      ⟨C.root, .pending⟩ from ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBind⟩⟩)).trans hCQ
    have hParent := parentViable_iff_of_earlier hΦ hΨ hB (earlier B hB hBs) hBs'
      hTree.symm hViable hVq hVp
    have hPHeld (hd : dp ⟨B.root, .full⟩) : FullHeld P.holds id B := by
      have hP' : (AC.walk sp P p.frame p.time true).1.tallies =
          {p with emittedHead := none} :: P.tallies := hP
      have hPd : ({p with emittedHead := none} : Tally sp.n).walkDomain = some (ap, dp) := hp
      obtain ⟨D, hD, hDr, hr⟩ := (proposer_tally_domain sp P p.frame p.time hP').2 ap dp hPd _ hd
      obtain rfl := hRoot hD.1 (earlier B hB hBs) hDr
      have hFull : Status.full ≠ Status.pending := by decide
      obtain ⟨E, hHeld, hBinds, -⟩ := (hr.resolve_left hFull).1 rfl
      exact ⟨E, hHeld, hBinds⟩
    refine split_replay hBs' hResolved hChosen (hDomain B hB hPath)
      (fun he => hSplitF B C hB hC (he ▸ hBind) (he ▸ hProposer) hCQ)
      (fun he => hSplitE B C hB hC (he ▸ hBind) (he ▸ hProposer) hCQ)
      (fun he => ?_) hPHeld (fun s => score_eq_of_earlier_support hRoot hΦ.1 hTree hView hSupport _)
      ?_ (congrArg Finset.card hView.1) (fun _ => hParent.symm) ?_ ?_
    · obtain ⟨E, hHeld, hBinds, -⟩ := hReady B hB (he ▸ hPath)
      exact ⟨E, hHeld, hBinds⟩
    · intro hFresh
      rw [← score_eq_of_earlier_support hRoot hΦ.1 hTree hView hSupport,
        ← score_eq_of_earlier_support hRoot hΦ.1 hTree hView hSupport]
      classical
      unfold Declaration.score
      congr 1
      ext v
      have hOff {s : Status} (hs : s ≠ .pending) :
          ¬ ∃ a ∈ p.heads.support, a.signer = v ∧ Extends p.frame ⟨B.root, s⟩ a.target :=
        fun ⟨a, ha, _, hpath⟩ => proposer_fresh_support_off_split hP hTime hPFin hRoot
          (earlier B hB hBs) hFresh hs ha hpath
      simp only [Finset.mem_filter]
      split
      · rfl
      · refine and_congr_right (fun _ => ⟨?_, ?_⟩)
        · rintro ⟨a, ha, hs, hpath⟩
          exact (hOff (s := .full) (by decide) ⟨a, hs, ha.2, hpath⟩).elim
        · rintro ⟨a, ha, hs, hpath⟩
          exact (hOff (s := .empty) (by decide) ⟨a, hs, ha.2, hpath⟩).elim
    · intro hFresh he hm
      have hCslot : C.slot = k + 1 := by have := hBind.2.1; have := hSlots C hC; omega
      have hBound : AC.fullBound sp A q.frame (k + 1) B :=
        ⟨Q, hCastTime ▸ hProposal, hUnique C hC hCslot ▸ he ▸ hBind⟩
      exact (splitCount_toward_binding sp P A p.frame q.frame (k + 1) B
        (hFresh.symm ▸ hFrozenPtc) (hFresh.symm ▸ hLivePtc)).1 hBound hm
    · intro hFresh he hm
      have hBound : ¬ AC.fullBound sp A q.frame (k + 1) B := by
        rintro ⟨D, hD, hBD⟩
        have hCslot : C.slot = k + 1 := by have := hBind.2.1; have := hSlots C hC; omega
        have hDC := (hUnique D hD.1 hD.2.1).trans (hUnique C hC hCslot).symm
        cases he.symm.trans (child_binding_unique hBind (hDC ▸ hBD))
      exact (splitCount_toward_binding sp P A p.frame q.frame (k + 1) B
        (hFresh.symm ▸ hFrozenPtc) (hFresh.symm ▸ hLivePtc)).2 hBound hm
  rcases (hSlots C hC).lt_or_eq with hCs | hCs
  · have hCs' := Nat.lt_succ_iff.mp hCs
    have hPrefix :=
      proposer_prefix_of_cast_prefix hΦ.1 hTree hB (hBind.2.1.le.trans hCs') hProposer .refl
    have hEarlierTip :
        Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1 := by
      rw [hTip]
      refine extends_proposer_tip_of_proposal hΦ.1 hTree hR hQ hBindQ hRs (fun he => ?_) hCQ
      have he' := hΦ.1 hC hQ (congrArg Node.root he)
      exact hCs.ne (he' ▸ hQs)
    exact earlier_child_best_of_proposer hP hA hp hq hΦ hRoot hFp hRooted hTree hViable hB hC hQ
      hBind hCs' hCQ hSlots hUnique hTime hPrefix hEarlierTip hView hSupport hCd
  · obtain rfl := hUnique C hC hCs
    obtain rfl := hΦ.1 hB hR (Option.some.inj (hBind.1.symm.trans hBindQ.1))
    have hst' := child_binding_unique hBind hBindQ
    exact final_child_best_of_proposer_tip hP hA hp hq hΦ hB hQ hQs hBind hSlots hUnique hPFin hRoot
      hFp hRooted earlier (fun X hX hXs => (hViable X hX (Nat.lt_succ_iff.mp hXs)).mp)
      (hst'.symm ▸ hTip) (hViable B hB (Nat.lt_succ_iff.mp (hBind.2.1.trans_eq hQs))).mpr
      (congrArg Finset.card hView.1.symm)
      (fun D _ _ =>
        (score_eq_of_earlier_support hRoot hΦ.1 hTree hView hSupport ⟨D.root, .pending⟩).symm)
      hCd

theorem recorded_domain_exists {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} {proposer : Bool} (h : WalkInput sp q proposer A) :
    ∃ a d, q.walkDomain = some (a, d) := by
  have hd := congrArg Tally.walkDomain (List.cons.inj h).1
  exact ⟨_, _, hd.symm⟩

private theorem erased_frame_ok {n : Nat} {Φ : Frame n} (hΦ : Goldilocks.FrameOK Φ) :
    Goldilocks.FrameOK (eraseFrame Φ) := by
  refine ⟨hΦ.finite.image _, ⟨?_, ?_⟩, ⟨⟨_, hΦ.rooted.1, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    exact congrArg eraseBlock (hΦ.coherent.1 hB hC he)
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    exact hΦ.coherent.2 B hB C hC he
  · rintro _ ⟨C, hC, rfl⟩
    exact anc_erase (hΦ.rooted.2 C hC)
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hΦ.viableHeads_subset hC, rfl⟩

-- Without a resolved-tip witness, a FULL header suffices and an EMPTY header needs eligibility.
theorem recorded_proposer_tip_of_binding {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {i k : Nat}
    {Q R : Beacon (Fintype.card V)} (hQs : Q.slot = k + 1) (hQ : Proposed ep r i Q)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) (hFrame : Goldilocks.FrameOK p.frame)
    (hR : R ∈ p.frame.tree) {u : Status} (hBind : ChildBinds R Q u) :
    let sp := Family.params (Reads.atCut r (r.2.key Q.proposer) i)
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
    let x := (AC.walk sp P p.frame p.time true).2.1
    (x.status ≠ .pending ∨ (u = .empty → R ∈ p.frame.viableHeads ∨
      ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) → x = ⟨R.root, u⟩ := by
  intro sp P x hResolve
  obtain ⟨-, hFrameEq, ht, hNone, hPar, hPay⟩ := proposed_read_walk r hQs hQ hp hpk
  have hP : WalkInput sp p true P := proposed_read_walkInput r hQs hQ hp hpk
  have he : {p with emittedHead := none} = p := by cases p; simp_all
  have hw := hP.trans (congrArg (· :: P.tallies) he)
  have hParent : Q.parent = some (AC.walk sp P p.frame p.time true).2.2.head.root := by
    simpa only [ht, hFrameEq] using hPar
  have hPayload : Q.acPayload.parentPayload = (if x.status = .full then
      some (AC.walk sp P p.frame p.time true).2.2.head.acPayload.bid.digest else none) := by
    simpa only [x, ht, hFrameEq] using hPay
  obtain ⟨a, d, hd⟩ := recorded_domain_exists hP
  obtain ⟨B, hB, hHead, hRoot, hCase⟩ :=
    proposer_walk_tip_status sp P p.frame p.time hFrame.coherent.1 hFrame.rooted.1 hw hd
  rw [hHead] at hParent
  obtain rfl := hFrame.coherent.1 hR hB (Option.some.inj (hBind.1.symm.trans hParent))
  change x.root = R.root at hRoot
  refine (Node.mk.injEq ..).mpr ⟨hRoot, ?_⟩
  rw [hHead] at hPayload
  have hx : x.status ≠ .pending := by
    rcases hResolve with hx | hEmpty
    · exact hx
    intro hx
    have hu : u = .empty := by
      have hStatus := hBind.2.2
      have hNo : Q.acPayload.parentPayload = none := by
        simpa only [hx, reduceCtorEq, ↓reduceIte] using hPayload
      cases u
      · exact hStatus.elim
      · have h := hStatus.symm.trans hNo
        contradiction
      · rfl
    have hV : R ∈ p.frame.viableTree p.frame.tree := by
      rcases hEmpty hu with h | ⟨C, hC, hRC⟩
      · exact ⟨hR, hFrame.rooted.2 R hR, R, hR, h, .refl⟩
      · obtain ⟨hCt, _, W, hWt, hWv, hCW⟩ := hC
        exact ⟨hR, hFrame.rooted.2 R hR, W, hWt, hWv,
          (Relation.ReflTransGen.single ⟨hR, hCt, hRC.1⟩).trans hCW⟩
    have hdE : d ⟨R.root, .empty⟩ := by
      unfold WalkInput AC.walk at hP
      have he := congrArg Tally.walkDomain (List.cons.inj hP).1
      rw [hd] at he
      have hdom := congrArg Prod.snd (Option.some.inj he)
      dsimp only [Prod.snd] at hdom
      rw [← hdom]
      exact ⟨⟨R, hV, rfl, Or.inr ⟨nofun, hEmpty hu⟩⟩, Or.inl (Or.inl rfl), Or.inl rfl⟩
    have hs : R.slot < sp.slot p.time := by
      rw [ht, slot_at_start r _ (k + 1), ← hQs]
      exact hBind.2.1
    change (x.status = .pending) at hx
    rcases hCase with ⟨-, ha, he⟩ | he
    · exact ha (he.symm.trans hx)
    · have h := he.symm.trans hx
      classical
      unfold chooseStatus at h
      simp only [not_le.mpr hs, ite_false, ForkChoice.olderStatus] at h
      split_ifs at h
  have hStatus := hBind.2.2
  change x.status = u
  generalize x.status = s at hx hPayload ⊢
  cases u <;> cases s <;> first | rfl | exact (hx rfl).elim | simp at hStatus hPayload
  all_goals have h := hStatus.symm.trans hPayload; contradiction

/-- Replay obligations for a fixed cast input, so relay evidence and replay cannot use
different witnesses for the same tally. -/
abbrev DeadlineReplayFor {sp : Goldilocks.AC.ACParams} (P A : State sp.n) (k : Nat)
    (p q : Tally sp.n) (Q : Beacon sp.n) (h : HeadVote sp.n) (post : State sp.n)
    (fullBack : State sp.n → (Node → Prop) → Beacon sp.n → Prop) : Prop :=
    ∃ ap aq dp dq, WalkInput sp q false A ∧
      p.walkDomain = some (ap, dp) ∧ q.walkDomain = some (aq, dq) ∧
      A.ptc ⊆ post.ptc ∧
      (Q ∈ q.frame.viableHeads →
      (∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
        (∃ B ∈ q.frame.tree, B.root = l.target.root) →
        Extends q.frame l.target ⟨Q.root, .pending⟩) →
      (∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
        Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ap →
        chooseStatus q.frame aq (sp.slot q.time) B q.heads
          (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = st) →
      (∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
        Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ap →
        let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
        (B ∉ q.frame.viableHeads ∨ C.slot = sp.slot q.time ∨
          q.heads.participants.card < 2 * score C) ∧
        ∀ D ∈ q.frame.tree, ChildBinds B D st → D ≠ C → score D < score C) →
      (∀ B ∈ q.frame.tree, ap.root = B.root → ap.status ≠ .pending →
        chooseStatus q.frame aq (sp.slot q.time) B q.heads
          (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = ap.status) →
      (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
        Extends q.frame ap ⟨B.root, .empty⟩ →
        Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
        dq ⟨B.root, .full⟩ → fullBack A dp B) →
      (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full →
        Extends q.frame ap ⟨B.root, .full⟩ →
        Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
        dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩) →
      (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
        t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) →
      (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v) →
      (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ ∧
      h.target = ⟨Q.root, .pending⟩)

/-- Shared replay result, parameterized by the FULL rival transport guarantee. -/
abbrev DeadlineReplayWith {sp : Goldilocks.AC.ACParams} (P : State sp.n) (k : Nat)
    (p q : Tally sp.n) (Q : Beacon sp.n) (h : HeadVote sp.n) (post : State sp.n)
    (fullBack : State sp.n → (Node → Prop) → Beacon sp.n → Prop) : Prop :=
  ∃ A, DeadlineReplayFor (sp := sp) P A k p q Q h post fullBack

/-- The recorded walk reaches the proposal given its prefix, rival-domain, and PTC inputs. -/
abbrev DeadlineReplay {sp : Goldilocks.AC.ACParams} (P : State sp.n) (k : Nat)
    (p q : Tally sp.n) (Q : Beacon sp.n) (h : HeadVote sp.n) (post : State sp.n) : Prop :=
  DeadlineReplayWith (sp := sp) P k p q Q h post fun _ dp B => dp ⟨B.root, .full⟩

/-- Replay only requires FULL rival transport when that rival can win the cast comparison. -/
abbrev DeadlineReplayWithRivalGate {sp : Goldilocks.AC.ACParams} (P : State sp.n) (k : Nat)
    (p q : Tally sp.n) (Q : Beacon sp.n) (h : HeadVote sp.n) (post : State sp.n) : Prop :=
  DeadlineReplayWith (sp := sp) P k p q Q h post fun A dp B =>
    (B.slot = k ∧ directMajority B (AC.splitCount sp A q.frame (k + 1) false B) ∨ B.slot < k ∧
      OlderFullWins q.frame q.heads B) → dp ⟨B.root, .full⟩

private theorem deadline_replay_at_input {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hQs : Q.slot = k + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hMem : Q ∈ q.frame.tree)
    {A : State (Fintype.card V)} (hCast : let sp := Family.params (Reads.atCut r y j)
      WalkInput sp q false A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = Q.slot ∧ AC.uniqueProposal sp A q.frame Q.slot Q ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hFrameQ : Goldilocks.FrameOK q.frame)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hView : ScoreViewAgree p.heads q.heads)
    (hResolve : (AC.walk (Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
      (∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
        ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) :
    let sp := Family.params (Reads.atCut r y j)
    DeadlineReplayFor (sp := sp)
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) A k p q Q h (Reads.atCut r y (j + 1)).node.ac
      (fun A dp B => (B.slot = k ∧ directMajority B (AC.splitCount sp A q.frame (k + 1) false B) ∨
        B.slot < k ∧ OlderFullWins q.frame q.heads B) → dp ⟨B.root, .full⟩) := by
  let sp := Family.params (Reads.atCut r y j)
  let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
    (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hh
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have hCastBound : BoundTree q.frame.tree := by
    have hKeep := (tally_frame_retained r.2 hv y j hj q hq).2
    have hBound := boundTree_erase
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    exact boundTree_iff.mpr fun C hC B hB => boundTree_iff.mp hBound C (hKeep hC) B (hKeep hB)
  have hP : WalkInput sp p true P := proposed_read_walkInput r hQs hQ.1 hp hpk
  obtain ⟨-, hpFrame, hpTime, -, -, -⟩ := proposed_read_walk r hQs hQ.1 hp hpk
  have hFrameP : Goldilocks.FrameOK p.frame := by
    rw [hpFrame]
    change Goldilocks.FrameOK (eraseFrame
      (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.fg.toFrame)
    rw [proposalRead_fg_eq_atCut]
    exact erased_frame_ok (Goldilocks.Store.frame_realization _ _ _ _
      (reachable_atCut (r := r) (r.2.key Q.proposer) i))
  have hpSlot : sp.slot p.time = k + 1 := hpTime ▸ slot_at_start r _ (k + 1)
  have hTick : r.2.events[i]? = some (Model.Event.tick (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))) := by simpa only [hQs] using hQ.1.1
  obtain ⟨hSlot, -⟩ := Family.lockSlot_proposalRead r hv rfl hTick
  have hFs : p.frame.F.slot ≤ k := by
    have hF := hFrameP.rooted.1
    rw [hpFrame] at hF ⊢
    obtain ⟨F, hF, hEq⟩ := hF
    rw [← hEq]
    exact (AC.lockSlot_iff.mp hSlot).1 F hF.1
  have hFq := (hTree.le ⟨hFrameP.rooted.1, hFs⟩).1
  have hFle := ((hFrameQ.rooted.2 p.frame.F hFq).slot_le hFrameQ.coherent).1
  have hNotFinal : Q ≠ q.frame.F := by intro h; rw [← h, hQs] at hFle; omega
  obtain ⟨R, hR, u, hBind⟩ : ∃ R ∈ q.frame.tree, ∃ u, ChildBinds R Q u := by
    rcases Relation.ReflTransGen.cases_tail (hFrameQ.rooted.2 Q hMem) with h | ⟨R, _, hEdge⟩
    · exact (hNotFinal h).elim
    · obtain ⟨hR, _, hPar⟩ := hEdge
      obtain ⟨u, hBind⟩ := boundTree_iff.mp hCastBound Q hMem R hR hPar
      exact ⟨R, hR, u, hBind⟩
  have hRp : R ∈ p.frame.tree := (hTree.ge ⟨hR, Nat.lt_succ_iff.mp (hBind.2.1.trans_eq hQs)⟩).1
  have hTip : (AC.walk sp P p.frame p.time true).2.1 = ⟨R.root, u⟩ :=
    recorded_proposer_tip_of_binding hQs hQ.1 hp hpk hFrameP hRp hBind
      (hResolve.imp_right fun hEmpty he => hEmpty R hRp (he ▸ hBind))
  obtain ⟨hA, ⟨self, e, he, hem⟩, hTime, hProposal, hPtc, hReady⟩ := hCast
  obtain ⟨ap, dp, hPd⟩ := recorded_domain_exists hP
  obtain ⟨aq, dq, hQd⟩ := recorded_domain_exists hA
  have hUnique D (hD : D ∈ q.frame.tree) (hDs : D.slot = k + 1) : D = Q := by
    have hEq := slot_succ_tree_unique r hv hQs hQ.1 hq hh (ht.symm ▸ hQ.2) D hD hDs
    have hRoot : (eraseBlock D).root = Q.root := congrArg Goldilocks.Block.root hEq
    exact hFrameQ.coherent.1 hD hMem hRoot
  refine ⟨ap, aq, dp, dq, hA, hPd, hQd, hPtc,
    fun hQViable hLocks hPrefixStatus hPrefixChild hPrefixEnd
      hSplitF hSplitE hFrozenPtc hLivePtc => ?_⟩
  have hWalk := walk_eq_pending_of_proposer_comparisons hP hA hPd hQd hMem hQs hpSlot
    (hTime.trans hQs) hFrameQ.coherent hFrameQ.finite hFrameQ.rooted.1 hFrameP.rooted.1
    hFrameP.coherent hFrameP.finite hFrameP.rooted.2 hTree hViable hFrameQ.viableHeads_subset
    hFrameP.viableHeads_subset
    (fun B hB => (cast_frame_slot_le hv hq hh B hB).trans_eq (hs.trans hQs))
    hUnique hView hFrameQ.rooted.2 hCastBound hLocks (hTime.symm ▸ hProposal)
    (fun B hB hp => by
      obtain ⟨E, hHeld, hBinds, t, -, hObs⟩ := hReady B hB hp
      exact ⟨E, hHeld, hBinds, t, hObs⟩)
    ⟨Q, hQViable, hMem, .refl, Or.inr ⟨Q, hMem, hTime.symm, .refl⟩⟩
    hPrefixStatus hPrefixChild hPrefixEnd hR hBind hTip
    hSplitF hSplitE hFrozenPtc hLivePtc
  refine ⟨hWalk, tryHead_target_of_ready_walk hFrameQ.coherent.1 hMem hTime.symm hWalk ?_ he hem⟩
  intro B hB hp
  have hd : q.time = sp.ts (sp.slot q.time) + sp.Δ := by rw [hTime]; exact ht
  exact hd ▸ hReady B hB hp

/-- Deadline replay with inferred proposer frame and binding edge. At an EMPTY binding,
the caller supplies EMPTY eligibility; FULL needs no additional tip witness. -/
theorem deadline_walk_of_proposer_replay_of_ready_with_empty {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hQs : Q.slot = k + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hMem : Q ∈ q.frame.tree)
    (hCast : let sp := Family.params (Reads.atCut r y j)
      ∃ A, WalkInput sp q false A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = Q.slot ∧ AC.uniqueProposal sp A q.frame Q.slot Q ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hFrameQ : Goldilocks.FrameOK q.frame)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hView : ScoreViewAgree p.heads q.heads)
    (hEmpty : ∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
      ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty) :
    DeadlineReplayWithRivalGate (sp := Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) k p q Q h (Reads.atCut r y (j + 1)).node.ac := by
  obtain ⟨A, hA⟩ := hCast
  exact ⟨A, deadline_replay_at_input hv hQ hQs hp hpk hq hh hs ht hMem hA hFrameQ hTree hViable
    hView (Or.inr hEmpty)⟩

set_option linter.unusedVariables false in
/-- Deadline replay on a ready cast input, with the original resolved-tip interface. -/
theorem deadline_walk_of_proposer_replay_of_ready {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hQs : Q.slot = k + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hMem : Q ∈ q.frame.tree)
    (hCast : let sp := Family.params (Reads.atCut r y j)
      ∃ A, WalkInput sp q false A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = Q.slot ∧ AC.uniqueProposal sp A q.frame Q.slot Q ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hFrameP : Goldilocks.FrameOK p.frame) (hFrameQ : Goldilocks.FrameOK q.frame)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hView : ScoreViewAgree p.heads q.heads)
    {R : Beacon (Fintype.card V)} {u : Status} (hR : R ∈ q.frame.tree) (hBind : ChildBinds R Q u)
    (hResolved : (AC.walk (Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending) :
    DeadlineReplay (sp := Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) k p q Q h (Reads.atCut r y (j + 1)).node.ac := by
  obtain ⟨A, hInput⟩ := hCast
  obtain ⟨ap, aq, dp, dq, hA, hap, haq, hPtc, hReplay⟩ :=
    deadline_replay_at_input hv hQ hQs hp hpk hq hh hs ht hMem hInput hFrameQ hTree hViable hView
      (Or.inl hResolved)
  refine ⟨A, ap, aq, dp, dq, hA, hap, haq, hPtc, fun hV hL hS hC hE hF => ?_⟩
  exact hReplay hV hL hS hC hE (fun B C hB hC hBind hStart hEnd hD _ =>
    hF B C hB hC hBind hStart hEnd hD)

/-- Recover the cast witness with the HEAD, PTC and payload facts needed for relay.
All inclusions concern the same state that supplied the logged walk input. -/
theorem cast_full_line_ready_with_relay {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hMem : Q ∈ q.frame.tree)
    (hReady : let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      sp.slot q.time = Q.slot ∧ AC.uniqueProposal sp A q.frame Q.slot Q ∧
      A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
      (Reads.atCut r y j).node.ac.heads ⊆ A.heads ∧
      (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧
      A.envelopes ⊆ (Reads.atCut r y (j + 1)).node.ac.envelopes ∧
      A.observations ⊆ (Reads.atCut r y (j + 1)).node.ac.observations ∧
      ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
        ReadyPayload B A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  obtain ⟨A, hPrePtc, hLower, -, hslot, -, -, -, hA, -, hPtc, -, -, hEmit, hRec,
    hEnv, hObs, -, -, -, -⟩ := walkInput_of_head_cast_ptc r hv hq hh
  obtain ⟨e, he, het⟩ := cast_event r hv hq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Run.cutTime, he] using het
  have hProposal := uniqueProposal_of_castReceipts hv hQ hj (hcut.symm ▸ hy)
    (hcut.trans ht).le hRec hMem
  exact ⟨A, hA, hEmit, hslot.symm.trans hs, hProposal, hPtc, hLower.1, hPrePtc, hEnv, hObs,
    hReady A hLower.2.2.1 hLower.2.2.2⟩

/-- Recover the ready cast witness, retaining the pre-cast HEAD pool for HEAD relay. -/
theorem cast_full_line_ready_of_accepted_of_ready {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hMem : Q ∈ q.frame.tree)
    (hReady : let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      sp.slot q.time = Q.slot ∧ AC.uniqueProposal sp A q.frame Q.slot Q ∧
      A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
      (Reads.atCut r y j).node.ac.heads ⊆ A.heads ∧
      ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
        ReadyPayload B A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  obtain ⟨A, hA, hEmit, hSlot, hUnique, hPtc, hHeads, -, -, -, hFull⟩ :=
    cast_full_line_ready_with_relay hv hQ hq hh hs ht hy hMem hReady
  exact ⟨A, hA, hEmit, hSlot, hUnique, hPtc, hHeads, hFull⟩

/-- Supply both PTC comparisons on the same recorded cast input, using the pool before
the cast for live relay and the retained pool after it for frozen relay. Only the two
ticks, not full participation throughout the run, are required. -/
theorem deadline_ptc_of_tick {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time}
    (hv : (epbsSystem ep V).Valid r) (hnet : NetService r g z)
    {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    (hj : r.2.events[j]? = some (.tick y (slotStart r (k + 1) + r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (slotStart r (k + 1) + r.1.ΔAC))
    (hz : slotStart r (k + 1) + r.1.ΔAC ≤ z) (hg : g ≤ slotStart r k)
    (hri : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l → evtTime r l ≤ slotStart r k)
    (hrj : ∀ l ≤ j, RestartAt r y l → evtTime r l ≤ slotStart r k)
    {A : State (Fintype.card V)} (hpre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc)
    (hpost : A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc) :
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ w t, (w, t) ∈ A.ptc → w.slot = k →
      t < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) → P.ptc.counts w) ∧
    (∀ w t, (w, t) ∈ P.ptc → w.slot = k → A.ptc.counts w) := by
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hjt : evtTime r j = slotStart r (k + 1) + r.1.ΔAC := by
    simp only [evtTime, Run.cutTime, hj, Event.time]
  have hi : r.2.events[i]? = some (.tick (r.2.key Q.proposer) (slotStart r (k + 1))) := hQs ▸ hQ.1.1
  have hΔ := r.1.ΔAC_pos
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (slotStart r (k + 1)) :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono
      (by rw [hQs]; exact Int.le_add_of_nonneg_right hΔ.le) hf)
  have hz' : slotStart r (k + 1) ≤ z := (Int.le_add_of_nonneg_right hΔ.le).trans hz
  have hgF : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC :=
    hg.trans (Int.le_add_of_nonneg_right (by positivity))
  have hgL : g ≤ slotStart r (k + 1) := hg.trans
    (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.le_succ k)) (by positivity))
  exact ⟨Family.frozenPtc_premise hv hnet hjl (hjt.symm ▸ hy) hpost hi hyi hz' hgF hri,
    Family.livePtc_premise hv hnet hi hyi hj hy hz hgL hrj hpre⟩

/-- In a healthy run the deadline cast comes from the scheduled tick. -/
theorem deadline_ptc_of_relay {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time} (hr : HealthyRun r g)
    (hnet : NetService r g z) {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hg : g ≤ slotStart r k)
    (hri : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l → evtTime r l ≤ slotStart r k)
    (hrj : ∀ l ≤ j, RestartAt r y l → evtTime r l ≤ slotStart r k)
    {A : State (Fintype.card V)} (hpre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc)
    (hpost : A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc) :
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ w t, (w, t) ∈ A.ptc → w.slot = k →
      t < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) → P.ptc.counts w) ∧
    (∀ w t, (w, t) ∈ P.ptc → w.slot = k → A.ptc.counts w) := by
  have hv := hr.1.1
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hjt : evtTime r j = q.time := by simp only [evtTime, Run.cutTime, hev, het]
  have hhSlot : h.slot = k + 1 := hs.trans hQs
  have hdl : evtTime r j = slotStart r h.slot + r.1.ΔAC := hjt.trans (hs ▸ ht)
  have hg' : g ≤ 4 * r.1.ΔAC * (h.slot - 1 : Nat) := by simpa [hhSlot, slotStart] using hg
  have hj : r.2.events[j]? = some (.tick y (slotStart r (k + 1) + r.1.ΔAC)) := by
    simpa only [hhSlot, slotStart] using deadline_cast_is_tick hv hr.2.2 hq hh hg' (by omega) hdl
  exact deadline_ptc_of_tick hv hnet hQ hQs hj (hQs ▸ ht ▸ hy) (hQs ▸ ht ▸ hz) hg hri hrj hpre hpost

/-- Replay on the same recorded input used for FULL-rival readiness and both PTC relays.
The caller supplies the remaining comparisons for that input. -/
theorem deadline_walk_of_proposer_replay_at_input {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hQs : Q.slot = k + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hMem : Q ∈ q.frame.tree)
    {A : State (Fintype.card V)} (hCast : let sp := Family.params (Reads.atCut r y j)
      WalkInput sp q false A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = Q.slot ∧ AC.uniqueProposal sp A q.frame Q.slot Q ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hFrameQ : Goldilocks.FrameOK q.frame)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hView : ScoreViewAgree p.heads q.heads)
    (hEmpty : ∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
      ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty) :
    let sp := Family.params (Reads.atCut r y j)
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    DeadlineReplayFor (sp := sp) P A k p q Q h (Reads.atCut r y (j + 1)).node.ac
      (fun A dp B => (B.slot = k ∧ directMajority B (AC.splitCount sp A q.frame (k + 1) false B) ∨
        B.slot < k ∧ OlderFullWins q.frame q.heads B) → dp ⟨B.root, .full⟩) :=
  deadline_replay_at_input hv hQ hQs hp hpk hq hh hs ht hMem hCast hFrameQ hTree hViable hView
    (Or.inr hEmpty)

/-- Acceptance and service supply readiness for the inferred-frame, EMPTY-eligibility entry. -/
theorem deadline_walk_of_proposer_replay_with_empty {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} (hr : HealthyRun r g)
    {i j a k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hQs : Q.slot = k + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (ha : AcceptAt r y a Q) (hat : evtTime r a < q.time) (hMem : Q ∈ q.frame.tree)
    {w : Time} (hw : 0 ≤ w) (hwt : w ≤ slotStart r Q.slot)
    (hAwake : r.2.point.AwakeOnClosed y w q.time)
    (hFrameQ : Goldilocks.FrameOK q.frame)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hView : ScoreViewAgree p.heads q.heads)
    (hEmpty : ∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
      ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty) :
    DeadlineReplayWithRivalGate (sp := Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) k p q Q h (Reads.atCut r y (j + 1)).node.ac :=
  deadline_walk_of_proposer_replay_of_ready_with_empty hr.1.1 hQ hQs hp hpk hq hh hs ht hMem
    (by
      have hOld : ∀ D ∈ q.frame.tree, D.slot < Q.slot → ∀ st,
          Extends q.frame ⟨D.root, st⟩ ⟨Q.root, .pending⟩ → D ∈ p.frame.tree := by
        intro D hD hDs _ _
        exact (hTree.ge ⟨hD, by omega⟩).1
      obtain ⟨A, hA, hEmit, hTime, hProposal, hPtc, hReady, -⟩ :=
        cast_full_line_ready_of_accepted hr hQ (by omega) hp hpk ha (ht ▸ hat) hq hh hs ht
          hMem hOld hw hwt hy hAwake
      exact ⟨A, hA, hEmit, hTime, hProposal, hPtc, hReady⟩)
    hFrameQ hTree hViable hView hEmpty

/-- Deadline replay with healthy-run readiness and the original resolved-tip interface. -/
theorem deadline_walk_of_proposer_replay {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} (hr : HealthyRun r g)
    {i j a k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hQs : Q.slot = k + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (ha : AcceptAt r y a Q) (hat : evtTime r a < q.time) (hMem : Q ∈ q.frame.tree)
    {w : Time} (hw : 0 ≤ w) (hwt : w ≤ slotStart r Q.slot)
    (hAwake : r.2.point.AwakeOnClosed y w q.time)
    (hFrameP : Goldilocks.FrameOK p.frame) (hFrameQ : Goldilocks.FrameOK q.frame)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hView : ScoreViewAgree p.heads q.heads)
    {R : Beacon (Fintype.card V)} {u : Status} (hR : R ∈ q.frame.tree) (hBind : ChildBinds R Q u)
    (hResolved : (AC.walk (Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending) :
    DeadlineReplay (sp := Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) k p q Q h (Reads.atCut r y (j + 1)).node.ac :=
  deadline_walk_of_proposer_replay_of_ready hr.1.1 hQ hQs hp hpk hq hh hs ht hMem
    (by
      have hOld : ∀ D ∈ q.frame.tree, D.slot < Q.slot → ∀ st,
          Extends q.frame ⟨D.root, st⟩ ⟨Q.root, .pending⟩ → D ∈ p.frame.tree := by
        intro D hD hDs _ _
        exact (hTree.ge ⟨hD, by omega⟩).1
      obtain ⟨A, hA, hEmit, hTime, hProposal, hPtc, hReady, -⟩ :=
        cast_full_line_ready_of_accepted hr hQ (by omega) hp hpk ha (ht ▸ hat) hq hh hs ht
          hMem hOld hw hwt hy hAwake
      exact ⟨A, hA, hEmit, hTime, hProposal, hPtc, hReady⟩)
    hFrameP hFrameQ hTree hViable hView hR hBind hResolved

/-- A strict majority of singleton resolved votes above the chosen child
supplies the comparison even if the proposer skipped the edge. -/
theorem skipped_child_best_of_majority {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {B C : Beacon sp.n} {st : Status}
    (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) (hBind : ChildBinds B C st) {V : Declaration sp.n Node}
    (H : Finset (Fin sp.n)) (hH : H ⊆ V.participants) (hMaj : V.participants.card < 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧
      Extends Φ ⟨C.root, .pending⟩ a.target ∧ ∀ a' ∈ V.held, a'.signer = k → a' = a) :
    let score (D : Beacon sp.n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    V.participants.card < 2 * score C ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → D ≠ C → score D < score C := by
  classical
  dsimp only
  have hCover k (hk : k ∈ H) : k ∈ V.participants ∧
      (1 < (V.held.filter fun a => a.signer = k).card ∨
        ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧ Extends Φ ⟨C.root, .pending⟩ a.target) := by
    obtain ⟨a, ha, hk', hs, hx, _⟩ := hVotes k hk
    exact ⟨hH hk, Or.inr ⟨a, ha, hk', hs, hx⟩⟩
  have hCscore :=
    (AC.score_bounds_cover (sp := sp) hRoot H hCover (x := ⟨C.root, .pending⟩)).1 .refl
  have hcards := Finset.card_sdiff_add_card_inter V.participants H
  rw [Finset.inter_eq_right.mpr hH] at hcards
  have hBad : (V.participants.filter fun k => k ∉ H ∨
      1 < (V.held.filter fun a => a.signer = k).card) = V.participants \ H := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    refine and_congr_right (fun _ => ⟨?_, Or.inl⟩)
    rintro (hn | he)
    · exact hn
    · intro hk
      obtain ⟨a, _, _, _, _, hu⟩ := hVotes k hk
      exact (not_lt_of_ge (Finset.card_le_one.mpr fun b hb c hc =>
        (hu b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
          (hu c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm)) he
  refine ⟨by omega, fun D hD hBD hDC => ?_⟩
  have hOff : ¬ Extends Φ ⟨D.root, .pending⟩ ⟨C.root, .pending⟩ := fun h =>
    hDC (child_unique hRoot hB hD hC hBD hBind h .refl)
  have hOff' : ¬ Extends Φ ⟨C.root, .pending⟩ ⟨D.root, .pending⟩ := fun h =>
    hDC (child_unique hRoot hB hD hC hBD hBind .refl h)
  have hDscore :=
    (AC.score_bounds_cover (sp := sp) hRoot H hCover (x := ⟨D.root, .pending⟩)).2 hOff hOff'
  rw [hBad] at hDscore
  omega

/-- Separate the honest previous-batch tally majority from direction at this skipped child. -/
theorem skipped_comparison_of_directional_votes {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {i k : Nat} {q : Tally (Fintype.card V)}
    (y : V) (hRoot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    (hMajority : ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      (r.2.sel (.c1 k)).card < 2 * H.card ∧ ∀ j ∈ H,
        j ∈ r.2.sel (.c1 k) ∧ r.2.point.HonestAt (r.2.key j) r.2.horizon ∧
        ∃ a ∈ q.heads.held, a.signer = j ∧ a.slot = k ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = j → a' = a) ∧
          (∃ T ∈ q.frame.tree, T.root = a.target.root) ∧ ∃ e < i, EmittedAt r a e)
    {dq : Node → Prop} {B C : Beacon (Fintype.card V)} {st : Status}
    (hB : B ∈ q.frame.tree) (hC : C ∈ q.frame.tree) (hBind : ChildBinds B C st)
    (hDirection : ∀ a e, e < i → EmittedAt r a e → a.slot = k → a.signer ∈ r.2.sel (.c1 k) →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a ∈ q.heads.support →
      (∃ T ∈ q.frame.tree, T.root = a.target.root) → Extends q.frame ⟨C.root, .pending⟩ a.target) :
    let score (D : Beacon _) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
    let gate (D : Beacon (Fintype.card V)) := B ∉ q.frame.viableHeads ∨ D.slot = k + 1 ∨
      q.heads.participants.card < 2 * score D
    gate C ∧ ∀ D ∈ q.frame.tree, ChildBinds B D st → dq ⟨D.root, .pending⟩ → gate D →
      score D < score C ∨ (score D = score C ∧ C.root ≤ D.root) := by
  obtain ⟨H, hH, hMaj, _, hVotes⟩ := hMajority
  obtain ⟨hg, hb⟩ := skipped_child_best_of_majority (V := q.heads)
    (sp := Family.params (Reads.atCut r y i)) hRoot hB hC hBind H hH hMaj (fun j hj => by
      obtain ⟨hj', hh, a, ha, hjk, hSlot, hs, hu, ht, e, hei, he⟩ := hVotes j hj
      exact ⟨a, ha, hjk, hs, hDirection a e hei he hSlot (hjk ▸ hj') (hjk ▸ hh) hs ht, hu⟩)
  refine ⟨Or.inr (Or.inr hg), fun D hD hBD _ _ => ?_⟩
  exact (eq_or_ne D C).elim (fun e => e ▸ Or.inr ⟨rfl, le_rfl⟩) (fun h => Or.inl (hb D hD hBD h))

/-- A cast score may count wildcards toward the majority gate. At a skipped edge
the rival comparison is separate: wildcards also count for each sibling. -/
theorem skipped_comparison_of_cast_scores {n k : Nat} {q : Tally n}
    {dq : Node → Prop} {B C : Beacon n} {st : Status}
    (hMajority : q.heads.participants.card <
      2 * q.heads.score (Extends q.frame ⟨C.root, .pending⟩) true)
    (hRivals : ∀ D ∈ q.frame.tree, ChildBinds B D st → dq ⟨D.root, .pending⟩ → D ≠ C →
      let score (X : Beacon n) := q.heads.score (Extends q.frame ⟨X.root, .pending⟩) true
      (B ∉ q.frame.viableHeads ∨ D.slot = k + 1 ∨ q.heads.participants.card < 2 * score D) →
      score D < score C ∨ (score D = score C ∧ C.root ≤ D.root)) :
    let score (D : Beacon n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
    let gate (D : Beacon n) := B ∉ q.frame.viableHeads ∨ D.slot = k + 1 ∨
      q.heads.participants.card < 2 * score D
    gate C ∧ ∀ D ∈ q.frame.tree, ChildBinds B D st → dq ⟨D.root, .pending⟩ → gate D →
      score D < score C ∨ (score D = score C ∧ C.root ≤ D.root) := by
  refine ⟨Or.inr (Or.inr hMajority), fun D hD hBind hDom hGate => ?_⟩
  exact (eq_or_ne D C).elim (fun e => e ▸ Or.inr ⟨rfl, le_rfl⟩)
    (fun h => hRivals D hD hBind hDom h hGate)

end Consensus.EpbsGoldilocks

end
