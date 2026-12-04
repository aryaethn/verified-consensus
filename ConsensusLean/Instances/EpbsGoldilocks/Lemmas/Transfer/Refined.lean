module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Lemmas.Model.Laws

/-! # Refined ancestry transport and pre-retreat walk replay -/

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
    generalize (if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i) = st at hstop ⊢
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
  have ⟨hB, hBa⟩ := AC.beacon_spec (sp := sp) (AC.anchor_root (A := U) (t := t) hF)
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

/-- Replay the raw cast walk along the current proposal's refined line. A run-level caller
must supply the post-unlock anchor and the binding status, eligibility, and score ordering
at each descent; same-slot HEAD targets are not themselves a fork-choice replay. -/
theorem walk_eq_pending_of_line {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {Q : Beacon sp.n} (hQ : Q ∈ Φ.tree) (hs : Q.slot = sp.slot t)
    (hSlots : ∀ B ∈ Φ.tree, B.slot ≤ Q.slot)
    (hAnchor : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → Extends Φ a ⟨Q.root, .pending⟩)
    (hStep : ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
        Extends Φ ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
        let V := AC.views sp A Φ t false
        let score (D : Beacon sp.n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
        chooseStatus Φ a Q.slot B V (AC.splitCount sp A Φ Q.slot false B) d A.holds id V = st ∧
        (d ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = Q.slot ∨
          V.participants.card < 2 * score C)) ∧
        ∀ D ∈ Φ.tree, ChildBinds B D st → D ≠ C → score D < score C) :
    (AC.walk sp A Φ t false).2.1 = ⟨Q.root, .pending⟩ := by
  refine walk_eq_pending_of_reaches hTree hRoot hF hQ hs hSlots hAnchor ?_
  classical
  unfold AC.walk at hAnchor hStep ⊢
  dsimp only at hAnchor hStep ⊢
  obtain ha := hAnchor _ _ rfl
  obtain hstep := hStep _ _ rfl
  generalize AC.unlock sp A Φ t _ _ = U at ha hstep ⊢
  rw [← hs] at hstep ⊢
  have ⟨hB, hBa⟩ := AC.beacon_spec (sp := sp) (AC.anchor_root (A := U) (t := t) hF)
  refine headWalk_reaches hTree hRoot hQ (fun B C st hB hC hb hq => (hstep B C st hB hC hb hq).1)
    (fun B C st hB hC hb hq => (hstep B C st hB hC hb hq).2) _ _ _ hB ?_ ?_
  · rw [hBa]; exact ha
  · have hc : {B ∈ Φ.tree | Extends Φ ⟨B.root, .pending⟩ ⟨Q.root, .pending⟩}.ncard ≤ Φ.tree.ncard :=
      Set.ncard_le_ncard Set.inter_subset_left hTree
    simp only [Confirmation.rank, ↓reduceIte] at hc ⊢
    omega

end Consensus.EpbsGoldilocks

end
