module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Lemmas.Model.Laws

/-! # Post-heal honest sources are comparable at the refined level

`ballotAbove_of_joint` (Joint.lean) carries honest fast locks at the beacon level only: a later
honest ballot's target beacon descends from the lock's beacon. That admits a FULL source and an
EMPTY source of one beacon, which `CompatibleNodes` (status-strict `RunExtends`) rejects. This file
refines the comparison to nodes, for a source family `Q` (read "`l` is an effective source held by
event `n`": an authenticated writer, its target the post-`live`/post-`unlock` lock target or a
recorded regular result, with its slot). Every member needs a counted honest ballot
(`RefinedCountedBefore`), so a bare finalized `⟨F, PENDING⟩` fallback without a backing writer is
not a member; such floors are compared separately, as stock does
(Goldilocks/Lemmas/Growing/Obligations/Healthy/CurrentSources.lean:114-150).

The stock comparison of record sources (Goldilocks/Lemmas/Growing/Obligations/Healthy/
CurrentSources.lean:126-150, `clean_sources_compatible_at`) compares two authenticated sources and
then their tips. Here, as there, two sources of slots `s ≤ s'` are compared through a counted
honest ballot `c` of the later one: `c` lies above both, and two ancestors of one node are
comparable (`extends_total`, Batch/Refined.lean:68-71).

* `s = s'`: `RefinedSameSlot` (optimistic (a′) quorums of one slot cannot split FULL/EMPTY,
  `same_slot_impossible`; regular majorities over shared resolved supporters cannot conflict,
  `no_conflicting_majorities`).
* `s < s'`, the earlier source at PENDING: the beacon carry (`ballotAbove_of_joint`) puts `c`'s
  beacon above the source's beacon, and each honest beacon child binds a status
  (`honestChildBinds`, proved in ChildBinds.lean), so the beacon chain is a refined chain from the
  PENDING node.
* `s < s'`, the earlier source at FULL or EMPTY: `StatusCarried`. It is required only of a counted
  ballot of a later source, already above the earlier source's beacon, not of every later honest
  ballot and not of a raw lock: a status split before the next child counts at PENDING
  (X4, ConsensusLeanTest/EpbsGoldilocks/G4aRejection/StatusSplitLocks.lean, `select_pending`), so
  an effective FULL or EMPTY source is backed by a quorum of resolved ballots of that status. It is
  the node-level form of stock's carry (Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:
  136-138) and does not follow from `DrainedAt` alone: without sample service an honest voter
  lacking the payload sample leaves FULL out of its domain and votes EMPTY above a FULL lock. Its
  discharge needs `Admissible` (sample service) and the FULL line staying in the voters' domain.

The consumer form (`runExtends_total_of_sources`) takes any node below an effective source, so the
read-time clipping of a source to an ancestor (`AC.live`, the `⟨F, PENDING⟩` fallback) needs no
separate case. -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-! ### Refined ancestry among the honest blocks -/

/-- `x` and `y` are comparable in the honest refined tree. -/
def NodesComparable (r : (epbsSystem ep V).Run) (x y : Node) : Prop :=
  RunExtends r x y ∨ RunExtends r y x

theorem nodesComparable_iff {x y : Node} :
    NodesComparable r x y ↔ RunExtends r x y ∨ RunExtends r y x := Iff.rfl

theorem runExtends_iff {x y : Node} :
    RunExtends r x y ↔ ∃ B ∈ HonestBlocks r, Extends ⟨HonestBlocks r, B, ∅⟩ x y := Iff.rfl

/-- `RunExtends` only inspects the tree: any honest block may serve as the frame's `F`. -/
private theorem runExtends_at {x y : Node} {B : Beacon (Fintype.card V)}
    (h : RunExtends r x y) : Extends ⟨HonestBlocks r, B, ∅⟩ x y := by
  obtain ⟨_, _, h⟩ := h
  exact h

theorem runExtends_trans {x y z : Node} (h₁ : RunExtends r x y) (h₂ : RunExtends r y z) :
    RunExtends r x z := by
  obtain ⟨B, hB, h₁⟩ := h₁
  exact ⟨B, hB, h₁.trans (runExtends_at h₂)⟩

private theorem honest_inj (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
  (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held

/-- **Two refined ancestors of one node are comparable** (Batch/Refined.lean:68-71 in the honest
tree). -/
theorem nodesComparable_of_common (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {x y d : Node} (hx : RunExtends r x d)
    (hy : RunExtends r y d) : NodesComparable r x y := by
  obtain ⟨B, hB, hx⟩ := hx
  have hy : Extends ⟨HonestBlocks r, B, ∅⟩ y d := runExtends_at hy
  rcases extends_total (Φ := ⟨HonestBlocks r, B, ∅⟩) (honest_inj hv hnc) hx hy with h | h
  · exact Or.inl ⟨B, hB, h⟩
  · exact Or.inr ⟨B, hB, h⟩

/-- Refined ancestry between nodes with honest blocks gives root comparability among the held
blocks. -/
theorem rootsComparable_of_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {x y : Node}
    (hx : ∃ R ∈ HonestBlocks r, R.root = x.root) (h : RunExtends r x y) :
    RootsComparable r x.root y.root := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨R, hR, hRr⟩ := hx
  obtain ⟨B, -, h⟩ := h
  obtain ⟨C, hC, hCr, hRC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) (honest_inj hv hnc) hR
    (i := x.status) (y := y) (by rw [hRr]; exact h)
  have hsub := honestBlocks_subset_held (r := r)
  rw [rootsComparable_iff]
  intro X hX hXr Y hY hYr
  obtain rfl : R = X := hcoh.1 (hsub hR) hX (hRr.trans hXr.symm)
  obtain rfl : C = Y := hcoh.1 (hsub hC) hY (hCr.trans hYr.symm)
  exact Or.inl (Goldilocks.Anc.mono hsub hRC)

/-- Refined comparability between nodes with honest blocks gives root comparability. -/
theorem rootsComparable_of_nodesComparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {x y : Node}
    (hx : ∃ R ∈ HonestBlocks r, R.root = x.root) (hy : ∃ R ∈ HonestBlocks r, R.root = y.root)
    (h : NodesComparable r x y) : RootsComparable r x.root y.root := by
  rcases h with h | h
  · exact rootsComparable_of_runExtends hv hnc hx h
  · rw [rootsComparable_iff]
    intro X hX hXr Y hY hYr
    exact (rootsComparable_iff.mp (rootsComparable_of_runExtends hv hnc hy h)
      Y hY hYr X hX hXr).symm

/-! ### Named inputs (refined) -/

/-- **Named input: honest beacon children bind a status.** Every honest block whose parent is an
honest block binds FULL or EMPTY to it (`ChildBinds`; the header's `parentPayload` is the parent's
bid digest or `none`). -/
def HonestChildBinds (r : (epbsSystem ep V).Run) : Prop :=
  ∀ B ∈ HonestBlocks r, ∀ C ∈ HonestBlocks r, C.parent = some B.root →
    ChildBinds B C .full ∨ ChildBinds B C .empty

theorem honestChildBinds_iff : HonestChildBinds r ↔
    ∀ B ∈ HonestBlocks r, ∀ C ∈ HonestBlocks r, C.parent = some B.root →
      ChildBinds B C .full ∨ ChildBinds B C .empty := Iff.rfl

/-- **Named input: indexed refined provenance.** A source held by `n` has an honest block at its
root and an honest counted ballot of its slot, emitted at an event before `n`, whose target
refines the source (`Confirmation.actual` counts ballots extending the selected node; `live` and
`unlock` only move a target to a refined ancestor). -/
def RefinedCountedBefore (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → (∃ R ∈ HonestBlocks r, R.root = l.target.root) ∧
    ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧ RunExtends r l.target a.target

theorem refinedCountedBefore_iff {Q : Lock → Nat → Prop} : RefinedCountedBefore r Q ↔
    ∀ l n, Q l n → (∃ R ∈ HonestBlocks r, R.root = l.target.root) ∧
      ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧ RunExtends r l.target a.target :=
  Iff.rfl

/-- **Named input: sources of one slot are comparable at the refined level** (optimistic (a′)
quorums: `same_slot_impossible`; regular majorities: `no_conflicting_majorities`). -/
def RefinedSameSlot (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l₁ n₁ l₂ n₂, Q l₁ n₁ → Q l₂ n₂ → l₁.slot = l₂.slot →
    NodesComparable r l₁.target l₂.target

theorem refinedSameSlot_iff {Q : Lock → Nat → Prop} : RefinedSameSlot r Q ↔
    ∀ l₁ n₁ l₂ n₂, Q l₁ n₁ → Q l₂ n₂ → l₁.slot = l₂.slot →
      NodesComparable r l₁.target l₂.target := Iff.rfl

/-- **Named input: the status of an effective FULL or EMPTY source is carried by the counted
ballots of a later source** that are already above its beacon. Not asked of other honest
ballots, nor of a raw lock: a status split before the next child counts at PENDING. -/
def StatusCarried (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n L' n', Q L n → Q L' n' → L.slot < L'.slot → L.target.status ≠ .pending →
    ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → c.slot = L'.slot →
      RunExtends r L'.target c.target →
      BallotAbove r L.target.root c → RunExtends r L.target c.target

theorem statusCarried_iff {Q : Lock → Nat → Prop} {z : Time} : StatusCarried r Q z ↔
    ∀ L n L' n', Q L n → Q L' n' → L.slot < L'.slot → L.target.status ≠ .pending →
      ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → c.slot = L'.slot →
      RunExtends r L'.target c.target →
        BallotAbove r L.target.root c → RunExtends r L.target c.target := Iff.rfl

/-- `HonestChildBinds` holds in every clean run (ChildBinds.lean: item admission checks the
header's `parentPayload` against the stored parent). -/
theorem honestChildBinds (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r) :
    HonestChildBinds r :=
  honestChildBinds_of_run hv hnc

/-! ### From the refined inputs to the beacon inputs -/

theorem countedBefore_of_refined (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop}
    (h : RefinedCountedBefore r Q) : CountedBefore r Q := by
  rw [countedBefore_iff]
  intro l n hl
  obtain ⟨⟨R, hR, hRr⟩, a, j, hj, ha, has, hext⟩ := h l n hl
  obtain ⟨B, -, hext⟩ := hext
  obtain ⟨T, hT, hTr, hRT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩)
    (honest_inj hv hnc) hR (i := l.target.status) (y := a.target) (by rw [hRr]; exact hext)
  exact ⟨a, j, hj, ha, has, ballotAbove_iff.mpr ⟨R, hR, hRr, T, hT, hTr, hRT⟩⟩

theorem sameSlotComparable_of_refined (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop}
    (hC : RefinedCountedBefore r Q) (h : RefinedSameSlot r Q) (z : Time) :
    SameSlotComparable r Q z :=
  sameSlotComparable_iff.mpr fun l₁ n₁ l₂ n₂ h₁ h₂ hs _ =>
    rootsComparable_of_nodesComparable hv hnc (hC l₁ n₁ h₁).1 (hC l₂ n₂ h₂).1
      (h l₁ n₁ l₂ n₂ h₁ h₂ hs)

/-! ### PENDING sources from beacon ancestry -/

/-- A beacon chain of honest blocks, each binding a status to its parent, is a refined chain
from the lower PENDING node to every status node of the upper block. -/
theorem runExtends_pending_of_anc (hCB : HonestChildBinds r) {R T : Beacon (Fintype.card V)}
    (hR : R ∈ HonestBlocks r) (h : Goldilocks.Anc (HonestBlocks r) R T) (st : Status) :
    RunExtends r ⟨R.root, .pending⟩ ⟨T.root, st⟩ := by
  have hT : T ∈ HonestBlocks r := by
    rcases h.cases_tail with rfl | ⟨_, -, hP⟩
    · exact hR
    · exact hP.2.1
  have chain : Extends ⟨HonestBlocks r, R, ∅⟩ ⟨R.root, .pending⟩ ⟨T.root, .pending⟩ := by
    clear hT
    induction h with
    | refl => exact .refl
    | @tail X Y _ hXY ih =>
      have hX := hXY.1
      have step : ∀ st, st ≠ .pending → ChildBinds X Y st →
          Extends ⟨HonestBlocks r, R, ∅⟩ ⟨R.root, .pending⟩ ⟨Y.root, .pending⟩ := by
        intro st hst hb
        have e₁ : RefinedEdge ⟨HonestBlocks r, R, ∅⟩ ⟨X.root, .pending⟩ ⟨X.root, st⟩ :=
          ⟨X, hX, rfl, Or.inl ⟨rfl, rfl, hst⟩⟩
        have e₂ : RefinedEdge ⟨HonestBlocks r, R, ∅⟩ ⟨X.root, st⟩ ⟨Y.root, .pending⟩ :=
          ⟨X, hX, rfl, Or.inr ⟨rfl, Y, hXY.2.1, rfl, hb⟩⟩
        exact (ih.tail e₁).tail e₂
      rcases hCB X hX Y hXY.2.1 hXY.2.2 with hb | hb
      · exact step .full (by simp) hb
      · exact step .empty (by simp) hb
  refine ⟨R, hR, chain.trans ?_⟩
  cases st with
  | pending => exact .refl
  | full => exact .single ⟨T, hT, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩
  | empty => exact .single ⟨T, hT, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩

/-! ### Sources are comparable -/

/-- **Effective sources are comparable at the refined level.** The beacon inputs of
`ballotAbove_of_joint` (with `CountedBefore` and `SameSlotComparable` derived from their refined
forms) and the refined inputs give, for two sources of `Q`, refined comparability of their
targets. -/
theorem nodesComparable_of_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hC : RefinedCountedBefore r Q) (hS : RefinedSameSlot r Q)
    (hQg : ∀ l n, Q l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hA : AttSourcedByLock r Q (resetHeight r g)) (hRR : ResolvedRelay r g z)
    (hLS : LockLineSampled r g z Q) (hFl : VoterFinalizedOnLine r (resetHeight r g) z Q)
    (hQh : ∀ l n, Q l n → HighAt r (resetHeight r g) l.target.root)
    (hK : LockCarryStep r (resetHeight r g) Q)
    (hQz : ∀ l n, Q l n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hSt : StatusCarried r Q z) :
    ∀ L n L' n', Q L n → Q L' n' → NodesComparable r L.target L'.target := by
  have hCB := honestChildBinds hv hnc
  have carry := ballotAbove_of_joint hv hnc hD (countedBefore_of_refined hv hnc hC) hQg
    (sameSlotComparable_of_refined hv hnc hC hS z) hA hRR hLS hFl hQh hK
  -- the earlier source is below a counted ballot of the later one
  have lower : ∀ L n L' n', Q L n → Q L' n' → L.slot < L'.slot →
      NodesComparable r L.target L'.target := by
    intro L n L' n' hL hL' hlt
    obtain ⟨-, c, j, hjn, hc, hcs, hL'c⟩ := hC L' n' hL'
    have hjz : r.2.cutTime (j + 1) ≤ z := by
      obtain ⟨hn', hz⟩ := hQz L' n' hL'
      exact le_trans (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        (j + 1) n' hjn hn') hz
    have hab := carry L n hL c j hc hjz (hcs ▸ hlt)
    have hLc : RunExtends r L.target c.target := by
      by_cases hp : L.target.status = .pending
      · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab
        have h := runExtends_pending_of_anc hCB hR hRT c.target.status
        rwa [hRr, hTr, ← hp] at h
      · exact hSt L n L' n' hL hL' hlt hp c j hc hjz hcs hL'c hab
    exact nodesComparable_of_common hv hnc hLc hL'c
  intro L n L' n' hL hL'
  rcases lt_trichotomy L.slot L'.slot with hlt | heq | hgt
  · exact lower L n L' n' hL hL' hlt
  · exact hS L n L' n' hL hL' heq
  · exact (lower L' n' L n hL' hL hgt).symm

/-- A node below an effective source of `Q`: the source clipped at a reader to a refined
ancestor (`AC.live`, the `⟨F, PENDING⟩` fallback), or the source itself. -/
def RefinedSourceOf (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (x : Node) : Prop :=
  ∃ l n, Q l n ∧ RunExtends r x l.target

theorem refinedSourceOf_iff {Q : Lock → Nat → Prop} {x : Node} :
    RefinedSourceOf r Q x ↔ ∃ l n, Q l n ∧ RunExtends r x l.target := Iff.rfl

/-- **The consumer form** (HealthyReadPoint.healed, Milestones/Statements/Healing.lean:103-109):
two nodes below effective sources are comparable in the honest refined tree. Ancestors of two
comparable nodes are both below the larger one. -/
theorem runExtends_total_of_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hC : RefinedCountedBefore r Q) (hS : RefinedSameSlot r Q)
    (hQg : ∀ l n, Q l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hA : AttSourcedByLock r Q (resetHeight r g)) (hRR : ResolvedRelay r g z)
    (hLS : LockLineSampled r g z Q) (hFl : VoterFinalizedOnLine r (resetHeight r g) z Q)
    (hQh : ∀ l n, Q l n → HighAt r (resetHeight r g) l.target.root)
    (hK : LockCarryStep r (resetHeight r g) Q)
    (hQz : ∀ l n, Q l n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hSt : StatusCarried r Q z) {a b : Node}
    (ha : RefinedSourceOf r Q a) (hb : RefinedSourceOf r Q b) :
    RunExtends r a b ∨ RunExtends r b a := by
  obtain ⟨L, n, hL, haL⟩ := ha
  obtain ⟨L', n', hL', hbL'⟩ := hb
  rcases nodesComparable_of_sources hv hnc hD hC hS hQg hA hRR hLS hFl hQh hK hQz
    hSt L n L' n' hL hL'
    with h | h
  · exact nodesComparable_of_common hv hnc (runExtends_trans haL h) hbL'
  · exact nodesComparable_of_common hv hnc haL (runExtends_trans hbL' h)

/-- The common-descendant form of `runExtends_total_of_sources`. -/
theorem exists_common_of_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hC : RefinedCountedBefore r Q) (hS : RefinedSameSlot r Q)
    (hQg : ∀ l n, Q l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hA : AttSourcedByLock r Q (resetHeight r g)) (hRR : ResolvedRelay r g z)
    (hLS : LockLineSampled r g z Q) (hFl : VoterFinalizedOnLine r (resetHeight r g) z Q)
    (hQh : ∀ l n, Q l n → HighAt r (resetHeight r g) l.target.root)
    (hK : LockCarryStep r (resetHeight r g) Q)
    (hQz : ∀ l n, Q l n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hSt : StatusCarried r Q z) {a b : Node}
    (ha : RefinedSourceOf r Q a) (hb : RefinedSourceOf r Q b) :
    ∃ d, RunExtends r a d ∧ RunExtends r b d := by
  have hrefl : ∀ {x y : Node}, RunExtends r x y → RunExtends r y y :=
    fun ⟨B, hB, _⟩ => ⟨B, hB, .refl⟩
  rcases runExtends_total_of_sources hv hnc hD hC hS hQg hA hRR hLS hFl hQh hK hQz
    hSt ha hb with h | h
  · exact ⟨b, h, hrefl h⟩
  · exact ⟨a, hrefl h, h⟩

end Consensus.EpbsGoldilocks

end
