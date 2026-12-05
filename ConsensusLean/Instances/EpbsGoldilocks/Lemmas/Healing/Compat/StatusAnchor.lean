module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusParts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.AnchorFloor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot

/-! # The recorded anchor of a later cast, in its consumed form

`StatusWalkInput` (StatusParts.lean) needs of the recorded anchor `a` only the trichotomy: `a` is
not above `⟨B, PENDING⟩`, is `⟨B, PENDING⟩`, or is above `L.target = ⟨B, st⟩`
(`StatusAnchorGood`). `StatusAnchorInput` (a node comparable with `L.target` above `a`) is one
way to get it; the other is a node `y` above `a` that is not above a sibling status of `B`
(`anchor_good_of_noSplit`): with `y` the target of the anchor's lock, a low lock target never
meets the sibling case, since a target above `⟨B, st'⟩` is above `B` and so high. This is the
status form of stock's anchor step, which compares the anchor's lock with the source over blocks
(Goldilocks/Lemmas/Growing/Obligations/Healthy/CurrentSources.lean:126-150); over refined nodes
only the sibling status has to be excluded. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A node strictly above `⟨B, PENDING⟩` is above `⟨B, st⟩` for a FULL or EMPTY `st`. -/
theorem status_above_pending {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B : Beacon n} (hB : B ∈ Φ.tree)
    {a : Node} (h : Extends Φ ⟨B.root, .pending⟩ a) (hne : a ≠ ⟨B.root, .pending⟩) :
    ∃ st, st ≠ .pending ∧ Extends Φ ⟨B.root, st⟩ a := by
  by_cases hr : a.root = B.root
  · obtain ⟨ar, ast⟩ := a
    simp only at hr
    subst hr
    exact ⟨ast, fun hp => hne (by rw [hp]), .refl⟩
  · obtain ⟨st, C, hC, hbind, -, hCa⟩ := extends_child hRoot hB h hr
    refine ⟨st, ?_, Relation.ReflTransGen.head ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩
      hCa⟩
    rintro rfl
    exact hbind.2.2

/-- **The anchor trichotomy from a node above it without a sibling status.** If `a` is below `y`
and every FULL or EMPTY node of `B` below `y` has status `st`, then `a` is not above
`⟨B, PENDING⟩`, is `⟨B, PENDING⟩`, or is above `⟨B, st⟩`. -/
theorem anchor_good_of_noSplit {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B : Beacon n} (hB : B ∈ Φ.tree)
    {st : Status} {a y : Node} (hay : Extends Φ a y)
    (hy : ∀ st', st' ≠ .pending → Extends Φ ⟨B.root, st'⟩ y → st' = st) :
    ¬ Extends Φ ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨ Extends Φ ⟨B.root, st⟩ a := by
  by_cases hBa : Extends Φ ⟨B.root, .pending⟩ a
  · by_cases ha : a = ⟨B.root, .pending⟩
    · exact Or.inr (Or.inl ha)
    obtain ⟨st', hst', h⟩ := status_above_pending hRoot hB hBa ha
    obtain rfl := hy st' hst' (h.trans hay)
    exact Or.inr (Or.inr h)
  · exact Or.inl hBa

/-- **(a1′) The anchor, in its consumed form**: `L`'s beacon is in the cast frame and the recorded
anchor is not above `⟨B, PENDING⟩`, is `⟨B, PENDING⟩`, or is above `L.target`. -/
def StatusAnchorGood (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    StatusPrior r Q z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      ∀ a d, q.walkDomain = some (a, d) →
        ¬ Extends q.frame ⟨L.target.root, .pending⟩ a ∨ a = ⟨L.target.root, .pending⟩ ∨
          Extends q.frame L.target a

theorem statusAnchorGood_iff {Q : Lock → Nat → Prop} {z : Time} : StatusAnchorGood r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        ∀ a d, q.walkDomain = some (a, d) →
          ¬ Extends q.frame ⟨L.target.root, .pending⟩ a ∨ a = ⟨L.target.root, .pending⟩ ∨
            Extends q.frame L.target a := Iff.rfl

/-- `StatusAnchorInput` gives the consumed form. -/
theorem statusAnchorGood_of_input (hv : (epbsSystem ep V).Valid r) {Q : Lock → Nat → Prop}
    {z : Time} (hA : StatusAnchorInput r Q z) : StatusAnchorGood r Q z := by
  rw [statusAnchorGood_iff]
  intro L n hL hst c j hc hjz hlt hab _ q hq hqe hBf a d had
  obtain ⟨B, hB, hBr⟩ := hBf
  obtain ⟨-, -, -, -, -, hinj, -⟩ := walkInput_of_head_cast r hv hq hqe
  obtain ⟨y, hay, hy⟩ :=
    statusAnchorInput_iff.mp hA L n hL hst c j hc hjz hlt hab q hq hqe ⟨B, hB, hBr⟩ a d had
  generalize L.target = T at hBr hy ⊢
  obtain ⟨ρ, st⟩ := T
  simp only at hBr
  subst hBr
  exact anchor_good_of_below hinj hB hay hy

/-- **The walk part from the consumed anchor form and the domain.** -/
theorem statusWalkInput_of_good {Q : Lock → Nat → Prop}
    {z : Time} (hG : StatusAnchorGood r Q z) (hD : StatusDomainInput r Q z) :
    StatusWalkInput r Q z := by
  rw [statusWalkInput_iff]
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf
  obtain ⟨B, hB, hBr⟩ := hBf
  refine ⟨B, hB, hBr, fun a d had => ⟨?_, statusDomainInput_iff.mp hD L n hL hst c j hc hjz hlt
    hab hprior q hq hqe ⟨B, hB, hBr⟩ a d had⟩⟩
  simpa only [hBr] using statusAnchorGood_iff.mp hG L n hL hst c j hc hjz hlt hab hprior q hq hqe
    ⟨B, hB, hBr⟩ a d had

/-! ### The anchor from the voter's locks at the cut -/

/-- **Named input: no sibling status above the voter's locks or confirmations.** For a later
honest cast `c` above a FULL or EMPTY source `L = ⟨B, st⟩`, no lock held by the voter at the cut
before the cast and live at it (slot at least the cast's slot minus `k`), and no confirmation of
a read the voter makes in the cast's event, is above the sibling `⟨B, st'⟩`
(`st' ∉ {PENDING, st}`). A lock or confirmation above `⟨B, st'⟩` is above `B`, so high:
the discharge is the refined comparability of high sources with `L`. -/
def StatusLockNoSplit (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    StatusPrior r Q z j → ∀ st', st' ≠ .pending → st' ≠ L.target.status →
      (∀ l₀ ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.locks,
        c.slot ≤ l₀.slot + (Family.params (Reads.atCut r (r.2.key c.signer) j)).k →
        ¬ RunExtends r ⟨L.target.root, st'⟩ l₀.target) ∧
      ∀ q' ∈ Reads.talliesAt r (r.2.key c.signer) j, c ∉ q'.heads.support → ∀ x,
        Compat.Confirms (Family.params (Reads.atCut r (r.2.key c.signer) j)) q' x →
        ¬ RunExtends r ⟨L.target.root, st'⟩ x

theorem statusLockNoSplit_iff {Q : Lock → Nat → Prop} {z : Time} : StatusLockNoSplit r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
      StatusPrior r Q z j → ∀ st', st' ≠ .pending → st' ≠ L.target.status →
        (∀ l₀ ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.locks,
          c.slot ≤ l₀.slot + (Family.params (Reads.atCut r (r.2.key c.signer) j)).k →
          ¬ RunExtends r ⟨L.target.root, st'⟩ l₀.target) ∧
        ∀ q' ∈ Reads.talliesAt r (r.2.key c.signer) j, c ∉ q'.heads.support → ∀ x,
          Compat.Confirms (Family.params (Reads.atCut r (r.2.key c.signer) j)) q' x →
          ¬ RunExtends r ⟨L.target.root, st'⟩ x := Iff.rfl

/-- **Named input: the lock provenance of a cast's pre-cast state**, the part of
`walkInput_of_head_cast_locks` (AC/CastInput.lean) the anchor uses, with the cast ballot absent
from the pre-cast pool (`∀ u, (h, u) ∉ A.heads`, the conjunct requested for its case (b); it
follows from `A.voted ≠ slot`). Every lock of the pre-cast state moved from a lock of the cut
keeping slot, kind and expiry, or was written by a read of the event whose ballots are pooled
before the cast. -/
def CastLockProvenance (r : (epbsSystem ep V).Run) : Prop :=
  ∀ v j q h, q ∈ Reads.talliesAt r v j → q.emittedHead = some h →
    r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
    ∃ A : State (Fintype.card V),
      h.slot = (Family.params (Reads.atCut r v j)).slot q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput (Family.params (Reads.atCut r v j)) q false A ∧ (∀ u, (h, u) ∉ A.heads) ∧
      ∀ l ∈ A.locks,
        (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
          l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧
          (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
            LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads

/-- `CastLockProvenance` holds in every run (`walkInput_of_head_cast_locks_own`). -/
theorem castLockProvenance_of_valid (hv : (epbsSystem ep V).Valid r) : CastLockProvenance r := by
  intro v j q h hq hh hon
  obtain ⟨A, hOwn, -, -, hs, -, -, hinj, hWI, -, -, -, -, -, -, -, -, -, -, hlocks, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq hh hon
  refine ⟨A, hs, hinj, hWI, hOwn, fun l hl => ?_⟩
  rcases hlocks l hl with hOld | ⟨q', hq', hs', -, hc, -, hp⟩
  · exact Or.inl hOld
  · exact Or.inr ⟨q', hq', hs', hc, hp⟩

/-- **The anchor from the voter's locks.** The recorded anchor is the frame's root or below the
target of a lock of the pre-cast state (`opening_anchor_floor_or_source`); that lock extends to a
lock of the cut before the cast or to a confirmation of the event
(`walkInput_of_head_cast_locks`, keeping its expiry, so live at the cast by `lockExpiry_atCut`),
neither above a sibling status (`StatusLockNoSplit`). -/
theorem statusAnchorGood_of_locks (hv : (epbsSystem ep V).Valid r) {Q : Lock → Nat → Prop}
    {z : Time} (hP : CastLockProvenance r) (hN : StatusLockNoSplit r Q z) :
    StatusAnchorGood r Q z := by
  rw [statusAnchorGood_iff]
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf a d had
  obtain ⟨B, hB, hBr⟩ := hBf
  obtain ⟨q₀, hq₀, -, hhon⟩ := emittedAt_iff.mp hc
  have hi : j < r.2.events.length := emittedAt_lt_length hv hc
  have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q₀ hq₀).1
  have hvh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := hqt ▸ hhon
  obtain ⟨st, hr, hbd, hf, -, hhi, -, -⟩ := Family.castStore_in_cut hq hqe
  obtain ⟨A, hcs, hinj, hWI, hnp, hlocks⟩ := hP _ j q c hq hqe hvh
  -- the recorded anchor is the walk's
  have hd : (AC.walk (Family.params (Reads.atCut r (r.2.key c.signer) j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = some (a, d) := by rw [hWI]; exact had
  unfold AC.walk at hd
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq,
    Bool.false_eq_true, ↓reduceIte] at hd
  obtain ⟨rfl, -⟩ := hd
  have hfloor : ∀ x : Node, (∃ B ∈ q.frame.tree, B.root = x.root) →
      Extends q.frame ⟨q.frame.F.root, .pending⟩ x := by
    rw [hf]; exact AC.erase_anchored hbd
  have hTree : q.frame.tree.Finite := hf ▸ AC.erase_finite hr
  rw [← hBr]
  rcases opening_anchor_floor_or_source (A := A) (t := q.time) hfloor
    with ha | ⟨l, hl, hle, hal⟩
  · -- the frame's root
    rw [ha]
    by_cases hBa : Extends q.frame ⟨B.root, .pending⟩ ⟨q.frame.F.root, .pending⟩
    · exact Or.inr (Or.inl (extends_antisymm hTree hinj hBa (hfloor _ ⟨B, hB, rfl⟩)).symm)
    · exact Or.inl hBa
  -- below a lock's target
  have hLt : L.target = ⟨B.root, L.target.status⟩ := by
    cases hT : L.target; rw [hT] at hBr; simp only [Node.mk.injEq, and_true]; exact hBr.symm
  rw [hLt]
  refine anchor_good_of_noSplit hinj hB hal fun st' hst' hy => ?_
  by_contra hne
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hvh
  have hR : (Reads.atCut r (r.2.key c.signer) (j + 1)).node.fg.F ∈ HonestBlocks r :=
    hsub (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r _ (j + 1))).1).1
  have hrun : RunExtends r ⟨L.target.root, st'⟩ l.target := by
    rw [← hBr]; exact runExtends_of_tally hv hi hvh hq hy
  obtain ⟨hN₁, hN₂⟩ := statusLockNoSplit_iff.mp hN L n hL hst c j hc hjz hlt hab hprior st' hst'
    hne
  rcases hlocks l hl with ⟨l₀, hl₀, hsl, -, hex, hext⟩ | ⟨q', hq', -, ⟨x, hx, hext⟩, hpool⟩
  · have hk := Family.lockExpiry_atCut r _ j l₀ hl₀
    refine hN₁ l₀ hl₀ ?_ (runExtends_trans hrun (runExtends_of_local hsub hR hext))
    have hle' : (Family.params (Reads.atCut r (r.2.key c.signer) j)).slot q.time ≤ l.expiry :=
      hle
    rw [hcs]; omega
  · refine hN₂ q' hq' (fun hcq => ?_) x hx
      (runExtends_trans hrun (runExtends_of_local hsub hR hext))
    obtain ⟨-, u, hu⟩ := hpool c (Finset.mem_union_right _ hcq)
    exact hnp u hu

end Consensus.EpbsGoldilocks

end
