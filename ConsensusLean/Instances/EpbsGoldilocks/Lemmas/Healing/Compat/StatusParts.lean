module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The three parts of `StatusCast`

`StatusCast` (StatusCast.lean) holds three facts at the tally `q` recording a later honest cast
`c` above a FULL or EMPTY source `L`: the walk's recorded anchor and domain (`StatusWalkInput`),
a cover for the source's status among the recorded beacon votes (`StatusCoverInput`), and the
sampling of the FULL edges at or below the source before `c`'s deadline (`StatusReadyInput`).
`statusCast_of_parts` assembles them. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **(a) The recorded walk**: `L`'s beacon is in the cast frame, the recorded anchor is not above
`⟨B, PENDING⟩` or is above `L.target`, and `L.target` is in the recorded domain. -/
def StatusWalkInput (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot →
    BallotAbove r L.target.root c →
    StatusPrior r Q z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      ∃ B ∈ q.frame.tree, B.root = L.target.root ∧
        ∀ a d, q.walkDomain = some (a, d) →
          (¬ Extends q.frame ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨
            Extends q.frame L.target a) ∧ d L.target

/-- **(b) The cover**: the recorded beacon votes carry a cover for `L.target`
(`chooseStatus_of_carried_cover`). -/
def StatusCoverInput (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot →
    BallotAbove r L.target.root c →
    StatusPrior r Q z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
          Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩

/-- **(c) Readiness**: every FULL edge at or below `L.target` in the cast frame was sampled
before `c`'s deadline, in the voter's state before the event. -/
def StatusReadyInput (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot →
    BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ L.target →
        ReadyPayload C
          (fun p => ∃ u, (p, u) ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.envelopes)
          (fun p => ∃ u < (Family.params (Reads.atCut r (r.2.key c.signer) j)).ts c.slot +
            (Family.params (Reads.atCut r (r.2.key c.signer) j)).Δ,
            (⟨p.slot, p.root, p.payload⟩, u) ∈
              (Reads.atCut r (r.2.key c.signer) j).node.ac.observations) id

theorem statusWalkInput_iff {Q : Lock → Nat → Prop} {z : Time} : StatusWalkInput r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot →
      BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        ∃ B ∈ q.frame.tree, B.root = L.target.root ∧
          ∀ a d, q.walkDomain = some (a, d) →
            (¬ Extends q.frame ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨
              Extends q.frame L.target a) ∧ d L.target := Iff.rfl

theorem statusCoverInput_iff {Q : Lock → Nat → Prop} {z : Time} : StatusCoverInput r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot →
      BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := Iff.rfl

theorem statusReadyInput_iff {Q : Lock → Nat → Prop} {z : Time} : StatusReadyInput r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot →
      BallotAbove r L.target.root c →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ L.target →
          ReadyPayload C
            (fun p => ∃ u, (p, u) ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.envelopes)
            (fun p => ∃ u < (Family.params (Reads.atCut r (r.2.key c.signer) j)).ts c.slot +
              (Family.params (Reads.atCut r (r.2.key c.signer) j)).Δ,
              (⟨p.slot, p.root, p.payload⟩, u) ∈
                (Reads.atCut r (r.2.key c.signer) j).node.ac.observations) id := Iff.rfl

/-- **`StatusCast` from its three parts.** -/
theorem statusCast_of_parts {Q : Lock → Nat → Prop} {z : Time} (hW : StatusWalkInput r Q z)
    (hC : StatusCoverInput r Q z) (hR : StatusReadyInput r Q z) : StatusCast r Q z := by
  rw [statusCast_iff]
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf
  obtain ⟨B, hB, hBr, hw⟩ := hW L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf
  exact ⟨B, hB, hBr, hw, hC L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf,
    hR L n hL hst c j hc hjz hlt hab q hq hqe hBf⟩

/-! ### The two halves of the walk part -/

/-- **(a1) The anchor**: `L`'s beacon is in the cast frame, and the recorded anchor sits below
some node `y` of the frame comparable with `L.target` (the anchor's lock, or the frame's root).
Its discharge is the comparability of the anchor's lock, a source of a lower slot, with `L`. -/
def StatusAnchorInput (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      ∀ a d, q.walkDomain = some (a, d) → ∃ y, Extends q.frame a y ∧
        (Extends q.frame y L.target ∨ Extends q.frame L.target y)

/-- **(a2) The domain**: `L.target` is in the recorded walk domain, given the carry of the
sources before the cast (`StatusPrior`). -/
def StatusDomainInput (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    StatusPrior r Q z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      ∀ a d, q.walkDomain = some (a, d) → d L.target

theorem statusAnchorInput_iff {Q : Lock → Nat → Prop} {z : Time} : StatusAnchorInput r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        ∀ a d, q.walkDomain = some (a, d) → ∃ y, Extends q.frame a y ∧
          (Extends q.frame y L.target ∨ Extends q.frame L.target y) := Iff.rfl

theorem statusDomainInput_iff {Q : Lock → Nat → Prop} {z : Time} : StatusDomainInput r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        ∀ a d, q.walkDomain = some (a, d) → d L.target := Iff.rfl

/-- A node below a node comparable with a refined node `⟨B, st⟩` is not above `⟨B, PENDING⟩`,
is `⟨B, PENDING⟩`, or is above `⟨B, st⟩`. -/
theorem anchor_good_of_below {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B : Beacon n} (hB : B ∈ Φ.tree)
    {st : Status} {a y : Node} (hay : Extends Φ a y)
    (hy : Extends Φ y ⟨B.root, st⟩ ∨ Extends Φ ⟨B.root, st⟩ y) :
    ¬ Extends Φ ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨ Extends Φ ⟨B.root, st⟩ a := by
  by_cases hBa : Extends Φ ⟨B.root, .pending⟩ a
  · right
    -- `a` between `⟨B, PENDING⟩` and `⟨B, st⟩`, or comparable with `⟨B, st⟩` below `y`
    have hcmp : Extends Φ a ⟨B.root, st⟩ ∨ Extends Φ ⟨B.root, st⟩ a := by
      rcases hy with hy | hy
      · exact Or.inl (hay.trans hy)
      · exact extends_total hRoot hay hy
    rcases hcmp with h | h
    · -- `⟨B, PENDING⟩ ≤ a ≤ ⟨B, st⟩`: `a` has root `B`
      rcases root_or_slot_lt hRoot hBa hB rfl with ⟨hr, -⟩ | ⟨C, hC, hCr, hlt⟩
      · by_cases hp : a.status = .pending
        · left
          cases a; simp only [Node.mk.injEq] at hr hp ⊢; exact ⟨hr, hp⟩
        · have hae : a = ⟨B.root, a.status⟩ := by cases a; simp only at hr; rw [hr]
          rw [hae] at h
          rcases root_or_slot_lt hRoot h hB rfl with ⟨-, hp' | he⟩ | ⟨C, hC, hCr, hlt⟩
          · exact (hp hp').elim
          · rw [hae, he]; exact Or.inr .refl
          · obtain rfl := hRoot hC hB hCr
            exact (lt_irrefl _ hlt).elim
      · obtain ⟨D, hD, hDr, hCD⟩ := slot_le_of_extends hRoot h hC hCr
        obtain rfl := hRoot hD hB hDr
        exact absurd hlt (not_lt.mpr hCD)
    · exact Or.inr h
  · exact Or.inl hBa

/-- **The walk part from its two halves.** -/
theorem statusWalkInput_of_parts (hv : (epbsSystem ep V).Valid r) {Q : Lock → Nat → Prop}
    {z : Time} (hA : StatusAnchorInput r Q z) (hD : StatusDomainInput r Q z) :
    StatusWalkInput r Q z := by
  rw [statusWalkInput_iff]
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf
  obtain ⟨B, hB, hBr⟩ := hBf
  have hanc := statusAnchorInput_iff.mp hA L n hL hst c j hc hjz hlt hab q hq hqe ⟨B, hB, hBr⟩
  obtain ⟨-, -, -, -, -, hinj, -⟩ := walkInput_of_head_cast r hv hq hqe
  have hLt : L.target = ⟨B.root, L.target.status⟩ := by
    cases hT : L.target; rw [hT] at hBr; simp only [Node.mk.injEq, and_true]; exact hBr.symm
  refine ⟨B, hB, hBr, fun a d had => ⟨?_, statusDomainInput_iff.mp hD L n hL hst c j hc hjz hlt
    hab hprior q hq hqe ⟨B, hB, hBr⟩ a d had⟩⟩
  obtain ⟨y, hay, hy⟩ := hanc a d had
  rw [hLt] at hy ⊢
  exact anchor_good_of_below hinj hB hay hy

/-- Assemble the status carry at one cast. The anchor and cover can use the combined induction's
earlier-event facts, in scope once the source and event are fixed. -/
theorem statusCarry_at_cast_of_parts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hFS : CastFrameStore r) (hC : RefinedCountedBefore r Q) (hTS : HonestTargetSlot r)
    (hFin : StatusFinalCase r Q z) (hD : StatusDomainInput r Q z)
    (hReady : StatusReadyInput r Q z)
    {L : Lock} {n : Nat} (hL : Q L n) (hst : L.target.status ≠ .pending)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : L.slot < c.slot) (hab : BallotAbove r L.target.root c)
    (hprior : StatusPrior r Q z j)
    (hA : ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      ∀ a d, q.walkDomain = some (a, d) → ∃ y, Extends q.frame a y ∧
        (Extends q.frame y L.target ∨ Extends q.frame L.target y))
    (hCover : ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩) :
    RunExtends r L.target c.target := by
  refine statusCarry_at_cast hv hnc hFS hC hTS hFin hL hst hc hjz hlt hab hprior ?_
  intro q hq hqe hBf
  obtain ⟨B, hB, hBr⟩ := hBf
  refine statusCastAt_iff.mpr ⟨B, hB, hBr, ?_,
    hCover q hq hqe ⟨B, hB, hBr⟩,
    statusReadyInput_iff.mp hReady L n hL hst c j hc hjz hlt hab q hq hqe ⟨B, hB, hBr⟩⟩
  intro a d had
  refine ⟨?_, statusDomainInput_iff.mp hD L n hL hst c j hc hjz hlt hab hprior
    q hq hqe ⟨B, hB, hBr⟩ a d had⟩
  obtain ⟨y, hay, hy⟩ := hA q hq hqe ⟨B, hB, hBr⟩ a d had
  obtain ⟨-, -, -, -, -, hinj, -⟩ := walkInput_of_head_cast r hv hq hqe
  have hLt : L.target = ⟨B.root, L.target.status⟩ := by
    cases hT : L.target; rw [hT] at hBr; simp only [Node.mk.injEq, and_true]; exact hBr.symm
  rw [hLt] at hy ⊢
  exact anchor_good_of_below hinj hB hay hy

end Consensus.EpbsGoldilocks

end
