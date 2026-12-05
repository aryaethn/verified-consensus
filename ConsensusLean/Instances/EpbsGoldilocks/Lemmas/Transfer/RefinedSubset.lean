module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitDomain
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # The deadline replay with a larger caster tree

`deadline_walk_of_proposer_replay_of_ready` assumes the caster's and the proposer's frames agree
on every block of slot at most `k`. A healthy run does not give that: honest nodes accept
old-slot blocks (`Spec/Family.lean`, only future-slot items are ignored), so a faulty validator
can show the caster alone a late block of an old slot. Here the proposer's old tree is only
included in the caster's. Every extra old block of the caster has a PENDING stamp at or after
the freeze of the cast's slot on the cast's walk input, and no descendant of the cast's slot in
the caster's frame, so the restricted walk set of the voter's walk (`AC.walk`) excludes it and
it is never eligible.

The caster may also have finalized a newer block `T` than the proposer (late finality at the
caster). Then the caster's tree holds nothing below `T`; inclusion is needed only above `T`, the
two frames agree on roots (both are honest stores), and the replay starts at `T`'s PENDING node
or at the proposer's anchor when that is later (`walk_eq_pending_of_proposer_checkpoint`).

Viability is needed only from the caster to the proposer on shared old blocks, and for the
proposal's parent at the caster. A block viable at the proposer alone only opens gates at the
caster: an earlier line child already has the proposer's majority, and an older split whose
parent is viable at the proposer alone needs the caster's FULL majority or a larger EMPTY score
(`split_replay_or`). -/

public section

namespace Consensus.EpbsGoldilocks

open Model

/-! ### Transport between a frame and a larger one -/

/-- Ancestry in the smaller frame up to slot `k` holds in the larger frame. -/
theorem anc_transport_of_sub {n k : Nat} {Φ Ψ : Frame n} (hΦ : Goldilocks.Coherent Φ.tree)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree) {A B : Beacon n} (h : Φ.Anc A B)
    (hBs : B.slot ≤ k) : Ψ.Anc A B := by
  induction h with
  | refl => exact .refl
  | @tail Y C _ hYC ih =>
    have hYs := (hΦ.2 Y hYC.1 C hYC.2.1 hYC.2.2).le.trans hBs
    exact (ih hYs).tail ⟨hSub Y hYC.1 hYs, hSub C hYC.2.1 hBs, hYC.2.2⟩

/-- **Reflect ancestry between two shared blocks.** In the larger frame, ancestry between two
blocks of the smaller, rooted frame is ancestry in the smaller frame: the larger frame's parent
of a non-root shared block is the smaller frame's parent, by root injectivity. -/
theorem anc_reflect_of_shared {n k : Nat} {Φ Ψ : Frame n} (hΦ : Goldilocks.Coherent Φ.tree)
    (hΨ : Goldilocks.Coherent Ψ.tree) (hRooted : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree) {A B : Beacon n} (hA : A ∈ Φ.tree)
    (hB : B ∈ Φ.tree) (hBs : B.slot ≤ k) (h : Ψ.Anc A B) : Φ.Anc A B := by
  revert hB hBs
  induction h with
  | refl => exact fun _ _ => .refl
  | @tail Y C hAY hYC ih =>
    intro hC hCs
    rcases (hRooted C hC).cases_tail with heq | ⟨Y', _, hY'C⟩
    · have hFA : Ψ.Anc C A := heq ▸ anc_transport_of_sub hΦ hSub (hRooted A hA)
        ((Goldilocks.Anc.slot_le hΨ (hAY.tail hYC)).1.trans hCs)
      obtain rfl := Goldilocks.Anc.antisymm hΨ (hAY.tail hYC) hFA
      exact .refl
    · have hY's := (hΦ.2 Y' hY'C.1 C hC hY'C.2.2).le.trans hCs
      obtain rfl : Y = Y' := hΨ.1 hYC.1 (hSub Y' hY'C.1 hY's)
        (Option.some.inj (hYC.2.2.symm.trans hY'C.2.2))
      exact (ih hY'C.1 hY's).tail hY'C

/-- **A block between two shared blocks is shared.** A block of the larger frame below a shared
block `T` and above a shared block `A` is in the smaller, rooted frame. -/
theorem mem_of_between_shared {n k : Nat} {Φ Ψ : Frame n} (hΦ : Goldilocks.Coherent Φ.tree)
    (hΨ : Goldilocks.Coherent Ψ.tree) (hRooted : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree) {A C T : Beacon n} (hA : A ∈ Φ.tree)
    (hAC : Ψ.Anc A C) (hT : T ∈ Φ.tree) (hTs : T.slot ≤ k) (hCT : Ψ.Anc C T) :
    C ∈ Φ.tree := by
  revert hT hTs
  induction hCT with
  | refl => exact fun hT _ => hT
  | @tail Y Z hCY hYZ ih =>
    intro hZ hZs
    rcases (hRooted Z hZ).cases_tail with heq | ⟨Y', _, hY'Z⟩
    · have hAs := (Goldilocks.Anc.slot_le hΨ (hAC.trans (hCY.tail hYZ))).1.trans hZs
      have hFA : Ψ.Anc Z A := heq ▸ anc_transport_of_sub hΦ hSub (hRooted A hA) hAs
      obtain rfl := Goldilocks.Anc.antisymm hΨ hAC (hCY.tail hYZ |>.trans hFA)
      exact hA
    · have hY's := (hΦ.2 Y' hY'Z.1 Z hZ hY'Z.2.2).le.trans hZs
      obtain rfl : Y = Y' := hΨ.1 hYZ.1 (hSub Y' hY'Z.1 hY's)
        (Option.some.inj (hYZ.2.2.symm.trans hY'Z.2.2))
      exact ih hY'Z.1 hY's

/-- **Extension between shared blocks reflects.** An extension in the larger frame from a node
of a shared block to a node of a shared block holds in the smaller, rooted frame. -/
theorem extends_reflect_of_shared {n k : Nat} {Φ Ψ : Frame n} (hΦ : Goldilocks.Coherent Φ.tree)
    (hΨ : Goldilocks.Coherent Ψ.tree) (hRooted : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree) {A T : Beacon n} (hA : A ∈ Φ.tree)
    (hAs : A.slot ≤ k) (hT : T ∈ Φ.tree) (hTs : T.slot ≤ k) {i : Status} {y : Node}
    (hy : T.root = y.root) (h : Extends Ψ ⟨A.root, i⟩ y) : Extends Φ ⟨A.root, i⟩ y := by
  have hAΨ := hSub A hA hAs
  have hTΨ := hSub T hT hTs
  refine extends_transport_between (fun Z hZ j hAZ hZy => ?_) h
  obtain ⟨Z', hZ', hZ'r, hAZ'⟩ := anc_of_extends hΨ.1 hAΨ hAZ
  obtain rfl := hΨ.1 hZ' hZ hZ'r
  obtain ⟨T', hT', hT'r, hZT'⟩ := anc_of_extends hΨ.1 hZ hZy
  obtain rfl := hΨ.1 hT' hTΨ (hT'r.trans hy.symm)
  exact mem_of_between_shared hΦ hΨ hRooted hSub hA hAZ' hT hTs hZT'

/-- Extension in the smaller frame towards a node of a block of slot at most `k` holds in the
larger frame. -/
theorem extends_transport_of_sub {n k : Nat} {Φ Ψ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree) {x y : Node} {T : Beacon n} (hT : T ∈ Φ.tree)
    (hTr : T.root = y.root) (hTs : T.slot ≤ k) (h : Extends Φ x y) : Extends Ψ x y := by
  refine extends_transport_between (fun C hC _ _ hCy => ?_) h
  obtain ⟨D, hD, hDr, hCD⟩ := slot_le_of_extends hRoot hCy hC rfl
  obtain rfl := hRoot hD hT (hDr.trans hTr.symm)
  exact hSub C hC (hCD.trans hTs)

/-- Extension in the larger frame towards a node of a block whose ancestors there are shared
holds in the smaller frame. -/
theorem extends_reflect_of_line {n : Nat} {Φ Ψ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Ψ.tree) {B : Beacon n} (hB : B ∈ Ψ.tree)
    {x : Node} (hLine : ∀ X ∈ Ψ.tree, ∀ i, Extends Ψ x ⟨X.root, i⟩ → Ψ.Anc X B → X ∈ Φ.tree)
    {st : Status} (h : Extends Ψ x ⟨B.root, st⟩) : Extends Φ x ⟨B.root, st⟩ := by
  refine extends_transport_between (fun Z hZ j hxZ hZB => ?_) h
  obtain ⟨B', hB', hB'r, hZB'⟩ := anc_of_extends hRoot hZ hZB
  obtain rfl := hRoot hB' hB hB'r
  exact hLine Z hZ j hxZ hZB'

/-- **Scores agree** when the two declarations agree as score views and every supported target
extends the node in one frame exactly when it does in the other. -/
theorem score_eq_of_geo {n : Nat} {Φ Ψ : Frame n} {d e : Declaration n Node}
    (hView : ScoreViewAgree d e) {a : Node}
    (hGeo : ∀ v ∈ d.support, Extends Φ a v.target ↔ Extends Ψ a v.target) :
    d.score (Extends Φ a) true = e.score (Extends Ψ a) true := by
  classical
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

/-- **Scores of a shared block agree** when the smaller frame's supported targets are shared
blocks and the two declarations agree as score views. -/
theorem score_eq_of_shared_support {n k : Nat} {Φ Ψ : Frame n} (hΦ : Goldilocks.Coherent Φ.tree)
    (hΨ : Goldilocks.Coherent Ψ.tree) (hRooted : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree)
    {d e : Declaration n Node} (hView : ScoreViewAgree d e)
    (hSupport : ∀ v ∈ d.support, ∃ B ∈ Φ.tree, B.root = v.target.root ∧ B.slot ≤ k)
    {A : Beacon n} (hA : A ∈ Φ.tree) (hAs : A.slot ≤ k) (i : Status) :
    d.score (Extends Φ ⟨A.root, i⟩) true = e.score (Extends Ψ ⟨A.root, i⟩) true := by
  refine score_eq_of_geo hView fun v hv => ?_
  obtain ⟨B, hB, hBr, hBs⟩ := hSupport v hv
  exact ⟨extends_transport_of_sub hΦ.1 hSub hB hBr hBs,
    extends_reflect_of_shared hΦ hΨ hRooted hSub hA hAs hB hBs hBr⟩

/-- **Reflect the caster's line above a newer root.** When the two frames agree on roots, a
caster block above a block `T` newer than the proposer's finalized block, below a proposer
block `Y`, is a proposer block below `Y` there. -/
theorem reflect_of_root_inj {n : Nat} {Φ Ψ : Frame n} (hΦ : Goldilocks.Coherent Φ.tree)
    (hRooted : ∀ X ∈ Ψ.tree, Ψ.Anc Ψ.F X)
    (hInj : ∀ X ∈ Ψ.tree, ∀ Y ∈ Φ.tree, X.root = Y.root → X = Y) {T X Y : Beacon n}
    (hFT : Ψ.F.slot < T.slot) (hTX : Φ.Anc T X) (hY : Y ∈ Ψ.tree) (hXY : Φ.Anc X Y) :
    X ∈ Ψ.tree ∧ Ψ.Anc X Y := by
  revert hY
  induction hXY with
  | refl => exact fun hY => ⟨hY, .refl⟩
  | @tail Z Y hXZ hZY ih =>
    intro hY
    have hTZ := (Goldilocks.Anc.slot_le hΦ (hTX.trans hXZ)).1
    have hZYs := hΦ.2 Z hZY.1 Y hZY.2.1 hZY.2.2
    rcases (hRooted Y hY).cases_tail with heq | ⟨Z', _, hZ'Y⟩
    · subst heq
      omega
    · obtain rfl : Z' = Z := hInj Z' hZ'Y.1 Z hZY.1
        (Option.some.inj (hZ'Y.2.2.symm.trans hZY.2.2))
      obtain ⟨hX, hXZ'⟩ := ih hZ'Y.1
      exact ⟨hX, hXZ'.tail hZ'Y⟩

/-- A proposer-supported target scores the same shared node in both frames above
the effective floor, even when the caster has extra old blocks. -/
theorem extends_iff_above_deadline_floor {n k : Nat} {Φ Ψ : Frame n}
    (hΦ : Goldilocks.Coherent Φ.tree) (hΨ : Goldilocks.Coherent Ψ.tree)
    (hRp : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X)
    (hRq : ∀ X ∈ Ψ.tree, Ψ.Anc Ψ.F X)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → (Ψ.F ∈ Φ.tree → Φ.Anc Ψ.F X) → X ∈ Ψ.tree)
    (hRoot : Ψ.F ∈ Φ.tree → ∀ X ∈ Φ.tree, ∀ T ∈ Ψ.tree, X.root = T.root → X = T)
    {Y B : Beacon n} (hY : Y ∈ Φ.tree) (hYs : Y.slot ≤ k)
    (hAbove : Ψ.F ∈ Φ.tree → Φ.Anc Ψ.F Y)
    (hB : B ∈ Φ.tree) (hBs : B.slot ≤ k) {z : Node} (hBr : B.root = z.root)
    (st : Status) : Extends Φ ⟨Y.root, st⟩ z ↔ Extends Ψ ⟨Y.root, st⟩ z := by
  by_cases hm : Ψ.F ∈ Φ.tree ∧ Ψ.F ≠ Φ.F
  · obtain ⟨hFq, hNe⟩ := hm
    have hLT := (Goldilocks.Anc.slot_le hΦ (hRp Ψ.F hFq)).2 hNe.symm
    constructor
    · intro h
      refine extends_transport_between (fun X hX j hYX hXz => ?_) h
      obtain ⟨X', hX', hXr, hYX'⟩ := anc_of_extends hΦ.1 hY hYX
      obtain rfl := hΦ.1 hX' hX hXr
      obtain ⟨D, hD, hDr, hXD⟩ := slot_le_of_extends hΦ.1 hXz hX' rfl
      obtain rfl := hΦ.1 hD hB (hDr.trans hBr.symm)
      exact hSub X' hX' (hXD.trans hBs) (fun _ => (hAbove hFq).trans hYX')
    · intro h
      refine extends_transport_between (fun X hX j _ hXz => ?_) h
      obtain ⟨D, hD, hDr, hXD⟩ := anc_of_extends hΨ.1 hX hXz
      obtain rfl := hRoot hFq B hB D hD (hBr.trans hDr.symm)
      exact (reflect_of_root_inj hΨ hRp (hRoot hFq) hLT (hRq X hX) hB hXD).1
  · have hFull X (hX : X ∈ Φ.tree) (hXs : X.slot ≤ k) : X ∈ Ψ.tree := by
      apply hSub X hX hXs
      intro hFq
      have hEq : Ψ.F = Φ.F := by by_contra hn; exact hm ⟨hFq, hn⟩
      rw [hEq]
      exact hRp X hX
    exact ⟨extends_transport_of_sub hΦ.1 hFull hB hBr hBs,
      extends_reflect_of_shared hΦ hΨ hRp hFull hY hYs hB hBs hBr⟩

/-- A vote counting at a node above a floor targets a block above that floor. -/
private theorem anc_of_scoring_extension {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {G Y X : Beacon n}
    (hY : Y ∈ Φ.tree) (hGY : Φ.Anc G Y) {st : Status} {z : Node}
    (hScore : Extends Φ ⟨Y.root, st⟩ z) (hX : X ∈ Φ.tree) (hXr : X.root = z.root) :
    Φ.Anc G X := by
  obtain ⟨T, hT, hTr, hYT⟩ := anc_of_extends hRoot hY hScore
  obtain rfl := hRoot hT hX (hTr.trans hXr.symm)
  exact hGY.trans hYT

/-- Restrict either direction of HEAD resolution to votes whose targets count at the
shared node. The same geometry transports scoring for proposer-supported targets. -/
theorem deadline_scoring_inputs {n k : Nat} {p q : Tally n} {frozen : Declaration n Node}
    {resolved : HeadVote n → Prop}
    (hp : Goldilocks.FrameOK p.frame) (hq : Goldilocks.FrameOK q.frame)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    (hRoot : q.frame.F ∈ p.frame.tree → ∀ X ∈ p.frame.tree, ∀ T ∈ q.frame.tree,
      X.root = T.root → X = T)
    (hTargets : ∀ v ∈ p.heads.support, ∃ B ∈ p.frame.tree, B.root = v.target.root ∧ B.slot ≤ k)
    (hForward : ∀ v ∈ p.heads.support, (∀ X ∈ p.frame.tree, X.root = v.target.root →
      q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → resolved v)
    (hReverse : ∀ v ∈ frozen.support, v ∈ p.heads.held →
      (∀ X ∈ q.frame.tree, X.root = v.target.root → q.frame.F ∉ p.frame.tree →
        q.frame.Anc p.frame.F X) → v ∈ p.heads.support)
    {Y : Beacon n} (hY : Y ∈ p.frame.tree) (hYs : Y.slot ≤ k)
    (hAboveP : q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y)
    (hAboveQ : q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) (st : Status) :
    (∀ v ∈ p.heads.support, Extends p.frame ⟨Y.root, st⟩ v.target →
      resolved v ∧ Extends q.frame ⟨Y.root, st⟩ v.target) ∧
    (∀ v ∈ frozen.support, v ∈ p.heads.held → Extends q.frame ⟨Y.root, st⟩ v.target →
      v ∈ p.heads.support) ∧
    (∀ v ∈ p.heads.support, Extends q.frame ⟨Y.root, st⟩ v.target →
      Extends p.frame ⟨Y.root, st⟩ v.target) := by
  have hYq := hSub Y hY hYs hAboveP
  have geo v (hv : v ∈ p.heads.support) :
      Extends p.frame ⟨Y.root, st⟩ v.target ↔ Extends q.frame ⟨Y.root, st⟩ v.target := by
    obtain ⟨B, hB, hBr, hBs⟩ := hTargets v hv
    exact extends_iff_above_deadline_floor hp.coherent hq.coherent hp.rooted.2 hq.rooted.2
      hSub hRoot hY hYs hAboveP hB hBs hBr st
  refine ⟨fun v hv h => ⟨hForward v hv ?_, (geo v hv).mp h⟩,
    fun v hv hh h => hReverse v hv hh ?_, fun v hv => (geo v hv).mpr⟩
  · intro X hX hr hf
    exact anc_of_scoring_extension hp.coherent.1 hY (hAboveP hf) h hX hr
  · intro X hX hr hf
    exact anc_of_scoring_extension hq.coherent.1 hYq (hAboveQ hf) h hX hr

/-- **A refined path passes the PENDING node of every block strictly between its ends.** -/
theorem extends_split_at_pending {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) (hΦ : Goldilocks.Coherent Φ.tree)
    {x y : Node} (h : Extends Φ x y) {X T Y : Beacon n} (hX : X ∈ Φ.tree)
    (hXr : X.root = x.root) (hXT : Φ.Anc X T) (hXT' : X ≠ T) (hY : Y ∈ Φ.tree)
    (hYr : Y.root = y.root) (hTY : Φ.Anc T Y) :
    Extends Φ x ⟨T.root, .pending⟩ ∧ Extends Φ ⟨T.root, .pending⟩ y := by
  induction h generalizing Y with
  | refl =>
    obtain rfl := hRoot hX hY (hXr.trans hYr.symm)
    exact (hXT' (Goldilocks.Anc.antisymm hΦ hXT hTY)).elim
  | @tail z y hxz hzy ih =>
    obtain ⟨B, hB, hBz, he | ⟨hyp, C, hC, hCy, hBC⟩⟩ := hzy
    · obtain rfl : B = Y := hRoot hB hY (he.2.1.symm.trans hYr.symm)
      by_cases hYT : B = T
      · subst hYT
        have hz : z = ⟨B.root, .pending⟩ := (Node.mk.injEq ..).mpr ⟨hBz.symm, he.1⟩
        subst hz
        exact ⟨hxz, .single ⟨B, hB, rfl, Or.inl he⟩⟩
      · obtain ⟨h1, h2⟩ := ih hB hBz hTY
        exact ⟨h1, h2.tail ⟨B, hB, hBz, Or.inl he⟩⟩
    · obtain rfl : C = Y := hRoot hC hY (hCy.trans hYr.symm)
      by_cases hYT : C = T
      · subst hYT
        have hy : y = ⟨C.root, .pending⟩ := (Node.mk.injEq ..).mpr ⟨hCy.symm, hyp⟩
        subst hy
        exact ⟨hxz.tail ⟨B, hB, hBz, Or.inr ⟨hyp, C, hC, hCy, hBC⟩⟩, .refl⟩
      · rcases hTY.cases_tail with heq | ⟨Y', hTY', hY'C⟩
        · exact (hYT heq).elim
        obtain rfl : Y' = B := hRoot hY'C.1 hB (Option.some.inj (hY'C.2.2.symm.trans hBC.1))
        obtain ⟨h1, h2⟩ := ih hY'C.1 hBz hTY'
        exact ⟨h1, h2.tail ⟨Y', hB, hBz, Or.inr ⟨hyp, C, hC, hCy, hBC⟩⟩⟩

/-- A refined path from a node of a block to that block's PENDING node is trivial. -/
theorem status_pending_of_extends {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) (hΦ : Goldilocks.Coherent Φ.tree)
    {T : Beacon n} (hT : T ∈ Φ.tree) {s : Status}
    (h : Extends Φ ⟨T.root, s⟩ ⟨T.root, .pending⟩) : s = .pending := by
  rcases h.cases_tail with he | ⟨z, hz, hzT⟩
  · exact (congrArg Node.status he).symm
  obtain ⟨B, hB, hBz, he | ⟨-, C, hC, hCr, hBC⟩⟩ := hzT
  · exact (he.2.2 rfl).elim
  obtain rfl := hRoot hC hT hCr
  obtain ⟨B', hB', hB'r, hTB'⟩ := slot_le_of_extends hRoot hz hT rfl
  obtain rfl := hRoot hB' hB (hB'r.trans hBz.symm)
  have := hΦ.2 B' hB' C hC hBC.1
  omega

/-- **A PENDING node in the restricted voter domain has a viable descendant in the walk set.**
When the voter's restricted walk set has a viable tree, the recorded voter domain reads it,
so a PENDING node in the domain is in the viable tree of that set. -/
theorem voter_pending_viableTree_restricted {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {a d} (hd : q.walkDomain = some (a, d))
    (hRoot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    (hNe : (q.frame.viableTree {B ∈ q.frame.tree | A.targetStamp ⟨B.root, .pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc B C}).Nonempty)
    {C : Beacon sp.n} (hC : C ∈ q.frame.tree) (hDom : d ⟨C.root, .pending⟩) :
    C ∈ q.frame.viableTree {B ∈ q.frame.tree | A.targetStamp ⟨B.root, .pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc B C} := by
  classical
  unfold WalkInput at hA
  have hD := congrArg Tally.walkDomain (List.cons.inj hA).1
  change some _ = q.walkDomain at hD
  rw [hd] at hD
  obtain ⟨_, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  rw [← hdom] at hDom
  obtain ⟨B, hB, hBr, _⟩ := hDom.1
  have hBT : B ∈ q.frame.viableTree {B ∈ q.frame.tree | A.targetStamp ⟨B.root, .pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc B C} := by
    split at hB
    · rename_i h
      simp only [Bool.false_eq_true, false_or] at h
      exact (hNe.ne_empty h).elim
    · exact hB
  obtain rfl := hRoot (Goldilocks.Frame.viableTree_subset hBT).1 hC hBr
  exact hBT

/-- **The proposer's and the caster's frames share their blocks above `G`** up to slot `k`: a
caster block above `G` below a proposer block of slot at most `k` is a proposer block with the
same ancestry, and the scores of a shared block above `G` agree. Supplied from inclusion of the
proposer's old tree (`G` its finalized block) or, when the caster finalized a newer block `G`,
from inclusion above `G` and root injectivity across the two frames. -/
structure SharedAbove {n : Nat} (p q : Tally n) (k : Nat) (G : Beacon n) : Prop where
  reflect : ∀ X ∈ q.frame.tree, ∀ Y ∈ p.frame.tree, Y.slot ≤ k → q.frame.Anc G X →
    q.frame.Anc X Y → X ∈ p.frame.tree ∧ p.frame.Anc X Y
  score : ∀ Y ∈ p.frame.tree, Y.slot ≤ k → q.frame.Anc G Y → ∀ s : Status,
    p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
      q.heads.score (Extends q.frame ⟨Y.root, s⟩) true

/-- Viability of a shared old block above `G` at the caster implies viability at the proposer. -/
abbrev ViableBack {n : Nat} (p q : Tally n) (k : Nat) (G : Beacon n) : Prop :=
  ∀ X ∈ p.frame.tree, X.slot ≤ k → q.frame.Anc G X → X ∈ q.frame.viableHeads →
    X ∈ p.frame.viableHeads

open Classical in
/-- The replay floor is the caster's finalized block if it is in the proposer frame, and the
proposer's finalized block otherwise. A block named on the proposer path and present at the
caster lies above this floor. -/
theorem deadline_split_floor {n k : Nat} {p q : Tally n}
    (hp : Goldilocks.FrameOK p.frame) (hq : Goldilocks.FrameOK q.frame)
    (hSlots : ∀ X ∈ p.frame.tree, X.slot ≤ k)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    {a : Node} (ha : ∃ X ∈ p.frame.tree, X.root = a.root)
    {B : Beacon n} (hB : B ∈ q.frame.tree) {st : Status}
    (hPath : Extends p.frame a ⟨B.root, st⟩) :
    q.frame.Anc (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) B := by
  classical
  split
  · exact hq.rooted.2 B hB
  · rename_i hNot
    obtain ⟨X, hX, hXr⟩ := root_of_extends ha hPath
    have hAll Y (hY : Y ∈ p.frame.tree) (hYs : Y.slot ≤ k) : Y ∈ q.frame.tree :=
      hSub Y hY hYs fun h => (hNot h).elim
    obtain rfl := hq.coherent.1 (hAll X hX (hSlots X hX)) hB hXr
    exact anc_transport_of_sub hp.coherent hAll (hp.rooted.2 X hX) (hSlots X hX)

open Classical in
/-- Frame inclusion and root agreement give shared ancestry and scores at the replay floor. -/
theorem deadline_shared_above {n k : Nat} {p q : Tally n}
    (hp : Goldilocks.FrameOK p.frame) (hq : Goldilocks.FrameOK q.frame)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    (hRoot : q.frame.F ∈ p.frame.tree → ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree,
      X.root = Y.root → X = Y)
    (hScore : ∀ Y ∈ p.frame.tree, Y.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ st : Status,
        p.heads.score (Extends p.frame ⟨Y.root, st⟩) true =
          q.heads.score (Extends q.frame ⟨Y.root, st⟩) true) :
    SharedAbove p q k (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) := by
  by_cases hm : q.frame.F ∈ p.frame.tree ∧ q.frame.F ≠ p.frame.F
  · obtain ⟨hF, hNe⟩ := hm
    rw [ite_eq_left hF]
    have hFT := (Goldilocks.Anc.slot_le hp.coherent (hp.rooted.2 _ hF)).2 hNe.symm
    have reflect {X Y : Beacon n} (hGX : q.frame.Anc q.frame.F X)
        (hY : Y ∈ p.frame.tree) (hXY : q.frame.Anc X Y) :=
      reflect_of_root_inj hq.coherent hp.rooted.2 (hRoot hF) hFT hGX hY hXY
    exact ⟨fun _ _ _ hY _ hGX hXY => reflect hGX hY hXY,
      fun _ hY hYs hGY st => hScore _ hY hYs (fun _ => (reflect .refl hY hGY).2)
        (fun h => (h hF).elim) st⟩
  · have hAll (X) (hX : X ∈ p.frame.tree) (hXs : X.slot ≤ k) :=
      hSub X hX hXs fun hF => by
        rw [show q.frame.F = p.frame.F from not_not.mp (not_and.mp hm hF)]
        exact hp.rooted.2 X hX
    have hFloor : (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) = p.frame.F := by
      split
      · rename_i hF
        exact not_not.mp (not_and.mp hm hF)
      · rfl
    rw [hFloor]
    refine ⟨fun X _ Y hY hYs hGX hXY => ?_,
      fun Y hY hYs hGY st => hScore Y hY hYs ?_ (fun _ => hGY) st⟩
    · have hX := mem_of_between_shared hp.coherent hq.coherent hp.rooted.2 hAll
        hp.rooted.1 hGX hY hYs hXY
      exact ⟨hX, anc_reflect_of_shared hp.coherent hq.coherent hp.rooted.2 hAll hX hY hYs hXY⟩
    · intro hF
      rw [show q.frame.F = p.frame.F from not_not.mp (not_and.mp hm hF)]
      exact hp.rooted.2 Y hY

/-- **A rival in the restricted voter domain is in the proposer domain.** Its viable witness is
in the voter's walk set, hence shared; the rival sits between the shared parent and that
witness, hence is shared too, and the witness's viability transfers. -/
theorem proposer_domain_of_voter_rival_restricted {sp : Goldilocks.AC.ACParams}
    {p q : Tally sp.n} {P A : State sp.n} (hP : WalkInput sp p true P)
    (hA : WalkInput sp q false A) {ap aq dp dq} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {k : Nat} {B C D Q : Beacon sp.n}
    (hΦ : Goldilocks.Coherent q.frame.tree)
    (hB : B ∈ q.frame.tree) (hC : C ∈ q.frame.tree)
    (hD : D ∈ q.frame.tree) (hne : D ≠ C) (hBC : C.parent = some B.root)
    (hBD : D.parent = some B.root) (hCQ : q.frame.Anc C Q)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X) {G : Beacon sp.n}
    (hShare : SharedAbove p q k G)
    (hRawS : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc G X →
      (A.targetStamp ⟨X.root, .pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc X C) → X ∈ p.frame.tree)
    (hViable : ViableBack p q k G)
    (hBfl : q.frame.Anc G B)
    (hNe : (q.frame.viableTree {B ∈ q.frame.tree | A.targetStamp ⟨B.root, .pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc B C}).Nonempty)
    (hDom : dq ⟨D.root, .pending⟩) : D ∈ p.frame.tree ∧ dp ⟨D.root, .pending⟩ := by
  obtain ⟨-, -, W, hWS, hWv, hDW⟩ := Goldilocks.Frame.mem_viableTree_iff.mp
    (voter_pending_viableTree_restricted hA hq hΦ.1 hNe hD hDom)
  have hW := hWS.1
  have hWs := Nat.lt_succ_iff.mp
    (rival_witness_earlier hΦ hB hC hD hW hne hBC hBD hCQ hDW hSlots hUnique)
  have hDG := hBfl.tail ⟨hB, hD, hBD⟩
  have hWp := hRawS W hW hWs (hDG.trans hDW) hWS.2
  obtain ⟨hDp, hDWp⟩ := hShare.reflect D hD W hWp hWs hDG hDW
  exact ⟨hDp, proposer_pending_domain_of_viableTree hP hp (Goldilocks.Frame.mem_viableTree_iff.mpr
    ⟨hDp, hRooted D hDp, W, hWp, hViable W hWp hWs (hDG.trans hDW) hWv, hDWp⟩)⟩

/-- The walk set of the voter's restricted walk at the cast. -/
abbrev castWalkSet {sp : Goldilocks.AC.ACParams} (A : State sp.n) (q : Tally sp.n) :
    Set (Beacon sp.n) :=
  {B ∈ q.frame.tree | A.targetStamp ⟨B.root, .pending⟩ <
    Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
    ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc B C}

/-- When the restricted walk set has a viable tree, it is the set used by the recorded
voter domain, including for resolved rival nodes. -/
private theorem cast_domain_of_restricted {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {aq dq} (hQd : q.walkDomain = some (aq, dq))
    (hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty) {x : Node} (hx : dq x) :
    AC.domain sp A q.frame (castWalkSet A q) x := by
  have hD := congrArg Tally.walkDomain (List.cons.inj hA).1
  change some _ = q.walkDomain at hD
  rw [hQd] at hD
  obtain ⟨_, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  rw [← hdom] at hx
  have hd := hx.1
  split at hd
  · rename_i h
    simp only [Bool.false_eq_true, false_or] at h
    exact (hNe.ne_empty h).elim
  · exact hd

/-- Transfer a resolved rival at a binding edge on the proposal's line. The witness in the
caster's restricted walk is old: a current-slot witness would be the proposal and would
descend through the opposite binding. Only that old witness must be reflected. -/
theorem split_rival_of_subset {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hPd : p.walkDomain = some (ap, dp)) (hQd : q.walkDomain = some (aq, dq))
    {k : Nat} {G B C Q : Beacon sp.n} {st σ : Status}
    (hΦ : Goldilocks.Coherent q.frame.tree) (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hShare : SharedAbove p q k G) (hViable : ViableBack p q k G)
    (hRawS : ∀ X ∈ castWalkSet A q, X.slot ≤ k → q.frame.Anc G X → X ∈ p.frame.tree)
    (hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hB : B ∈ q.frame.tree) (hC : C ∈ q.frame.tree) (hBQ : q.frame.Anc G B)
    (hBind : ChildBinds B C st) (hCQ : q.frame.Anc C Q)
    (hσ : σ ≠ st) (hn : σ ≠ .pending) (hd : dq ⟨B.root, σ⟩)
    (hReady : B ∈ p.frame.tree →
      (B ∈ q.frame.viableHeads ∨ ∃ D ∈ p.frame.tree, ChildBinds B D σ) →
      σ = .full → ReadyPayload B P.holds P.sampled id) : dp ⟨B.root, σ⟩ := by
  obtain ⟨B', hB', hr, hs⟩ := cast_domain_of_restricted hA hQd hNe hd
  have he : B' = B := hΦ.1 (Goldilocks.Frame.viableTree_subset hB').1 hB hr
  subst B'
  rcases hs with he | ⟨-, hcase⟩
  · exact (hn he).elim
  have toVT (X W : Beacon sp.n) (hX : X ∈ q.frame.tree) (hGX : q.frame.Anc G X)
      (hWS : W ∈ castWalkSet A q) (hWv : W ∈ q.frame.viableHeads) (hWs : W.slot ≤ k)
      (hXW : q.frame.Anc X W) : X ∈ p.frame.viableTree p.frame.tree := by
    have hGW := hGX.trans hXW
    have hWp := hRawS W hWS hWs hGW
    obtain ⟨hXp, hXWp⟩ := hShare.reflect X hX W hWp hWs hGX hXW
    exact Goldilocks.Frame.mem_viableTree_iff.mpr
      ⟨hXp, hRooted X hXp, W, hWp, hViable W hWp hWs hGW hWv, hXWp⟩
  have emit (hBp : B ∈ p.frame.viableTree p.frame.tree)
      (hp : B ∈ p.frame.viableHeads ∨ ∃ D ∈ p.frame.viableTree p.frame.tree, ChildBinds B D σ)
      (hq : B ∈ q.frame.viableHeads ∨ ∃ D ∈ p.frame.tree, ChildBinds B D σ) :
      dp ⟨B.root, σ⟩ :=
    dp_of_domain hP hPd
      ⟨B, hBp, rfl, Or.inr ⟨hReady (Goldilocks.Frame.viableTree_subset hBp) hq, hp⟩⟩
  rcases hcase with hHead | ⟨D, hD, hBD⟩
  · have hBs := Nat.lt_succ_iff.mp (hBind.2.1.trans_le (hSlots C hC))
    have hBS := Goldilocks.Frame.viableTree_subset hB'
    exact emit (toVT B B hB hBQ hBS hHead hBs .refl)
      (Or.inl (hViable B (hRawS B hBS hBs hBQ) hBs hBQ hHead)) (Or.inl hHead)
  · obtain ⟨hDS, -, W, hWS, hWv, hDW⟩ := Goldilocks.Frame.mem_viableTree_iff.mp hD
    have hBDa : q.frame.Anc B D := .single ⟨hB, hDS.1, hBD.1⟩
    have hWs := Nat.lt_succ_iff.mp (rival_witness_earlier hΦ hB hC hDS.1 hWS.1
      (fun he => hσ (child_binding_unique (he ▸ hBD) hBind)) hBind.1 hBD.1 hCQ hDW
      hSlots hUnique)
    have hDp := toVT D W hDS.1 (hBQ.trans hBDa) hWS hWv hWs hDW
    exact emit (toVT B W hB hBQ hWS hWv hWs (hBDa.trans hDW)) (Or.inr ⟨D, hDp, hBD⟩)
      (Or.inr ⟨D, Goldilocks.Frame.viableTree_subset hDp, hBD⟩)

/-- The EMPTY and gated FULL split premises above the shared floor. The proposer-side anchor
guard is not needed for EMPTY or a reflected FULL child, but is available to the readiness
supplier for a viable FULL head. -/
theorem deadline_splits_of_subset {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hPd : p.walkDomain = some (ap, dp)) (hQd : q.walkDomain = some (aq, dq))
    {k : Nat} {G Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree) (hQV : Q ∈ q.frame.viableHeads)
    (hTime : sp.slot q.time = Q.slot) (hQs : Q.slot = k + 1)
    (hΦ : Goldilocks.Coherent q.frame.tree) (hQRooted : ∀ X ∈ q.frame.tree, q.frame.Anc q.frame.F X)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hShare : SharedAbove p q k G) (hViable : ViableBack p q k G)
    (hRawS : ∀ X ∈ castWalkSet A q, X.slot ≤ k → q.frame.Anc G X → X ∈ p.frame.tree)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hFresh : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      dq ⟨B.root, .full⟩ → B.slot = k → ReadyPayload B P.holds P.sampled id)
    (hChild : ∀ B D, B ∈ p.frame.tree → D ∈ p.frame.tree → ChildBinds B D .full →
      ReadyPayload B P.holds P.sampled id)
    (hOlderHead : ∀ B C, B ∈ q.frame.viableHeads → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B →
      ReadyPayload B P.holds P.sampled id) :
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty → q.frame.Anc G B →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ →
      (B.slot = k ∧ directMajority B (AC.splitCount sp A q.frame (k + 1) false B) ∨
        B.slot < k ∧ OlderFullWins q.frame q.heads B) → dp ⟨B.root, .full⟩) ∧
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full → q.frame.Anc G B →
      Extends p.frame ap ⟨B.root, .full⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩) := by
  have hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty :=
    ⟨Q, Goldilocks.Frame.mem_viableTree_iff.mpr
      ⟨⟨hQ, Or.inr ⟨Q, hQ, hTime.symm, .refl⟩⟩, hQRooted Q hQ,
        Q, ⟨hQ, Or.inr ⟨Q, hQ, hTime.symm, .refl⟩⟩, hQV, .refl⟩⟩
  have anc C (hC : C ∈ q.frame.tree)
      (hCQ : Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩) : q.frame.Anc C Q := by
    obtain ⟨D, hD, hr, hCD⟩ := anc_of_extends hΦ.1 hC hCQ
    obtain rfl : D = Q := hΦ.1 hD hQ hr
    exact hCD
  constructor
  · intro B C hB hC hBC hGB hAp hCQ hd hGate
    refine split_rival_of_subset hP hA hPd hQd hΦ hRooted hShare hViable hRawS hNe hSlots hUnique
      hB hC hGB hBC (anc C hC hCQ) (by decide) (by decide) hd fun hBp hWitness _ => ?_
    rcases hGate with ⟨hBs, _⟩ | ⟨hBs, hWin⟩
    · exact hFresh B C hB hC hBC hd hBs
    · rcases hWitness with hHead | ⟨D, hDp, hBD⟩
      · exact hOlderHead B C hHead hC hBC hAp hCQ hd hBs hWin
      · exact hChild B D hBp hDp hBD
  · intro B C hB hC hBC hGB _ hCQ hd
    exact split_rival_of_subset hP hA hPd hQd hΦ hRooted hShare hViable hRawS hNe hSlots hUnique
      hB hC hGB hBC (anc C hC hCQ) (by decide) (by decide) hd (fun _ _ h => by cases h)

/-- **A FULL node in the restricted voter domain** is a block of the voter's viable tree over its
walk set that is a viable head or has a FULL child in that viable tree. -/
theorem voter_full_restricted {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {a d} (hd : q.walkDomain = some (a, d))
    (hRoot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    (hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty)
    {C : Beacon sp.n} (hC : C ∈ q.frame.tree) (hDom : d ⟨C.root, .full⟩) :
    C ∈ q.frame.viableTree (castWalkSet A q) ∧ (C ∈ q.frame.viableHeads ∨
      ∃ C' ∈ q.frame.viableTree (castWalkSet A q), ChildBinds C C' .full) := by
  classical
  unfold WalkInput at hA
  have hD := congrArg Tally.walkDomain (List.cons.inj hA).1
  change some _ = q.walkDomain at hD
  rw [hd] at hD
  obtain ⟨_, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  rw [← hdom] at hDom
  have h1 := hDom.1
  split at h1
  · rename_i h
    simp only [Bool.false_eq_true, false_or] at h
    exact (hNe.ne_empty h).elim
  obtain ⟨B, hB, hBr, hst⟩ := h1
  obtain rfl := hRoot (Goldilocks.Frame.viableTree_subset hB).1 hC hBr
  rcases hst with hp | ⟨-, hst⟩
  · cases hp
  exact ⟨hB, hst⟩

/-- **A FULL node of the proposer's domain** from a block of its viable tree, ready at the
proposer, that is a viable head or has a FULL child in the viable tree. -/
theorem proposer_full_domain_of_viableTree {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {P : State sp.n} (hP : WalkInput sp q true P) {a d} (hd : q.walkDomain = some (a, d))
    {C : Beacon sp.n} (hC : C ∈ q.frame.viableTree q.frame.tree)
    (hReady : ReadyPayload C P.holds P.sampled id)
    (hV : C ∈ q.frame.viableHeads ∨ ∃ C' ∈ q.frame.viableTree q.frame.tree, ChildBinds C C' .full) :
    d ⟨C.root, .full⟩ := by
  unfold WalkInput at hP
  have hD := congrArg Tally.walkDomain (List.cons.inj hP).1
  change some _ = q.walkDomain at hD
  rw [hd] at hD
  obtain ⟨_, hdom⟩ := Prod.mk.inj (Option.some.inj hD)
  rw [← hdom]
  simp only [true_or, ite_true, and_true]
  exact ⟨C, hC, rfl, Or.inr ⟨fun _ => hReady, hV⟩⟩

/-- **An earlier line edge of the cast replays the proposer's comparison**, the proposer's old
tree included in the caster's: as `earlier_child_best_of_proposer`, with rivals reflected
through the voter's walk set. -/
theorem earlier_child_best_of_proposer_subset {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hp : p.walkDomain = some (ap, dp)) (hq : q.walkDomain = some (aq, dq))
    {k : Nat} {B C Q : Beacon sp.n} {st : Status} (hΦ : Goldilocks.Coherent q.frame.tree)
    (hΨ : Goldilocks.Coherent p.frame.tree) (hF : p.frame.F ∈ p.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X) {G : Beacon sp.n}
    (hShare : SharedAbove p q k G)
    (hRawS : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc G X →
      X ∈ castWalkSet A q → X ∈ p.frame.tree)
    (hViable : ViableBack p q k G)
    (hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty)
    (hB : B ∈ q.frame.tree) (hC : C ∈ q.frame.tree) (hQ : Q ∈ q.frame.tree)
    (hBp : B ∈ p.frame.tree) (hCp : C ∈ p.frame.tree) (hBfl : q.frame.Anc G B)
    (hBind : ChildBinds B C st) (hCs : C.slot ≤ k)
    (hCQ : Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hTime : sp.slot p.time = k + 1) (hPrefix : Extends p.frame ap ⟨B.root, st⟩)
    (hTip : Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1)
    (hCard : p.heads.participants.card = q.heads.participants.card)
    (hDom : dq ⟨C.root, .pending⟩) :
    let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
    let gate (D : Beacon sp.n) := B ∉ q.frame.viableHeads ∨ D.slot = k + 1 ∨
      q.heads.participants.card < 2 * score D
    (dq ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → dq ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ C.root ≤ D.root) := by
  have hBs := hBind.2.1.le.trans hCs
  obtain ⟨X, hX, hXr, hCX⟩ := anc_of_extends hΦ.1 hC hCQ
  have hCQ' : q.frame.Anc C Q := hΦ.1 hX hQ hXr ▸ hCX
  have hBV := hViable B hBp hBs hBfl
  have hcScore {Y : Beacon sp.n} (hY : Y ∈ p.frame.tree) (hYs : Y.slot ≤ k)
      (hYG : q.frame.Anc G Y) := hShare.score Y hY hYs hYG .pending
  have hCG : q.frame.Anc G C := hBfl.tail ⟨hB, hC, hBind.1⟩
  have hCount := hCard
  obtain ⟨_, ⟨_, hGate⟩, hBest⟩ := proposer_edge_best hP hp hΨ.1 hF hBp hCp hBind hPrefix hTip
  refine ⟨⟨hDom, ?_⟩, ?_⟩
  · rcases hGate with hn | hs | hm
    · exact Or.inl (hn ∘ hBV)
    · exact Or.inr (Or.inl (hs.trans hTime))
    · exact Or.inr (Or.inr (by dsimp only; rw [← hCount, ← hcScore hCp hCs hCG]; exact hm))
  · intro D hD hBD hDdom _
    by_cases hDC : D = C
    · subst D
      exact Or.inr ⟨rfl, le_rfl⟩
    have hDs : D.slot < k + 1 := by
      refine lt_of_le_of_ne (hSlots D hD) fun he => ?_
      obtain rfl := hUnique D hD he
      exact hDC (child_unique hΦ.1 hB hQ hC hBD hBind .refl hCQ)
    obtain ⟨hDp, hDdom'⟩ := proposer_domain_of_voter_rival_restricted hP hA hp hq hΦ hB
      hC hD hDC hBind.1 hBD.1 hCQ' hSlots hUnique hRooted hShare
      (fun X hX hXs hXf hS => hRawS X hX hXs hXf ⟨hX, hS⟩)
      hViable hBfl hNe hDdom
    have hDs' := Nat.lt_succ_iff.mp hDs
    have hDG : q.frame.Anc G D := hBfl.tail ⟨hB, hD, hBD.1⟩
    dsimp only
    rw [← hcScore hDp hDs' hDG, ← hcScore hCp hCs hCG]
    by_cases hGate' : B ∉ p.frame.viableHeads ∨ D.slot = sp.slot p.time ∨
        p.heads.participants.card <
          2 * p.heads.score (Extends p.frame ⟨D.root, .pending⟩) true
    · exact hBest D hDp hBD hDdom' hGate'
    -- a rival that fails the proposer's gate loses to the line child's majority there
    simp only [not_or, not_not, not_lt] at hGate'
    obtain ⟨hBv, -, hDm⟩ := hGate'
    have hCm : p.heads.participants.card <
        2 * p.heads.score (Extends p.frame ⟨C.root, .pending⟩) true := by
      rcases hGate with hn | hs | hm
      · exact (hn hBv).elim
      · exact absurd (hs.trans hTime) (by omega)
      · exact hm
    exact Or.inl (by omega)

/-- **At the final edge, no older voter rival passes the gate**, the proposer's old tree
included in the caster's: as `final_child_best_of_proposer_tip`, with rivals reflected through
the voter's walk set. -/
theorem final_child_best_of_proposer_tip_subset {sp : Goldilocks.AC.ACParams}
    {p q : Tally sp.n} {P A : State sp.n} (hP : WalkInput sp p true P)
    (hA : WalkInput sp q false A) {ap aq dp dq} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {k : Nat} {B Q : Beacon sp.n} {st : Status}
    (hΦ : Goldilocks.Coherent q.frame.tree) (hΨ : Goldilocks.Coherent p.frame.tree)
    (hB : B ∈ q.frame.tree) (hBp : B ∈ p.frame.tree) (hQ : Q ∈ q.frame.tree)
    (hQs : Q.slot = k + 1) (hBQ : ChildBinds B Q st)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hTree : p.frame.tree.Finite) (hF : p.frame.F ∈ p.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X) {G : Beacon sp.n}
    (hShare : SharedAbove p q k G)
    (hRawS : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc G X →
      X ∈ castWalkSet A q → X ∈ p.frame.tree)
    (hViable : ViableBack p q k G) (hBV : B ∈ q.frame.viableHeads)
    (hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty) (hBfl : q.frame.Anc G B)
    (hTip : (AC.walk sp P p.frame p.time true).2.1 = ⟨B.root, st⟩)
    (hCard : p.heads.participants.card = q.heads.participants.card)
    (hDom : dq ⟨Q.root, .pending⟩) :
    let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
    let gate (D : Beacon sp.n) := B ∉ q.frame.viableHeads ∨ D.slot = k + 1 ∨
      q.heads.participants.card < 2 * score D
    (dq ⟨Q.root, .pending⟩ ∧ gate Q) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → dq ⟨D.root, .pending⟩ → gate D →
        score D < score Q ∨ (score D = score Q ∧ Q.root ≤ D.root) := by
  refine proposal_child_best_of_old_ineligible hQs hSlots hUnique hDom ?_
  intro D hD hDs hBD hDdom
  have hDne : D ≠ Q := fun h => hDs.ne (h ▸ hQs)
  obtain ⟨hDp, hDdom'⟩ := proposer_domain_of_voter_rival_restricted hP hA hp hq hΦ hB hQ
    hD hDne hBQ.1 hBD.1 .refl hSlots hUnique hRooted hShare
    (fun X hX hXs hXf hS => hRawS X hX hXs hXf ⟨hX, hS⟩) hViable hBfl hNe hDdom
  have hDs' := Nat.lt_succ_iff.mp hDs
  exact old_child_gate_false_of_proposer_tip hP hTree hΨ.1 hF hp hBp hDp
    (congrArg Node.root hTip) (by rw [hTip]; exact hBD) hDdom' (fun _ => hBV) hDs
    hCard.symm
    (hShare.score D hDp hDs' (hBfl.tail ⟨hB, hD, hBD.1⟩) .pending).symm

/-- A nontrivial path to the proposal's PENDING node ends at its unique binding edge; with
the cast line below the binding parent shared, the path reaches it in the smaller frame. -/
theorem extends_proposer_tip_of_line {n : Nat} {Φ Ψ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Ψ.tree) {B Q : Beacon n} {st : Status}
    (hB : B ∈ Ψ.tree) (hQ : Q ∈ Ψ.tree) (hBind : ChildBinds B Q st)
    {x : Node} (hLineB : ∀ X ∈ Ψ.tree, ∀ i, Extends Ψ x ⟨X.root, i⟩ → Ψ.Anc X B → X ∈ Φ.tree)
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
  exact extends_reflect_of_line hRoot hB hLineB (hz ▸ hxz)

/-- **`split_replay` with a weaker parent condition**: a viable parent at the caster is one at
the proposer, and a viable parent at the proposer alone needs the caster's FULL score to be a
majority or its EMPTY score to be larger, so that it cannot change the older split. -/
theorem split_replay_or {n k : Nat} {Φ Ψ : Frame n} {B : Beacon n}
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
    (hParentQ : B.slot < k → ForkChoice.parentViable Ψ B → ForkChoice.parentViable Φ B)
    (hParentP : B.slot < k → ForkChoice.parentViable Φ B → ForkChoice.parentViable Ψ B ∨
      J.participants.card < 2 * J.score (Extends Ψ ⟨B.root, .full⟩) true ∨
      J.score (Extends Ψ ⟨B.root, .full⟩) true < J.score (Extends Ψ ⟨B.root, .empty⟩) true)
    (hLive : B.slot = k → st = .full → directMajority B p → directMajority B q)
    (hFrozen : B.slot = k → st = .empty → directMajority B q → directMajority B p) :
    chooseStatus Ψ b (k + 1) B J q dq A.holds id = st := by
  classical
  by_cases h : B.slot = k
  · exact split_replay hs hne hChosen hDomain hRivalF hRivalE hQHeld hPHeld hScore hTie hSeats
      (fun hlt => absurd h hlt.ne) hLive hFrozen
  have hlt' := lt_of_le_of_ne hs h
  have hsplit (hiff : ForkChoice.parentViable Φ B ↔ ForkChoice.parentViable Ψ B) :
      chooseStatus Ψ b (k + 1) B J q dq A.holds id = st :=
    split_replay hs hne hChosen hDomain hRivalF hRivalE hQHeld hPHeld hScore hTie hSeats
      (fun _ => hiff) hLive hFrozen
  by_cases hpv : ForkChoice.parentViable Φ B
  swap
  · exact hsplit ⟨fun h => (hpv h).elim, fun h => (hpv (hParentQ hlt' h)).elim⟩
  by_cases hqv : ForkChoice.parentViable Ψ B
  · exact hsplit ⟨fun _ => hqv, fun _ => hpv⟩
  have hlt : ¬ k + 1 ≤ B.slot := by omega
  have heq : k + 1 ≠ B.slot + 1 := by omega
  rcases (hParentP hlt' hpv).resolve_left hqv with hmaj | hfe
  · -- the FULL majority makes the parent lookup irrelevant: replay against the proposer's frame
    -- carrying the caster's viable heads
    let Φ' : Frame n := { Φ with viableHeads := Ψ.viableHeads }
    have hm : H.participants.card < 2 * H.score (Extends Φ ⟨B.root, .full⟩) true := by
      rw [hSeats, hScore]; exact hmaj
    have hm' : H.participants.card < 2 * H.score (Extends Φ' ⟨B.root, .full⟩) true := hm
    have hChosen' : chooseStatus Φ' a (k + 1) B H p dp P.holds id = st := by
      rw [← hChosen]
      simp only [chooseStatus, hlt, heq, ite_false, ForkChoice.olderStatus, hm, hm', or_true]
      rfl
    exact split_replay hs hne hChosen' hDomain hRivalF hRivalE hQHeld hPHeld hScore hTie hSeats
      (fun _ => Iff.rfl) hLive hFrozen
  simp only [chooseStatus, hlt, heq, ite_false, ForkChoice.olderStatus, hScore,
    hSeats, hpv, hqv] at hChosen ⊢
  cases st with
  | pending => exact (hne rfl).elim
  | full => split_ifs at hChosen ⊢ <;> grind
  | empty => split_ifs at hChosen ⊢ <;> grind

/-- **The recorded cast walk reaches the proposal from a checkpoint**, the two frames sharing
their old blocks above `G`: as `walk_eq_pending_of_proposer_comparisons`, with the cast line
below the proposal and the voter's walk set above `G` shared instead of the whole old tree. The
cast walk reaches the checkpoint `c`, which lies after the proposer's anchor and above `G`; each
older split after it needs the parent lookups to agree only when they could decide it. -/
theorem walk_eq_pending_of_proposer_checkpoint {sp : Goldilocks.AC.ACParams}
    {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hp : p.walkDomain = some (ap, dp)) (hq : q.walkDomain = some (aq, dq))
    {k : Nat} {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree) (hQs : Q.slot = k + 1)
    (hTime : sp.slot p.time = k + 1) (hCastTime : sp.slot q.time = k + 1)
    (hΦ : Goldilocks.Coherent q.frame.tree) (hFin : q.frame.tree.Finite)
    (hFq : q.frame.F ∈ q.frame.tree) (hFp : p.frame.F ∈ p.frame.tree)
    (hΨ : Goldilocks.Coherent p.frame.tree) (hPFin : p.frame.tree.Finite)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X) {G : Beacon sp.n}
    (hShare : SharedAbove p q k G)
    (hLine : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc G X → q.frame.Anc X Q →
      X ∈ p.frame.tree)
    (hRawS : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc G X →
      X ∈ castWalkSet A q → X ∈ p.frame.tree)
    (hViable : ViableBack p q k G)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hCard : p.heads.participants.card = q.heads.participants.card)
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
    (hPrefixEnd : ∀ B ∈ q.frame.tree, ap.root = B.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = ap.status)
    {c : Node} (hcQ : Extends q.frame c ⟨Q.root, .pending⟩)
    (hcReach : Extends q.frame c (AC.walk sp A q.frame q.time false).2.1)
    (hcG : ∀ Z ∈ q.frame.tree, ∀ i, Extends q.frame c ⟨Z.root, i⟩ → q.frame.Anc G Z)
    (hcP : Extends p.frame ap c)
    (hParentOK : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame c ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      B.slot < k → (ForkChoice.parentViable q.frame B → ForkChoice.parentViable p.frame B) ∧
        (ForkChoice.parentViable p.frame B → ForkChoice.parentViable q.frame B ∨
          q.heads.participants.card < 2 * q.heads.score (Extends q.frame ⟨B.root, .full⟩) true ∨
          q.heads.score (Extends q.frame ⟨B.root, .full⟩) true <
            q.heads.score (Extends q.frame ⟨B.root, .empty⟩) true))
    {R : Beacon sp.n} {u : Status} (hR : R ∈ q.frame.tree) (hRp : R ∈ p.frame.tree)
    (hRV : R ∈ q.frame.viableHeads) (hBindQ : ChildBinds R Q u)
    (hTip : (AC.walk sp P p.frame p.time true).2.1 = ⟨R.root, u⟩)
    (hSplitF : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot = k →
      directMajority B (AC.splitCount sp A q.frame (k + 1) false B) → dp ⟨B.root, .full⟩)
    (hSplitOlder : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B →
      ReadyPayload B P.holds P.sampled id)
    (hSplitE : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full →
      Extends p.frame ap ⟨B.root, .full⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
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
  -- the proposal's parent is the proposer's walk tip, a block of its frame
  have hRs := Nat.lt_succ_iff.mp (hBindQ.2.1.trans_eq hQs)
  have hRQ : q.frame.Anc R Q := .single ⟨hR, hQ, hBindQ.1⟩
  -- the cast line below the proposal, from the checkpoint, is shared
  have lineIn {Y : Beacon sp.n} (hYQ : q.frame.Anc Y Q) (hYs : Y.slot ≤ k) :
      ∀ X ∈ q.frame.tree, ∀ i, Extends q.frame c ⟨X.root, i⟩ → q.frame.Anc X Y →
        X ∈ p.frame.tree := fun X hX i hx hXY =>
    hLine X hX ((Goldilocks.Anc.slot_le hΦ hXY).1.trans hYs) (hcG X hX i hx)
      (hXY.trans hYQ)
  have hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty := by
    obtain ⟨W, hWv, hW, hQW, hWS⟩ := hFrozenViable
    refine ⟨Q, Goldilocks.Frame.mem_viableTree_iff.mpr ⟨⟨hQ, Or.inr ⟨Q, hQ, ?_, .refl⟩⟩,
      hCastRooted Q hQ, W, ⟨hW, hWS⟩, hWv, hQW⟩⟩
    exact hQs.trans hCastTime.symm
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
  refine walk_eq_pending_of_checkpoint hFin hΦ.1 hFq hQ (hQs.trans hCastTime.symm)
    (by simpa only [hQs] using hSlots) ?_ (fun _ => c)
    (fun _ _ _ => ⟨hcQ, hcReach⟩) ?_
  · intro a d hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hqDom))
    exact hAnchor
  intro a d hd B C st hB hC hBind _ hProposer hCQ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hqDom))
  rw [hViews, hQs]
  have hCd := hDomain C hC hCQ
  have hBs : B.slot < k + 1 := hBind.2.1.trans_le (hSlots C hC)
  have hBs' := Nat.lt_succ_iff.mp hBs
  obtain ⟨X₀, hX₀, hX₀r, hCX₀⟩ := anc_of_extends hΦ.1 hC hCQ
  have hCQa : q.frame.Anc C Q := hΦ.1 hX₀ hQ hX₀r ▸ hCX₀
  have hBQa : q.frame.Anc B Q := (Relation.ReflTransGen.single ⟨hB, hC, hBind.1⟩).trans hCQa
  have hBfl := hcG B hB st hProposer
  have hCfl : q.frame.Anc G C := hBfl.tail ⟨hB, hC, hBind.1⟩
  have hPrefixP : Extends p.frame ap ⟨B.root, st⟩ :=
    hcP.trans (extends_reflect_of_line hΦ.1 hB (lineIn hBQa hBs') hProposer)
  have hBp := hLine B hB hBs' hBfl hBQa
  have fromC : ∀ X ∈ q.frame.tree, ∀ i, Extends q.frame ⟨C.root, .pending⟩ ⟨X.root, i⟩ →
      q.frame.Anc X R → X ∈ p.frame.tree := by
    intro X hX i hCX hXR
    obtain ⟨X', hX', hX'r, hCX'⟩ := anc_of_extends hΦ.1 hC hCX
    obtain rfl := hΦ.1 hX' hX hX'r
    exact hLine X' hX' ((Goldilocks.Anc.slot_le hΦ hXR).1.trans hRs) (hCfl.trans hCX')
      (hXR.trans hRQ)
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
    · have hPrefix := hPrefixP
      have hEarlierTip :
          Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1 := by
        rw [hTip]
        refine extends_proposer_tip_of_line hΦ.1 hR hQ hBindQ fromC (fun he => ?_) hCQ
        exact hCs.ne (hΦ.1 hC hQ (congrArg Node.root he) ▸ hQs)
      rw [← hTime]
      exact (proposer_edge_best hP hp hRoot hFp hBp
        (hLine C hC (Nat.lt_succ_iff.mp hCs) hCfl hCQa)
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
    have hPHeld (hd : dp ⟨B.root, .full⟩) : FullHeld P.holds id B := by
      have hP' : (AC.walk sp P p.frame p.time true).1.tallies =
          {p with emittedHead := none} :: P.tallies := hP
      have hPd : ({p with emittedHead := none} : Tally sp.n).walkDomain = some (ap, dp) := hp
      obtain ⟨D, hD, hDr, hr⟩ := (proposer_tally_domain sp P p.frame p.time hP').2 ap dp hPd _ hd
      obtain rfl := hRoot hD.1 hBp hDr
      have hFull : Status.full ≠ Status.pending := by decide
      obtain ⟨E, hHeld, hBinds, -⟩ := (hr.resolve_left hFull).1 rfl
      exact ⟨E, hHeld, hBinds⟩
    -- an older FULL rival of an EMPTY split is in the proposer's domain, from its readiness
    have olderDp (he : st = .empty) (hdF : d ⟨B.root, .full⟩) (hlt : B.slot < k)
        (hw : OlderFullWins q.frame q.heads B) : dp ⟨B.root, .full⟩ := by
      have hReady := hSplitOlder B C hB hC (he ▸ hBind) (he ▸ hPrefixP) hCQ hdF hlt hw
      obtain ⟨-, hBV⟩ := voter_full_restricted hA hq hΦ.1 hNe hB hdF
      have hpair : B ∈ p.frame.viableTree p.frame.tree ∧ (B ∈ p.frame.viableHeads ∨
          ∃ C' ∈ p.frame.viableTree p.frame.tree, ChildBinds B C' .full) := by
        rcases hBV with hv | ⟨C', hC'T, hBC'⟩
        · have hpv := hViable B hBp hBs' hBfl hv
          exact ⟨Goldilocks.Frame.mem_viableTree_iff.mpr
            ⟨hBp, hRooted B hBp, B, hBp, hpv, .refl⟩, Or.inl hpv⟩
        obtain ⟨⟨hC'q, -⟩, -, W, hWS, hWv, hC'W⟩ := Goldilocks.Frame.mem_viableTree_iff.mp hC'T
        have hBC'a : q.frame.Anc B C' := .single ⟨hB, hC'q, hBC'.1⟩
        have hWs : W.slot ≤ k := by
          rcases (hSlots W hWS.1).lt_or_eq with h | h
          · omega
          exfalso
          obtain rfl := hUnique W hWS.1 h
          have hst : st = .full → False := fun hf => by rw [he] at hf; cases hf
          rcases Goldilocks.Anc.total hΦ hC'W hCQa with h1 | h1
          · rcases h1.cases_tail with heq | ⟨Y, hC'Y, hYC⟩
            · subst heq
              exact hst (child_binding_unique hBind hBC')
            · obtain rfl := hΦ.1 hYC.1 hB (Option.some.inj (hYC.2.2.symm.trans hBind.1))
              have := (Goldilocks.Anc.slot_le hΦ hC'Y).1
              have := hBC'.2.1
              omega
          · rcases h1.cases_tail with heq | ⟨Y, hCY, hYC'⟩
            · subst heq
              exact hst (child_binding_unique hBind hBC')
            · obtain rfl := hΦ.1 hYC'.1 hB (Option.some.inj (hYC'.2.2.symm.trans hBC'.1))
              have := (Goldilocks.Anc.slot_le hΦ hCY).1
              have := hBind.2.1
              omega
        have hGW := (hBfl.trans hBC'a).trans hC'W
        have hWp := hRawS W hWS.1 hWs hGW hWS
        have hWpv := hViable W hWp hWs hGW hWv
        obtain ⟨hC'p, hC'Wp⟩ := hShare.reflect C' hC'q W hWp hWs (hBfl.trans hBC'a) hC'W
        have hBWp : p.frame.Anc B W :=
          (Relation.ReflTransGen.single ⟨hBp, hC'p, hBC'.1⟩).trans hC'Wp
        exact ⟨Goldilocks.Frame.mem_viableTree_iff.mpr ⟨hBp, hRooted B hBp, W, hWp, hWpv, hBWp⟩,
          Or.inr ⟨C', Goldilocks.Frame.mem_viableTree_iff.mpr
            ⟨hC'p, hRooted C' hC'p, W, hWp, hWpv, hC'Wp⟩, hBC'⟩⟩
      exact proposer_full_domain_of_viableTree hP hp hpair.1 hReady hpair.2
    refine split_replay_or hBs' hResolved hChosen (hDomain B hB hPath)
      (fun he hd hcase => hcase.elim
        (fun h => hSplitF B C hB hC (he ▸ hBind) (he ▸ hPrefixP) hCQ hd h.1 h.2)
        (fun h => olderDp he hd h.1 h.2))
      (fun he => hSplitE B C hB hC (he ▸ hBind) (he ▸ hPrefixP) hCQ)
      (fun he => ?_) hPHeld (fun s => hShare.score B hBp hBs' hBfl s)
      ?_ hCard
      (fun hlt => (hParentOK B C st hB hC hBind hProposer hCQ hlt).1)
      (fun hlt => (hParentOK B C st hB hC hBind hProposer hCQ hlt).2) ?_ ?_
    · obtain ⟨E, hHeld, hBinds, -⟩ := hReady B hB (he ▸ hPath)
      exact ⟨E, hHeld, hBinds⟩
    · intro hFresh
      rw [← hShare.score B hBp hBs' hBfl, ← hShare.score B hBp hBs' hBfl]
      classical
      unfold Declaration.score
      congr 1
      ext v
      have hOff {s : Status} (hs : s ≠ .pending) :
          ¬ ∃ a ∈ p.heads.support, a.signer = v ∧ Extends p.frame ⟨B.root, s⟩ a.target :=
        fun ⟨a, ha, _, hpath⟩ => proposer_fresh_support_off_split hP hTime hPFin hRoot
          hBp hFresh hs ha hpath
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
    have hEarlierTip :
        Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1 := by
      rw [hTip]
      refine extends_proposer_tip_of_line hΦ.1 hR hQ hBindQ fromC (fun he => ?_) hCQ
      have he' := hΦ.1 hC hQ (congrArg Node.root he)
      exact hCs.ne (he' ▸ hQs)
    exact earlier_child_best_of_proposer_subset hP hA hp hq hΦ hΨ hFp hRooted hShare hRawS
      hViable hNe hB hC hQ hBp (hLine C hC hCs' hCfl hCQa) hBfl hBind hCs' hCQ hSlots hUnique
      hTime hPrefixP hEarlierTip hCard hCd
  · obtain rfl := hUnique C hC hCs
    obtain rfl := hΦ.1 hB hR (Option.some.inj (hBind.1.symm.trans hBindQ.1))
    have hst' := child_binding_unique hBind hBindQ
    exact final_child_best_of_proposer_tip_subset hP hA hp hq hΦ hΨ hB hRp hQ hQs hBind hSlots
      hUnique hPFin hFp hRooted hShare hRawS hViable hRV hNe hBfl (hst'.symm ▸ hTip) hCard hCd

/-- **The deadline replay result, the split inputs read on the proposer's line**: as
`DeadlineReplayWithRivalGate`, with the FULL and EMPTY rival transports guarded by the
proposer's walk from its anchor (`Extends p.frame ap`) instead of the caster's frame, so that
they also reach splits above a finalized block of the caster newer than the proposer's. -/
abbrev DeadlineReplaySubsetFor {sp : Goldilocks.AC.ACParams} (P A : State sp.n) (k : Nat)
    (p q : Tally sp.n) (Q : Beacon sp.n) (h : HeadVote sp.n) (post : State sp.n) : Prop :=
  ∃ ap aq dp dq, WalkInput sp q false A ∧
    p.walkDomain = some (ap, dp) ∧ q.walkDomain = some (aq, dq) ∧ A.ptc ⊆ post.ptc ∧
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
      Extends p.frame ap ⟨B.root, .empty⟩ →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ → dq ⟨B.root, .full⟩ →
      B.slot = k → directMajority B (AC.splitCount sp A q.frame (k + 1) false B) →
      dp ⟨B.root, .full⟩) →
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ → dq ⟨B.root, .full⟩ →
      B.slot < k → OlderFullWins q.frame q.heads B → ReadyPayload B P.holds P.sampled id) →
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full →
      Extends p.frame ap ⟨B.root, .full⟩ →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩) →
    (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
      t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) →
    (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v) →
    (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ ∧
    h.target = ⟨Q.root, .pending⟩)

/-- The deadline replay result for some cast walk input (`DeadlineReplaySubsetFor`). -/
abbrev DeadlineReplaySubset {sp : Goldilocks.AC.ACParams} (P : State sp.n) (k : Nat)
    (p q : Tally sp.n) (Q : Beacon sp.n) (h : HeadVote sp.n) (post : State sp.n) : Prop :=
  ∃ A, DeadlineReplaySubsetFor P A k p q Q h post

/-- **The deadline replay, the proposer's old tree included in the caster's above both finalized
blocks.** As `deadline_walk_of_proposer_replay_of_ready_with_empty`, with tree equality
replaced by inclusion and the freeze condition on the caster's extra old blocks. When the caster
finalized a block newer than the proposer's (it is in the proposer's tree), inclusion and the
freeze condition are needed only above it, the two frames must agree on roots, and the replay
starts there. Viability is needed only from the caster to the proposer, and for the proposal's
parent at the caster; an older split whose parent is viable at the proposer alone needs the
caster's FULL majority or a larger EMPTY score. -/
theorem deadline_walk_of_proposer_replay_of_subset {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hQs : Q.slot = k + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hMem : Q ∈ q.frame.tree)
    {A : State (Family.params (Reads.atCut r y j)).n}
    (hCast : let sp := Family.params (Reads.atCut r y j)
      WalkInput sp q false A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = Q.slot ∧ AC.uniqueProposal sp A q.frame Q.slot Q ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hFrameP : Goldilocks.FrameOK p.frame) (hFrameQ : Goldilocks.FrameOK q.frame)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    (hExtra : ∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
      (∀ A, WalkInput (Family.params (Reads.atCut r y j)) q false A →
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1))
          ≤ A.targetStamp ⟨X.root, .pending⟩) ∧
      ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C)
    (hRootPQ : q.frame.F ∈ p.frame.tree →
      ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads →
      X ∈ p.frame.viableHeads)
    (hParentV : ∀ R ∈ q.frame.tree, Q.parent = some R.root → R ∈ q.frame.viableHeads)
    (hParV : ∀ X ∈ q.frame.viableHeads, X.slot ≤ k → q.frame.Anc X Q → X ∈ p.frame.tree)
    (hOlder : ∀ B ∈ q.frame.tree, B.slot < k → q.frame.Anc B Q →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F B) →
      ForkChoice.parentViable p.frame B → ForkChoice.parentViable q.frame B ∨
        q.heads.participants.card < 2 * q.heads.score (Extends q.frame ⟨B.root, .full⟩) true ∨
        q.heads.score (Extends q.frame ⟨B.root, .full⟩) true <
          q.heads.score (Extends q.frame ⟨B.root, .empty⟩) true)
    (hCard : p.heads.participants.card = q.heads.participants.card)
    (hScore : ∀ Y ∈ p.frame.tree, Y.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
        p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
          q.heads.score (Extends q.frame ⟨Y.root, s⟩) true)
    {R : Beacon (Fintype.card V)} {u : Status} (hR : R ∈ q.frame.tree) (hBind : ChildBinds R Q u)
    (hResolved : (AC.walk (Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
      (∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
        ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) :
    DeadlineReplaySubsetFor (sp := Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) A k p q Q h (Reads.atCut r y (j + 1)).node.ac := by
  classical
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
  obtain ⟨-, hpFrame, hpTime, hNone, hPar, -⟩ := proposed_read_walk r hQs hQ.1 hp hpk
  have hpSlot : sp.slot p.time = k + 1 := hpTime ▸ slot_at_start r _ (k + 1)
  -- every block of the proposer's read frame is of an old slot
  have hTick : r.2.events[i]? = some (Model.Event.tick (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))) := by simpa only [hQs] using hQ.1.1
  obtain ⟨hSlot, -⟩ := Family.lockSlot_proposalRead r hv rfl hTick
  have hpSlots : ∀ X ∈ p.frame.tree, X.slot ≤ k := by
    intro X hX
    rw [hpFrame] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    exact (AC.lockSlot_iff.mp hSlot).1 Y hY.1
  have hΦ := hFrameQ.coherent
  have hΨ := hFrameP.coherent
  have hLine : ∀ X ∈ q.frame.tree, X.slot ≤ k →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
      q.frame.Anc X Q → X ∈ p.frame.tree := by
    intro X hX hXs hXf hXQ
    by_contra hXp
    exact (hExtra X hX hXs hXp hXf).2 Q hMem hQs hXQ
  have hRs : R.slot ≤ k := Nat.lt_succ_iff.mp (hBind.2.1.trans_eq hQs)
  have hRQ : q.frame.Anc R Q := .single ⟨hR, hMem, hBind.1⟩
  -- the caster finalized a newer block than the proposer, or the proposer's old tree is included
  have hSubFull (hm : ¬ (q.frame.F ∈ p.frame.tree ∧ q.frame.F ≠ p.frame.F)) :
      ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.tree := fun X hX hXs =>
    hSub X hX hXs fun hF => by
      rw [show q.frame.F = p.frame.F from not_not.mp (not_and.mp hm hF)]
      exact hFrameP.rooted.2 X hX
  -- the proposal's parent is the proposer's walk tip, a block of its frame
  have hRp : R ∈ p.frame.tree := by
    by_cases hm : q.frame.F ∈ p.frame.tree ∧ q.frame.F ≠ p.frame.F
    · exact hLine R hR hRs (fun h => (h hm.1).elim) hRQ
    have he : {p with emittedHead := none} = p := by cases p; simp_all
    have hw := hP.trans (congrArg (· :: P.tallies) he)
    have hParent : Q.parent = some (AC.walk sp P p.frame p.time true).2.2.head.root := by
      simpa only [hpTime, hpFrame] using hPar
    obtain ⟨a, d, hd⟩ := recorded_domain_exists hP
    obtain ⟨S, hS, hHead, -, -⟩ := proposer_walk_tip_status sp P p.frame p.time
      hFrameP.coherent.1 hFrameP.rooted.1 hw hd
    rw [hHead] at hParent
    obtain rfl : S = R := hFrameQ.coherent.1 (hSubFull hm S hS (hpSlots S hS)) hR
      (Option.some.inj (hParent.symm.trans hBind.1))
    exact hS
  have hTip : (AC.walk sp P p.frame p.time true).2.1 = ⟨R.root, u⟩ :=
    recorded_proposer_tip_of_binding hQs hQ.1 hp hpk hFrameP hRp hBind
      (hResolved.imp_right fun hEmpty he => hEmpty R hRp (he ▸ hBind))
  obtain ⟨hA, ⟨self, e, he, hem⟩, hTime, hProposal, hPtc, hKeep, hReady⟩ := hCast
  have hRawS : ∀ X ∈ q.frame.tree, X.slot ≤ k →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
      X ∈ castWalkSet A q → X ∈ p.frame.tree := by
    intro X hX hXs hXf hXS
    by_contra hXp
    obtain ⟨hstamp, hdesc⟩ := hExtra X hX hXs hXp hXf
    rcases hXS.2 with hlt | ⟨C, hC, hCs, hXC⟩
    · rw [hTime, hQs] at hlt
      exact (not_lt_of_ge (hstamp A hA hKeep)) hlt
    · exact hdesc C hC (hCs.trans (hTime.trans hQs)) hXC
  obtain ⟨ap, dp, hPd⟩ := recorded_domain_exists hP
  obtain ⟨aq, dq, hQd⟩ := recorded_domain_exists hA
  have hUnique D (hD : D ∈ q.frame.tree) (hDs : D.slot = k + 1) : D = Q := by
    have hEq := slot_succ_tree_unique r hv hQs hQ.1 hq hh (ht.symm ▸ hQ.2) D hD hDs
    have hRoot : (eraseBlock D).root = Q.root := congrArg Goldilocks.Block.root hEq
    exact hFrameQ.coherent.1 hD hMem hRoot
  have hpDom : (AC.walk sp P p.frame p.time true).1.tallies.head?.bind Tally.walkDomain =
      some (ap, dp) := by rw [show _ = _ from hP]; exact hPd
  have hqDom : (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (aq, dq) := by rw [show _ = _ from hA]; exact hQd
  have hAp := recorded_anchor_extends hFrameP.rooted.1 hpDom
  rw [hTip] at hAp
  obtain ⟨A₀, hA₀, hA₀r⟩ : ∃ X ∈ p.frame.tree, X.root = ap.root :=
    root_of_extends_left ⟨R, hRp, rfl⟩ hAp
  have hProposalQ : AC.uniqueProposal sp A q.frame (sp.slot q.time) Q := hTime.symm ▸ hProposal
  have hReadyQ : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id := fun B hB hp => by
    obtain ⟨E, hHeld, hBinds, t, -, hObs⟩ := hReady B hB hp
    exact ⟨E, hHeld, hBinds, t, hObs⟩
  have hSlotsQ : ∀ B ∈ q.frame.tree, B.slot ≤ k + 1 :=
    fun B hB => (cast_frame_slot_le hv hq hh B hB).trans_eq (hs.trans hQs)
  refine ⟨ap, aq, dp, dq, hA, hPd, hQd, hPtc,
    fun hQViable hLocks hPrefixStatus hPrefixChild hPrefixEnd
      hSplitF hSplitOlder hSplitE hFrozenPtc hLivePtc => ?_⟩
  have hFrozenViable : ∃ W ∈ q.frame.viableHeads, W ∈ q.frame.tree ∧ q.frame.Anc Q W ∧
      (A.targetStamp ⟨W.root, .pending⟩ < Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc W C) :=
    ⟨Q, hQViable, hMem, .refl, Or.inr ⟨Q, hMem, hTime.symm, .refl⟩⟩
  have hAnchor : Extends q.frame aq ⟨Q.root, .pending⟩ :=
    walk_anchor_below hA hQd (anchored_of_bound hFrameQ.rooted.2 hCastBound ⟨Q, hMem, rfl⟩)
      hLocks
  -- the cast walk reaches the proposer anchor once it lies on the proposal's line
  have reachAp (hL : Extends q.frame ap ⟨Q.root, .pending⟩) :
      Extends q.frame ap (AC.walk sp A q.frame q.time false).2.1 := by
    rcases extends_total hΦ.1 hL hAnchor with h | h
    · exact h.trans (recorded_anchor_extends hFrameQ.rooted.1 hqDom)
    · obtain ⟨B, hB, hBr⟩ := root_of_extends_left ⟨Q, hMem, rfl⟩ hL
      refine walk_through hA hQd hFrameQ.finite hΦ.1 hB hBr.symm h hPrefixStatus ?_
        (hPrefixEnd B hB hBr.symm)
      intro X C st hX hC hBind hCast hCap
      obtain ⟨hGate, hBest⟩ := hPrefixChild X C st hX hC hBind hCast hCap
      exact ⟨⟨cast_domain_of_proposal_line hA hQd hFrameQ.finite hΦ.1 hFrameQ.rooted.1
        hProposalQ hReadyQ hFrozenViable _
        (anchored_of_bound hFrameQ.rooted.2 hCastBound ⟨C, hC, rfl⟩) (hCap.trans hL),
        hGate⟩, hBest⟩
  -- the replay from a checkpoint above `G`, the frames sharing their old blocks above it
  have finish (G : Beacon (Fintype.card V)) (c : Node) (hShare : SharedAbove p q k G)
      (hguard : ∀ X ∈ q.frame.tree, q.frame.Anc G X →
        q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X)
      (hcQ : Extends q.frame c ⟨Q.root, .pending⟩)
      (hcReach : Extends q.frame c (AC.walk sp A q.frame q.time false).2.1)
      (hcG : ∀ Z ∈ q.frame.tree, ∀ i, Extends q.frame c ⟨Z.root, i⟩ → q.frame.Anc G Z)
      (hcP : Extends p.frame ap c) :
      (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ := by
    refine walk_eq_pending_of_proposer_checkpoint hP hA hPd hQd hMem hQs hpSlot
      (hTime.trans hQs) hΦ hFrameQ.finite hFrameQ.rooted.1 hFrameP.rooted.1 hΨ
      hFrameP.finite hFrameP.rooted.2 hShare
      (fun X hX hXs hXG => hLine X hX hXs (hguard X hX hXG))
      (fun X hX hXs hXG => hRawS X hX hXs (hguard X hX hXG))
      (fun X hX hXs _ hXv => hViable X hX hXs hXv) hSlotsQ hUnique hCard hFrameQ.rooted.2
      hCastBound hLocks hProposalQ hReadyQ hFrozenViable hPrefixEnd hcQ hcReach hcG hcP
      ?_ hR hRp (hParentV R hR hBind.1) hBind hTip hSplitF hSplitOlder hSplitE hFrozenPtc hLivePtc
    intro B C st hB hC hBindBC hcB hCQ hBs
    obtain ⟨X₀, hX₀, hX₀r, hCX₀⟩ := anc_of_extends hΦ.1 hC hCQ
    have hBQ : q.frame.Anc B Q :=
      (Relation.ReflTransGen.single ⟨hB, hC, hBindBC.1⟩).trans (hΦ.1 hX₀ hMem hX₀r ▸ hCX₀)
    refine ⟨fun ⟨X, hXv, hXB⟩ => ?_, hOlder B hB hBs hBQ (hguard B hB (hcG B hB st hcB))⟩
    have hXq := hFrameQ.viableHeads_subset hXv
    have hXs := (hΦ.2 X hXq B hB hXB).le.trans hBs.le
    exact ⟨X, hViable X (hParV X hXv hXs ((Relation.ReflTransGen.single ⟨hXq, hB, hXB⟩).trans
      hBQ)) hXs hXv, hXB⟩
  have hWalk : (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ := by
    by_cases hm : q.frame.F ∈ p.frame.tree ∧ q.frame.F ≠ p.frame.F
    · -- the caster finalized a newer block `T`: share above it, start at or after it
      obtain ⟨hTp, hTne⟩ := hm
      have hFT : p.frame.F.slot < q.frame.F.slot :=
        (Goldilocks.Anc.slot_le hΨ (hFrameP.rooted.2 _ hTp)).2 (Ne.symm hTne)
      have hInj := hRootPQ hTp
      have hRefl {X Y : Beacon (Fintype.card V)} (hXG : q.frame.Anc q.frame.F X)
          (hY : Y ∈ p.frame.tree) (hXY : q.frame.Anc X Y) :=
        reflect_of_root_inj hΦ hFrameP.rooted.2 hInj hFT hXG hY hXY
      have hpT {Y : Beacon (Fintype.card V)} (hY : Y ∈ p.frame.tree) (hYq : Y ∈ q.frame.tree) :
          p.frame.Anc q.frame.F Y := (hRefl .refl hY (hFrameQ.rooted.2 Y hYq)).2
      have hSubT {Z : Beacon (Fintype.card V)} (hZ : Z ∈ p.frame.tree)
          (hTZ : p.frame.Anc q.frame.F Z) : Z ∈ q.frame.tree :=
        hSub Z hZ (hpSlots Z hZ) fun _ => hTZ
      -- a proposer path from a node above `T` stays above `T`, so it is a caster path
      have hUp {Y : Beacon (Fintype.card V)} (hY : Y ∈ p.frame.tree)
          (hTY : p.frame.Anc q.frame.F Y) {i : Status} {z : Node}
          (hz : Extends p.frame ⟨Y.root, i⟩ z) : Extends q.frame ⟨Y.root, i⟩ z := by
        refine extends_transport_between (fun Z hZ j hYZ _ => ?_) hz
        obtain ⟨Z', hZ', hZ'r, hYZ'⟩ := anc_of_extends hΨ.1 hY hYZ
        obtain rfl := hΨ.1 hZ' hZ hZ'r
        exact hSubT hZ' (hTY.trans hYZ')
      have hShare : SharedAbove p q k q.frame.F := by
        simpa only [ite_eq_left hTp] using deadline_shared_above hFrameP hFrameQ hSub hRootPQ hScore
      have hguard : ∀ X ∈ q.frame.tree, q.frame.Anc q.frame.F X →
          q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X := fun _ _ _ h => (h hTp).elim
      have hcG : ∀ c, ∀ Z ∈ q.frame.tree, ∀ i, Extends q.frame c ⟨Z.root, i⟩ →
          q.frame.Anc q.frame.F Z := fun _ Z hZ _ _ => hFrameQ.rooted.2 Z hZ
      have hTR : p.frame.Anc q.frame.F R := (hRefl .refl hRp (hFrameQ.rooted.2 R hR)).2
      have hAp' : Extends p.frame ⟨A₀.root, ap.status⟩ ⟨R.root, u⟩ := by rw [hA₀r]; exact hAp
      obtain ⟨A₁, hA₁, hA₁r, hA₀R⟩ := anc_of_extends hΨ.1 hA₀ hAp'
      have apL (hTA₀ : p.frame.Anc q.frame.F A₀) : Extends q.frame ap ⟨Q.root, .pending⟩ := by
        have h := (hUp hA₀ hTA₀ hAp').tail (show RefinedEdge q.frame ⟨R.root, u⟩
          ⟨Q.root, .pending⟩ from ⟨R, hR, rfl, Or.inr ⟨rfl, Q, hMem, rfl, hBind⟩⟩)
        rw [hA₀r] at h
        exact h
      obtain rfl := hΨ.1 hA₁ hRp hA₁r
      have hBindStep : RefinedEdge q.frame ⟨A₁.root, u⟩ ⟨Q.root, .pending⟩ :=
        ⟨A₁, hR, rfl, Or.inr ⟨rfl, Q, hMem, rfl, hBind⟩⟩
      rcases Goldilocks.Anc.total hΨ hA₀R hTR with hA₀T | hTA₀
      · by_cases hEq : A₀ = q.frame.F
        · subst hEq
          exact finish q.frame.F ap hShare hguard (apL .refl) (reachAp (apL .refl)) (hcG ap) .refl
        -- the proposer anchor is below `T`: start at `T`'s PENDING node
        obtain ⟨hApT, hTR'⟩ := extends_split_at_pending hΨ.1 hΨ hAp hA₀ hA₀r hA₀T hEq hRp rfl hTR
        have hcQ : Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨Q.root, .pending⟩ :=
          (hUp hTp .refl hTR').tail hBindStep
        refine finish q.frame.F ⟨q.frame.F.root, .pending⟩ hShare hguard hcQ ?_ (hcG _) hApT
        rcases extends_total hΦ.1 hcQ hAnchor with h | h
        · exact h.trans (recorded_anchor_extends hFrameQ.rooted.1 hqDom)
        obtain ⟨X, hX, hXr⟩ := root_of_extends_left ⟨Q, hMem, rfl⟩ hAnchor
        have h' : Extends q.frame ⟨X.root, aq.status⟩ ⟨q.frame.F.root, .pending⟩ := by
          rw [hXr]; exact h
        obtain ⟨T', hT', hT'r, hXT'⟩ := anc_of_extends hΦ.1 hX h'
        obtain rfl := hΦ.1 hT' hFrameQ.rooted.1 hT'r
        obtain rfl := Goldilocks.Anc.antisymm hΦ hXT' (hFrameQ.rooted.2 X hX)
        have hs := status_pending_of_extends hΦ.1 hΦ hX h'
        have haq : aq = ⟨q.frame.F.root, .pending⟩ := (Node.mk.injEq ..).mpr ⟨hXr.symm, hs⟩
        rw [← haq]
        exact recorded_anchor_extends hFrameQ.rooted.1 hqDom
      · exact finish q.frame.F ap hShare hguard (apL hTA₀) (reachAp (apL hTA₀)) (hcG ap) .refl
    · -- the proposer's old tree is included: share above its finalized block
      have hSubF := hSubFull hm
      have hA₀q := hSubF A₀ hA₀ (hpSlots A₀ hA₀)
      have hFA₀ : q.frame.Anc p.frame.F A₀ :=
        anc_transport_of_sub hΨ hSubF (hFrameP.rooted.2 A₀ hA₀) (hpSlots A₀ hA₀)
      have floorOf : ∀ Z ∈ q.frame.tree, ∀ i, Extends q.frame ap ⟨Z.root, i⟩ →
          q.frame.Anc p.frame.F Z := by
        intro Z hZ i h
        have h' : Extends q.frame ⟨A₀.root, ap.status⟩ ⟨Z.root, i⟩ := by rw [hA₀r]; exact h
        obtain ⟨Z', hZ', hZ'r, hAZ⟩ := anc_of_extends hΦ.1 hA₀q h'
        obtain rfl := hΦ.1 hZ' hZ hZ'r
        exact hFA₀.trans hAZ
      have hShare : SharedAbove p q k p.frame.F := by
        have hShare := deadline_shared_above hFrameP hFrameQ hSub hRootPQ hScore
        by_cases hF : q.frame.F ∈ p.frame.tree
        · rw [ite_eq_left hF, not_not.mp (not_and.mp hm hF)] at hShare
          exact hShare
        · simpa only [ite_eq_right hF] using hShare
      have hL : Extends q.frame ap ⟨Q.root, .pending⟩ :=
        (extends_transport_of_sub hΨ.1 hSubF hRp rfl hRs hAp).tail
          ⟨R, hR, rfl, Or.inr ⟨rfl, Q, hMem, rfl, hBind⟩⟩
      exact finish p.frame.F ap hShare (fun _ _ hXG _ => hXG) hL (reachAp hL) floorOf .refl
  refine ⟨hWalk, tryHead_target_of_ready_walk hFrameQ.coherent.1 hMem hTime.symm hWalk ?_ he hem⟩
  intro B hB hp
  have hd : q.time = sp.ts (sp.slot q.time) + sp.Δ := by rw [hTime]; exact ht
  exact hd ▸ hReady B hB hp

end Consensus.EpbsGoldilocks

end
