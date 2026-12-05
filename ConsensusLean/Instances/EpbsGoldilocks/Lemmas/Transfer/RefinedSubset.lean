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
it is never eligible. Viable-head agreement is required only on the shared old blocks. -/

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

/-- **Scores of a shared block agree** when the smaller frame's supported targets are shared
blocks and the two declarations agree as score views. -/
theorem score_eq_of_shared_support {n k : Nat} {Φ Ψ : Frame n} (hΦ : Goldilocks.Coherent Φ.tree)
    (hΨ : Goldilocks.Coherent Ψ.tree) (hRooted : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree)
    {d e : Declaration n Node} (hView : ScoreViewAgree d e)
    (hSupport : ∀ v ∈ d.support, ∃ B ∈ Φ.tree, B.root = v.target.root ∧ B.slot ≤ k)
    {A : Beacon n} (hA : A ∈ Φ.tree) (hAs : A.slot ≤ k) (i : Status) :
    d.score (Extends Φ ⟨A.root, i⟩) true = e.score (Extends Ψ ⟨A.root, i⟩) true := by
  classical
  have hGeo (v) (hv : v ∈ d.support) :
      Extends Φ ⟨A.root, i⟩ v.target ↔ Extends Ψ ⟨A.root, i⟩ v.target := by
    obtain ⟨B, hB, hBr, hBs⟩ := hSupport v hv
    exact ⟨extends_transport_of_sub hΦ.1 hSub hB hBr hBs,
      extends_reflect_of_shared hΦ hΨ hRooted hSub hA hAs hB hBs hBr⟩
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
      have h : (∃ v, v ∈ D ∧ Extends Φ ⟨A.root, i⟩ v.target) ↔
          (∃ v, v ∈ E ∧ Extends Ψ ⟨A.root, i⟩ v.target) := by
        rw [← hDE]
        exact exists_congr fun v => and_congr_right (fun hv => hGeo v (Finset.mem_inter.mp hv).2)
      simpa only [D, E, Finset.mem_inter, Finset.mem_filter, and_assoc] using h
  · simp [hk, ← hView.1]

/-- The older FULL/EMPTY split's parent lookup agrees when the larger frame's parent of the
split beacon is shared. -/
theorem parentViable_iff_of_shared_parent {n s : Nat} {Φ Ψ : Frame n} {B : Beacon n}
    (hΦ : Goldilocks.Coherent Φ.tree) (hΨ : Goldilocks.Coherent Ψ.tree)
    (hBΦ : B ∈ Φ.tree) (hBΨ : B ∈ Ψ.tree) (hs : B.slot ≤ s)
    (hPar : ∀ C ∈ Φ.viableHeads, B.parent = some C.root → C ∈ Ψ.tree)
    (hHeads : ∀ C ∈ Ψ.tree, C.slot ≤ s → (C ∈ Φ.viableHeads ↔ C ∈ Ψ.viableHeads))
    (hVΦ : Φ.viableHeads ⊆ Φ.tree) (hVΨ : Ψ.viableHeads ⊆ Ψ.tree) :
    ForkChoice.parentViable Φ B ↔ ForkChoice.parentViable Ψ B := by
  constructor
  · rintro ⟨C, hC, hpar⟩
    have hCΦ := hVΦ hC
    have hCΨ := hPar C hC hpar
    exact ⟨C, (hHeads C hCΨ ((hΦ.2 C hCΦ B hBΦ hpar).le.trans hs)).mp hC, hpar⟩
  · rintro ⟨C, hC, hpar⟩
    have hCΨ := hVΨ hC
    have hCs := (hΨ.2 C hCΨ B hBΨ hpar).le.trans hs
    exact ⟨C, (hHeads C hCΨ hCs).mpr hC, hpar⟩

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

/-- **A rival in the restricted voter domain is in the proposer domain.** Its viable witness is
in the voter's walk set, hence shared; the rival sits between the shared parent and that
witness, hence is shared too, and the witness's viability transfers. -/
theorem proposer_domain_of_voter_rival_restricted {sp : Goldilocks.AC.ACParams}
    {p q : Tally sp.n} {P A : State sp.n} (hP : WalkInput sp p true P)
    (hA : WalkInput sp q false A) {ap aq dp dq} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {k : Nat} {B C D Q : Beacon sp.n}
    (hΦ : Goldilocks.Coherent q.frame.tree) (hΨ : Goldilocks.Coherent p.frame.tree)
    (hB : B ∈ q.frame.tree) (hBp : B ∈ p.frame.tree) (hC : C ∈ q.frame.tree)
    (hD : D ∈ q.frame.tree) (hne : D ≠ C) (hBC : C.parent = some B.root)
    (hBD : D.parent = some B.root) (hCQ : q.frame.Anc C Q)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.tree)
    (hRawS : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc p.frame.F X →
      (A.targetStamp ⟨X.root, .pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc X C) → X ∈ p.frame.tree)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hBfl : q.frame.Anc p.frame.F B)
    (hNe : (q.frame.viableTree {B ∈ q.frame.tree | A.targetStamp ⟨B.root, .pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc B C}).Nonempty)
    (hDom : dq ⟨D.root, .pending⟩) : D ∈ p.frame.tree ∧ dp ⟨D.root, .pending⟩ := by
  obtain ⟨-, -, W, hWS, hWv, hDW⟩ := Goldilocks.Frame.mem_viableTree_iff.mp
    (voter_pending_viableTree_restricted hA hq hΦ.1 hNe hD hDom)
  have hW := hWS.1
  have hWs := Nat.lt_succ_iff.mp
    (rival_witness_earlier hΦ hB hC hD hW hne hBC hBD hCQ hDW hSlots hUnique)
  have hWp := hRawS W hW hWs ((hBfl.tail ⟨hB, hD, hBD⟩).trans hDW) hWS.2
  have hDp := mem_of_between_shared hΨ hΦ hRooted hSub hBp (.single ⟨hB, hD, hBD⟩) hWp hWs hDW
  have hDWp := anc_reflect_of_shared hΨ hΦ hRooted hSub hDp hWp hWs hDW
  exact ⟨hDp, proposer_pending_domain_of_viableTree hP hp (Goldilocks.Frame.mem_viableTree_iff.mpr
    ⟨hDp, hRooted D hDp, W, hWp, (hViable W hWp hWs).mp hWv, hDWp⟩)⟩

/-- The walk set of the voter's restricted walk at the cast. -/
abbrev castWalkSet {sp : Goldilocks.AC.ACParams} (A : State sp.n) (q : Tally sp.n) :
    Set (Beacon sp.n) :=
  {B ∈ q.frame.tree | A.targetStamp ⟨B.root, .pending⟩ <
    Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
    ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc B C}

/-- **An earlier line edge of the cast replays the proposer's comparison**, the proposer's old
tree included in the caster's: as `earlier_child_best_of_proposer`, with rivals reflected
through the voter's walk set. -/
theorem earlier_child_best_of_proposer_subset {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hp : p.walkDomain = some (ap, dp)) (hq : q.walkDomain = some (aq, dq))
    {k : Nat} {B C Q : Beacon sp.n} {st : Status} (hΦ : Goldilocks.Coherent q.frame.tree)
    (hΨ : Goldilocks.Coherent p.frame.tree) (hF : p.frame.F ∈ p.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.tree)
    (hRawS : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc p.frame.F X →
      X ∈ castWalkSet A q → X ∈ p.frame.tree)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty)
    (hB : B ∈ q.frame.tree) (hC : C ∈ q.frame.tree) (hQ : Q ∈ q.frame.tree)
    (hBp : B ∈ p.frame.tree) (hCp : C ∈ p.frame.tree) (hBfl : q.frame.Anc p.frame.F B)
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
  have hBs := hBind.2.1.le.trans hCs
  obtain ⟨X, hX, hXr, hCX⟩ := anc_of_extends hΦ.1 hC hCQ
  have hCQ' : q.frame.Anc C Q := hΦ.1 hX hQ hXr ▸ hCX
  have hBV := hViable B hBp hBs
  have hcScore {Y : Beacon sp.n} (hY : Y ∈ p.frame.tree) (hYs : Y.slot ≤ k) :=
    score_eq_of_shared_support hΨ hΦ hRooted hSub hView hSupport hY hYs .pending
  have hCount := congrArg Finset.card hView.1
  obtain ⟨_, ⟨_, hGate⟩, hBest⟩ := proposer_edge_best hP hp hΨ.1 hF hBp hCp hBind hPrefix hTip
  refine ⟨⟨hDom, ?_⟩, ?_⟩
  · rcases hGate with hn | hs | hm
    · exact Or.inl (hn ∘ hBV.mp)
    · exact Or.inr (Or.inl (hs.trans hTime))
    · exact Or.inr (Or.inr (by dsimp only; rw [← hCount, ← hcScore hCp hCs]; exact hm))
  · intro D hD hBD hDdom hDgate
    by_cases hDC : D = C
    · subst D
      exact Or.inr ⟨rfl, le_rfl⟩
    have hDs : D.slot < k + 1 := by
      refine lt_of_le_of_ne (hSlots D hD) fun he => ?_
      obtain rfl := hUnique D hD he
      exact hDC (child_unique hΦ.1 hB hQ hC hBD hBind .refl hCQ)
    obtain ⟨hDp, hDdom'⟩ := proposer_domain_of_voter_rival_restricted hP hA hp hq hΦ hΨ hB hBp
      hC hD hDC hBind.1 hBD.1 hCQ' hSlots hUnique hRooted hSub
      (fun X hX hXs hXf hS => hRawS X hX hXs hXf ⟨hX, hS⟩)
      hViable hBfl hNe hDdom
    have hDs' := Nat.lt_succ_iff.mp hDs
    have hGate' : B ∉ p.frame.viableHeads ∨ D.slot = sp.slot p.time ∨
        p.heads.participants.card <
          2 * p.heads.score (Extends p.frame ⟨D.root, .pending⟩) true := by
      rcases hDgate with hn | hs | hm
      · exact Or.inl (hn ∘ hBV.mpr)
      · exact Or.inr (Or.inl (hs.trans hTime.symm))
      · exact Or.inr (Or.inr (by rw [hCount, hcScore hDp hDs']; exact hm))
    have h := hBest D hDp hBD hDdom' hGate'
    dsimp only at h ⊢
    rwa [hcScore hDp hDs', hcScore hCp hCs] at h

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
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.tree)
    (hRawS : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc p.frame.F X →
      X ∈ castWalkSet A q → X ∈ p.frame.tree)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty) (hBfl : q.frame.Anc p.frame.F B)
    (hTip : (AC.walk sp P p.frame p.time true).2.1 = ⟨B.root, st⟩)
    (hView : ScoreViewAgree p.heads q.heads)
    (hSupport : ∀ v ∈ p.heads.support, ∃ X ∈ p.frame.tree, X.root = v.target.root ∧ X.slot ≤ k)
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
  obtain ⟨hDp, hDdom'⟩ := proposer_domain_of_voter_rival_restricted hP hA hp hq hΦ hΨ hB hBp hQ
    hD hDne hBQ.1 hBD.1 .refl hSlots hUnique hRooted hSub
    (fun X hX hXs hXf hS => hRawS X hX hXs hXf ⟨hX, hS⟩) hViable hBfl hNe hDdom
  have hBs := Nat.lt_succ_iff.mp (hBQ.2.1.trans_eq hQs)
  have hDs' := Nat.lt_succ_iff.mp hDs
  exact old_child_gate_false_of_proposer_tip hP hTree hΨ.1 hF hp hBp hDp
    (congrArg Node.root hTip) (by rw [hTip]; exact hBD) hDdom' (hViable B hBp hBs).mpr hDs
    (congrArg Finset.card hView.1.symm)
    (score_eq_of_shared_support hΨ hΦ hRooted hSub hView hSupport hDp hDs' .pending).symm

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

/-- **The recorded cast walk reaches the proposal**, the proposer's old tree included in the
caster's: as `walk_eq_pending_of_proposer_comparisons`, with the cast line below the proposal
and the voter's walk set shared instead of the whole old tree. -/
theorem walk_eq_pending_of_proposer_comparisons_subset {sp : Goldilocks.AC.ACParams}
    {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hp : p.walkDomain = some (ap, dp)) (hq : q.walkDomain = some (aq, dq))
    {k : Nat} {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree) (hQs : Q.slot = k + 1)
    (hTime : sp.slot p.time = k + 1) (hCastTime : sp.slot q.time = k + 1)
    (hΦ : Goldilocks.Coherent q.frame.tree) (hFin : q.frame.tree.Finite)
    (hFq : q.frame.F ∈ q.frame.tree) (hFp : p.frame.F ∈ p.frame.tree)
    (hΨ : Goldilocks.Coherent p.frame.tree) (hPFin : p.frame.tree.Finite)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.tree)
    (hLine : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc p.frame.F X → q.frame.Anc X Q →
      X ∈ p.frame.tree)
    (hRawS : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc p.frame.F X →
      X ∈ castWalkSet A q → X ∈ p.frame.tree)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hpSlots : ∀ X ∈ p.frame.tree, X.slot ≤ k)
    (hParV : ∀ X ∈ q.frame.viableHeads, X.slot ≤ k → q.frame.Anc X Q → X ∈ p.frame.tree)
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
  -- the proposal's parent is the proposer's walk tip, a block of its frame
  have hRs := Nat.lt_succ_iff.mp (hBindQ.2.1.trans_eq hQs)
  have hRQ : q.frame.Anc R Q := .single ⟨hR, hQ, hBindQ.1⟩
  have hRp : R ∈ p.frame.tree := by
    obtain ⟨S, hS, _, hSr, -⟩ := proposer_walk_tip_status sp P p.frame p.time hRoot hFp hP hp
    rw [hTip] at hSr
    obtain rfl : S = R := hΦ.1 (hSub S hS (hpSlots S hS)) hR hSr.symm
    exact hS
  -- every node at or after the proposer anchor is above the proposer's floor
  obtain ⟨A₀, hA₀, hA₀r⟩ : ∃ X ∈ p.frame.tree, X.root = ap.root :=
    root_of_extends_left ⟨R, hRp, rfl⟩ (hTip ▸ recorded_anchor_extends hFp hpDom)
  have hA₀q := hSub A₀ hA₀ (hpSlots A₀ hA₀)
  have hFA₀ : q.frame.Anc p.frame.F A₀ :=
    anc_transport_of_sub hΨ hSub (hRooted A₀ hA₀) (hpSlots A₀ hA₀)
  have floorOf : ∀ Z ∈ q.frame.tree, ∀ i, Extends q.frame ap ⟨Z.root, i⟩ →
      q.frame.Anc p.frame.F Z := by
    intro Z hZ i h
    have h' : Extends q.frame ⟨A₀.root, ap.status⟩ ⟨Z.root, i⟩ := by rw [hA₀r]; exact h
    obtain ⟨Z', hZ', hZ'r, hAZ⟩ := anc_of_extends hΦ.1 hA₀q h'
    obtain rfl := hΦ.1 hZ' hZ hZ'r
    exact hFA₀.trans hAZ
  -- the cast line below the proposal, from the proposer anchor, is shared
  have lineIn {Y : Beacon sp.n} (hYQ : q.frame.Anc Y Q) (hYs : Y.slot ≤ k) :
      ∀ X ∈ q.frame.tree, ∀ i, Extends q.frame ap ⟨X.root, i⟩ → q.frame.Anc X Y →
        X ∈ p.frame.tree := fun X hX i hx hXY =>
    hLine X hX ((Goldilocks.Anc.slot_le hΦ hXY).1.trans hYs) (floorOf X hX i hx)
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
  have hAp := recorded_anchor_extends hFp hpDom
  rw [hTip] at hAp
  have hProposerLine : Extends q.frame ap ⟨Q.root, .pending⟩ :=
    (extends_transport_of_sub hΨ.1 hSub hRp rfl hRs hAp).tail
      ⟨R, hR, rfl, Or.inr ⟨rfl, Q, hQ, rfl, hBindQ⟩⟩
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
  obtain ⟨X₀, hX₀, hX₀r, hCX₀⟩ := anc_of_extends hΦ.1 hC hCQ
  have hCQa : q.frame.Anc C Q := hΦ.1 hX₀ hQ hX₀r ▸ hCX₀
  have hBQa : q.frame.Anc B Q := (Relation.ReflTransGen.single ⟨hB, hC, hBind.1⟩).trans hCQa
  have hBfl := floorOf B hB st hProposer
  have hCfl : q.frame.Anc p.frame.F C := hBfl.tail ⟨hB, hC, hBind.1⟩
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
    · have hPrefix := extends_reflect_of_line hΦ.1 hB (lineIn hBQa hBs') hProposer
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
    have hParent := parentViable_iff_of_shared_parent hΦ hΨ hB hBp hBs'
      (fun X hXv hXB => hParV X hXv ((hΦ.2 X (hVq hXv) B hB hXB).le.trans hBs')
        ((Relation.ReflTransGen.single ⟨hVq hXv, hB, hXB⟩).trans hBQa)) hViable hVq hVp
    have hPHeld (hd : dp ⟨B.root, .full⟩) : FullHeld P.holds id B := by
      have hP' : (AC.walk sp P p.frame p.time true).1.tallies =
          {p with emittedHead := none} :: P.tallies := hP
      have hPd : ({p with emittedHead := none} : Tally sp.n).walkDomain = some (ap, dp) := hp
      obtain ⟨D, hD, hDr, hr⟩ := (proposer_tally_domain sp P p.frame p.time hP').2 ap dp hPd _ hd
      obtain rfl := hRoot hD.1 hBp hDr
      have hFull : Status.full ≠ Status.pending := by decide
      obtain ⟨E, hHeld, hBinds, -⟩ := (hr.resolve_left hFull).1 rfl
      exact ⟨E, hHeld, hBinds⟩
    refine split_replay hBs' hResolved hChosen (hDomain B hB hPath)
      (fun he => hSplitF B C hB hC (he ▸ hBind) (he ▸ hProposer) hCQ)
      (fun he => hSplitE B C hB hC (he ▸ hBind) (he ▸ hProposer) hCQ)
      (fun he => ?_) hPHeld
      (fun s => score_eq_of_shared_support hΨ hΦ hRooted hSub hView hSupport hBp hBs' s)
      ?_ (congrArg Finset.card hView.1) (fun _ => hParent.symm) ?_ ?_
    · obtain ⟨E, hHeld, hBinds, -⟩ := hReady B hB (he ▸ hPath)
      exact ⟨E, hHeld, hBinds⟩
    · intro hFresh
      rw [← score_eq_of_shared_support hΨ hΦ hRooted hSub hView hSupport hBp hBs',
        ← score_eq_of_shared_support hΨ hΦ hRooted hSub hView hSupport hBp hBs']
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
    have hPrefix := extends_reflect_of_line hΦ.1 hB (lineIn hBQa hBs') hProposer
    have hEarlierTip :
        Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1 := by
      rw [hTip]
      refine extends_proposer_tip_of_line hΦ.1 hR hQ hBindQ fromC (fun he => ?_) hCQ
      have he' := hΦ.1 hC hQ (congrArg Node.root he)
      exact hCs.ne (he' ▸ hQs)
    exact earlier_child_best_of_proposer_subset hP hA hp hq hΦ hΨ hFp hRooted hSub hRawS
      hViable hNe hB hC hQ hBp (hLine C hC hCs' hCfl hCQa) hBfl hBind hCs' hCQ hSlots hUnique
      hTime hPrefix hEarlierTip hView hSupport
      hCd
  · obtain rfl := hUnique C hC hCs
    obtain rfl := hΦ.1 hB hR (Option.some.inj (hBind.1.symm.trans hBindQ.1))
    have hst' := child_binding_unique hBind hBindQ
    exact final_child_best_of_proposer_tip_subset hP hA hp hq hΦ hΨ hB hRp hQ hQs hBind hSlots
      hUnique hPFin hFp hRooted hSub hRawS hViable hNe hBfl (hst'.symm ▸ hTip) hView hSupport hCd


/-- **The deadline replay, the proposer's old tree included in the caster's**: as
`deadline_walk_of_proposer_replay_of_ready_with_empty` (resolved tip or EMPTY eligibility,
rival-gated FULL transport), with tree equality replaced by inclusion and the
freeze condition on the caster's extra old blocks. -/
theorem deadline_walk_of_proposer_replay_of_subset {V : Type} [Fintype V] [DecidableEq V]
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
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hFrameP : Goldilocks.FrameOK p.frame) (hFrameQ : Goldilocks.FrameOK q.frame)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.tree)
    (hExtra : ∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree → q.frame.Anc p.frame.F X →
      (∀ A, WalkInput (Family.params (Reads.atCut r y j)) q false A →
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1))
          ≤ A.targetStamp ⟨X.root, .pending⟩) ∧
      ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hParV : ∀ X ∈ q.frame.viableHeads, X.slot ≤ k → q.frame.Anc X Q → X ∈ p.frame.tree)
    (hView : ScoreViewAgree p.heads q.heads)
    {R : Beacon (Fintype.card V)} {u : Status} (hR : R ∈ q.frame.tree) (hBind : ChildBinds R Q u)
    (hResolved : (AC.walk (Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
      (∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
        ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) :
    DeadlineReplayWithRivalGate (sp := Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) k p q Q h (Reads.atCut r y (j + 1)).node.ac := by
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
  have hLine : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc p.frame.F X →
      q.frame.Anc X Q → X ∈ p.frame.tree := by
    intro X hX hXs hXf hXQ
    by_contra hXp
    exact (hExtra X hX hXs hXp hXf).2 Q hMem hQs hXQ
  -- the proposal's parent is the proposer's walk tip, a block of its frame
  have hRp : R ∈ p.frame.tree := by
    have he : {p with emittedHead := none} = p := by cases p; simp_all
    have hw := hP.trans (congrArg (· :: P.tallies) he)
    have hParent : Q.parent = some (AC.walk sp P p.frame p.time true).2.2.head.root := by
      simpa only [hpTime, hpFrame] using hPar
    obtain ⟨a, d, hd⟩ := recorded_domain_exists hP
    obtain ⟨S, hS, hHead, -, -⟩ := proposer_walk_tip_status sp P p.frame p.time
      hFrameP.coherent.1 hFrameP.rooted.1 hw hd
    rw [hHead] at hParent
    obtain rfl : S = R := hFrameQ.coherent.1 (hSub S hS (hpSlots S hS)) hR
      (Option.some.inj (hParent.symm.trans hBind.1))
    exact hS
  have hTip : (AC.walk sp P p.frame p.time true).2.1 = ⟨R.root, u⟩ :=
    recorded_proposer_tip_of_binding hQs hQ.1 hp hpk hFrameP hRp hBind
      (hResolved.imp_right fun hEmpty he => hEmpty R hRp (he ▸ hBind))
  obtain ⟨A, hA, ⟨self, e, he, hem⟩, hTime, hProposal, hPtc, hKeep, hReady⟩ := hCast
  have hRawS : ∀ X ∈ q.frame.tree, X.slot ≤ k → q.frame.Anc p.frame.F X →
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
  refine ⟨A, ap, aq, dp, dq, hA, hPd, hQd, hPtc,
    fun hQViable hLocks hPrefixStatus hPrefixChild hPrefixEnd
      hSplitF hSplitE hFrozenPtc hLivePtc => ?_⟩
  have hWalk := walk_eq_pending_of_proposer_comparisons_subset hP hA hPd hQd hMem hQs hpSlot
    (hTime.trans hQs) hFrameQ.coherent hFrameQ.finite hFrameQ.rooted.1 hFrameP.rooted.1
    hFrameP.coherent hFrameP.finite hFrameP.rooted.2 hSub hLine hRawS hViable hpSlots hParV
    hFrameQ.viableHeads_subset hFrameP.viableHeads_subset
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

end Consensus.EpbsGoldilocks

end
