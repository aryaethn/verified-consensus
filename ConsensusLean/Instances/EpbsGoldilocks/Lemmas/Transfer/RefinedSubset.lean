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
    (hLine : ∀ X ∈ Ψ.tree, Ψ.Anc X B → X ∈ Φ.tree) {x : Node} {st : Status}
    (h : Extends Ψ x ⟨B.root, st⟩) : Extends Φ x ⟨B.root, st⟩ := by
  refine extends_transport_between (fun Z hZ _ _ hZB => ?_) h
  obtain ⟨B', hB', hB'r, hZB'⟩ := anc_of_extends hRoot hZ hZB
  obtain rfl := hRoot hB' hB hB'r
  exact hLine Z hZ hZB'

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
    (hPar : ∀ C ∈ Φ.tree, B.parent = some C.root → C ∈ Ψ.tree)
    (hHeads : ∀ C ∈ Ψ.tree, C.slot ≤ s → (C ∈ Φ.viableHeads ↔ C ∈ Ψ.viableHeads))
    (hVΦ : Φ.viableHeads ⊆ Φ.tree) (hVΨ : Ψ.viableHeads ⊆ Ψ.tree) :
    ForkChoice.parentViable Φ B ↔ ForkChoice.parentViable Ψ B := by
  constructor
  · rintro ⟨C, hC, hpar⟩
    have hCΦ := hVΦ hC
    have hCΨ := hPar C hCΦ hpar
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

/-- **The deadline replay, the proposer's old tree included in the caster's**: as
`deadline_walk_of_proposer_replay_of_ready`, with tree equality replaced by inclusion and the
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
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hFrameP : Goldilocks.FrameOK p.frame) (hFrameQ : Goldilocks.FrameOK q.frame)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.tree)
    (hExtra : ∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
      (∀ A, WalkInput (Family.params (Reads.atCut r y j)) q false A →
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1))
          ≤ A.targetStamp ⟨X.root, .pending⟩) ∧
      ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hView : ScoreViewAgree p.heads q.heads)
    {R : Beacon (Fintype.card V)} {u : Status} (hR : R ∈ q.frame.tree) (hBind : ChildBinds R Q u)
    (hResolved : (AC.walk (Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending) :
    DeadlineReplay (sp := Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) k p q Q h (Reads.atCut r y (j + 1)).node.ac := by
  sorry

end Consensus.EpbsGoldilocks

end
