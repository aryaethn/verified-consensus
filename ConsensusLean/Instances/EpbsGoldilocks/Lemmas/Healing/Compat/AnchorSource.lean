module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HonestCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk

/-! # The source lock of the proposer's anchor

The proposer's starting anchor `ap` (the anchor after unlocking its proposal-read state against
its views) is the finalized root's PENDING node, or lies below the target of a lock the proposer
holds at the cut before its event (`anchor_source`, `proposer_anchor_source`): `unlock` and
`live` only move targets down. That stored lock is a `SourceLock` of its slot (and, when fast, an
`HonestFastLock`), so the lock-family carries apply to it, and every ballot extending its target
extends `ap` (`honestCarry_of_anchor`). -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **The anchor after `unlock` is the root or below a stored lock.** In an anchored frame, the
anchor of `unlock sp A Φ t V batch` is `⟨Φ.F.root, PENDING⟩`, or there is an unexpired stored lock
of `A`, rooted in the frame, whose target is above the anchor. -/
theorem anchor_source (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (V : Declaration sp.n Node) (batch : Nat) :
    anchor sp (unlock sp A Φ t V batch) Φ t = ⟨Φ.F.root, .pending⟩ ∨
      ∃ l₀ ∈ A.locks, sp.slot t ≤ l₀.expiry ∧ (∃ B ∈ Φ.tree, B.root = l₀.target.root) ∧
        Extends Φ (anchor sp (unlock sp A Φ t V batch) Φ t) l₀.target := by
  rcases anchor_cases (sp := sp) (A := unlock sp A Φ t V batch) (Φ := Φ) (t := t) with
    ha | ⟨k, hk, ha⟩
  · exact Or.inl ha
  right
  rw [← ha]
  obtain ⟨k₀, hk₀, -, -, -, -, -, -, hkk₀⟩ := mem_live hk
  obtain ⟨k₁, hk₁, -, -, -, hsame, hmove⟩ := unlock_locks hk₀
  obtain ⟨l, hl, he, hr, -, -, -, -, hk₁l⟩ := mem_live hk₁
  refine ⟨l, hl, he, hr, hkk₀.trans ?_⟩
  by_cases hs : batch ≤ k₁.slot
  · rw [hsame hs]; exact hk₁l
  · rcases hmove (by omega) with h | ⟨x, hx, -, hxk, -⟩
    · rw [h]; exact hAnch _ hr
    · rw [hx]; exact hxk.trans hk₁l

end AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The proposer's anchor is the root or below a lock held at the cut before its event.** For
`C` proposed at event `i` with `0 < C.slot`, its proposer `v` honest at `cutTime i`, and the
proposal read `L` at `t = ts(C.slot)` with `A = eraseState L.node.ac` and erased frame `Φ`: the
anchor after unlocking `A` against `views … true` (batch `slot t - 1`) is `⟨Φ.F.root, PENDING⟩`,
or some unexpired lock `l₀` held by `v` at cut `i`, rooted in `Φ`, has its target above the anchor,
in `Φ` and in the honest tree. -/
theorem proposer_anchor_source (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {C : Beacon (Fintype.card V)}
    (hP : Proposed ep r i C) (hC : 0 < C.slot)
    (hvi : r.2.point.HonestAt (r.2.key C.proposer) (r.2.cutTime i)) :
    let v := r.2.key C.proposer
    let t : Time := 4 * r.1.ΔAC * C.slot
    let L := proposalRead ep r i v t
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let ap := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1)) Φ t
    ap = ⟨Φ.F.root, .pending⟩ ∨
      ∃ l₀ ∈ (Reads.atCut r v i).node.ac.locks, sp.slot t ≤ l₀.expiry ∧
        (∃ B ∈ Φ.tree, B.root = l₀.target.root) ∧ Extends Φ ap l₀.target ∧
        RunExtends r ap l₀.target := by
  intro v t L sp A Φ ap
  obtain ⟨s, hs⟩ : ∃ s, C.slot = s + 1 := ⟨C.slot - 1, by omega⟩
  have ht : t = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) := by
    change 4 * r.1.ΔAC * (C.slot : Int) = _; rw [hs]
  have he : r.2.events[i]? = some (Model.Event.tick v t) := hP.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, hchain⟩ := Family.lockSlot_proposalRead r hv ht he
  obtain ⟨hreach, hb, -, -⟩ := AC.nodeChain_iff.mp hchain
  have hAnch := AC.erase_anchored (st := L.node.fg) hb
  have hlocks : A.locks = (Reads.atCut r v i).node.ac.locks :=
    Family.locks_proposalRead r hv ht he
  rcases AC.anchor_source (A := A) (Φ := Φ) (t := t) hAnch (AC.views sp A Φ t true)
      (sp.slot t - 1) with h | ⟨l₀, hl₀, hexp, hr, hap⟩
  · exact Or.inl h
  right
  refine ⟨l₀, hlocks ▸ hl₀, hexp, hr, hap, ?_⟩
  -- the erased frame's blocks are honest
  have hfg : L.node.fg = (Reads.atCut r v i).node.fg := by
    change (proposalRead ep r i v t).node.fg = _
    rw [ht]; exact proposalRead_fg_eq_atCut r v i s
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := by
    rw [hfg]; exact store_subset_honestBlocks hv hil.le hvi
  have hF : L.node.fg.F ∈ HonestBlocks r :=
    hsub (Goldilocks.Store.cache_invariants _ _ _ _ hreach).1
  refine ⟨L.node.fg.F, hF, Relation.ReflTransGen.mono ?_ _ _ hap⟩
  rintro u w ⟨_, ⟨B, hB, rfl⟩, hBu, hE | ⟨hp, _, ⟨D, hD, rfl⟩, hDw, hbd⟩⟩
  · exact ⟨B, hsub hB.1, hBu, Or.inl hE⟩
  · exact ⟨B, hsub hB.1, hBu, Or.inr ⟨hp, D, hsub hD.1, hDw, hbd.1, hbd.2.1, hbd.2.2⟩⟩

/-- **The proposer's source lock is a `SourceLock`.** A lock held at cut `i` by a node honest there,
of slot at least `σ`, is a source lock at `i`; when fast it is an honest fast lock. -/
theorem sourceLock_of_held {σ : Nat} {v : V} {i : Nat} (hi : i ≤ r.2.events.length)
    (hvi : r.2.point.HonestAt v (r.2.cutTime i)) {l : Lock}
    (hl : l ∈ (Reads.atCut r v i).node.ac.locks) (hσ : σ ≤ l.slot) :
    SourceLock r σ l i ∧ (l.fast = true → HonestFastLock r σ l i) :=
  ⟨sourceLock_iff.mpr (Or.inr ⟨hi, v, hvi, hl, hσ⟩),
    fun hf => honestFastLock_iff.mpr ⟨hi, v, hvi, hl, hf, hσ⟩⟩

/-- **The anchor carry from its source lock's carry.** If `ap` is below `l₀.target` in the honest
tree and every horizon-honest slot-`s` ballot extends `l₀.target`, every such ballot extends
`ap`: the `hCarry` input of `cast_through_of_honest_carry` for `x = ap`. -/
theorem honestCarry_of_anchor {ap : Node} {l₀ : Lock} {s : Nat}
    (hap : RunExtends r ap l₀.target)
    (hcarry : ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r l₀.target c.target) :
    ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r ap c.target :=
  fun c j hc hcs hch => runExtends_trans hap (hcarry c j hc hcs hch)

/-- **Below a refined lock target, the beacon carry suffices.** If `ap` is below `l₀.target` but
not equal to it, `ap` is below `l₀`'s beacon PENDING node: a refined node reaches only itself at
its own root (`split_exclusive`), and a path from another root passes the split
(`extends_pending_of_root`). So every ballot above `l₀`'s root extends `ap`. Only
`ap = l₀.target` with a FULL or EMPTY target needs the status carry. -/
theorem honestCarry_of_anchor_below (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {ap : Node} {l₀ : Lock} {s : Nat}
    (hroot : ∃ R ∈ HonestBlocks r, R.root = l₀.target.root)
    (hap : RunExtends r ap l₀.target) (hne : ap ≠ l₀.target)
    (hBA : ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → BallotAbove r l₀.target.root c) :
    ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r ap c.target := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hpend : RunExtends r ap ⟨l₀.target.root, .pending⟩ := by
    by_cases hts : l₀.target.status = .pending
    · have he : (⟨l₀.target.root, .pending⟩ : Node) = l₀.target := by rw [← hts]
      rw [he]; exact hap
    obtain ⟨F, hF, hE⟩ := hap
    refine ⟨F, hF, ?_⟩
    by_cases hr : ap.root = l₀.target.root
    · by_cases hs : ap.status = .pending
      · have : ap = ⟨l₀.target.root, .pending⟩ := by
          calc ap = ⟨ap.root, ap.status⟩ := rfl
            _ = _ := by rw [hr, hs]
        rw [this]
      · exfalso
        obtain ⟨R, hR, hRr⟩ := hroot
        have hE' : Extends (⟨HonestBlocks r, F, ∅⟩ : Frame _) ⟨R.root, ap.status⟩
            ⟨R.root, l₀.target.status⟩ := by
          have he : (⟨R.root, ap.status⟩ : Node) = ap := by rw [hRr, ← hr]
          have he' : (⟨R.root, l₀.target.status⟩ : Node) = l₀.target := by rw [hRr]
          rw [he, he']; exact hE
        have heq := split_exclusive (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hR hs hE' .refl hts
        apply hne
        calc ap = ⟨ap.root, ap.status⟩ := rfl
          _ = ⟨l₀.target.root, l₀.target.status⟩ := by rw [hr, heq]
    · exact extends_pending_of_root hE hr
  intro c j hc hcs hch
  exact runExtends_trans hpend (runExtends_of_ballotAbove hv hnc (x := ⟨l₀.target.root, .pending⟩)
    (hBA c j hc hcs hch) (fun h => (h rfl).elim))

end Consensus.EpbsGoldilocks

end
