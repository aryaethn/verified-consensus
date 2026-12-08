module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # A previous-slot lock's root is below the next honest proposal

`prevSlotLock_comparable` (`NextSlotDrained`) at the PENDING node of a previous-slot lock's target
root instead of the target itself: the walk-domain premise is asked only on the line below
`⟨root, PENDING⟩`, and the conclusion is that `⟨root, PENDING⟩` is comparable with the proposal.
This is the next-slot case of a lock whose effective target is PENDING (`effTarget`): a presented
`⟨B, EMPTY⟩` target need not be in the proposer's walk domain, while `⟨B, PENDING⟩` is. The
proposer walk's quorum, lock and anchor facts carry over, since `⟨root, PENDING⟩` is below the
target. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **The PENDING node of a previous-slot lock's target root is comparable with the proposal**,
when the target's honest blocks are above the proposer's finalized block or the target refines
`⟨F, PENDING⟩`, and the proposer's walk domain holds on the line below `⟨root, PENDING⟩`
(`prevSlotLock_comparable` at `⟨l.target.root, PENDING⟩`). -/
theorem prevSlotLock_comparable_pending (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    (hCH : C ∈ HonestBlocks r)
    {w : V} {n : Nat} (hn : n ≤ r.2.events.length)
    (hwn : r.2.point.HonestAt w (r.2.cutTime n)) (hnt : r.2.cutTime n < 4 * r.1.ΔAC * C.slot)
    {l : Lock} (hl : l ∈ (Reads.atCut r w n).node.ac.locks) (hlf : l.fast = true)
    {σ : Nat} (hσF : CommitteeHonestHalf r σ) (hσ : σ ≤ s)
    (hls : l.slot = s)
    (hFl : (∀ D ∈ HonestBlocks r, D.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
      RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩)
    (hDom : (∃ R ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, R.root = l.target.root ∧
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R) →
      ∀ x, Extends (eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) x
          ⟨l.target.root, .pending⟩ →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)).tree x) :
    NodesComparable r ⟨C.root, .pending⟩ ⟨l.target.root, .pending⟩ := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set y := r.2.key C.proposer
  set L := proposalRead ep r i y (4 * r.1.ΔAC * C.slot)
  have hil : i < r.2.events.length := hcall.1
  have hpos : 0 < C.slot := by omega
  -- the writing read: optimistic, as it is before `ts(C.slot)`
  obtain ⟨v₁, j₁, q, x', hW, -⟩ := lock_writer_atCut hv hn hwn hl
  obtain ⟨hjn, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩ := writtenBy_iff.mp hW
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hk : q.kind = .optimistic := writtenBy_optimistic_of_early hv hW (by
    have := hmono (j₁ + 1) n (by omega) hn
    change r.2.cutTime (j₁ + 1) ≤ r.2.cutTime n at this
    rw [hls, ← hs]; linarith)
  -- `⟨root, PENDING⟩` is below the target, at the target's honest block
  obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w n)).2.2.1 l hl
  have hXH : X ∈ HonestBlocks r := store_subset_honestBlocks hv hn hwn hX
  have htl : RunExtends r ⟨l.target.root, .pending⟩ l.target := by
    have h := split_extends (Φ := ⟨HonestBlocks r, X, ∅⟩) hXH .pending l.target.status
      (fun h => (h rfl).elim)
    rw [hXr] at h
    exact runExtends_iff.mpr ⟨X, hXH, h⟩
  -- the proposer's frame
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hrL : L.node.fg.Reachable (epbsAC (Family.params (Reads.atCut r y i))).genesisPayload := by
    rw [hfg]; exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hcut : HonestCut r y i := ⟨hil.le, fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)⟩
  have hbound := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).2.1
  rw [← hfg] at hbound
  -- a target at or below the proposer's finalized block: its root's PENDING node is below too
  rcases hFl with hFl | hlo
  swap
  · have hw := AC.erase_anchored (st := L.node.fg) hbound _
      (walk_root_mem (eraseState L.node.ac) _ (4 * r.1.ΔAC * C.slot) (AC.erase_F_mem hrL) true)
    have hFC := proposed_runExtends_of_walk hv hnc hC hpos hCH hcut ⟨_, AC.erase_F_mem hrL, rfl⟩
      hw
    refine nodesComparable_iff.mpr (Or.inr (runExtends_trans (runExtends_trans htl hlo) ?_))
    rw [← hfg]
    exact hFC
  -- the supported targets are above the target's honest block, hence above `F`
  have hFS : ∀ a ∈ optimisticSupporters q x', ∀ D ∈ HonestBlocks r, D.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F D := by
    intro a ha D hD hDr
    obtain ⟨-, hax, -⟩ := mem_optimisticSupporters.mp ha
    have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
      (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
    have hxe : l.target = ⟨X.root, l.target.status⟩ := by rw [hXr]
    obtain ⟨B0, -, hE⟩ := runExtends_iff.mp
      (runExtends_trans hxx' (runExtends_of_tally hv hj₁ hh₁ hq hax))
    rw [hxe] at hE
    obtain ⟨D', hD', hD'r, hXD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hXH hE
    obtain rfl : D' = D := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hD')
      (honestBlocks_subset_held hD) (hD'r.trans hDr.symm)
    exact (hFl X hXH hXr).trans hXD
  -- the target's beacon in the proposer's erased frame
  obtain ⟨b, hlt, hb, hbs, -⟩ := lockTarget_in_proposerFrame hv hnc hnet hC hs hy hcall hz hrs
    hg hHalf hn hwn hnt hl hq hk (hqs.trans hls) hj₁ hh₁ hc hxx' hFS hFl
  have hroot : l.target.root = b.root := congrArg Node.root hlt
  replace hDom := hDom (by
    obtain ⟨R, ⟨hRL, hFRL⟩, hRe⟩ := hb
    rw [hfg] at hRL hFRL
    exact ⟨R, hRL, by rw [hroot, ← hRe]; rfl, hFRL⟩)
  rw [hroot] at hDom ⊢
  have hxΦ : ∃ X ∈ (Goldilocks.Node.frame L.node).tree,
      X.root = (⟨b.root, .pending⟩ : Node).root := by
    obtain ⟨X, hX, rfl⟩ := hb
    exact ⟨X, hX, rfl⟩
  have hbx' : RunExtends r ⟨b.root, .pending⟩ x' := by
    rw [← hroot]; exact runExtends_trans htl hxx'
  obtain ⟨hS, hCount⟩ := proposer_quorum_cover hv hnc hnet hC hs hy hcall hz hrs hg hE hHalf hq hk
    (hqs.trans hls) hj₁ hh₁ hp hc hbx' hxΦ hFS
    (proposalRead_heads_sub_next hv hC.1)
  have hslot : (Family.params L).slot (4 * r.1.ΔAC * C.slot) = C.slot :=
    slot_at_start r L C.slot
  -- the lock comparabilities of the target pass to `⟨b, PENDING⟩` below it
  have hbΦ : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, B.root = l.target.root :=
    ⟨b, hb, hroot.symm⟩
  have hLocks := proposerLocks_comparable_fast hv hnc hσF hC hpos hcut.2
    (honestFastLock_iff.mpr ⟨hn, w, hwn, hl, hlf, hls ▸ hσ⟩) (by omega) hnt hbΦ
  have hpl : Extends (eraseFrame (Goldilocks.Node.frame L.node)) ⟨b.root, .pending⟩ l.target := by
    rw [hlt]
    exact split_extends hb .pending _ (fun h => (h rfl).elim)
  have hFb := AC.erase_anchored (st := L.node.fg) hbound ⟨b.root, .pending⟩ ⟨b, hb, rfl⟩
  obtain ⟨hQq, -⟩ := optimistic_quorum hk hc
  have hH : min (Fintype.card V) ep.headSeats ≤
      2 * ((optimisticSupporters q x').image Ballot.signer).card := by omega
  have hAnchor := AC.unlock_anchor_comparable (A := eraseState L.node.ac)
    (t := 4 * r.1.ΔAC * C.slot) (batch := (Family.params L).slot (4 * r.1.ΔAC * C.slot) - 1)
    (AC.erase_injOn hrL) hFb ((optimisticSupporters q x').image Ballot.signer)
    hH
    (fun k hk' => ⟨(hS k hk').1, (hS k hk').2.imp_right fun ⟨a, _, hka, has, hab⟩ =>
      ⟨a, has, hka, hab⟩⟩)
    (fun l' hl' hb' _ hr' => by
      rcases hLocks l' hl' hb' hr' with h | h
      · exact Or.inl (hpl.trans h)
      · exact (extends_total (AC.erase_injOn hrL) h hpl).symm)
  have hw := AC.walk_proposer_cover (A := eraseState L.node.ac) (t := 4 * r.1.ΔAC * C.slot)
    (AC.erase_finite hrL) (AC.erase_injOn hrL) (AC.erase_F_mem hrL) hb (by rw [hslot]; exact hbs)
    (st := .pending) (fun h => (h rfl).elim) _ hS hCount hAnchor hDom
  exact nodesComparable_iff.mpr (Or.inr (proposed_runExtends_of_walk hv hnc hC hpos hCH hcut
    ⟨b, hb, rfl⟩ hw))

end Consensus.EpbsGoldilocks

end
