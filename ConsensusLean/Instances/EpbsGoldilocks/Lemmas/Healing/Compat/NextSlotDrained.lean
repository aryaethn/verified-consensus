module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Tactic.Linarith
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Prefix
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Lemmas.Model.Laws
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Next-slot fast locks are comparable with an honest proposal, in a drained run

`NextSlotFastCarry` at an honest proposal `C` of slot `s + 1` in an admissible run drained at
`C.slot`. A fast lock of slot `s` held before `ts(C.slot)` either has a high target, and is then
a high joint lock: its target is above the proposer's finalized block `F` or refines
`⟨F, PENDING⟩` (the justification's honest attestation is on the target's status line,
`heldStatusLine_of_highLock`; a low justification puts `F` below every high block), its line is
in the proposer walk's domain (`proposerDomain_of_statusLine`), and the proposer walk covers it
(`prevSlotLock_comparable`, ProposerCover's `proposal_extends_prevSlot_lock` with the supported
targets placed above `F` through the target itself). Or its target is not high, and the reset
seed carries it (`fastLock_comparable_of_seed` with `seedCarry_at_proposal`). Stock Goldilocks
compares the previous slot's fast locks with the proposal through its fork-choice head
(Goldilocks/Lemmas/Growing/Simulation/GoldilocksReadPoint.lean:230-237); ePBS reads the status of
the target's child as well. -/

public section

namespace Consensus.EpbsGoldilocks

open Family
open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem anc_of_runExtends' (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    {x y : Node} (hxr : X.root = x.root) (h : RunExtends r x y) :
    ∃ Y ∈ HonestBlocks r, Y.root = y.root ∧ Goldilocks.Anc (HonestBlocks r) X Y := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hxr.symm
  rw [hxe] at hE
  exact anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **A previous-slot lock is comparable with the proposal, when its target's honest blocks are
above the proposer's finalized block or the target refines `⟨F, PENDING⟩`** (ProposerCover's
`proposal_extends_prevSlot_lock` without its `hF`: the writer's supported targets refine the
lock's target, so their honest blocks are above `F` with it). -/
theorem prevSlotLock_comparable (hv : (epbsSystem ep V).Valid r)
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
        (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) x l.target →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)).tree x) :
    NodesComparable r ⟨C.root, .pending⟩ l.target := by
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
  -- a lock target at or below the proposer's finalized block is below the proposal
  have below : RunExtends r l.target ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ →
      NodesComparable r ⟨C.root, .pending⟩ l.target := fun hlo => by
    have hw := AC.erase_anchored (st := L.node.fg) hbound _
      (walk_root_mem (eraseState L.node.ac) _ (4 * r.1.ΔAC * C.slot) (AC.erase_F_mem hrL) true)
    have hFC := proposed_runExtends_of_walk hv hnc hC hpos hCH hcut ⟨_, AC.erase_F_mem hrL, rfl⟩
      hw
    refine nodesComparable_iff.mpr (Or.inr (runExtends_trans hlo ?_))
    rw [← hfg]
    exact hFC
  rcases hFl with hFl | hlo
  swap
  · exact below hlo
  -- the supported targets are above the target's honest block, hence above `F`
  have hFS : ∀ a ∈ optimisticSupporters q x', ∀ D ∈ HonestBlocks r, D.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F D := by
    intro a ha D hD hDr
    obtain ⟨-, hax, -⟩ := mem_optimisticSupporters.mp ha
    obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w n)).2.2.1 l hl
    have hXH : X ∈ HonestBlocks r := store_subset_honestBlocks hv hn hwn hX
    obtain ⟨D', hD', hD'r, hXD⟩ := anc_of_runExtends' hv hnc hXH hXr
      (runExtends_trans hxx' (runExtends_of_tally hv hj₁ hh₁ hq hax))
    obtain rfl : D' = D := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hD')
      (honestBlocks_subset_held hD) (hD'r.trans hDr.symm)
    exact (hFl X hXH hXr).trans hXD
  -- the target's beacon in the proposer's erased frame
  obtain ⟨b, hlt, hb, hbs, hst⟩ := lockTarget_in_proposerFrame hv hnc hnet hC hs hy hcall hz hrs
    hg hHalf hn hwn hnt hl hq hk (hqs.trans hls) hj₁ hh₁ hc hxx' hFS hFl
  replace hDom := hDom (by
    obtain ⟨R, ⟨hRL, hFRL⟩, hRe⟩ := hb
    rw [hfg] at hRL hFRL
    exact ⟨R, hRL, by rw [hlt, ← hRe]; rfl, hFRL⟩)
  generalize l.target.status = st at hlt hst
  rw [hlt] at hDom
  have hxΦ : ∃ X ∈ (Goldilocks.Node.frame L.node).tree, X.root = l.target.root := by
    obtain ⟨X, hX, rfl⟩ := hb
    exact ⟨X, hX, by rw [hlt]; rfl⟩
  obtain ⟨hS, hCount⟩ := proposer_quorum_cover hv hnc hnet hC hs hy hcall hz hrs hg hE hHalf hq hk
    (hqs.trans hls) hj₁ hh₁ hp hc hxx' hxΦ hFS
    (proposalRead_heads_sub_next hv hC.1)
  have hslot : (Family.params L).slot (4 * r.1.ΔAC * C.slot) = C.slot :=
    slot_at_start r L C.slot
  -- the anchor after the unlock is on the target's line (PSP's proposer locks)
  have hbΦ : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, B.root = l.target.root :=
    ⟨b, hb, by rw [hlt]⟩
  have hLocks := proposerLocks_comparable_fast hv hnc hσF hC hpos hcut.2
    (honestFastLock_iff.mpr ⟨hn, w, hwn, hl, hlf, hls ▸ hσ⟩) (by omega) hnt hbΦ
  have hFb := AC.erase_anchored (st := L.node.fg) hbound l.target hbΦ
  obtain ⟨hQq, -⟩ := optimistic_quorum hk hc
  have hH : min (Fintype.card V) ep.headSeats ≤
      2 * ((optimisticSupporters q x').image Ballot.signer).card := by omega
  have hAnchor := AC.unlock_anchor_comparable (A := eraseState L.node.ac)
    (t := 4 * r.1.ΔAC * C.slot) (batch := (Family.params L).slot (4 * r.1.ΔAC * C.slot) - 1)
    (AC.erase_injOn hrL) hFb ((optimisticSupporters q x').image Ballot.signer)
    hH
    (fun k hk' => ⟨(hS k hk').1, (hS k hk').2.imp_right fun ⟨a, _, hka, has, hab⟩ =>
      ⟨a, has, hka, hab⟩⟩)
    (fun l' hl' hb' _ hr' => hLocks l' hl' hb' hr')
  rw [hlt] at hAnchor
  rw [hlt] at hS ⊢
  have hw := AC.walk_proposer_cover (A := eraseState L.node.ac) (t := 4 * r.1.ΔAC * C.slot)
    (AC.erase_finite hrL) (AC.erase_injOn hrL) (AC.erase_F_mem hrL) hb (by rw [hslot]; exact hbs)
    (fun h => by rw [hslot]; exact hst h) _ hS hCount hAnchor hDom
  exact nodesComparable_iff.mpr (Or.inr (proposed_runExtends_of_walk hv hnc hC hpos hCH hcut
    ⟨b, hb, rfl⟩ hw))


private theorem honest_anc_of_held_anc' (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X B : Beacon (Fintype.card V)}
    (hB : B ∈ HonestBlocks r) (h : Goldilocks.Anc (HeldBlocks r) X B) :
    Goldilocks.Anc (HonestBlocks r) X B := by
  obtain ⟨y, i, t, hi, ht0, hk, hyt, hBy⟩ := hB
  exact Goldilocks.Anc.mono (fun Y hY => ⟨y, i, t, hi, ht0, hk, hyt, hY⟩)
    (store_anc_of_held_anc (heldBlocks_coherent hv hnc) h hBy)

set_option backward.isDefEq.respectTransparency false in
/-- **A high joint lock's target is above the proposer's finalized block `F` or refines
`⟨F, PENDING⟩`** (the `hFl` of `prevSlotLock_comparable`). At the proposal `C` in a run drained at
`C.slot`, split on the proposer store's justified height: above the reset height, its honest
attestation naming the justification `J ⪰ F` is on the target block `P`'s status line
(`heldStatusLine_of_highLock`), so `J` is at or below `P` (then `F ⪯ P`), or at or above `P` with a
PENDING target, or at or above a child of `P` binding the target's status; the last two put
`F ⪯ P` or the target below `⟨F, PENDING⟩`. At most the reset height, `F` is below every high
block (G1.2). -/
theorem highLock_F_split (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hC : Proposed ep r i C)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) (hls : l.slot + 1 ≤ C.slot) :
    (∀ D ∈ HonestBlocks r, D.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
      RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩ := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  set y := r.2.key C.proposer
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hiz : r.2.cutTime i ≤ z := (hmono i (i + 1) (Nat.le_succ i) hil).trans hz
  have hsz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z := by
    have h1 : (4 * r.1.ΔAC * l.slot : Time) + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * C.slot := by
      have : ((l.slot : Int) + 1) ≤ (C.slot : Int) := by exact_mod_cast hls
      nlinarith
    linarith
  set S := (Reads.atCut r y i).node.fg with hS
  have hR : S.Reachable (epbsAC (Family.params (Reads.atCut r y i))).genesisPayload :=
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hheld : ∀ (w : V) (k : Nat), (Reads.atCut r w k).node.fg.tree ⊆ HeldBlocks r :=
    fun w k _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, h⟩
  have hSH := store_subset_honestBlocks hv hil.le hyi
  have hFm : S.F ∈ S.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  have hFH : S.F ∈ HonestBlocks r := hSH hFm
  have hn0 : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  -- the target's high block
  obtain ⟨x, i', hi', hx, X, hX, hXr, hXh⟩ := highAt_iff.mp (highLock_iff.mp hl).2
  have hXH : X ∈ HonestBlocks r := store_subset_honestBlocks hv hi' hx hX
  have hxe : l.target = ⟨X.root, l.target.status⟩ := by
    cases hlt : l.target; rw [hlt] at hXr; simp only [Node.mk.injEq, and_true]; exact hXr.symm
  have left : Goldilocks.Anc (HonestBlocks r) S.F X →
      (∀ D ∈ HonestBlocks r, D.root = l.target.root → Goldilocks.Anc (HonestBlocks r) S.F D) :=
    fun h D hD hDr => by
      obtain rfl : D = X := hcoh.1 (hsubH hD) (hsubH hXH) (hDr.trans hXr.symm)
      exact h
  -- fewer than `2q − n`, so fewer than `q`, validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
      hD.2.2.1.2.1.1
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hf])
  have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [Hs, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hV : Hsᶜ.ncard < 2 * (Family.params (Reads.atCut r y i)).toParams.fg.q -
      (Family.params (Reads.atCut r y i)).toParams.n := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r y i)).toParams.fg.q := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  by_cases hhighJ : resetHeight r g + 1 ≤ S.hj
  · obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hR hq hhighJ
    obtain ⟨j', hj', t, o, hso, ho, hom⟩ := held_att_released hv hn0 hY ha haH
    have hL := heldStatusLine_of_highLock hv hnc hD hAdm hl hn hnz hsz hXH hXr hil.le hiz
    obtain ⟨T, hT, hTr, hcase⟩ := heldStatusLine_iff.mp hL j' hj' _ t o hso ho haH a hom hah
    have hJm : S.J ∈ S.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hR).2.1
    have hJH : S.J ∈ HonestBlocks r := hSH hJm
    have hTJ : T = S.J := hcoh.1 hT (hheld y i hJm) (hTr.trans haT)
    subst hTJ
    have hFJ : Goldilocks.Anc (HeldBlocks r) S.F S.J :=
      Goldilocks.Anc.mono (hheld y i) (Goldilocks.Store.cache_invariants _ _ _ _ hR).2.2.1
    rcases hcase with hTX | ⟨hp, hXT⟩ | ⟨Cc, -, hCB, hCT⟩
    · exact Or.inl (left (honest_anc_of_held_anc' hv hnc hXH (hFJ.trans hTX)))
    · rcases Goldilocks.Anc.total hcoh hFJ hXT with h | h
      · exact Or.inl (left (honest_anc_of_held_anc' hv hnc hXH h))
      · have h' := honest_anc_of_held_anc' hv hnc hFH h
        rw [hxe, hp]
        exact Or.inr (runExtends_pending_of_anc (honestChildBinds hv hnc) hXH h' .pending)
    · have hCTh := honest_anc_of_held_anc' hv hnc hJH hCT
      have hCH : Cc ∈ HonestBlocks r := anc_mem_left hCTh hJH
      have edge : RunExtends r l.target ⟨Cc.root, .pending⟩ := by
        rw [hxe]
        exact ⟨X, hXH, Relation.ReflTransGen.single ⟨X, hXH, rfl, Or.inr ⟨rfl, Cc, hCH, rfl, hCB⟩⟩⟩
      rcases Goldilocks.Anc.total hcoh hCT hFJ with h | h
      · exact Or.inr (runExtends_trans edge (runExtends_pending_of_anc (honestChildBinds hv hnc)
          hCH (honest_anc_of_held_anc' hv hnc hFH h) .pending))
      · rcases h.cases_tail with he | ⟨Z, hFZ, hZC⟩
        · rw [← he]; exact Or.inr edge
        · obtain rfl : Z = X := hcoh.1 hZC.1 (hsubH hXH)
            (Option.some.inj (hZC.2.2.symm.trans hCB.1))
          exact Or.inl (left (honest_anc_of_held_anc' hv hnc hXH hFZ))
  · have hR₂ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i')).1
    exact Or.inl (left (Goldilocks.Anc.mono (store_subset_honestBlocks hv hi' hx)
      (ProtocolBlocks.F_anc_of_hj_lt_of_safe hR hR₂ hcoh (hheld y i) (hheld x i') hV
        (fun a b ha hb hav => FGProjection.RunCuts.held_atts_not_slashable r hv
          (S := HeldBlocks r) (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheld y i hY, h⟩)
          (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld x i' hY, h⟩) hav) hX (by omega))))

set_option backward.isDefEq.respectTransparency false in
/-- **`NextSlotFastCarry` at an honest proposal, in an admissible run drained at its slot.** A
fast lock of slot `C.slot − 1` held at an honest cut before `ts(C.slot)` with a high target is a
high joint lock: `prevSlotLock_comparable` with `highLock_F_split` and the domain from its status
line (`proposerDomain_of_statusLine`, the slot-`s` ballot its counted one). One with a target
that is not high is carried by the reset seed (`fastLock_comparable_of_seed`,
`seedCarry_at_proposal`). -/
theorem nextSlotFastCarry_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z) :
    NextSlotFastCarry r C := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hpos : 0 < C.slot := by omega
  have hcoh := heldBlocks_coherent hv hnc
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hnet := hD.2.2.2.1.1
  have hcall : IsCall r (r.2.key C.proposer) i := Family.tick_isCall hv hC.1
  have hil : i < r.2.events.length := hcall.1
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  have hFk := committeeHonestHalf_of_drained hv hD
  have hgk := gst_le_of_drained hD
  have hk2 := ep.two_le_k
  have hks : C.slot - ep.k ≤ s - 1 := by rw [hs]; omega
  have hg1 : g ≤ 4 * r.1.ΔAC * ((s - 1 : Nat) : Int) := hgk.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hks) (by linarith))
  have hg : g ≤ 4 * r.1.ΔAC * s := hg1.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith))
  have hgw : g ≤ slotStart r (C.slot - 1) := by
    rw [show C.slot - 1 = s by omega]; exact hg
  have hrs := restarts_le_of_healthy hv hD.2.2.1 hg (r.2.key C.proposer) i
  have hgst := gstSlot_add_le_of_drained hD
  rw [toNat_max_ediv g _ (by positivity)] at hgst
  have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    rw [hs]; push_cast; ring
  have hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats := by
    have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
      have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
      change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
      rw [h, min_comm]
    have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
      have h2 : (4 * r.1.ΔAC * C.slot : Time) ≤ r.2.horizon :=
        (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
      linarith
    have hbad := committeeHonestHalf_iff.mp (hFk.mono (by omega) : CommitteeHonestHalf r s) s
      le_rfl hstart
    convert hbad using 3
  set y := r.2.key C.proposer
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hiz : r.2.cutTime i ≤ z := (hmono i (i + 1) (Nat.le_succ i) hil).trans hz
  have hseed := seedCarry_at_proposal hv hnc hD hAdm hC hs hij hCH hcut hy hz
  refine nextSlotFastCarry_iff.mpr fun w n hn hwn hnt l hl hlf hls => ?_
  have hnt' : r.2.cutTime n < 4 * r.1.ΔAC * C.slot := hnt
  have hnz : r.2.cutTime n ≤ z := by linarith
  by_cases hH : HighAt r (resetHeight r g) l.target.root
  swap
  · exact fastLock_comparable_of_seed hv hnc hFk hseed hn hwn hnt hl hlf (by omega) hH
  have hlH : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n :=
    highLock_iff.mpr ⟨jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
      ⟨hn, w, hwn, hl, hlf, by omega⟩)), hH⟩
  have hsz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z := by
    have h1 : (4 * r.1.ΔAC * l.slot : Time) + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * C.slot := by
      have : ((l.slot : Int) + 1) ≤ (C.slot : Int) := by exact_mod_cast hls.le
      nlinarith
    linarith
  have hFl := highLock_F_split hv hnc hD hAdm hC hy hz hlH hn hnz hls.le
  -- the domain at a target block above `F`, from its status line and the counted ballot
  have hDom : (∃ R ∈ (Reads.atCut r y i).node.fg.tree, R.root = l.target.root ∧
      (Reads.atCut r y i).node.fg.Anc (Reads.atCut r y i).node.fg.F R) →
      ∀ x, Extends (eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node)) x l.target →
      AC.domain (Family.params (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node)).tree x := by
    rintro ⟨R, hR, hRr, hFR⟩
    have hRH : R ∈ HonestBlocks r := store_subset_honestBlocks hv hil.le hyi hR
    have hL := heldStatusLine_of_highLock hv hnc hD hAdm hlH hn hnz hsz hRH hRr hil.le hiz
    have hheld (w' : V) (m : Nat) : (Reads.atCut r w' m).node.fg.tree ⊆ HeldBlocks r :=
      fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w', m, h⟩
    have hh : resetHeight r g + 1 ≤ ((Reads.atCut r y i).node.fg.σ R.root).h := by
      obtain ⟨x, i', -, -, X, hX, hXr, hXh⟩ := highAt_iff.mp hH
      obtain rfl : X = R := hcoh.1 (hheld x i' hX) (hheld y i hR) (hXr.trans hRr.symm)
      rw [ProtocolBlocks.σ_eq_of_mem (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i')).1
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1 hcoh.1 (hheld x i') (hheld y i)
        hX hR] at hXh
      omega
    have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
      (g_le_floor g (4 * r.1.ΔAC) (by positivity))
    obtain ⟨-, c, jc, -, hc, hcs, hext, -, -⟩ :=
      refinedCountedBefore_of_run_horizon hv hF3 l n (highLock_iff.mp hlH).1
    exact proposerDomain_of_statusLine hv hnc hAdm.1 hAdm.2 hD hC hpos hy hz hgw hc
      (by omega) hext hRr hL hR hFR hh
  exact prevSlotLock_comparable hv hnc hnet hC hs hy hcall hz hrs hg (honestEmitsOnce_of_run hv)
    hHalf hCH hn hwn hnt' hl hlf (hFk.mono (by omega)) (by omega) (by omega) hFl hDom

/-- **Honest proposals extend the recent fast locks, in an admissible run drained at the
proposal's slot** (`fastLocksComparable_of_drained_seed` with `seedCarry_at_proposal` and
`nextSlotFastCarry_of_drained`): no named input left. -/
theorem fastLocksComparable_of_drained_run (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z) :
    FastLocksComparable r C :=
  fastLocksComparable_of_drained_seed hv hnc hD hAdm hC hs hij hCH hcut hy hz
    (seedCarry_at_proposal hv hnc hD hAdm hC hs hij hCH hcut hy hz)
    (nextSlotFastCarry_of_drained hv hnc hD hAdm hC hs hij hCH hcut hy hz)

end Consensus.EpbsGoldilocks

end
