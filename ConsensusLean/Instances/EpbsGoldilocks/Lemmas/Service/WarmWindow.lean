module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WarmStatusStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OlderFastStatusWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlinePrefixWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallFloorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlinePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineSameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocksEff
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlinePrefixWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalFinalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerFloorVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ProposerFinalTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.PreFloorLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Older fast locks and the deadline prefix at a warm proposal, without a seed

`OlderFastStatusCarryEff r Q` (over effective lock targets, `effTarget`) at an honest proposal `Q`
of a frame window with `s₀ + 2k ≤ Q.slot`, as in the seeded `olderFastStatusCarry_of_window`, the
seed's floor `B.slot` replaced by `s₀ + k`: a fast lock live at `Q` has slot at least `Q.slot − k ≥
s₀ + k`. The effective carry of the written locks of that floor is named (`hX1`: later honest
ballots extend each written lock's effective target), as are the proposer-specific facts the seed
gave: its call's finalized block below the previous slot's honest HEAD targets
(`ProposerFloorPrev`), and an older live fast lock's line in the proposer's viable frame
(`OlderWindowLockLine`). The finalized block's comparability with such a lock's target is seedless
(`callFloor_head_comparable_of_window` at the lock's counted ballot). The deadline prefix callbacks
(`deadline_prefix_of_frameWindow_warm`) follow the same pattern: an older stored lock whose
effective target is the raw one is carried by `hX1`, and the cover of the proposer's anchor below
a demoted older lock is a named input (`hDemoted`): the proposal is below the anchor's line by the
proposer's walk, so what remains is the casters' agreement. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: an older live fast lock's line is in the proposer's viable frame** (the
older-slot form of `WindowLockLineEff`). For such a lock, every block `R` of its target's root held
above the proposer's finalized block is in the viable tree of the proposer's read frame, and for a
FULL or EMPTY effective target it is a viable head or has a viable-tree child binding that status
(a presented EMPTY target that no honest exact-target ballot chose is effectively PENDING, so only
the first clause is asked of it). -/
def OlderWindowLockLine (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r Q.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → Q.slot - ep.k ≤ l.slot →
      l.slot + 2 ≤ Q.slot →
      ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
        (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
        let Φ := eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
        eraseBlock R ∈ Φ.viableTree Φ.tree ∧ ((effTarget r l).status ≠ .pending →
          eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
            ChildBinds (eraseBlock R) C (effTarget r l).status)

theorem olderWindowLockLine_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    OlderWindowLockLine r i Q ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → Q.slot - ep.k ≤ l.slot →
        l.slot + 2 ≤ Q.slot →
        ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
          (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
            (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
          let Φ := eraseFrame (Goldilocks.Node.frame
            (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
          eraseBlock R ∈ Φ.viableTree Φ.tree ∧ ((effTarget r l).status ≠ .pending →
            eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
              ChildBinds (eraseBlock R) C (effTarget r l).status) :=
  Iff.rfl

open Goldilocks Classical in
/-- **The status of an older fast lock is carried to a warm honest proposal, without a seed**
(`OlderFastStatusCarryEff r Q`), given the effective carry of the written locks of floor `s₀ + k`
(`hX1`: later honest ballots extend each such lock's effective target; a slow lock is asked
only with held provenance, an honest node holding it at the cut) and the proposer-specific
named inputs, with the proposer floor in node form (`ProposerNodeFloorPrev`: `⟨F, PENDING⟩` is
comparable with each honest previous-slot HEAD target). If `F` is below the lock target's block,
the floor below the slot-`(Q.slot − 1)` targets follows from the carry; otherwise one honest
seat's target is either above `⟨F, PENDING⟩` (the route through `F`) or below it, and then the
lock target is below `⟨F, PENDING⟩` and so below the proposal. -/
theorem olderFastStatusCarryEff_of_window_warm_nodeFloor {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r (effTarget r l) a.target)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQN : Q.slot ≤ N)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hFB : ProposerNodeFloorPrev r i Q)
    (hLine : OlderWindowLockLine r i Q) :
    OlderFastStatusCarryEff r Q := by
  rw [olderFastStatusCarryEff_iff]
  intro v n hn hvn hts l hl hf hk h2 hst
  -- a FULL or EMPTY effective target is the raw target
  have hle := effTarget_eq_of_status_ne_pending hst
  rw [hle] at hst ⊢
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  set z := slotStart r N + 2 * r.1.ΔAC with hzdef
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hsucc (u : Nat) : slotStart r (u + 1) = slotStart r u + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hmono' := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hkp : (Family.params (Reads.atCut r v n)).k = ep.k := rfl
  rw [hkp] at hk
  -- the floor `σ = s₀ + k`
  have hσ1 : 1 ≤ s₀ + ep.k := by omega
  have hgσ : g ≤ 4 * r.1.ΔAC * (s₀ + ep.k - 1 : Nat) := by
    have h1 := hmono (show s₀ ≤ s₀ + ep.k - 1 by omega)
    have := le_max_left g 0
    change g ≤ slotStart r (s₀ + ep.k - 1)
    linarith
  have hgσ' : g ≤ 4 * r.1.ΔAC * (s₀ + ep.k) :=
    hgσ.trans (hmono (show s₀ + ep.k - 1 ≤ s₀ + ep.k by omega))
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgσ'
  have hzH : z ≤ r.2.horizon := hb
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  have hCz : slotStart r Q.slot ≤ z := by
    have := hmono hQN; linarith only [this, hΔ]
  have hσl : s₀ + ep.k ≤ l.slot := by omega
  obtain ⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩ := lock_writer_atCut_fast hv hn hvn hl
  have hlW : WrittenAny r (s₀ + ep.k) z l n :=
    ⟨⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩, hσl, hn, hts.le.trans hCz⟩
  have habove : ∀ a j, EmittedAt r a j → Q.slot - 1 ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * Q.slot → RunExtends r l.target a.target :=
    fun a j ha has hjt =>
      hle ▸ hX1 l n hlW (fun _ => ⟨v, hn, hvn, hl⟩) a j ha (hjt.trans hCz) (by omega)
  obtain ⟨⟨R, hR, hRr⟩, c, ic, -, hc, hcs, hlc, -, hch⟩ :=
    writtenAny_counted hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hlW
  -- the proposer's call and store
  set w := r.2.key Q.proposer with hwdef
  set s := Q.slot - 1 with hsdef
  have hQs : Q.slot = s + 1 := by omega
  have hpos : 0 < Q.slot := by omega
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hQ.1 hpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have h0 : 0 < (eventLog r w i).length := lt_of_le_of_lt (Nat.zero_le _) hpp
  have hcall : IsCall r w i := isCall_of_log_index hpp
  have hil : i < r.2.events.length := hcall.1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hyi : r.2.point.HonestAt w (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hwc : r.2.point.HonestAt w (r.2.cutTime i) := fun hf => hyi (r.2.point.faultyAt_mono
    (hmono' i (i + 1) (Nat.le_succ i) hil) hf)
  have hcut : HonestCut r w i := ⟨hil.le, hwc⟩
  have hilo : slotStart r s₀ ≤ evtTime r i := by rw [hit]; exact hmono (by omega)
  have hihi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by rw [hit]; linarith only [hCz]
  have hQH : Q ∈ HonestBlocks r := honestProposal_mem_honestBlocks hv hnc hQ hpos
  have hgs : g ≤ 4 * r.1.ΔAC * s := hgσ'.trans (hmono (show s₀ + ep.k ≤ s by omega))
  have hrs : ∀ k ≤ i, RestartAt r w k → evtTime r k ≤ 4 * r.1.ΔAC * s := by
    intro k _ hk'
    obtain ⟨t, ht'⟩ := Family.restart_event hv hk'
    rw [Family.evtTime_of ht']
    have h1 := restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? ht')
    have h2 := hmono (show s₀ + ep.k ≤ s by omega)
    have h3 := hmono (show s₀ ≤ s₀ + ep.k by omega)
    change t ≤ slotStart r s
    linarith only [h1, h2, h3, hg, hΔ]
  have hFs : CommitteeHonestHalf r s := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgs
  have hzs : 4 * r.1.ΔAC * (s : Time) + 3 * r.1.ΔAC ≤ z := by
    have := hmono (show s + 1 ≤ N by omega); rw [hsucc] at this
    change 4 * r.1.ΔAC * (s : Time) + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (N : Time) at this
    rw [hzdef]
    change _ ≤ 4 * r.1.ΔAC * (N : Time) + 2 * r.1.ΔAC
    linarith only [this, hΔ]
  have hcast := honest_seat_casts hv hzH hh.2.2.2.1.2 s (by omega)
    (hgσ.trans (hmono (show s₀ + ep.k - 1 ≤ s - 1 by omega))) hzs
  have hFH : (Reads.atCut r w i).node.fg.F ∈ HonestBlocks r := by
    have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1
    exact store_subset_honestBlocks hv hil.le hwc (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  -- `⟨F, PENDING⟩` below a node gives `F` below every honest block of its root
  have hFanc : ∀ {x : Node}, RunExtends r ⟨(Reads.atCut r w i).node.fg.F.root, .pending⟩ x →
      ∀ D ∈ HonestBlocks r, D.root = x.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F D := by
    intro x hx D hD hDr
    obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hx
    obtain ⟨D', hD', hD'r, hFD'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hFH hE
    obtain rfl : D' = D := hinj hD' hD (hD'r.trans hDr.symm)
    exact hFD'
  have hslot : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * Q.slot := by
    intro a j ha has
    have h1 := (emittedAt_time hv ha).2
    rw [has] at h1
    have h2 := hsucc s
    rw [← hQs] at h2
    change 4 * r.1.ΔAC * (Q.slot : Time) = 4 * r.1.ΔAC * (s : Time) + 4 * r.1.ΔAC at h2
    linarith only [h1, h2, hΔ]
  have hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        D.slot ≤ a.slot ∧ (D.slot = a.slot → a.target.status = .pending) :=
    fun a j ha _ _ D hD hDr =>
      honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j ha D hD hDr
  have hzi : evtTime r i ≤ z := hihi
  -- `R` and the proposer's finalized block `F` are below the counted ballot's target block
  have hsplit : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F R ∨
      (Goldilocks.Anc (HonestBlocks r) R (Reads.atCut r w i).node.fg.F ∧
        R ≠ (Reads.atCut r w i).node.fg.F) := by
    -- the counted ballot's target block `T` is above `R` and comparable with `F` (D1's H1)
    obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hlc
    have hxe : l.target = ⟨R.root, l.target.status⟩ := by
      cases hlt : l.target; rw [hlt] at hRr; simp only [Node.mk.injEq, and_true]; exact hRr.symm
    rw [hxe] at hE
    obtain ⟨T, hT, hTr, hRT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hR hE
    have hct := (emittedAt_time hv hc).1
    have hct' := (emittedAt_time hv hc).2
    have hcH : r.2.point.HonestAt (r.2.key c.signer) (evtTime r ic) := fun hf =>
      hch (r.2.point.faultyAt_mono (by
        have := (show r.2.ExecutionValid from hv).in_horizon _
          (List.getElem_mem (emittedAt_lt_length hv hc))
        change r.2.cutTime (ic + 1) ≤ _
        simp only [Model.Run.cutTime, List.getElem?_eq_getElem (emittedAt_lt_length hv hc)]
        exact this.2) hf)
    have hclo : slotStart r s₀ ≤ evtTime r ic := by
      change slotStart r s₀ ≤ r.2.cutTime (ic + 1)
      have := hmono (show s₀ ≤ c.slot by omega)
      exact this.trans hct
    have hchi : evtTime r ic ≤ slotStart r N + 2 * r.1.ΔAC := by
      change r.2.cutTime (ic + 1) ≤ _
      have := hmono (show c.slot ≤ N by omega)
      change 4 * r.1.ΔAC * (c.slot : Time) ≤ 4 * r.1.ΔAC * (N : Time) at this
      change r.2.cutTime (ic + 1) ≤ 4 * r.1.ΔAC * (N : Time) + 2 * r.1.ΔAC
      linarith only [hct', this, hΔ]
    have hFT := callFloor_head_comparable_of_window hW hh.1 hmargin h0 hyi hilo hihi hc hcH hclo
      hchi hT hTr
    have hFT' : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F T ∨
        Goldilocks.Anc (HonestBlocks r) T (Reads.atCut r w i).node.fg.F := hFT
    have hRF0 : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F R ∨
        Goldilocks.Anc (HonestBlocks r) R (Reads.atCut r w i).node.fg.F := by
      rcases hFT' with h | h
      · exact Goldilocks.Anc.total (honestBlocks_coherent hh.1) h hRT
      · exact Or.inr (hRT.trans h)
    rcases hRF0 with h | h
    · exact Or.inl h
    · by_cases hne : R = (Reads.atCut r w i).node.fg.F
      · exact Or.inl (hne ▸ .refl)
      · exact Or.inr ⟨h, hne⟩
  -- an honest seat of slot `s` casts a ballot above the lock target
  obtain ⟨kk, hkk, hkkH⟩ : ∃ kk ∈ r.2.sel (.c1 s),
      r.2.point.HonestAt (r.2.key kk) r.2.horizon := by
    by_contra hall
    push Not at hall
    have hHalf := committeeHonestHalf_iff.mp hFs s le_rfl
      ((show 4 * r.1.ΔAC * (s : Time) ≤ z by linarith only [hzs, hΔ]).trans hzH)
    have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
      have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
      change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
      rw [h, min_comm]
    have hfil : ((r.2.sel (.c1 s)).filter fun k =>
        ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) = r.2.sel (.c1 s) :=
      Finset.filter_true_of_mem fun k hk => hall k hk
    rw [hfil, hcard] at hHalf
    have : 0 < min (Fintype.card V) ep.headSeats :=
      lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos
    omega
  obtain ⟨a₁, j₁, ha₁, ha₁k, ha₁s⟩ := hcast kk hkk hkkH
  have ha₁H : r.2.point.HonestAt (r.2.key a₁.signer) r.2.horizon := ha₁k ▸ hkkH
  have hla₁ := habove a₁ j₁ ha₁ (by omega) (hslot a₁ j₁ ha₁ ha₁s)
  rcases hsplit with hFR | ⟨hRF, hne⟩
  · -- `F` below `R`: the proposer's walk covers the target
    have hlF : ∀ R' ∈ HonestBlocks r, R'.root = l.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F R' := by
      intro R' hR' hR'r
      obtain rfl : R' = R := hinj hR' hR (hR'r.trans hRr.symm)
      exact hFR
    -- `F` is below every horizon-honest slot-`s` HEAD target, through the lock target
    have hFB : ∀ a j, EmittedAt r a j → a.slot = s →
        r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
        ∀ D ∈ HonestBlocks r, D.root = a.target.root →
          Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F D := by
      intro a j ha has _
      have hFl : RunExtends r ⟨(Reads.atCut r w i).node.fg.F.root, .pending⟩ l.target := by
        have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hFH hFR l.target.status
        rwa [hRr] at h
      exact hFanc (runExtends_trans hFl (habove a j ha (by omega) (hslot a j ha has)))
    obtain ⟨avail, hAdm⟩ := hh.2.1
    have hgw : g ≤ slotStart r (Q.slot - 1) := hgs
    have hDomP : ∀ b ∈ (Reads.atCut r w i).node.fg.tree, b.root = l.target.root →
        (Reads.atCut r w i).node.fg.Anc (Reads.atCut r w i).node.fg.F b →
        ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i w
          (4 * r.1.ΔAC * Q.slot)).node)) y l.target →
        AC.domain (Family.params (proposalRead ep r i w (4 * r.1.ΔAC * Q.slot)))
          (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * Q.slot)).node.ac)
          (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i w (4 * r.1.ΔAC * Q.slot)).node))
          (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i w
            (4 * r.1.ΔAC * Q.slot)).node)).tree y := by
      intro b hbS hbr hFb
      obtain ⟨hVT, hTop⟩ := olderWindowLockLine_iff.mp hLine v n hn hvn hts l hl hf hk h2 b hbS
        hbr hFb
      rw [hle] at hTop
      exact proposerDomain_of_viable hv hnc hAdm.2.2.1 hAdm.2.2.2 hnet hh.2.2 hQ.1 hpos hyi hcall
        hzi hgw ha₁ (by omega) hla₁ hVT hbr.symm hTop
    obtain ⟨hx, -, hDomL⟩ := proposerLockInputs_iff.mp
      (proposerLockInputs_of_carry_at hv hnc hnet hQ.1 hQs hyi hcall hzi hrs hgs hFs hcast hFB
        hShape hn hvn hts hl hlF habove hDomP)
    exact runExtends_of_proposerStatusCover hv hnc hQ.1 hpos hQH hcut
      (proposerStatusCover_of_casts hv hnc hnet hQ.1 hQs hyi hcall hzi hrs hgs hFs hcast hFB hShape
        hx (fun a j ha has hjt => habove a j ha (by omega) hjt) hDomL)
  · -- `R` strictly below `F`: through the seat's target, comparable with `⟨F, PENDING⟩`
    rcases proposerNodeFloorPrev_iff.mp hFB a₁ j₁ ha₁ (by omega) ha₁H with hFa | haF
    · -- the seat's target is above `⟨F, PENDING⟩`: it names a store block above `F`
      obtain ⟨-, -, Y, hY, hYr⟩ := proposer_view_supports_honest_cast hv hnc hnet hQ.1 hQs hyi
        hcall hzi hrs hgs ha₁ ha₁H ha₁s (hFanc hFa) (hShape a₁ j₁ ha₁ ha₁s ha₁H)
      have hfg : (proposalRead ep r i w (4 * r.1.ΔAC * Q.slot)).node.fg =
          (Reads.atCut r w i).node.fg := by
        have h := proposalRead_fg_eq_atCut r w i s
        rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * Q.slot by rw [hQs]; rfl] at h
        exact h
      have hΦ : eraseFrame (Goldilocks.Node.frame (proposalRead ep r i w
          (4 * r.1.ΔAC * Q.slot)).node) = eraseFrame (Reads.atCut r w i).node.fg.toFrame := by
        change eraseFrame (proposalRead ep r i w (4 * r.1.ΔAC * Q.slot)).node.fg.toFrame = _
        rw [hfg]
      rw [hΦ] at hY
      obtain ⟨Y₀, ⟨-, hFY₀⟩, rfl⟩ := hY
      exact runExtends_proposal_of_below_finalized hv hnc hQ.1 hpos hQH hcut hR hRr hRF hne hla₁
        hFY₀ hYr
    · -- the seat's target is below `⟨F, PENDING⟩`, which is below the proposal
      exact runExtends_trans (runExtends_trans hla₁ haF)
        (finalized_runExtends_proposal hv hnc hQ.1 hpos hQH hcut)

open Goldilocks Classical in
/-- **The status of an older fast lock is carried to a warm honest proposal, without a seed**
(`OlderFastStatusCarryEff r Q`), given the effective carry of the written locks of floor `s₀ + k`
(`hX1`: later honest ballots extend each such lock's effective target; a slow lock is asked
only with held provenance, an honest node holding it at the cut) and the proposer-specific
named inputs. -/
theorem olderFastStatusCarryEff_of_window_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r (effTarget r l) a.target)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQN : Q.slot ≤ N)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hFB : ProposerFloorPrev r i Q)
    (hLine : OlderWindowLockLine r i Q) :
    OlderFastStatusCarryEff r Q :=
  olderFastStatusCarryEff_of_window_warm_nodeFloor hh hnet hb hW hg hX1 hQ hQN hwarm
    (proposerNodeFloorPrev_of_floor hh.1.1 hh.1.2 hQ (by have := ep.two_le_k; omega) hFB) hLine

/-- The far end of a frame path from a node rooted in the frame is rooted in the frame. -/
private theorem root_of_extends_right_warm {n : Nat} {Φ : Frame n} {a b : Node}
    (ha : ∃ A ∈ Φ.tree, A.root = a.root) (h : Extends Φ a b) :
    ∃ B ∈ Φ.tree, B.root = b.root := by
  induction h with
  | refl => exact ha
  | tail _ he _ =>
    obtain ⟨D, hD, -, ⟨-, hbr, -⟩ | ⟨-, C, hC, hCr, -⟩⟩ := he
    · exact ⟨D, hD, hbr.symm⟩
    · exact ⟨C, hC, hCr⟩

/-- No child edge of a frame lies below the frame's finalized root: every tree block is above
`Φ.F` (`Rooted`), and slots increase along child edges. -/
private theorem not_child_below_frameF {n : Nat} {Φ : Frame n} (hΦ : Goldilocks.FrameOK Φ)
    {C D : Beacon n} {st : Status} (hC : C ∈ Φ.tree) (hD : D ∈ Φ.tree) (hCD : ChildBinds C D st)
    (h : Extends Φ ⟨D.root, .pending⟩ ⟨Φ.F.root, .pending⟩) : False := by
  obtain ⟨B, hB, hBr, hle⟩ := slot_le_of_extends hΦ.coherent.1 h hD rfl
  obtain rfl : B = Φ.F := hΦ.coherent.1 hB hΦ.rooted.1 hBr
  have hFC := (Goldilocks.Anc.slot_le hΦ.coherent (hΦ.rooted.2 C hC)).1
  have := hCD.2.1
  omega

/-- **The old floor gives the finalized-root arm**: below every horizon-honest HEAD target of the
previous slot (`ProposerFloorPrev`, through `emitted_target_held`). -/
private theorem farm_of_floor {g : Time} (hh : HealthyRun r g) {i k : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hFB : ProposerFloorPrev r i Q) {q : Tally (Fintype.card V)} {ap : Node} :
    (∃ X ∈ q.frame.tree, X.root = ap.root) → RunExtends r ap
          ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ →
        (∀ a e, EmittedAt r a e → a.slot = k →
          r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r ap a.target) ∨
        ap = ⟨q.frame.F.root, .pending⟩ := by
  intro _ hapF
  left
  intro a e ha has hah
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  obtain ⟨qa, hqa, hqae, hqah⟩ := emittedAt_iff.mp ha
  have hxa : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (e + 1)) := by
    change r.2.point.HonestAt _ (evtTime r e)
    rw [(head_cast_sends hv hqa hqae).2.1]; exact hqah
  have hsuba := store_subset_honestBlocks hv
    (show e + 1 ≤ r.2.events.length by have := emittedAt_lt_length hv ha; omega) hxa
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hqa hqae
  have hFT := proposerFloorPrev_iff.mp hFB a e ha (by omega) hah T (hsuba hT) hTr
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hwc : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono ((((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
      hv).cutTime_mono i (i + 1) (Nat.le_succ i) hil).trans (by
        change evtTime r i ≤ _; rw [hit]; linarith only [hΔ])) hf)
  have hFH : (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hil.le hwc (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key Q.proposer) i)).1).1
  have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hFH hFT a.target.status
  rw [hTr] at h
  exact runExtends_trans hapF h

/-- A refined path from a FULL or EMPTY node never returns to the PENDING node of its own root:
its first edge goes to a child, of a larger slot. -/
private theorem status_pending_of_extends_self {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {R : Nat} {s : Status}
    (h : Extends Φ ⟨R, s⟩ ⟨R, .pending⟩) : s = .pending := by
  rcases Relation.ReflTransGen.cases_head h with he | ⟨c, hc, hrest⟩
  · exact (Node.mk.inj he).2
  obtain ⟨B, hB, hBr, ⟨hs, -⟩ | ⟨hcs, C, hC, hCr, hBC⟩⟩ := hc
  · exact hs
  have hcC : c = ⟨C.root, .pending⟩ := by
    cases c; simp only [Node.mk.injEq] at hcs hCr ⊢; exact ⟨hCr.symm, hcs⟩
  rw [hcC] at hrest
  obtain ⟨B', hB', hB'r, hle⟩ := slot_le_of_extends hRoot hrest hC rfl
  obtain rfl : B' = B := hRoot hB' hB (hB'r.trans hBr.symm)
  have := hBC.2.1
  omega

/-- **At a deadline cast, an anchor below the proposer's finalized root and rooted in the cast frame
is the cast frame's finalized root, PENDING**: the cast store's finalized block is above the
proposer's (`proposer_finalized_below_call`), every cast-frame block is above the cast store's
finalized block, and slots pin the three blocks together. -/
private theorem farm_of_transfer {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hn : 0 < (Model.pubOf r.1).n)
    (run : Goldilocks.Growing.FGLocalRun
      (epbsAC (FGProjection.RunCuts.sp ep r.1 hn)).genesisPayload
      (FGProjection.RunCuts.honestAt r.2)
      ((FGProjection.RunCuts.runTrace r.2 hn).HonestBlocksAt (FGProjection.RunCuts.honestAt r.2))
      (FGProjection.RunCuts.runTrace r.2 hn).projFG)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot ≤ N)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time) (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    {ap : Node} : (∃ X ∈ q.frame.tree, X.root = ap.root) → RunExtends r ap
          ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ →
        (∀ a e, EmittedAt r a e → a.slot = k →
          r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r ap a.target) ∨
        ap = ⟨q.frame.F.root, .pending⟩ := by
  intro hapq hapF
  right
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hgQ : max g 0 ≤ slotStart r Q.slot := by
    have := hmono (show s₀ ≤ Q.slot by omega); linarith only [this, hg, hΔ]
  obtain ⟨pc, e, ℓ, hpe, -, -, hfr⟩ := cast_call_store hv hq hqh
  have hpc : pc < (eventLog r y j).length := (List.getElem?_eq_some_iff.mp hpe).1
  have hjl := (isCall_of_log_index hpc).1
  have hev : evtTime r j = q.time := (head_cast_sends hv hq hqh).2.1
  have hyj : r.2.point.HonestAt y (evtTime r j) := hev ▸ hy
  have hFF := proposer_finalized_below_call hh hn run hnet hQ hgQ hpc hyj (by rw [hev, ht])
    (by rw [hev, ht]; have := hmono hQN; linarith only [this, hΔ])
  set st := fgBeforeCall r y j pc with hst
  have hsub := fgBeforeCall_honestBlocks hv (p := pc) hjl hyj
  have hcoh := honestBlocks_coherent hh.1
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨X, hX, hXr⟩ := hapq
  rw [hfr] at hX
  obtain ⟨X', ⟨hX't, hFX'⟩, rfl⟩ := hX
  have hX'r : X'.root = ap.root := hXr
  -- the anchor's block is below the proposer's finalized block
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hapF
  have hap : ap = ⟨X'.root, ap.status⟩ := by rw [hX'r]
  rw [hap] at hE
  obtain ⟨T, hT, hTr, hXT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj (hsub hX't) hE
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hwc : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono ((((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
      hv).cutTime_mono i (i + 1) (Nat.le_succ i) hil).trans (by
        change evtTime r i ≤ _; rw [hit]; linarith only [hΔ])) hf)
  set FQ := (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F with hFQ
  have hFQH : FQ ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hil.le hwc (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key Q.proposer) i)).1).1
  obtain rfl : T = FQ := hinj hT hFQH hTr
  have hStX : Goldilocks.Anc (HonestBlocks r) st.F X' := hFX'.mono hsub
  have s1 := (Goldilocks.Anc.slot_le hcoh hXT).1
  have s2 := (Goldilocks.Anc.slot_le hcoh hFF).1
  have s3 := (Goldilocks.Anc.slot_le hcoh hStX).1
  have hXF : X' = st.F := by
    by_contra hne
    have := (Goldilocks.Anc.slot_le hcoh hStX).2 (Ne.symm hne)
    omega
  have hXQ : X' = FQ := by
    by_contra hne
    have := (Goldilocks.Anc.slot_le hcoh hXT).2 hne
    omega
  have hs : ap.status = .pending := by
    rw [← hXQ] at hE
    exact status_pending_of_extends_self hinj hE
  rw [hfr, hap, hs]
  change (⟨X'.root, .pending⟩ : Node) = ⟨(eraseBlock st.F).root, .pending⟩
  rw [hXF]
  rfl

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix at a warm proposal, without a seed**
(`deadline_prefix_of_window` with floor `s₀ + k`): the status, child and end callbacks of an honest
deadline cast of `Q`, given the eligibility inputs of the cast, the effective carry of the written
locks of that floor (`hX1`), the proposer's finalized block below the previous slot's honest HEAD
targets (`hFB`), the cover from a slot-`k` proposer lock (`hSame`), and the cover of an anchor
below an older proposer lock whose target `effTarget` demotes (`hDemoted`). -/
private theorem deadline_prefix_core {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r (effTarget r l) a.target)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hwarm : s₀ + 2 * ep.k ≤ Q.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hapq : ∃ X ∈ q.frame.tree, X.root = ap.root)
    (hLine : Extends q.frame ap ⟨Q.root, .pending⟩)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hSame : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot = k →
      RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card)
    (hDemoted : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot < k →
      effTarget r L ≠ L.target → RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card)
    (hFarm : (∃ X ∈ q.frame.tree, X.root = ap.root) → RunExtends r ap
        ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ →
      (∀ a e, EmittedAt r a e → a.slot = k →
        r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r ap a.target) ∨
      ap = ⟨q.frame.F.root, .pending⟩) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) := by
  intro sp
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  set z := slotStart r N + 2 * r.1.ΔAC with hzdef
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hsucc (u : Nat) : slotStart r (u + 1) = slotStart r u + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hmono' := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  -- the floor `σ = s₀ + k`
  have hσ1 : 1 ≤ s₀ + ep.k := by omega
  have hgσ : g ≤ 4 * r.1.ΔAC * (s₀ + ep.k - 1 : Nat) := by
    have h1 := hmono (show s₀ ≤ s₀ + ep.k - 1 by omega)
    have := le_max_left g 0
    change g ≤ slotStart r (s₀ + ep.k - 1)
    linarith
  have hgσ' : g ≤ 4 * r.1.ΔAC * (s₀ + ep.k) :=
    hgσ.trans (hmono (show s₀ + ep.k - 1 ≤ s₀ + ep.k by omega))
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgσ'
  have hzH : z ≤ r.2.horizon := hb
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  -- timing at slot `k`
  have hBk : s₀ + ep.k + 1 ≤ k := by omega
  have hGST : g ≤ slotStart r (k - 1) :=
    (le_max_left g 0).trans (by
      have := hmono (show s₀ ≤ k - 1 by omega); linarith only [hg, this, hΔ])
  have hzk : slotStart r k + 3 * r.1.ΔAC ≤ z := by
    have := hmono (show k + 1 ≤ N by omega); rw [hsucc] at this; linarith only [this, hΔ]
  -- an honest cover of `ap` from the carry of every honest slot-`k` HEAD
  have coverOfCarry : (∀ a e, EmittedAt r a e → a.slot = k →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r ap a.target) →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card := by
    intro hC
    obtain ⟨S, hcount, hS⟩ := deadline_prefix_honest_cover_of_service hv hnc hh.2.2 hnet hzH
      hq hqh hy (hhs.trans hQk) hGST (by omega) hzk hCS hapq hC
    refine ⟨S, ∅, fun x hx => ?_, fun x hx hlt => ?_, by simpa using hcount⟩
    · obtain ⟨hpart, a, ha, hsig, hsup, hext, -⟩ := hS x hx
      exact ⟨hpart, Or.inr ⟨a, ha, hsig, hsup, hext⟩⟩
    · exfalso
      obtain ⟨-, a, ha, hsig, -, -, huniq⟩ := hS x hx
      have hle : (q.heads.held.filter fun a => a.signer = x).card ≤ 1 :=
        Finset.card_le_one.mpr fun b hb c hc =>
          (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
            (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
      omega
  -- the proposer's walk and store
  set w := r.2.key Q.proposer with hwdef
  have hCpos : 0 < Q.slot := by omega
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hQ.1 hCpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have h0 : 0 < (eventLog r w i).length := lt_of_le_of_lt (Nat.zero_le _) hpp
  have hil : i < r.2.events.length := (isCall_of_log_index hpp).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hwi : r.2.point.HonestAt w (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hwi1 : r.2.point.HonestAt w (r.2.cutTime (i + 1)) := hwi
  have hwc : r.2.point.HonestAt w (r.2.cutTime i) := fun hf => hwi (r.2.point.faultyAt_mono
    (hmono' i (i + 1) (Nat.le_succ i) hil) hf)
  have hilo : slotStart r s₀ ≤ evtTime r i := by rw [hit]; exact hmono (by omega)
  have hihi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by
    rw [hit]; have := hmono hQN; linarith only [this, hΔ]
  have hev : r.2.events[i]? = some (.tick w (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    have h := hQ.1.1
    rw [hQk] at h
    exact h
  have hP := proposed_read_walkInput r hQk hQ.1 hp hpk
  obtain ⟨-, hfrp, htp, -, -, -⟩ := proposed_read_walk r hQk hQ.1 hp hpk
  obtain ⟨-, hap, -, -⟩ := proposer_walk_head_eq hP hpd
  have hslotp : (Family.params (Reads.atCut r w i)).slot p.time = k + 1 := by
    rw [htp]; exact Family.slot_slotStart _ k
  have hfg : (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.fg =
      (Reads.atCut r w i).node.fg := proposalRead_fg_eq_atCut r w i k
  have hlocksP := locks_proposalRead (ep := ep) r hv rfl hev
  have hLSlot := (AC.lockSlot_iff.mp (Family.lockSlot_proposalRead (ep := ep) r hv rfl hev).1).2
  have hFr : p.frame.F.root = (Reads.atCut r w i).node.fg.F.root := by
    rw [hfrp]
    change (eraseBlock (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.fg.F).root = _
    rw [hfg]; rfl
  have hFH : (Reads.atCut r w i).node.fg.F ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hil.le hwc
      (Store.cache_invariants _ _ _ _ (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1).1
  -- the cover, by the anchor's source
  have hcover : (∃ S E : Finset (Fin (Fintype.card V)),
      (∀ x ∈ S, x ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
          ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
            Extends q.frame ap a.target)) ∧
      (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
      q.heads.participants.card + E.card < 2 * S.card) ∨
      ap = ⟨q.frame.F.root, .pending⟩ := by
    rcases AC.anchor_cases (sp := Family.params (Reads.atCut r w i))
        (A := AC.unlock _ (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac)
          p.frame p.time (AC.views _ (eraseState (proposalRead ep r i w
            (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true)
          ((Family.params (Reads.atCut r w i)).slot p.time - 1))
        (Φ := p.frame) (t := p.time) with hF | ⟨l', hl', hl'e⟩
    · -- the anchor is the finalized root
      have hapF : RunExtends r ap ⟨(Reads.atCut r w i).node.fg.F.root, .pending⟩ := by
        rw [hap, hF, hFr]; exact runExtends_iff.mpr ⟨_, hFH, .refl⟩
      exact (hFarm hapq hapF).imp coverOfCarry id
    obtain ⟨l₀', h₀', -, -, -, -, -, -, hx₀⟩ := AC.mem_live hl'
    obtain ⟨l₁, h₁, hl₁⟩ := AC.unlock_target h₀'
    rcases hl₁ with hFp | h01
    · -- moved to the finalized root: below it
      rw [hFp] at hx₀
      have hapF : RunExtends r ap ⟨(Reads.atCut r w i).node.fg.F.root, .pending⟩ := by
        rw [hap, ← hl'e, ← hFr]; exact runExtends_of_tally hv hil hwi1 hp hx₀
      exact (hFarm hapq hapF).imp coverOfCarry id
    obtain ⟨L, hL, hexp, -, -, -, -, -, h1L⟩ := AC.mem_live h₁
    have hapL : Extends p.frame l'.target L.target := hx₀.trans (h01.trans h1L)
    have hapLr : RunExtends r l'.target L.target := runExtends_of_tally hv hil hwi1 hp hapL
    have hL0 : L ∈ (Reads.atCut r w i).node.ac.locks := by
      have : L ∈ (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.locks := hL
      rwa [hlocksP] at this
    have hLk : L.slot ≤ k := (hLSlot L hL).1
    rw [hslotp] at hexp
    rcases Nat.lt_or_ge L.slot k with hlt | hge
    · -- an older lock: a written lock of floor `s₀ + k`, carried by every later honest HEAD
      have hLe := lockExpiry_atCut r w i L hL0
      change L.expiry ≤ L.slot + ep.k at hLe
      obtain ⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩ := lock_writer_atCut_fast hv hil.le hwc hL0
      have hLW : WrittenAny r (s₀ + ep.k) z L i := ⟨⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩, by omega,
        hil.le, (hmono' i (i + 1) (Nat.le_succ i) hil).trans (hihi.trans le_rfl)⟩
      by_cases hdem : effTarget r L = L.target
      swap
      · -- a demoted target: the named cover
        exact Or.inl (hDemoted L hL0 hlt hdem (by rw [hap, ← hl'e]; exact hapLr))
      refine Or.inl (coverOfCarry fun a e ha has _ => ?_)
      rw [hap, ← hl'e]
      refine runExtends_trans hapLr ?_
      have hez : r.2.cutTime (e + 1) ≤ z := by
        have h1 := (emittedAt_time hv ha).2
        rw [has] at h1
        have hzk' : 4 * r.1.ΔAC * (k : Time) + 3 * r.1.ΔAC ≤ z := hzk
        linarith only [h1, hzk', hΔ]
      rw [← hdem]
      exact hX1 L i hLW (fun _ => ⟨w, hil.le, hwc, hL0⟩) a e ha hez (by omega)
    · -- a lock of slot `k`: the named cover
      exact Or.inl (hSame L hL0 (by omega) (by rw [hap, ← hl'e]; exact hapLr))
  rcases hcover with ⟨S, E, hS, hE, hCount⟩ | hapE
  swap
  · -- the anchor is the cast frame's finalized root: every callback is vacuous
    refine ⟨fun C D st hC hD hCD _ hDa => (not_child_below_frameF hFrame hC hD hCD
        (hapE ▸ hDa)).elim, fun C D st hC hD hCD _ hDa => (not_child_below_frameF hFrame hC hD hCD
        (hapE ▸ hDa)).elim, fun C _ _ hst => (hst (by rw [hapE])).elim⟩
  have hDomain := deadline_prefix_domain hA hqd hFrame hBound hQu hQV hLine fun C hC hCQ => by
    obtain ⟨E', hE', hb', τ, -, hτ⟩ := hReady C hC hCQ
    exact ⟨E', hE', hb', τ, hτ⟩
  exact deadline_prefix_of_cover hFrame.coherent.1 S E hS hE hCount hDomain

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix at a warm proposal, without a seed**
(`deadline_prefix_of_window_warm` with the anchor's line to the proposal derived). When the
proposer's anchor `ap` is rooted in the cast frame, it is below the proposer's walk head
(`headWalk_extends`), whose beacon `Q` binds (`proposed_read_walk`), so below `⟨Q, PENDING⟩` in
the run and then in the cast frame (`runExtends_in_cast`);
otherwise the three callbacks are vacuous. -/
private theorem deadline_prefix_core' {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r (effTarget r l) a.target)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hwarm : s₀ + 2 * ep.k ≤ Q.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hSame : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot = k →
      RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card)
    (hDemoted : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot < k →
      effTarget r L ≠ L.target → RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card)
    (hFarm : (∃ X ∈ q.frame.tree, X.root = ap.root) → RunExtends r ap
        ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ →
      (∀ a e, EmittedAt r a e → a.slot = k →
        r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r ap a.target) ∨
      ap = ⟨q.frame.F.root, .pending⟩) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) := by
  intro sp
  by_cases hapq : ∃ X ∈ q.frame.tree, X.root = ap.root
  swap
  · -- the anchor is not rooted in the cast frame: every callback is vacuous
    refine ⟨fun C D st _ hD _ _ hDa => (hapq (root_of_extends_right_warm ⟨D, hD, rfl⟩ hDa)).elim,
      fun C D st _ hD _ _ hDa => (hapq (root_of_extends_right_warm ⟨D, hD, rfl⟩ hDa)).elim,
      fun C hC hr _ => (hapq ⟨C, hC, hr.symm⟩).elim⟩
  have hv := hh.1.1
  have hnc := hh.1.2
  set w := r.2.key Q.proposer with hwdef
  have hΔ := r.1.ΔAC_pos
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hwi1 : r.2.point.HonestAt w (r.2.cutTime (i + 1)) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (show evtTime r i ≤ _ by rw [hit]; linarith only [hΔ]) hf)
  have hev : r.2.events[i]? = some (.tick w (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    have h := hQ.1.1
    rw [hQk] at h
    exact h
  have hP := proposed_read_walkInput r hQk hQ.1 hp hpk
  obtain ⟨-, hfrp, htp, -, hpar, hpay⟩ := proposed_read_walk r hQk hQ.1 hp hpk
  obtain ⟨-, hap, -, hwalk⟩ := proposer_walk_head_eq hP hpd
  have hTreeP := (AC.lockSlot_iff.mp (Family.lockSlot_proposalRead (ep := ep) r hv rfl hev).1).1
  -- the anchor is rooted in the proposer frame
  have hFmemP : p.frame.F ∈ p.frame.tree := by
    rw [hfrp]
    exact ⟨_, ⟨(Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.lockSlot_proposalRead (ep := ep) r hv rfl hev).2).1).1, .refl⟩,
      rfl⟩
  have hapR : ∃ X ∈ p.frame.tree, X.root = ap.root := by
    rw [hap]
    rcases AC.anchor_cases (sp := Family.params (Reads.atCut r w i))
        (A := AC.unlock _ (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac)
          p.frame p.time (AC.views _ (eraseState (proposalRead ep r i w
            (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true)
          ((Family.params (Reads.atCut r w i)).slot p.time - 1))
        (Φ := p.frame) (t := p.time) with hF | ⟨l', hl', hl'e⟩
    · rw [hF]; exact ⟨p.frame.F, hFmemP, rfl⟩
    · rw [← hl'e]
      obtain ⟨-, -, -, -, -, -, -, ⟨X, hX, hXr, -⟩, -⟩ := AC.mem_live hl'
      exact ⟨X, hX.1, hXr⟩
  -- the anchor is below the proposer's walk head
  obtain ⟨H, hHdef⟩ : ∃ H, H = (AC.walk (Family.params (Reads.atCut r w i))
      (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time
      true).2.1 := ⟨_, rfl⟩
  obtain ⟨hbA, hbAr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r w i)) hapR
  have hapH : Extends p.frame ap H := by
    rw [hHdef, hwalk]
    have h := headWalk_extends (Φ := p.frame) ap ((Family.params (Reads.atCut r w i)).slot p.time)
      p.heads p.heads (AC.splitCount (Family.params (Reads.atCut r w i))
        (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame
        ((Family.params (Reads.atCut r w i)).slot p.time) true) dp
      (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).holds
      p.frame.tree.ncard _ ap.status hbA
    have he : (⟨(AC.beacon (Family.params (Reads.atCut r w i)) p.frame ap).root, ap.status⟩ :
        Node) = ap := by rw [hbAr]
    rw [he] at h
    exact h
  have hHR := root_of_extends_right_warm hapR hapH
  obtain ⟨hbH, hbHr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r w i)) hHR
  set Hb := AC.beacon (Family.params (Reads.atCut r w i)) p.frame H with hHbdef
  -- the proposal binds the walk head's beacon
  have hpar' : Q.parent = some Hb.root := by
    rw [hHbdef, hHdef, hfrp, htp]; exact hpar
  have hpay' : Q.acPayload.parentPayload =
      (if H.status = .full then some Hb.acPayload.bid.digest else none) := by
    rw [hHbdef, hHdef, hfrp, htp]; exact hpay
  -- the walk head's beacon, unerased: an honest block below the proposal
  obtain ⟨-, htr⟩ := tally_frame_retained r.2 (show r.2.ExecutionValid from hv) w i hil p hp
  obtain ⟨X₀, hX₀, hX₀e⟩ := htr hbH
  have hX₀H : X₀ ∈ HonestBlocks r := store_subset_honestBlocks hv hil hwi1 hX₀
  have hCpos : 0 < Q.slot := by omega
  have hQH : Q ∈ HonestBlocks r := honestProposal_mem_honestBlocks hv hnc hQ hCpos
  have hX₀r : X₀.root = Hb.root := by rw [← hX₀e]; rfl
  have hX₀s : X₀.slot ≤ k := by
    have h1 : Hb ∈ p.frame.tree := hbH
    rw [hfrp] at h1
    obtain ⟨Y, ⟨hY, -⟩, hYe⟩ := h1
    have h2 := hTreeP Y hY
    have : Y.slot = Hb.slot := by rw [← hYe]; rfl
    have : X₀.slot = Hb.slot := by rw [← hX₀e]; rfl
    omega
  have hbind : ∀ st : Status, st = (if H.status = .full then .full else .empty) →
      ChildBinds X₀ Q st := by
    intro st hst
    refine ⟨by rw [hpar', hX₀r], by omega, ?_⟩
    have hd : X₀.acPayload.bid.digest = Hb.acPayload.bid.digest := by rw [← hX₀e]; rfl
    by_cases hf : H.status = .full
    · simp only [hf, ↓reduceIte] at hst hpay'; subst hst; rw [hpay', hd]
    · simp only [hf, ↓reduceIte] at hst hpay'; subst hst; exact hpay'
  have hHQ : RunExtends r H ⟨Q.root, .pending⟩ := by
    have hHr : H.root = X₀.root := by rw [hX₀r, hHbdef]; exact hbHr.symm
    have hHe : H = ⟨X₀.root, H.status⟩ := by
      cases H; simp only [Node.mk.injEq, and_true]; exact hHr
    refine runExtends_iff.mpr ⟨Q, hQH, ?_⟩
    rw [hHe]
    by_cases hf : H.status = .full
    · rw [hf]
      exact .single ⟨X₀, hX₀H, rfl, Or.inr ⟨rfl, Q, hQH, rfl, hbind .full (by simp [hf])⟩⟩
    · have hE := hbind .empty (by simp [hf])
      have hstep : Extends ⟨HonestBlocks r, Q, ∅⟩ ⟨X₀.root, .empty⟩ ⟨Q.root, .pending⟩ :=
        .single ⟨X₀, hX₀H, rfl, Or.inr ⟨rfl, Q, hQH, rfl, hE⟩⟩
      by_cases he : H.status = .empty
      · rw [he]; exact hstep
      · have hp' : H.status = .pending := by
          cases hs : H.status with
          | pending => rfl
          | full => exact absurd hs hf
          | empty => exact absurd hs he
        rw [hp']
        exact (Relation.ReflTransGen.single ⟨X₀, hX₀H, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩).trans
          hstep
  have hRun : RunExtends r ap ⟨Q.root, .pending⟩ :=
    runExtends_trans (runExtends_of_tally hv hil hwi1 hp hapH) hHQ
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hqh
  have hj1 : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hevj] using hevt
  have hLine : Extends q.frame ap ⟨Q.root, .pending⟩ :=
    runExtends_in_cast hv hnc hq hqh hj1 (hcut ▸ hy) hRun hapq ⟨Q, hQu.1, rfl⟩
  exact deadline_prefix_core hh hnet hb hg hX1 hQ hQk hQN hwarm hq hqh hhs hy
    hp hpk hA hCS hpd hqd hFrame hBound hQu hQV hapq hLine hReady hSame hDemoted hFarm

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix at a warm proposal, without a seed**
(`deadline_prefix_of_frameWindow` with floor `s₀ + k`: `deadline_prefix_of_window_warm'` with the
cover from a slot-`k` proposer lock, `deadline_prefix_same_slot_cover`). Named inputs: the
effective carry of the written locks of floor `s₀ + k` (`hX1`), the proposer's floor `hFB`, and
the cover of an anchor below a demoted older proposer lock (`hDemoted`). -/
private theorem deadline_prefix_core'' {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r (effTarget r l) a.target)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hwarm : s₀ + 2 * ep.k ≤ Q.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hDemoted : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot < k →
      effTarget r L ≠ L.target → RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card)
    (hFarm : (∃ X ∈ q.frame.tree, X.root = ap.root) → RunExtends r ap
        ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ →
      (∀ a e, EmittedAt r a e → a.slot = k →
        r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r ap a.target) ∨
      ap = ⟨q.frame.F.root, .pending⟩) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) := by
  intro sp
  by_cases hapq : ∃ X ∈ q.frame.tree, X.root = ap.root
  swap
  · refine ⟨fun C D st _ hD _ _ hDa => (hapq (root_of_extends_right_warm ⟨D, hD, rfl⟩ hDa)).elim,
      fun C D st _ hD _ _ hDa => (hapq (root_of_extends_right_warm ⟨D, hD, rfl⟩ hDa)).elim,
      fun C hC hr _ => (hapq ⟨C, hC, hr.symm⟩).elim⟩
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hgk : g ≤ slotStart r k := by
    have h1 := hmono (show s₀ ≤ k by have := ep.two_le_k; omega)
    have := le_max_left g 0
    linarith only [h1, hg, this, hΔ]
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hCHk := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := k) hgk
  have hzq : q.time ≤ slotStart r N + 2 * r.1.ΔAC := by
    obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hqh
    have hcut : r.2.cutTime (j + 1) = q.time := by
      simpa only [Model.Run.cutTime, hevj] using hevt
    have hkey := emitted_signer_key hv hq hqh
    have hem : EmittedAt r h j := emittedAt_iff.mpr ⟨q, hkey ▸ hq, hqh, hkey ▸ hy⟩
    have h1 := (emittedAt_time hv hem).2
    rw [hcut, hhs] at h1
    have h2 := hmono hQN
    change q.time ≤ 4 * r.1.ΔAC * (Q.slot : Time) + r.1.ΔAC at h1
    change 4 * r.1.ΔAC * (Q.slot : Time) ≤ 4 * r.1.ΔAC * (N : Time) at h2
    change q.time ≤ 4 * r.1.ΔAC * (N : Time) + 2 * r.1.ΔAC
    linarith only [h1, h2, hΔ]
  have hev := hQ.1.1
  have hStart : slotStart r Q.slot = 4 * r.1.ΔAC * (k + 1 : Nat) := by rw [hQk]; rfl
  have hk2 := ep.two_le_k
  have hσ1 : 1 ≤ s₀ + ep.k := by omega
  have hgσ : g ≤ slotStart r (s₀ + ep.k - 1) := by
    have h1 := hmono (show s₀ ≤ s₀ + ep.k - 1 by omega)
    have := le_max_left g 0
    linarith only [h1, hg, this, hΔ]
  refine deadline_prefix_core' hh hnet hb hg hX1 hQ hQk hQN hwarm hq hqh
    hhs hy hp hpk hA hCS hpd hqd hFrame hBound hQu hQV hReady (fun L hL hLk hRun => ?_) hDemoted
    hFarm
  have hLP : L ∈ (eraseState
      (proposalRead ep r i (r.2.key Q.proposer) (slotStart r Q.slot)).node.ac).locks := by
    change L ∈ (proposalRead ep r i (r.2.key Q.proposer) (slotStart r Q.slot)).node.ac.locks
    rwa [Family.locks_proposalRead r hv hStart hev]
  exact deadline_prefix_same_slot_cover hh hnet hb hCHk le_rfl hgk hQ hQk hLk hLP hRun hq hqh hhs
    hy hzq hCS hapq

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix at a warm proposal, without a seed**
(`deadline_prefix_of_window` with floor `s₀ + k`): the status, child and end callbacks of an honest
deadline cast of `Q`, given the eligibility inputs of the cast, the effective carry of the written
locks of that floor (`hX1`), the proposer's finalized block below the previous slot's honest HEAD
targets (`hFB`), the cover from a slot-`k` proposer lock (`hSame`), and the cover of an anchor
below an older proposer lock whose target `effTarget` demotes (`hDemoted`). -/
theorem deadline_prefix_of_window_warm {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r (effTarget r l) a.target)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hwarm : s₀ + 2 * ep.k ≤ Q.slot)
    (hFB : ProposerFloorPrev r i Q)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hapq : ∃ X ∈ q.frame.tree, X.root = ap.root)
    (hLine : Extends q.frame ap ⟨Q.root, .pending⟩)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hSame : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot = k →
      RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card)
    (hDemoted : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot < k →
      effTarget r L ≠ L.target → RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) :=
  deadline_prefix_core hh hnet hb hg hX1 hQ hQk hQN hwarm hq hqh hhs hy hp hpk hA hCS hpd hqd
    hFrame hBound hQu hQV hapq hLine hReady hSame hDemoted (farm_of_floor hh hQ hQk hFB)

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix at a warm proposal, without a seed**
(`deadline_prefix_of_window_warm` with the anchor's line to the proposal derived). When the
proposer's anchor `ap` is rooted in the cast frame, it is below the proposer's walk head
(`headWalk_extends`), whose beacon `Q` binds (`proposed_read_walk`), so below `⟨Q, PENDING⟩` in
the run and then in the cast frame (`runExtends_in_cast`);
otherwise the three callbacks are vacuous. -/
theorem deadline_prefix_of_window_warm' {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r (effTarget r l) a.target)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hwarm : s₀ + 2 * ep.k ≤ Q.slot)
    (hFB : ProposerFloorPrev r i Q)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hSame : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot = k →
      RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card)
    (hDemoted : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot < k →
      effTarget r L ≠ L.target → RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) :=
  deadline_prefix_core' hh hnet hb hg hX1 hQ hQk hQN hwarm hq hqh hhs hy hp hpk hA hCS hpd hqd
    hFrame hBound hQu hQV hReady hSame hDemoted (farm_of_floor hh hQ hQk hFB)

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix at a warm proposal, without a seed**
(`deadline_prefix_of_frameWindow` with floor `s₀ + k`: `deadline_prefix_of_window_warm'` with the
cover from a slot-`k` proposer lock, `deadline_prefix_same_slot_cover`). Named inputs: the
effective carry of the written locks of floor `s₀ + k` (`hX1`), the proposer's floor `hFB`, and
the cover of an anchor below a demoted older proposer lock (`hDemoted`). -/
theorem deadline_prefix_of_frameWindow_warm {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r (effTarget r l) a.target)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hwarm : s₀ + 2 * ep.k ≤ Q.slot)
    (hFB : ProposerFloorPrev r i Q)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hDemoted : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot < k →
      effTarget r L ≠ L.target → RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) :=
  deadline_prefix_core'' hh hnet hb hg hX1 hQ hQk hQN hwarm hq hqh hhs hy hp hpk hA hCS hpd hqd
    hFrame hBound hQu hQV hReady hDemoted (farm_of_floor hh hQ hQk hFB)

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix at a warm proposal's deadline cast, with no
floor input**: `deadline_prefix_of_frameWindow_warm` without the proposer's floor `hFB`, for a cast
at the deadline `ts(Q.slot) + Δ`. When the proposer's anchor is its finalized root, or a lock
target moved to it, and is rooted in the cast frame, it is the cast frame's finalized root
(`anchor_eq_castFrameF`, from `proposer_finalized_below_call`), and every callback is vacuous. -/
theorem deadline_prefix_of_frameWindow_warm_at {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hn : 0 < (Model.pubOf r.1).n)
    (run : Goldilocks.Growing.FGLocalRun
      (epbsAC (FGProjection.RunCuts.sp ep r.1 hn)).genesisPayload
      (FGProjection.RunCuts.honestAt r.2)
      ((FGProjection.RunCuts.runTrace r.2 hn).HonestBlocksAt (FGProjection.RunCuts.honestAt r.2))
      (FGProjection.RunCuts.runTrace r.2 hn).projFG)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r (effTarget r l) a.target)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hwarm : s₀ + 2 * ep.k ≤ Q.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time) (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hDemoted : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot < k →
      effTarget r L ≠ L.target → RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) :=
  deadline_prefix_core'' hh hnet hb hg hX1 hQ hQk hQN hwarm hq hqh hhs hy hp hpk hA hCS hpd hqd
    hFrame hBound hQu hQV hReady hDemoted
    (farm_of_transfer hh hn run hnet hg hQ hwarm hQN hq hqh hy ht)

end Consensus.EpbsGoldilocks

end
