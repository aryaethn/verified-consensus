module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageArmedCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SelectionTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredLockFast
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredLockSlow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkTiming
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CacheQuorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window

/-! # The anchor of an honest cast is below genesis or an earlier honest HEAD

The anchor of an honest HEAD cast's walk is the finalized root's PENDING node or a target of a
live lock of the post-unlock state; that target is below the finalized root or below a stored
lock of the walk input (`AC.anchor_cases`, `AC.mem_live`, `AC.unlock_target`). A stored lock of
the walk input is a lock of the cut, below an earlier honest HEAD (`restored_lock_supporters`),
or written by an optimistic tally earlier in the casting event, whose quorum excludes the
caster's own ballot (`optimistic_supporter_before_cast`); a regular tally never shares an event
with a HEAD cast. A non-genesis finalized root is named by an honest row of the cast store, which
was released strictly before the cast's event (`held_att_released_before_of_cut`) and is below
its supporter (`released_row_supporter`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- **The anchor of an honest cast is below genesis or below an honest HEAD emitted at a
strictly earlier event.** -/
theorem restored_cast_anchor_provenance {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Relayed r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {w : HeadVote (Fintype.card V)} {k : Nat} {qw : Tally (Fintype.card V)}
    (hqw : qw ∈ Reads.talliesAt r (r.2.key w.signer) k) (hqww : qw.emittedHead = some w)
    (hwh : r.2.point.HonestAt (r.2.key w.signer) qw.time)
    {a : Node} {d : Node → Prop} (hwd : qw.walkDomain = some (a, d)) :
    RunExtends r a ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < k ∧ EmittedAt r b m ∧
        RunExtends r a b.target := by
  have hv := clean.1
  set y := r.2.key w.signer
  obtain ⟨send, htime, lo, hi⟩ := head_cast_sends hv hqw hqww
  have hk : k < r.2.events.length := send.2.1
  have hy : r.2.point.HonestAt y (evtTime r k) := by rw [htime]; exact hwh
  have hyc : r.2.point.HonestAt y (r.2.cutTime (k + 1)) := hy
  have lift {x z : Node} (h : Extends qw.frame x z) : RunExtends r x z :=
    runExtends_of_tally hv hk hyc hqw h
  -- the cast store's finalized root: genesis or below an earlier honest HEAD
  have finalized : RunExtends r ⟨qw.frame.F.root, .pending⟩ ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < k ∧ EmittedAt r b m ∧
        RunExtends r ⟨qw.frame.F.root, .pending⟩ b.target := by
    obtain ⟨st, hr, -, hf, -, hsub, -⟩ := Family.castStore_in_cut hqw hqww
    have hroot : qw.frame.F.root = st.F.root := by rw [hf]; rfl
    rcases ProtocolBlocks.cache_quorum hr st.F (Or.inr rfl) with hg | ⟨Q, hQ, rows⟩
    · refine Or.inl ?_
      have e : (⟨qw.frame.F.root, .pending⟩ : Node) = ⟨ep.genesisRoot, .pending⟩ := by
        rw [hroot, hg]; rfl
      exact e ▸ lift (.refl : Extends qw.frame ⟨qw.frame.F.root, .pending⟩ _)
    have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have h0 : 0 ≤ r.2.cutTime (k + 1) :=
      laws.cutTime_zero ▸ laws.cutTime_mono 0 (k + 1) (Nat.zero_le _) hk
    have hh := laws.cutTime_le_horizon (k + 1) hk
    obtain ⟨u, hu, hon⟩ := outage_fg_quorum_honest hout h0 hh Q hQ
    obtain ⟨Z, hZ, row, hrow, hval, hT⟩ := rows u hu
    have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
    obtain ⟨j', hj', t', o, hs, ho, hm⟩ := held_att_released_before_of_cut hv hn
      (Nat.succ_le_of_lt hk) (hsub hZ) hrow (hval.symm ▸ hon)
    have hjl : j' < r.2.events.length := hj'.trans hk
    have hwj : r.2.point.HonestAt (r.2.key row.val) (evtTime r j') := fun hf' =>
      (hval.symm ▸ hon) (r.2.point.faultyAt_mono
        (Family.evtTime_le_evtTime hv hj'.le hk) hf')
    obtain ⟨b, m, hb, hmj, hpath⟩ := released_row_supporter clean hout hs ho hm hwj
    refine Or.inr ⟨b, m, lt_of_le_of_lt hmj hj', hb, ?_⟩
    rw [hroot, ← hT]
    exact hpath
  -- the walk input's anchor
  obtain ⟨A, idx, hidx, hWI, -, lockWriters, -, -, -, -, -, -, -, -⟩ :=
    walkInput_of_head_cast_emit_order_retained r hv hqw hqww
  have ha := walkInput_anchor hWI hwd
  -- every stored lock of the walk input is below an earlier honest HEAD
  have stored : ∀ l ∈ A.locks, ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < k ∧
      EmittedAt r b m ∧ RunExtends r l.target b.target := by
    intro l hl
    rcases lockWriters l hl with ⟨l₀, hl₀, -, -, -, hpath⟩ |
      ⟨i', q', hq', hlt, -, -, ⟨x, hcx, hpath⟩, -, -⟩
    · have hcut : HonestCut r y (k + 1) := ⟨Nat.succ_le_of_lt hk, hyc⟩
      have hsubH := store_subset_honestBlocks hv hcut.1 hcut.2
      have hF := hsubH (Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (k + 1))).1).1
      obtain ⟨b, m, hm, hb, hbp⟩ := (restored_lock_supporters clean hout
        (restored_slow_lock_supporter clean adm hout pre post)).1 y k
        (honestCut_of_le hv (Nat.le_succ k) hcut) l₀ hl₀
      exact ⟨b, m, hm, hb, (runExtends_of_local hsubH hF hpath).trans hbp⟩
    have hq'm := List.mem_of_getElem? hq'
    rcases Compat.confirms_iff.mp hcx with ⟨hkind, -⟩ | ⟨hkind, -⟩
    · -- a regular tally runs at `+2Δ` of a slot, a HEAD cast in its slot's first `Δ`
      exfalso
      obtain ⟨p', e', he', hq'e⟩ := (mem_talliesAt_iff hv).mp hq'm
      obtain ⟨ℓ', hℓ'⟩ := tallyDelta_ac he' hq'e
      have hreg := logged_regular_time hv he' hℓ' ((tallyDelta_eq e').symm ▸ hq'e) hkind
      change 4 * r.1.ΔAC * w.slot ≤ evtTime r k at lo
      change evtTime r k ≤ 4 * r.1.ΔAC * w.slot + r.1.ΔAC at hi
      rw [hreg] at lo hi
      have hΔ := r.1.ΔAC_pos
      push_cast at lo hi
      rcases Nat.lt_or_ge (q'.slot + 1) w.slot with h | h
      · have h' : ((q'.slot : Time) + 1) + 1 ≤ w.slot := by exact_mod_cast h
        nlinarith
      · have h' : (w.slot : Time) ≤ (q'.slot : Time) + 1 := by exact_mod_cast h
        nlinarith
    · obtain ⟨b, m, hm, hb, -, hxb⟩ := optimistic_supporter_before_cast hv
        (outage_optimistic_committee_budget hv hout) hq'm hkind hy hcx
        (emittedAt_iff.mpr ⟨qw, hqw, hqww, hwh⟩) le_rfl
        (fun _ => own_head_absent_of_tally_lt hv hy hidx hqww hq' hlt hkind)
      have hcut : HonestCut r y (k + 1) := ⟨Nat.succ_le_of_lt hk, hyc⟩
      have hsubH := store_subset_honestBlocks hv hcut.1 hcut.2
      have hF := hsubH (Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (k + 1))).1).1
      exact ⟨b, m, hm, hb, (runExtends_of_local hsubH hF hpath).trans hxb⟩
  -- the anchor is the finalized root or below a live, hence a stored, lock
  have viaF {z : Node} (h : RunExtends r z ⟨qw.frame.F.root, .pending⟩) :
      RunExtends r z ⟨ep.genesisRoot, .pending⟩ ∨
        ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < k ∧ EmittedAt r b m ∧
          RunExtends r z b.target := by
    rcases finalized with hg | ⟨b, m, hm, hb, hp⟩
    · exact Or.inl (h.trans hg)
    · exact Or.inr ⟨b, m, hm, hb, h.trans hp⟩
  rw [ha]
  rcases AC.anchor_cases with hF | ⟨l, hl, hla⟩
  · rw [hF]
    exact viaF (lift .refl)
  rw [← hla]
  obtain ⟨l₀, hl₀, -, -, -, -, -, -, hll₀⟩ := AC.mem_live hl
  obtain ⟨l₁, hl₁, hfin | hl₀l₁⟩ := AC.unlock_target hl₀
  · rw [hfin] at hll₀
    exact viaF (lift hll₀)
  obtain ⟨l₂, hl₂, -, -, -, -, -, -, hl₁l₂⟩ := AC.mem_live hl₁
  obtain ⟨b, m, hm, hb, hp⟩ := stored l₂ hl₂
  exact Or.inr ⟨b, m, hm, hb, (lift (hll₀.trans (hl₀l₁.trans hl₁l₂))).trans hp⟩

end Consensus.EpbsGoldilocks.Correct

end
