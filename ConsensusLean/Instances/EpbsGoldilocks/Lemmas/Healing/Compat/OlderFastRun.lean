module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastBeacon
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalFinalized
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalServiceWindow
import Mathlib.Tactic.Ring
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast

/-! # Honest proposals extend the recent fast locks, from the honest casts

The run-level assembly of `FastLocksComparable` for an honest proposal `C` of slot `s + 1`
(`fastLocksComparable_of_high_carry`). Fast locks whose target is not high are carried by the
reset seed (`SeedCarry`), and the next-slot case is `NextSlotFastCarry`. For the high locks two
or more slots old, the proposer walk's cover (`proposerStatusCover_of_casts`) feeds both the
beacon carry (`olderFastBeaconCarry_high_of_proposer`) and the status carry
(`olderFastStatusCarry_high_of_proposer`). Per lock, what remains is `ProposerLockInputs`: a frame
block of the target, the run-level carry of the target to every honest ballot of slot at least
`s` emitted by the proposal, and the target's line in the walk domain. Stock Goldilocks compares
an honest proposal with recent locks through its own fork-choice head
(Goldilocks/Lemmas/Growing/Simulation/GoldilocksReadPoint.lean:230-237); ePBS reads them through
the proposer walk because the target may carry a FULL or EMPTY status. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: what the proposer walk needs of a lock target `x`.** At the read of the
proposal `C` made at event `i`: a frame block of `x`'s root of an earlier slot (two earlier when
`x` is FULL or EMPTY), every honest ballot of slot at least `C.slot - 1` emitted by the proposal
extends `x`, and `x`'s line is in the walk domain. -/
def ProposerLockInputs (r : (epbsSystem ep V).Run) (i : Nat) (C : Beacon (Fintype.card V))
    (x : Node) : Prop :=
  let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  (∃ B ∈ Φ.tree, B.root = x.root ∧ B.slot < C.slot ∧
      (x.status ≠ .pending → B.slot + 1 < C.slot)) ∧
    (∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r x a.target) ∧
    ∀ y, Extends Φ y x → AC.domain (Family.params L) (eraseState L.node.ac) Φ Φ.tree y

theorem proposerLockInputs_iff {i : Nat} {C : Beacon (Fintype.card V)} {x : Node} :
    ProposerLockInputs r i C x ↔
      let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      (∃ B ∈ Φ.tree, B.root = x.root ∧ B.slot < C.slot ∧
          (x.status ≠ .pending → B.slot + 1 < C.slot)) ∧
        (∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
          r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r x a.target) ∧
        ∀ y, Extends Φ y x → AC.domain (Family.params L) (eraseState L.node.ac) Φ Φ.tree y :=
  Iff.rfl

/-- **An honest proposal extends every recent fast lock** (`FastLocksComparable`), from the
honest casts of the previous slot. At the proposal `C` of slot `s + 1` (an honest block, its
proposer honest at the cut before it and calling at the proposal event within the service
horizon, its restarts by `ts(s)`), with the GST by `ts(s)`, fewer than half of slot `s`'s and
slot `C.slot - k`'s committees faulty, every horizon-honest seat of slot `s` casting a ballot
whose target is above the proposer's finalized block and of at most its slot, the reset seed's
carry (`SeedCarry`), the next-slot case (`NextSlotFastCarry`), and `ProposerLockInputs` for the
target of every high fast lock two or more slots old held at an honest cut before the proposal. -/
theorem fastLocksComparable_of_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {i s H : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hF : CommitteeHonestHalf r s)
    (hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending))
    (hFk : CommitteeHonestHalf r (C.slot - ep.k)) (hseed : SeedCarry r H (C.slot - ep.k) C)
    (hnext : NextSlotFastCarry r C)
    (hlock : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        HighAt r H l.target.root → ProposerLockInputs r i C l.target) :
    FastLocksComparable r C := by
  have hpos : 0 < C.slot := by omega
  have cover : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        HighAt r H l.target.root → ProposerStatusCover r i C l.target := by
    intro v n hn hvn hts l hl hf hk h2 hH
    obtain ⟨hx, habove, hDom⟩ :=
      proposerLockInputs_iff.mp (hlock v n hn hvn hts l hl hf hk h2 hH)
    exact proposerStatusCover_of_casts hv hnc hnet hC hs hy hcall hz hrs hg hF hcast hFB hShape
      hx (fun a j ha has hjt => habove a j ha (by omega) hjt) hDom
  refine fastLocksComparable_of_high_carry hv hnc hFk hseed
    (olderFastBeaconCarryHigh_iff.mpr
      (olderFastBeaconCarry_high_of_proposer hv hnc hC hpos hCH hcut cover))
    (olderFastStatusCarryHigh_iff.mpr
      (olderFastStatusCarry_high_of_proposer hv hnc hC hpos hCH hcut
        fun v n hn hvn hts l hl hf hk h2 _ hH => cover v n hn hvn hts l hl hf hk h2 hH))
    hnext

/-- **The carry part of `ProposerLockInputs` from the status carry.** Let `l` be a source of a
family `Q` whose FULL or EMPTY sources are carried to every later honest ballot above their beacon
emitted by `z` (`statusCarry_all`'s conclusion, e.g. `statusCarry_all_of_drained_writers`), and
let every honest ballot emitted by `z` of a later slot than `l` be above `l`'s beacon. Then for a
proposal `C` with `l.slot + 2 ≤ C.slot` and `ts(C.slot) ≤ z`, every honest ballot of slot at least
`C.slot - 1` emitted by the proposal extends `l`'s target: by the carry when FULL or EMPTY, and by
the beacon ancestry alone when PENDING (`runExtends_pending_of_anc`). -/
theorem lockCarry_of_statusCarry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hcarry : ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      BallotAbove r L.target.root c → RunExtends r L.target c.target)
    {l : Lock} {n : Nat} (hl : Q l n)
    (hBA : ∀ b j', EmittedAt r b j' → r.2.cutTime (j' + 1) ≤ z → l.slot < b.slot →
      BallotAbove r l.target.root b)
    {C : Beacon (Fintype.card V)} (h2 : l.slot + 2 ≤ C.slot) (hz : 4 * r.1.ΔAC * C.slot ≤ z) :
    ∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target := by
  intro a j ha has hjt
  have hjz := hjt.trans hz
  have hlt : l.slot < a.slot := by omega
  have hab := hBA a j ha hjz hlt
  by_cases hst : l.target.status = .pending
  · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT a.target.status
    have hx : l.target = ⟨R.root, .pending⟩ := by
      cases hlt' : l.target; rw [hlt'] at hRr hst; simp only [Node.mk.injEq]; exact ⟨hRr.symm, hst⟩
    have ha' : a.target = ⟨T.root, a.target.status⟩ := by
      cases hat : a.target; rw [hat] at hTr; simp only [Node.mk.injEq, and_true]; exact hTr.symm
    rw [hx, ha']; exact h
  · exact hcarry l n hl hst a j ha hjz hlt hab

/-- **`fastLocksComparable_of_casts` in a run drained at the proposal's slot**: both committee
premises (slots `C.slot − k` and `s`) from `committeeHonestHalf_of_drained`, since the drained
slot is `2k + 8` slots past the GST's (`gstSlot_add_le_of_drained`). -/
theorem fastLocksComparable_of_casts_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {i s H : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {g' a' z' : Time} (hD : DrainedAt ep r g' a' C.slot z')
    (hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending))
    (hseed : SeedCarry r H (C.slot - ep.k) C) (hnext : NextSlotFastCarry r C)
    (hlock : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        HighAt r H l.target.root → ProposerLockInputs r i C l.target) :
    FastLocksComparable r C :=
  have hFk := committeeHonestHalf_of_drained hv hD
  fastLocksComparable_of_casts hv hnc hnet hC hs hCH hcut hy hcall hz hrs hg
    (hFk.mono (by have := ep.two_le_k; omega)) hcast hFB hShape hFk hseed hnext hlock

/-- **A recent fast lock that is not high is carried, status included, through the reset seed.**
The refined form of `fastLock_comparable_of_seed`: the lock's counted honest ballot extends both
its target and the seed `S`; `S` below the target would make the target high
(`highAt_of_runExtends`), so the target, FULL or EMPTY included, is below `S`, and through `S`
below every horizon-honest seat ballot of slot at least `σ` emitted before the proposal's slot
(`SeedCarry`) and below `⟨b, PENDING⟩`. -/
theorem fastLock_runExtends_of_seed (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} {b : Beacon (Fintype.card V)}
    (hF : CommitteeHonestHalf r (b.slot - ep.k)) (hseed : SeedCarry r H (b.slot - ep.k) b)
    {v : V} {n : Nat} (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hts : r.2.cutTime n < slotStart r b.slot)
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hf : l.fast = true)
    (hk : b.slot - ep.k ≤ l.slot) (hlow : ¬ HighAt r H l.target.root) :
    RunExtends r l.target ⟨b.root, .pending⟩ ∧
      ∀ c j, EmittedAt r c j → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
        c.signer ∈ r.2.sel (.c1 c.slot) → b.slot - ep.k ≤ c.slot →
        r.2.cutTime (j + 1) < slotStart r b.slot → RunExtends r l.target c.target := by
  obtain ⟨S, hSH, hSb, hSa⟩ := seedCarry_iff.mp hseed
  have hJ : JointLock r (b.slot - ep.k) l n :=
    jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr ⟨hn, v, hvn, hl, hf, hk⟩))
  obtain ⟨⟨R, hR, hRr⟩, a, j, hj, ha, has, hext, hah, hseat⟩ :=
    refinedCountedBefore_of_run_horizon hv hF l n hJ
  have hjn : r.2.cutTime (j + 1) ≤ r.2.cutTime n :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (j + 1) n
      (by omega) hn
  have hSa' := hSa a j ha hah (has ▸ hseat) (has ▸ hk) (lt_of_le_of_lt hjn hts)
  have hlS : RunExtends r l.target S := by
    rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hext hSa') with h | h
    · exact h
    · exfalso
      obtain ⟨y, i, t, hi, ht0, hit, hyt, hRy⟩ := hR
      have hyi : r.2.point.HonestAt y (r.2.cutTime i) := by
        refine fun hfy => hyt (r.2.faultyAt_mono ?_ hfy)
        cases i with
        | zero => exact ht0
        | succ i' => exact hit i' (Nat.lt_succ_self i')
      exact hlow (highAt_of_runExtends hv hnc hSH (s := S.status) h hi hyi ⟨R, hRy, hRr⟩)
  exact ⟨runExtends_trans hlS hSb, fun c j hc hch hcs hck hct =>
    runExtends_trans hlS (hSa c j hc hch hcs hck hct)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **`ProposerLockInputs` for a lock held before the proposal, from its carry.** Let `l` be held
at an honest cut `n` of `v` before the proposal `C` of slot `s + 1`, with
every honest block of `l`'s target root above the proposer's finalized block at the cut before
the proposal, and every honest ballot of slot at least `s` emitted by the proposal extending `l`'s
target. With the proposal's service premises, its committee bound and the seats' casts (as in
`proposerStatusCover_of_casts`), the target has a frame block of an earlier slot (two earlier
when FULL or EMPTY): the holder stores a block of the target root (`NodeChain`), of slot below
`C.slot` and below `s` when FULL or EMPTY (`lockSlot_atCut`); a horizon-honest seat's cast has its
target in the proposer's frame (`proposer_view_supports_honest_cast`) above `l`'s target, so the
target block is in the proposer's store above its finalized block (`reachable_anc_of_honest_anc`).
The domain stays named, asked at a block of the target root in the proposer's store above
its finalized block. -/
theorem proposerLockInputs_of_carry_at (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {i s : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hF : CommitteeHonestHalf r s)
    (hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending))
    {v : V} {n : Nat} (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hts : r.2.cutTime n < slotStart r C.slot) {l : Lock}
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks)
    (hlF : ∀ R ∈ HonestBlocks r, R.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R)
    (habove : ∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target)
    (hDom : ∀ b ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, b.root = l.target.root →
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.F b →
      ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y l.target →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree y) :
    ProposerLockInputs r i C l.target := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  -- the holder's block of the target root, and its slot
  obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
  have hXH : X ∈ HonestBlocks r := store_subset_honestBlocks hv hn hvn hX
  have hLS := Family.lockSlot_atCut r hv v hn (C.slot - 1) (by
    intro j hj e he _ _
    have he' : r.2.cutTime (j + 1) = e.time := by simp only [Model.Run.cutTime, he]
    have h1 := hmono (j + 1) n (by omega) hn
    have hcs : ((C.slot - 1 + 1 : Nat) : Int) = (C.slot : Int) := by
      rw [show C.slot - 1 + 1 = C.slot by omega]
    rw [hcs, ← he']
    exact lt_of_le_of_lt h1 hts)
  obtain ⟨hblk, hlk⟩ := AC.lockSlot_iff.mp hLS
  have hXs : X.slot ≤ C.slot - 1 := hblk X hX
  have hXs2 : l.target.status ≠ .pending → X.slot + 1 < C.slot := by
    intro hst
    obtain ⟨X', hX', hX'r, hX's⟩ := (hlk l hl).2 hst
    obtain rfl : X' = X := hinj (store_subset_honestBlocks hv hn hvn hX') hXH
      (hX'r.trans hXr.symm)
    omega
  -- a horizon-honest seat of slot `s`
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hil : i < r.2.events.length := hcall.1
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
    have h1 : (4 * r.1.ΔAC * s : Time) ≤ 4 * r.1.ΔAC * C.slot := by
      rw [hs]; push_cast; linarith
    have h2 : (4 * r.1.ΔAC * C.slot : Time) ≤ r.2.horizon :=
      (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
    linarith
  have hbad := committeeHonestHalf_iff.mp hF s le_rfl hstart
  obtain ⟨k, hkS, hkh⟩ : ∃ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra hno
    push Not at hno
    have hsub : r.2.sel (.c1 s) ⊆ (r.2.sel (.c1 s)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) :=
      fun k hk => Finset.mem_filter.mpr ⟨hk, hno k hk⟩
    have h1 := Finset.card_le_card hsub
    have hpos : 0 < min (Fintype.card V) ep.headSeats := lt_min
      (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos
    have hbad' : 2 * ((r.2.sel (.c1 s)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats := by convert hbad using 3
    omega
  obtain ⟨a, j, ha, hak, has⟩ := hcast k hkS hkh
  have haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := hak ▸ hkh
  obtain ⟨-, -, Y, hY, hYr⟩ := proposer_view_supports_honest_cast hv hnc hnet hC hs hy hcall hz hrs
    hg ha haH has (hFB a j ha has haH) (hShape a j ha has haH)
  have hjt : r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot := by
    have h := (emittedAt_time hv ha).2
    rw [has] at h
    have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
      rw [hs]; push_cast; ring
    rw [hCs]; linarith
  have hrun := habove a j ha (by omega) hjt
  -- the proposer's frame is the store at the cut before the event
  set y := r.2.key C.proposer
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg =
      (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hΦ : eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
      (4 * r.1.ΔAC * C.slot)).node) = eraseFrame (Reads.atCut r y i).node.fg.toFrame := by
    change eraseFrame (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg.toFrame = _
    rw [hfg]
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hsub := store_subset_honestBlocks hv hil.le hyi
  rw [hΦ] at hY
  obtain ⟨Y₀, ⟨hY₀, -⟩, rfl⟩ := hY
  have hY₀r : Y₀.root = a.target.root := hYr
  -- the target block lies below the cast's target block, hence in the store above `F`
  obtain ⟨F0, -, hext⟩ := runExtends_iff.mp hrun
  have hxe : l.target = ⟨X.root, l.target.status⟩ := by
    cases hlt : l.target; rw [hlt] at hXr; simp only [Node.mk.injEq, and_true]; exact hXr.symm
  rw [hxe] at hext
  obtain ⟨T, hT, hTr, hXT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj hXH hext
  obtain rfl : T = Y₀ := hinj hT (hsub hY₀) (hTr.trans hY₀r.symm)
  have hXst := reachable_anc_of_honest_anc hinj hr hsub hXT hY₀
  have hXin : X ∈ (Reads.atCut r y i).node.fg.tree := by
    rcases hXst.cases_head with he | ⟨W, hW, -⟩
    · exact he ▸ hY₀
    · exact hW.1
  have hFX := reachable_anc_of_honest_anc hinj hr hsub (hlF X hXH hXr) hXin
  rw [proposerLockInputs_iff]
  refine ⟨?_, habove, hDom X hXin hXr hFX⟩
  change ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
    (4 * r.1.ΔAC * C.slot)).node)).tree, _
  rw [hΦ]
  exact ⟨eraseBlock X, ⟨X, ⟨hXin, hFX⟩, rfl⟩, hXr, by
    change X.slot < C.slot; omega, fun hst => by change X.slot + 1 < C.slot; exact hXs2 hst⟩

set_option backward.isDefEq.respectTransparency false in
/-- `proposerLockInputs_of_carry_at` with the domain asked at every node below the target. -/
theorem proposerLockInputs_of_carry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {i s : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hF : CommitteeHonestHalf r s)
    (hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending))
    {v : V} {n : Nat} (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hts : r.2.cutTime n < slotStart r C.slot) {l : Lock}
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks)
    (hlF : ∀ R ∈ HonestBlocks r, R.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R)
    (habove : ∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target)
    (hDom : ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y l.target →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree y) :
    ProposerLockInputs r i C l.target :=
  proposerLockInputs_of_carry_at hv hnc hnet hC hs hy hcall hz hrs hg hF hcast hFB hShape hn hvn hts
    hl hlF habove fun _ _ _ _ => hDom

set_option backward.isDefEq.respectTransparency false in
/-- **The FULL edges below a counted honest node are ready at the proposal's read.** At the
proposal `C` (its proposer honest and calling at the proposal event within the service horizon,
in a run healthy from `g ≤ ts(C.slot − 1)`, with the readiness service), if an honest ballot `a`
of slot `C.slot − 1` extends `x`, then every FULL node at or below `x` in the proposer's frame has
its payload ready in the read state (`proposalRead_line_ready`): its envelope was honestly
admitted and its sample available by `a`'s cast (`admission_of_counted`), within the proposer's
service window (`proposal_service_window`). The `hReady` input of `AC.domain_on_line_tree`. -/
theorem proposerLine_ready (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g z : Time} (hnet : NetService r g z)
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hgw : g ≤ slotStart r (C.slot - 1)) {a : HeadVote (Fintype.card V)} {ja : Nat}
    (ha : EmittedAt r a ja) (has : a.slot = C.slot - 1) {x : Node}
    (hxa : RunExtends r x a.target) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    ∀ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree,
      Extends (eraseFrame (Goldilocks.Node.frame L.node)) ⟨B.root, .full⟩ x →
      ReadyPayload B (eraseState L.node.ac).holds (eraseState L.node.ac).sampled id := by
  intro L
  have hΔ : (0 : Time) < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hw0, hgT, hdlt, hdH, hHon, hAwake, hrs⟩ :=
    proposal_service_window hv hh hC hpos hy hgw
  set y := r.2.key C.proposer
  have hil : i < r.2.events.length := hcall.1
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i (C.slot - 1)
    rw [show slotStart r (C.slot - 1 + 1) = 4 * r.1.ΔAC * C.slot by
      rw [show C.slot - 1 + 1 = C.slot by omega]; rfl] at h
    exact h
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := hfg ▸ store_subset_honestBlocks hv hil.le hyi
  have hjt : r.2.cutTime (ja + 1) ≤ slotStart r (C.slot - 1) + r.1.ΔAC := by
    have h := (emittedAt_time hv ha).2
    rw [has] at h; exact h
  refine proposalRead_line_ready hv hS hnet hC hpos hy hcall hz hgT
    (fun k _ hk => hrs k hk) hw0 hdlt.le hdH hHon hAwake ?_
  intro B hB hBx
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  have hB₀H : B₀ ∈ HonestBlocks r := hsub hB₀.1
  have hrun : RunExtends r ⟨B₀.root, .full⟩ x := by
    refine ⟨B₀, hB₀H, Relation.ReflTransGen.mono ?_ _ _ hBx⟩
    rintro u v ⟨_, ⟨D, hD, rfl⟩, hDu, he | ⟨hp, _, ⟨E, hE, rfl⟩, hEv, hb⟩⟩
    · exact ⟨D, hsub hD.1, hDu, Or.inl he⟩
    · exact ⟨D, hsub hD.1, hDu, Or.inr ⟨hp, E, hsub hE.1, hEv, hb⟩⟩
  obtain ⟨P, w, j, u, hP, hsw, hwj, hjT, hav, hu⟩ :=
    admission_of_counted hv hnc hSS ha hxa hB₀H hrun
  exact ⟨P, w, j, u, hP, hsw, hwj, hjT.trans hjt, hav, hu.trans hjt⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The proposer walk's domain on the line below `x`** (the `hDom` input of the proposer
cover), from `AC.domain_on_line_tree`: the line's viability from a viable top beacon `bx` of `x`'s
root, the top's status clause, and the FULL edges' readiness from an honest slot-`C.slot − 1`
ballot extending `x` (`proposerLine_ready`). The viability of `bx` and the top clause stay
named (FG viability at the proposal's read). -/
theorem proposerDomain_of_viable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g z : Time} (hnet : NetService r g z)
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hgw : g ≤ slotStart r (C.slot - 1)) {a : HeadVote (Fintype.card V)} {ja : Nat}
    (ha : EmittedAt r a ja) (has : a.slot = C.slot - 1) {x : Node}
    (hxa : RunExtends r x a.target) {bx : Beacon (Fintype.card V)}
    (hbx : bx ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node)).viableTree
      (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree)
    (hxb : x.root = bx.root)
    (hTop : x.status ≠ .pending →
      bx ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).viableHeads ∨
      ∃ D ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).viableTree
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree, ChildBinds bx D x.status) :
    ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y x →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree y := by
  set L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
  have hCs : C.slot = (C.slot - 1) + 1 := by omega
  have ht : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * ((C.slot - 1 + 1 : Nat) : Int) := by
    rw [← hCs]
  obtain ⟨-, hchain⟩ := Family.lockSlot_proposalRead r hv ht hC.1
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hchain
  have hRooted : ∀ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree,
      (eraseFrame (Goldilocks.Node.frame L.node)).Anc
        (eraseFrame (Goldilocks.Node.frame L.node)).F B := by
    rintro _ ⟨D, ⟨hD, hFD⟩, rfl⟩
    exact anc_erase (Φ := L.node.fg.toFrame) (Goldilocks.Anc.restrict .refl hFD)
  exact AC.domain_on_line_tree (AC.erase_injOn hr) hRooted hbx hxb
    (proposerLine_ready hv hnc hS hSS hnet hh hC hpos hy hcall hz hgw ha has hxa) hTop

set_option backward.isDefEq.respectTransparency false in
/-- **A high honest block above the proposer's finalized block is viable in the proposer's
frame** (the top-viability input of `proposerDomain_of_viable`), from H's `readLine_viable` at the
proposer's store (the cut before the proposal; `proposalRead_fg_eq_atCut`), moved into the erased
frame (`viableTree_erase`). The line inputs (`LineVotedBy`, `LineKeptBy`), the joint carry step,
and the committee bound at slot `slot(g) + 3` are `readLine_viable`'s. -/
theorem proposerTop_viable (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hVoted : LineVotedBy r B z) (hLine : LineKeptBy r B z) {i : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hiz : r.2.cutTime i ≤ z)
    (hBi : B ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree)
    (hFB : (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    (hHigh : resetHeight r g + 1 ≤
      ((Reads.atCut r (r.2.key C.proposer) i).node.fg.σ B.root).h) :
    eraseBlock B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node)).viableTree
      (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree := by
  set y := r.2.key C.proposer
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg =
      (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i (C.slot - 1)
    rw [show slotStart r (C.slot - 1 + 1) = 4 * r.1.ΔAC * C.slot by
      rw [show C.slot - 1 + 1 = C.slot by omega]; rfl] at h
    exact h
  have hΦ : eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
      (4 * r.1.ΔAC * C.slot)).node) = eraseFrame (Reads.atCut r y i).node.fg.toFrame := by
    change eraseFrame (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg.toFrame = _
    rw [hfg]
  rw [hΦ]
  set st := (Reads.atCut r y i).node.fg
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  have hRoot : Set.InjOn (fun X : Beacon _ => X.root) st.toFrame.tree :=
    fun X hX Y hY h => hcoh.1 hX.1 hY.1 h
  have hFm : st.toFrame.F ∈ st.toFrame.tree :=
    ⟨(Goldilocks.Store.cache_invariants _ _ _ st hr).1, .refl⟩
  have hline := readLine_viable hv hnc hD hB hF hK hVoted hLine hil.le hiz hyi hBi hFB hHigh
  refine viableTree_erase hRoot hFm ⟨hBi, hFB⟩ ?_ ⟨B, ⟨hBi, hFB⟩, rfl⟩ ⟨B, ⟨hBi, hFB⟩, rfl⟩
    (anc_erase (Goldilocks.Anc.restrict .refl hFB)) .refl
  intro B₀ hB₀ hFB₀ hB₀B
  obtain ⟨hB₀t, hFB₀', W, hW, hWv, hB₀W⟩ := hline B₀ hB₀.1.1 hFB₀ hB₀B
  have hFW : st.toFrame.Anc st.toFrame.F W := hFB₀'.trans hB₀W
  have hWt : W ∈ st.toFrame.tree := ⟨hW, Goldilocks.Anc.mono (fun _ h => h.1) hFW⟩
  exact ⟨hB₀, hFB₀', W, ⟨hWt, ⟨W, hWt, rfl⟩⟩, hWv, hB₀W⟩

/-- **A high honest block is above or below the proposer's finalized block** (beacon level).
At the cut `j + 1` before the proposal, the proposer's store's finalized block `F` and a block `P`
held above `H` by an honest node are comparable in the honest tree (Joint's
`castFinalized_comparable`, applied to the proposer's store). When `F` is below `P`, `P`'s target
nodes are in the proposer's frame (`proposerLockInputs_of_carry`'s `hlF`); when `F` is above `P`,
a PENDING node of `P` is below `⟨F, PENDING⟩`, and a FULL or EMPTY node needs `F`'s chain to take
its status. -/
theorem proposerF_comparable_high (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {Q : Lock → Nat → Prop} (hA : AttSourcedByLock r Q H) {P : Beacon (Fintype.card V)}
    {x : V} {k : Nat} (hk : k ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime k))
    (hPx : P ∈ (Reads.atCut r x k).node.fg.tree)
    (hPh : H < ((Reads.atCut r x k).node.fg.σ P.root).h) {y : V} {j : Nat}
    (hj : j < r.2.events.length) (hyh : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root P.root) :
    Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r y (j + 1)).node.fg.F ∨
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F P :=
  castFinalized_comparable hv hnc hf hA hk hx hPx hPh hj hyh
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1 (fun _ h => h) hlines

/-- **A carried node strictly below the proposer's finalized block refines the proposal.** Let
`x` be named by an honest block `P` strictly below the finalized block `F` of the proposer's store
at the cut before the proposal, and let `x` refine a node `z` named by a block of that store above
`F` (e.g. the target of an honest seat's cast in the proposer's frame, carried from `x`). Then
`⟨F, PENDING⟩` refines `z` too, so `x` and `⟨F, PENDING⟩` are comparable; `⟨F, PENDING⟩` below
`x` would put `F` below `P`, so `x` refines `⟨F, PENDING⟩`, status included, and hence the
proposal (`finalized_runExtends_proposal`). The status step of the finalized split
(`proposerF_comparable_high`'s right case). -/
theorem runExtends_proposal_of_below_finalized (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) (hCH : C ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key C.proposer) i) {x : Node} {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r) (hPr : P.root = x.root)
    (hPF : Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r (r.2.key C.proposer) i).node.fg.F)
    (hne : P ≠ (Reads.atCut r (r.2.key C.proposer) i).node.fg.F) {z : Node}
    (hxz : RunExtends r x z) {Z : Beacon (Fintype.card V)}
    (hFZ : (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z) (hZr : Z.root = z.root) :
    RunExtends r x ⟨C.root, .pending⟩ := by
  set y := r.2.key C.proposer
  set st := (Reads.atCut r y i).node.fg
  have hsub : st.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hcut.1 hcut.2
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hFt : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ st hr).1
  have hFH : st.F ∈ HonestBlocks r := hsub hFt
  have hcoh : Goldilocks.Coherent (HonestBlocks r) :=
    ⟨(heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held,
      fun B hB C hC h => (heldBlocks_coherent hv hnc).2 B (honestBlocks_subset_held hB) C
        (honestBlocks_subset_held hC) h⟩
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) := hcoh.1
  have hFz : RunExtends r ⟨st.F.root, .pending⟩ z := by
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hFH
      (Goldilocks.Anc.mono hsub hFZ) z.status
    have hz : z = ⟨Z.root, z.status⟩ := by
      cases z; simp only [Node.mk.injEq, and_true]; exact hZr.symm
    rw [hz]; exact h
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hxz hFz) with h | h
  · exact runExtends_trans h (finalized_runExtends_proposal hv hnc hC hpos hCH hcut)
  · exfalso
    obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
    obtain ⟨P', hP', hP'r, hFP'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hFH hE
    obtain rfl : P' = P := hinj hP' hP (hP'r.trans hPr.symm)
    exact hne (Goldilocks.Anc.antisymm hcoh hPF hFP')

set_option backward.isDefEq.respectTransparency false in
/-- **The proposer walk's domain on a carried line, from the FG attestations** (the `hDom` input
of the proposer cover). At the proposal `C` in a run drained at `u` with `g ≤ ts(C.slot − 1)`,
for a node `x` on a block `b` of the proposer's store above its finalized block and above the
reset height, every honest FG attestation above the reset height naming a block at or below `b`
or at or above a child of `b` binding `x`'s status (`hCst`), and an honest slot-`C.slot − 1`
ballot extending `x`: the line below `x` is in the domain. F2's `viable_line_at_read_erase` gives
the viable top and its status clause; `proposerDomain_of_viable` the rest. -/
theorem proposerDomain_of_read (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hgw : g ≤ slotStart r (C.slot - 1)) {a : HeadVote (Fintype.card V)} {ja : Nat}
    (ha : EmittedAt r a ja) (has : a.slot = C.slot - 1) {x : Node}
    (hxa : RunExtends r x a.target) {b : Beacon (Fintype.card V)} (hbr : b.root = x.root)
    (hCst : ∀ j < i, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i', i' ≤ r.2.events.length → let st := (Reads.atCut r z i').node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C x.status ∧ st.Anc C X)
    (hbk : b ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree)
    (hFb : (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r (r.2.key C.proposer) i).node.fg.σ b.root).h) :
    ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y x →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree y := by
  set y := r.2.key C.proposer
  have hil : i < r.2.events.length := hcall.1
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg =
      (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i (C.slot - 1)
    rw [show slotStart r (C.slot - 1 + 1) = 4 * r.1.ΔAC * C.slot by
      rw [show C.slot - 1 + 1 = C.slot by omega]; rfl] at h
    exact h
  obtain ⟨hbV, hTop⟩ := viable_line_at_read_erase hv hD hil.le (st₀ := x.status) hCst hbk hFb hh
    hfg
  exact proposerDomain_of_viable hv hnc hS hSS hD.2.2.2.1.1 hD.2.2.1 hC hpos hy hcall hz hgw ha
    has hxa hbV hbr.symm (fun _ => hTop)

/-- **`FastLocksComparable` from a refinement of the proposal per high lock.** The composition of
`fastLocksComparable_of_high_carry` with the high-lock carries given directly: every high fast
lock two or more slots old, held at an honest cut before the proposal, has its target refining
`⟨C, PENDING⟩` (by the frame route, `runExtends_of_proposerStatusCover`, when its block is above
the proposer's finalized block, and by `runExtends_proposal_of_below_finalized` otherwise); the
beacon carry is its beacon projection (`anc_of_extends_to`). -/
theorem fastLocksComparable_of_runs (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} {C : Beacon (Fintype.card V)}
    (hCH : C ∈ HonestBlocks r)
    (hFk : CommitteeHonestHalf r (C.slot - ep.k)) (hseed : SeedCarry r H (C.slot - ep.k) C)
    (hnext : NextSlotFastCarry r C)
    (hruns : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        HighAt r H l.target.root → RunExtends r l.target ⟨C.root, .pending⟩) :
    FastLocksComparable r C := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  refine fastLocksComparable_of_high_carry hv hnc hFk hseed
    (olderFastBeaconCarryHigh_iff.mpr fun v n hn hvn hts l hl hf hk h2 hH => ?_)
    (olderFastStatusCarryHigh_iff.mpr fun v n hn hvn hts l hl hf hk h2 _ hH =>
      hruns v n hn hvn hts l hl hf hk h2 hH) hnext
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp (hruns v n hn hvn hts l hl hf hk h2 hH)
  exact anc_of_extends_to (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hCH hE

/-- **A carried high lock target refines the proposal, by the finalized split.** For a lock
target `x` on an honest block `P` held above `H` at an honest cut, the proposer store's finalized
block `F` (at the cut `j + 1` before the proposal) and `P` are comparable
(`proposerF_comparable_high`). If `F` is below `P`, the frame route applies (`hframe`, e.g.
`proposerLockInputs_of_carry` with `proposerStatusCover_of_casts`); if `P` is strictly below `F`,
`x` refines the proposal through `F`, given a node `z` on a store block above `F` that `x` refines
(`runExtends_proposal_of_below_finalized`). -/
theorem lockTarget_runExtends_proposal (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {Q : Lock → Nat → Prop} (hA : AttSourcedByLock r Q H) {i j : Nat} (hij : i = j + 1)
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    {x : Node} {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = x.root)
    {w : V} {k : Nat} (hk : k ≤ r.2.events.length) (hw : r.2.point.HonestAt w (r.2.cutTime k))
    (hPw : P ∈ (Reads.atCut r w k).node.fg.tree)
    (hPh : H < ((Reads.atCut r w k).node.fg.σ P.root).h)
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root P.root)
    (hframe : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F P →
      RunExtends r x ⟨C.root, .pending⟩)
    {z : Node} (hxz : RunExtends r x z) {Z : Beacon (Fintype.card V)}
    (hFZ : (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z) (hZr : Z.root = z.root) :
    RunExtends r x ⟨C.root, .pending⟩ := by
  subst hij
  have hj : j < r.2.events.length := hcut.1
  rcases proposerF_comparable_high hv hnc hf hA hk hw hPw hPh hj hcut.2 hlines with hPF | hFP
  · by_cases hne : P = (Reads.atCut r (r.2.key C.proposer) (j + 1)).node.fg.F
    · exact hframe (hne ▸ .refl)
    · exact runExtends_proposal_of_below_finalized hv hnc hC hpos hCH hcut hP hPr hPF hne hxz
        hFZ hZr
  · exact hframe hFP

set_option backward.isDefEq.respectTransparency false in
/-- **A horizon-honest seat's cast target is above the proposer's finalized block.** At the
proposal `C` of slot `s + 1` (as in `proposerStatusCover_of_casts`), some horizon-honest seat of
slot `s` casts a ballot `a` of slot `s`, emitted by the proposal, whose target is named by a block
of the proposer's store (the cut before the proposal) above that store's finalized block
(`proposer_view_supports_honest_cast`). The witness of `runExtends_proposal_of_below_finalized`. -/
theorem exists_seatTarget_above_F (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {i s : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hF : CommitteeHonestHalf r s)
    (hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
    have h1 : (4 * r.1.ΔAC * s : Time) ≤ 4 * r.1.ΔAC * C.slot := by
      rw [hs]; push_cast; linarith
    have h2 : (4 * r.1.ΔAC * C.slot : Time) ≤ r.2.horizon :=
      (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
    linarith
  have hbad := committeeHonestHalf_iff.mp hF s le_rfl hstart
  obtain ⟨k, hkS, hkh⟩ : ∃ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra hno
    push Not at hno
    have hsub : r.2.sel (.c1 s) ⊆ (r.2.sel (.c1 s)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) :=
      fun k hk => Finset.mem_filter.mpr ⟨hk, hno k hk⟩
    have h1 := Finset.card_le_card hsub
    have hpos : 0 < min (Fintype.card V) ep.headSeats := lt_min
      (Fintype.card_pos_iff.mpr ⟨r.2.key C.proposer⟩) ep.headSeats_pos
    have hbad' : 2 * ((r.2.sel (.c1 s)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats := by convert hbad using 3
    omega
  obtain ⟨a, j, ha, hak, has⟩ := hcast k hkS hkh
  have haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := hak ▸ hkh
  obtain ⟨-, -, Y, hY, hYr⟩ := proposer_view_supports_honest_cast hv hnc hnet hC hs hy hcall hz hrs
    hg ha haH has (hFB a j ha has haH) (hShape a j ha has haH)
  have hjt : r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot := by
    have h := (emittedAt_time hv ha).2
    rw [has] at h
    have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
      rw [hs]; push_cast; ring
    rw [hCs]; linarith
  set y := r.2.key C.proposer
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg =
      (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hΦ : eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
      (4 * r.1.ΔAC * C.slot)).node) = eraseFrame (Reads.atCut r y i).node.fg.toFrame := by
    change eraseFrame (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg.toFrame = _
    rw [hfg]
  rw [hΦ] at hY
  obtain ⟨Y₀, ⟨hY₀, hFY₀⟩, rfl⟩ := hY
  exact ⟨a, j, ha, by omega, hjt, Y₀, hY₀, hFY₀, hYr⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Honest proposals extend the recent fast locks, in a run drained at the proposal's slot.**
`fastLocksComparable_of_runs` with each high fast lock's refinement of the proposal by the
finalized split (`lockTarget_runExtends_proposal`): the frame route
(`proposerLockInputs_of_carry`, `proposerStatusCover_of_casts`,
`runExtends_of_proposerStatusCover`) when the proposer's finalized block is below the target's
block, and `runExtends_proposal_of_below_finalized` through a seat's cast target
(`exists_seatTarget_above_F`) otherwise. The committee bounds and the proposer's restart bound
come from `DrainedAt` (`committeeHonestHalf_of_drained`, `restarts_le_of_healthy`). Per high lock
the inputs left are the target's carry (`hcarry`, e.g. from `lockCarry_of_statusCarry`), the
frame-case domain (`hdom`, e.g. `proposerDomain_of_read`) and the sources' root comparability
(`hlines`, for `castFinalized_comparable`). -/
theorem fastLocksComparable_of_drained_high (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s H : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending))
    {Q : Lock → Nat → Prop} (hA : AttSourcedByLock r Q H)
    (hseed : SeedCarry r H (C.slot - ep.k) C) (hnext : NextSlotFastCarry r C)
    (hlock : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        HighAt r H l.target.root →
        (∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
          r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target) ∧
        (∀ P ∈ HonestBlocks r, P.root = l.target.root →
          (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root)) ∧
        (∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
            (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y l.target →
          AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)))
            (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
            (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)).node))
            (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)).node)).tree y)) :
    FastLocksComparable r C := by
  have hpos : 0 < C.slot := by omega
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hnet := hD.2.2.2.1.1
  have hcall : IsCall r (r.2.key C.proposer) i := Family.tick_isCall hv hC.1
  have hFk := committeeHonestHalf_of_drained hv hD
  have hFs : CommitteeHonestHalf r s := hFk.mono (by have := ep.two_le_k; omega)
  have hgk := gst_le_of_drained hD
  have hk2 := ep.two_le_k
  have hks : C.slot - ep.k ≤ s - 1 := by rw [hs]; omega
  have hg1 : g ≤ 4 * r.1.ΔAC * ((s - 1 : Nat) : Int) := hgk.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hks) (by linarith))
  have hg : g ≤ 4 * r.1.ΔAC * s := hg1.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith))
  have hrs := restarts_le_of_healthy hv hD.2.2.1 hg (r.2.key C.proposer) i
  have hzC : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z := by
    have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
    have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
      rw [hs]; push_cast; ring
    linarith
  have hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s := by
    intro k hk hkh
    have hs1 : 1 ≤ s := by
      have := gstSlot_add_le_of_drained hD
      omega
    exact honest_seat_casts hv hD.2.2.2.2.2 hD.2.2.1.2.1.2 s hs1 hg1 hzC k hk hkh
  obtain ⟨a₀, j₀, ha₀, has₀, hjt₀, Z, hZ, hFZ, hZr⟩ := exists_seatTarget_above_F hv hnc hnet hC hs
    hy hcall hz hrs hg hFs hcast hFB hShape
  refine fastLocksComparable_of_runs hv hnc hCH hFk hseed hnext
    fun v n hn hvn hts l hl hf hk h2 hH => ?_
  obtain ⟨hcarry, hlines, hdom⟩ := hlock v n hn hvn hts l hl hf hk h2 hH
  obtain ⟨w, kw, hkw, hw, P, hPw, hPr, hPh⟩ := highAt_iff.mp hH
  have hPH : P ∈ HonestBlocks r := store_subset_honestBlocks hv hkw hw hPw
  refine lockTarget_runExtends_proposal hv hnc hD.2.2.1.2.1.1 hA hij hC hpos hCH hcut hPH hPr
    hkw hw hPw hPh (hlines P hPH hPr) (fun hFP => ?_) (hcarry a₀ j₀ ha₀ has₀ hjt₀) hFZ hZr
  have hlF : ∀ R ∈ HonestBlocks r, R.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R := by
    intro R hR hRr
    obtain rfl : R = P := hinj hR hPH (hRr.trans hPr.symm)
    exact hFP
  have hLI := proposerLockInputs_of_carry_at hv hnc hnet hC hs hy hcall hz hrs hg hFs hcast hFB
    hShape hn hvn hts hl hlF hcarry (fun _ _ _ _ => hdom)
  obtain ⟨hx, habove, hDom⟩ := proposerLockInputs_iff.mp hLI
  exact runExtends_of_proposerStatusCover hv hnc hC hpos hCH hcut
    (proposerStatusCover_of_casts hv hnc hnet hC hs hy hcall hz hrs hg hFs hcast hFB hShape hx
      (fun a j ha has hjt => habove a j ha (by omega) hjt) hDom)


set_option backward.isDefEq.respectTransparency false in
/-- **Honest proposals extend the recent fast locks, in a run drained at the proposal's slot**
(`fastLocksComparable_of_drained_high` with the seat-target premises discharged).
`fastLocksComparable_of_runs` with each high fast lock's refinement of the proposal by the
finalized split (`lockTarget_runExtends_proposal`): the frame route
(`proposerLockInputs_of_carry`, `proposerStatusCover_of_casts`,
`runExtends_of_proposerStatusCover`) when the proposer's finalized block is below the target's
block, and `runExtends_proposal_of_below_finalized` through a seat's cast target
(`exists_seatTarget_above_F`) otherwise. The committee bounds and the proposer's restart bound
come from `DrainedAt` (`committeeHonestHalf_of_drained`, `restarts_le_of_healthy`). Per high lock
the inputs left are the target's carry (`hcarry`, e.g. from `lockCarry_of_statusCarry`), the
frame-case domain (`hdom`, e.g. `proposerDomain_of_read`) and the sources' root comparability
(`hlines`, for `castFinalized_comparable`). -/
theorem fastLocksComparable_of_drained_at (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s H : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hW : ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root)
    {Q : Lock → Nat → Prop} (hA : AttSourcedByLock r Q H)
    (hseed : SeedCarry r H (C.slot - ep.k) C) (hnext : NextSlotFastCarry r C)
    (hlock : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        HighAt r H l.target.root →
        (∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
          r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target) ∧
        (∀ P ∈ HonestBlocks r, P.root = l.target.root →
          (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root)) ∧
        (∀ b ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, b.root = l.target.root →
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
            (Reads.atCut r (r.2.key C.proposer) i).node.fg.F b →
          ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
            (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y l.target →
          AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)))
            (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
            (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)).node))
            (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)).node)).tree y)) :
    FastLocksComparable r C := by
  have hpos : 0 < C.slot := by omega
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hnet := hD.2.2.2.1.1
  have hcall : IsCall r (r.2.key C.proposer) i := Family.tick_isCall hv hC.1
  have hFk := committeeHonestHalf_of_drained hv hD
  have hFs : CommitteeHonestHalf r s := hFk.mono (by have := ep.two_le_k; omega)
  have hgk := gst_le_of_drained hD
  have hk2 := ep.two_le_k
  have hks : C.slot - ep.k ≤ s - 1 := by rw [hs]; omega
  have hg1 : g ≤ 4 * r.1.ΔAC * ((s - 1 : Nat) : Int) := hgk.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hks) (by linarith))
  have hg : g ≤ 4 * r.1.ΔAC * s := hg1.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith))
  have hrs := restarts_le_of_healthy hv hD.2.2.1 hg (r.2.key C.proposer) i
  have hzC : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z := by
    have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
    have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
      rw [hs]; push_cast; ring
    linarith
  have hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s := by
    intro k hk hkh
    have hs1 : 1 ≤ s := by
      have := gstSlot_add_le_of_drained hD
      omega
    exact honest_seat_casts hv hD.2.2.2.2.2 hD.2.2.1.2.1.2 s hs1 hg1 hzC k hk hkh
  obtain ⟨a₀, j₀, ha₀, has₀, hjt₀, Z, hZ, hFZ, hZr⟩ := hW
  have hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending) :=
    fun a j ha _ _ => honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j ha
  refine fastLocksComparable_of_runs hv hnc hCH hFk hseed hnext
    fun v n hn hvn hts l hl hf hk h2 hH => ?_
  obtain ⟨hcarry, hlines, hdom⟩ := hlock v n hn hvn hts l hl hf hk h2 hH
  obtain ⟨w, kw, hkw, hw, P, hPw, hPr, hPh⟩ := highAt_iff.mp hH
  have hPH : P ∈ HonestBlocks r := store_subset_honestBlocks hv hkw hw hPw
  refine lockTarget_runExtends_proposal hv hnc hD.2.2.1.2.1.1 hA hij hC hpos hCH hcut hPH hPr
    hkw hw hPw hPh (hlines P hPH hPr) (fun hFP => ?_) (hcarry a₀ j₀ ha₀ has₀ hjt₀) hFZ hZr
  have hlF : ∀ R ∈ HonestBlocks r, R.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R := by
    intro R hR hRr
    obtain rfl : R = P := hinj hR hPH (hRr.trans hPr.symm)
    exact hFP
  -- in the frame case the seat targets are above `P`, hence above the proposer's `F`
  have hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B := by
    intro a ja ha has _ B hB hBr
    have hjt : r.2.cutTime (ja + 1) ≤ 4 * r.1.ΔAC * C.slot := by
      have h := (emittedAt_time hv ha).2
      rw [has] at h
      have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
        rw [hs]; push_cast; ring
      rw [hCs]; linarith
    obtain ⟨B0, -, hE⟩ := runExtends_iff.mp (hcarry a ja ha (by omega) hjt)
    have hxe : l.target = ⟨P.root, l.target.status⟩ := by
      cases hlt : l.target; rw [hlt] at hPr; simp only [Node.mk.injEq, and_true]; exact hPr.symm
    rw [hxe] at hE
    obtain ⟨T, hT, hTr, hPT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hPH hE
    obtain rfl : B = T := hinj hB hT (hBr.trans hTr.symm)
    exact hFP.trans hPT
  have hLI := proposerLockInputs_of_carry_at hv hnc hnet hC hs hy hcall hz hrs hg hFs hcast hFB
    hShape hn hvn hts hl hlF hcarry hdom
  obtain ⟨hx, habove, hDom⟩ := proposerLockInputs_iff.mp hLI
  exact runExtends_of_proposerStatusCover hv hnc hC hpos hCH hcut
    (proposerStatusCover_of_casts hv hnc hnet hC hs hy hcall hz hrs hg hFs hcast hFB hShape hx
      (fun a j ha has hjt => habove a j ha (by omega) hjt) hDom)

set_option backward.isDefEq.respectTransparency false in
/-- `fastLocksComparable_of_drained_at` with the per-lock domain asked unconditionally. -/
theorem fastLocksComparable_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s H : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hW : ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root)
    {Q : Lock → Nat → Prop} (hA : AttSourcedByLock r Q H)
    (hseed : SeedCarry r H (C.slot - ep.k) C) (hnext : NextSlotFastCarry r C)
    (hlock : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        HighAt r H l.target.root →
        (∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
          r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target) ∧
        (∀ P ∈ HonestBlocks r, P.root = l.target.root →
          (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root)) ∧
        (∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
            (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y l.target →
          AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)))
            (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
            (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)).node))
            (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)).node)).tree y)) :
    FastLocksComparable r C :=
  fastLocksComparable_of_drained_at hv hnc hD hC hs hij hCH hcut hy hz hW hA hseed hnext
    fun v n hn hvn hts l hl hf hk h2 hH =>
      let ⟨hc, hli, hd⟩ := hlock v n hn hvn hts l hl hf hk h2 hH
      ⟨hc, hli, fun _ _ _ _ => hd⟩

/-- **`AttSourcedByLock` for the high joint locks in a drained run** (`attSourcedByLock_high`
with the high-source floor from `highSourceFloor_of` and the committee bound at `slot(g) + 3`
from Healthy, `committeeHonestHalf_of_healthy_gst`). -/
theorem attSourcedByLock_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) :
    AttSourcedByLock r (HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g))
      (resetHeight r g) :=
  attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD
    (committeeHonestHalf_of_healthy_gst hv hD.2.2.1
      (g_le_floor g _ (by have := r.1.ΔAC_pos; positivity))))

/-- **High joint-lock targets are root-comparable with a high joint lock's target, in a drained
run** (the `hlines` input of `castFinalized_comparable`). For high joint locks `l` and `l'` of
`HighLock (slot(g) + 3) (resetHeight g)`, held by `z`, with `l`'s same-slot deadline within `z`:
across slots, the earlier lock's target is carried (`highCarry_at`, beacon level) to the later
lock's counted honest ballot (`refinedCountedBefore_of_run_horizon`), whose target also extends
the later lock's target, so the two are comparable (`nodesComparable_of_common`); within a slot,
`jointLocks_sameSlot_roots` (with the relays from `NetService`). -/
theorem highLocks_rootsComparable (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {l l' : Lock} {n n' : Nat}
    (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    (hl' : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l' n')
    (hn' : n' ≤ r.2.events.length) (hnz' : r.2.cutTime n' ≤ z)
    (hsz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z) :
    RootsComparable r l'.target.root l.target.root := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set σ := (g / (4 * r.1.ΔAC)).toNat + 3
  have hgσ : g ≤ 4 * r.1.ΔAC * σ := g_le_floor g _ (by positivity)
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  have hBA := highCarry_at hv hnc hD hF (by omega) le_rfl
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hC := refinedCountedBefore_of_run_horizon hv hF
  obtain ⟨hR, a, j, hj, ha, has, hext, -, -⟩ := hC l n (highLock_iff.mp hl).1
  obtain ⟨hR', a', j', hj', ha', has', hext', -, -⟩ := hC l' n' (highLock_iff.mp hl').1
  -- the earlier lock's target is carried to the later lock's counted ballot
  have carry : ∀ {l₁ l₂ : Lock} {n₁ : Nat} {a₂ : HeadVote (Fintype.card V)} {j₂ : Nat},
      HighLock r σ (resetHeight r g) l₁ n₁ → n₁ ≤ r.2.events.length → r.2.cutTime n₁ ≤ z →
      (∃ R ∈ HonestBlocks r, R.root = l₁.target.root) →
      (∃ R ∈ HonestBlocks r, R.root = l₂.target.root) →
      EmittedAt r a₂ j₂ → r.2.cutTime (j₂ + 1) ≤ z → l₁.slot < a₂.slot →
      RunExtends r l₂.target a₂.target → RootsComparable r l₁.target.root l₂.target.root := by
    intro l₁ l₂ n₁ a₂ j₂ h₁ hn₁ hnz₁ hR₁ hR₂ ha₂ hj₂ hlt hext₂
    obtain ⟨R, hRH, hRr, T, -, hTr, hRT⟩ :=
      ballotAbove_iff.mp (hBA l₁ n₁ h₁ hn₁ hnz₁ a₂ j₂ ha₂ hj₂ hlt)
    have h1 : RunExtends r ⟨R.root, .pending⟩ a₂.target := by
      have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hRH hRT a₂.target.status
      have he : a₂.target = ⟨T.root, a₂.target.status⟩ := by
        cases ht : a₂.target; rw [ht] at hTr; simp only [Node.mk.injEq, and_true]; exact hTr.symm
      rw [he]; exact h
    have hc := rootsComparable_of_nodesComparable hv hnc ⟨R, hRH, rfl⟩ hR₂
      (nodesComparable_of_common hv hnc h1 hext₂)
    rw [hRr] at hc
    exact hc
  have hjz : r.2.cutTime (j + 1) ≤ z := (hmono (j + 1) n (by omega) hn).trans hnz
  have hjz' : r.2.cutTime (j' + 1) ≤ z := (hmono (j' + 1) n' (by omega) hn').trans hnz'
  rcases lt_trichotomy l'.slot l.slot with hlt | heq | hgt
  · exact carry hl' hn' hnz' hR' hR ha hjz (has ▸ hlt) hext
  · have hnet := hD.2.2.2.1.1
    exact jointLocks_sameSlot_roots hv hnc (regularRelayed_of_netService hv hnet)
      (optimisticRelayed_of_netService hv hnet) hF (honestEmitsOnce_of_run hv) hgσ
      l' n' l n (highLock_iff.mp hl').1 (highLock_iff.mp hl).1 heq (heq ▸ hsz)
  · rw [rootsComparable_iff]
    intro X hX hXr Y hY hYr
    exact (rootsComparable_iff.mp (carry hl hn hnz hR hR' ha' hjz' (has' ▸ hgt) hext')
      Y hY hYr X hX hXr).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Honest proposals extend the recent fast locks, in a run drained at the proposal's slot,
for the reset family** (`fastLocksComparable_of_drained` at `H := resetHeight g` and the source
family `HighLock (slot(g) + 3) (resetHeight g)`): `AttSourcedByLock` from
`attSourcedByLock_of_drained` and the sources' root comparability from
`highLocks_rootsComparable`. Per high lock the inputs left are its carry and the frame-case
domain. -/
theorem fastLocksComparable_of_drained_reset_at (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hW : ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root)
    (hseed : SeedCarry r (resetHeight r g) (C.slot - ep.k) C) (hnext : NextSlotFastCarry r C)
    (hlock : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        HighAt r (resetHeight r g) l.target.root →
        (∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
          r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target) ∧
        (∀ b ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, b.root = l.target.root →
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
            (Reads.atCut r (r.2.key C.proposer) i).node.fg.F b →
          ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
            (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y l.target →
          AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)))
            (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
            (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)).node))
            (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)).node)).tree y)) :
    FastLocksComparable r C := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  have hgst := gstSlot_add_le_of_drained hD
  rw [toNat_max_ediv g _ (by positivity)] at hgst
  refine fastLocksComparable_of_drained_at hv hnc hD hC hs hij hCH hcut hy hz hW
    (attSourcedByLock_of_drained hv hnc hD) hseed hnext
    fun v n hn hvn hts l hl hf hk h2 hH => ?_
  obtain ⟨hcarry, hdom⟩ := hlock v n hn hvn hts l hl hf hk h2 hH
  refine ⟨hcarry, fun P hP hPr l' n' hn' hl' => ?_, hdom⟩
  have hkk : (Family.params (Reads.atCut r v n)).k = ep.k := rfl
  have hlH : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n :=
    highLock_iff.mpr ⟨jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
      ⟨hn, v, hvn, hl, hf, by omega⟩)), hH⟩
  have hnz : r.2.cutTime n ≤ z := by
    have : r.2.cutTime n < 4 * r.1.ΔAC * C.slot := hts
    linarith
  have hn'z : r.2.cutTime n' ≤ z := by
    have h1 := hmono n' (j + 1) (Nat.le_succ_of_le hn') (by rw [← hij]; exact hil.le)
    have h2 : r.2.cutTime (j + 1) ≤ evtTime r i := by
      rw [← hij]; exact hmono i (i + 1) (Nat.le_succ i) hil
    exact h1.trans (h2.trans hz)
  have hsz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z := by
    have h1 : (4 * r.1.ΔAC * l.slot : Time) + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * C.slot := by
      have : ((l.slot : Int) + 1) ≤ (C.slot : Int) := by
        exact_mod_cast (by omega : l.slot + 1 ≤ C.slot)
      nlinarith
    linarith
  rw [hPr]
  exact highLocks_rootsComparable hv hnc hD hlH hn hnz hl' (by omega) hn'z hsz

set_option backward.isDefEq.respectTransparency false in
/-- `fastLocksComparable_of_drained_reset_at` with the per-lock domain asked unconditionally. -/
theorem fastLocksComparable_of_drained_reset (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hW : ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root)
    (hseed : SeedCarry r (resetHeight r g) (C.slot - ep.k) C) (hnext : NextSlotFastCarry r C)
    (hlock : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        HighAt r (resetHeight r g) l.target.root →
        (∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
          r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target) ∧
        (∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
            (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y l.target →
          AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)))
            (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
            (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)).node))
            (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
              (4 * r.1.ΔAC * C.slot)).node)).tree y)) :
    FastLocksComparable r C :=
  fastLocksComparable_of_drained_reset_at hv hnc hD hC hs hij hCH hcut hy hz hW hseed hnext
    fun v n hn hvn hts l hl hf hk h2 hH =>
      let ⟨hc, hd⟩ := hlock v n hn hvn hts l hl hf hk h2 hH
      ⟨hc, fun _ _ _ _ => hd⟩

end Consensus.EpbsGoldilocks

end
