module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastBeacon
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Lemmas.Model.Laws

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

end Consensus.EpbsGoldilocks

end
