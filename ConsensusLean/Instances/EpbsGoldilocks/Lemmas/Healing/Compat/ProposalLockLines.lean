module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SharedViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotRoots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotTick
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # High joint locks held by a deadline cast are comparable with the proposal

The lock-lines input of item 5b (`attTargets_comparable_of_lockLines`): for an honest proposal in
a run drained at its slot, every high joint lock held at a cut up to the deadline cast of its slot
has its target root-comparable with the proposal (`lockLines_of_drained`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **High joint locks held by a deadline cast are root-comparable with the proposal**
(`hlines(B)` of `attTargets_comparable_of_lockLines`, the widened `FastLocksComparable`). For an
honest proposal `C` in a run drained at its slot, every high joint lock held at a cut up to
`ts(C.slot) + Δ` has its target root-comparable with `C`: two or more slots old by
`runExtends_proposal_of_highLock`, and younger by the named input `hnext`, the next-slot carry
over the same cuts at the block level (`NextSlotFastCarry` widened to the cast, root
comparability only; a lock of `C`'s own slot is not yet written there). -/
theorem lockLines_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} {N : Nat} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hcz : slotStart r C.slot + r.1.ΔAC ≤ z)
    (hnext : ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n → n ≤ N →
      n ≤ r.2.events.length → r.2.cutTime n ≤ slotStart r C.slot + r.1.ΔAC →
      C.slot ≤ l.slot + 1 → RootsComparable r l.target.root C.root) :
    ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n → n ≤ N →
      n ≤ r.2.events.length → r.2.cutTime n ≤ slotStart r C.slot + r.1.ΔAC →
      RootsComparable r l.target.root C.root := by
  intro l n hl hN hn hnt
  have hx : ∃ R ∈ HonestBlocks r, R.root = l.target.root := by
    obtain ⟨x, k, hk, hxk, X, hX, hXr, -⟩ := highAt_iff.mp (highLock_iff.mp hl).2
    exact ⟨X, store_subset_honestBlocks hv hk hxk hX, hXr⟩
  by_cases h2 : l.slot + 2 ≤ C.slot
  · exact rootsComparable_of_runExtends hv hnc hx
      (runExtends_proposal_of_highLock hv hnc hD hAdm hC hs hij hCH hcut hy hz
        (seatTarget_above_F hv hnc hD hC hs hy hz) hl hn
        (hnt.trans hcz) h2)
  · exact hnext l n hl hN hn hnt (by omega)

/-- **A previous-slot fast lock of an attest-duty state after the slot start is on the proposal's
line**, at root level. The state is `Moved` from the cut before the tick (`moved_step`): a carried
lock moved down from a lock of that cut, which `nextSlotFastRootsComparable_upto` covers; no lock
of slot `C.slot - 1` is written at a tick in `[ts(C.slot), ts(C.slot) + Δ]` (`WriteKind`). -/
theorem tickPre_prevSlot_roots (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {C : Beacon (Fintype.card V)}
    (hCH : C ∈ HonestBlocks r) (hnextC : NextSlotFastCarry r C) {v : V} {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true)
    {pre post : List Duty} (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    (hvt : r.2.point.HonestAt v t) (hlate : slotStart r C.slot ≤ t)
    (htC : t ≤ slotStart r C.slot + r.1.ΔAC) {l : Lock}
    (hl : l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks) (hf : l.fast = true)
    (hls : l.slot + 1 = C.slot) : RootsComparable r l.target.root C.root := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
  have h0 : 0 ≤ t := by
    have h := evtTime_nonneg hv j
    rw [evtTime_of_getElem he] at h
    exact h
  obtain ⟨⟨hM, -, -⟩, -, -⟩ := Family.nodeStepOn_tickPre r (Compat.moved_step r _ h0 _) v
    he hw rfl hds ⟨Compat.moved_refl (Family.nodeChain_atCut r v j), Compat.grows_refl _,
      Compat.stamp_iff.mpr fun e he => Or.inl he⟩
  have hgrow := (Compat.grows_iff.mp (Family.nodeStepOn_tickPost r
    (Compat.grows_step _ _ fun _ => True) v he hw trivial hds (Compat.grows_refl _))).2
  have hcs : (C.slot : Int) = l.slot + 1 := by exact_mod_cast hls.symm
  rcases Compat.moved_iff.mp hM l hl hf with
    ⟨l₀, hl₀, hf₀, hs₀, R, hR, hRr, R₀, hR₀, hR₀r, hRR₀⟩ | ⟨-, hW⟩
  · have hjt : r.2.cutTime j ≤ t := hte ▸ cutTime_le hv (Nat.le_succ j) hj
    have ih := nextSlotFastRootsComparable_upto hv hnc hCH hnextC v j hj.le
      (honestAt_of_le hjt hvt) (hjt.trans htC) l₀ hl₀ hf₀ (hs₀ ▸ hls)
    have hsub : (Family.tickPre r v j t pre).1.st.node.fg.tree ⊆
        FGProjection.RunCuts.HeldBlocks r :=
      fun X hX => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, j + 1, hgrow hX⟩
    have hRR₀' := Goldilocks.Anc.mono hsub hRR₀
    refine rootsComparable_iff.mpr fun X hX hXr Y hY hYr => ?_
    obtain rfl : X = R := hcoh.1 hX (hsub hR) (hXr.trans hRr.symm)
    rcases rootsComparable_iff.mp ih R₀ (hsub hR₀) hR₀r Y hY hYr with h | h
    · exact Or.inl (hRR₀'.trans h)
    · exact Goldilocks.Anc.total hcoh hRR₀' h
  · exfalso
    rcases Compat.writeKind_iff.mp hW with hT | ⟨hT, -⟩
    · change 4 * r.1.ΔAC * (C.slot : Int) ≤ t at hlate
      rw [hcs] at hlate
      linarith
    · change t ≤ 4 * r.1.ΔAC * (C.slot : Int) + r.1.ΔAC at htC
      rw [hcs] at htC
      linarith

open Classical in
/-- **A joint lock of the proposal's slot held by the deadline cast is on the proposal's line**,
for both kinds of joint lock (`sameSlotLock_roots` from its writing read, `jointLock_writer_fast`):
the writing read is optimistic, since a regular read of that slot is at `ts(C.slot + 1) + 2Δ`, and
its quorum holds an honest ballot of the slot emitted before the lock's cut, which targets
`⟨C, PENDING⟩` by `hcasts`. -/
theorem sameSlotJointLock_roots (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {C : Beacon (Fintype.card V)}
    (hC : C ∈ HonestBlocks r)
    (hHalf : 2 * ((r.2.sel (.c1 C.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {σ : Nat} {l : Lock} {n : Nat} (hl : JointLock r σ l n) (hn : n ≤ r.2.events.length)
    (hb : r.2.cutTime n ≤ slotStart r C.slot + r.1.ΔAC)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = C.slot → ja < n →
      a.target = ⟨C.root, .pending⟩)
    (hs : l.slot = C.slot) : RootsComparable r l.target.root C.root := by
  obtain ⟨v', j, q, x, hW, -, -⟩ := jointLock_writer_fast hv hl
  obtain ⟨hjn, hjl, hvj, hq, hqs, -, hc, hlx⟩ := writtenBy_iff.mp hW
  have hk : q.kind = .optimistic := by
    rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
    · exfalso
      obtain ⟨-, -, -, hqt, A, hreg, -⟩ := Family.regular_event hv v' hq hk
      have hT := (AC.regTally_iff.mp hreg).1
      have hd : (Family.params (Reads.atCut r v' j)).Δ = r.1.ΔAC := rfl
      simp only [Goldilocks.AC.ACParams.ts, hd, hqs, hs] at hT
      have hle := cutTime_le hv (show j + 1 ≤ n by omega) hn
      change q.time ≤ r.2.cutTime (j + 1) at hqt
      change r.2.cutTime n ≤ 4 * r.1.ΔAC * (C.slot : Int) + r.1.ΔAC at hb
      rw [hT] at hqt
      have hΔ := r.1.ΔAC_pos
      push_cast at hqt
      linarith
    · exact hk
  obtain ⟨hS, hm⟩ := optimistic_quorum (r := r) hk hc
  have hhor : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
    exact (hv.in_horizon _ (List.getElem_mem _)).2
  obtain ⟨a, j', hj', ha, has, hxa, -, -⟩ := optimistic_supporter_emitted hv hjl hvj hq hk hhor
    (by rw [hqs, hs]; exact hHalf) hS hm
  have hat := hcasts a j' ha (has.trans (hqs.trans hs)) (by omega)
  rw [hat] at hxa
  have hlC := runExtends_trans hlx hxa
  obtain ⟨R, hR, hRr⟩ : ∃ R ∈ HonestBlocks r, R.root = l.target.root := by
    obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hlC
    exact root_of_extends_left (Φ := ⟨HonestBlocks r, B0, ∅⟩) ⟨C, hC, rfl⟩ hE
  exact rootsComparable_of_runExtends hv hnc ⟨R, hR, hRr⟩ hlC

/-- **The young high locks' lines from their parts** (the `hnext` input of
`lockLines_of_drained`). A high joint lock held at a cut up to `ts(C.slot) + Δ` has slot at most
`C.slot` (`jointLock_slot_le_of_cutTime`). Of slot `C.slot - 1`: a held fast lock by
`nextSlotFastRootsComparable_upto`, an attest-duty lock at a tick from `ts(C.slot)` by
`tickPre_prevSlot_roots`, and one at an earlier tick by the named input `htick`. Of slot `C.slot`:
the named input `hsame`. -/
theorem youngLockLines_of_parts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time} {C : Beacon (Fintype.card V)} {N : Nat}
    (hCH : C ∈ HonestBlocks r) (hnextC : NextSlotFastCarry r C)
    (htick : ∀ (v : V) (j : Nat) (t : Time) (pre post : List Duty),
      r.2.events[j]? = some (.tick v t) → r.1.awake v t = true →
      (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post →
      r.2.point.HonestAt v t → t < slotStart r C.slot →
      ∀ l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks, l.fast = true →
        l.slot + 1 = C.slot → RootsComparable r l.target.root C.root)
    (hsame : ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n → n ≤ N →
      n ≤ r.2.events.length → r.2.cutTime n ≤ slotStart r C.slot + r.1.ΔAC →
      l.slot = C.slot → RootsComparable r l.target.root C.root) :
    ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n → n ≤ N →
      n ≤ r.2.events.length → r.2.cutTime n ≤ slotStart r C.slot + r.1.ΔAC →
      C.slot ≤ l.slot + 1 → RootsComparable r l.target.root C.root := by
  intro l n hl hN hn hnt hyoung
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hle : l.slot ≤ C.slot := jointLock_slot_le_of_cutTime hv (highLock_iff.mp hl).1 hn (by
    change r.2.cutTime n ≤ 4 * r.1.ΔAC * (C.slot : Int) + r.1.ΔAC at hnt
    push_cast
    linarith)
  rcases (show l.slot = C.slot ∨ l.slot + 1 = C.slot by omega) with heq | hls
  · exact hsame l n hl hN hn hnt heq
  rcases jointLock_iff.mp (highLock_iff.mp hl).1 with h | ⟨v, j, t, pre, post, rfl, he, hw, hds,
    hvt, hlk, hf, -⟩
  · obtain ⟨-, v, hvn, hlk, hf, -⟩ := honestFastLock_iff.mp h
    exact nextSlotFastRootsComparable_upto hv hnc hCH hnextC v n hn hvn hnt l hlk hf hls
  · have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    by_cases hlate : slotStart r C.slot ≤ t
    · exact tickPre_prevSlot_roots hv hnc hCH hnextC he hw hds hvt hlate (hte ▸ hnt) hlk hf hls
    · exact htick v j t pre post he hw hds hvt (lt_of_not_ge hlate) l hlk hf hls

/-- **Item 5b in a run drained at the proposal's slot**: the proposal's parent is a viable head of
every honest deadline cast of its slot, from `parentViable_of_cast_parentHigh` with
`AttSourcedByLock` from `attSourcedByLock_of_drained` and the lock lines from
`lockLines_of_drained` and `youngLockLines_of_parts`, with `NextSlotFastCarry` from
`nextSlotFastCarry_of_drained` and the parent's height from `parent_highAnchor_of_drained`, for
a run drained at the proposal's slot or before, `htick` from `tickPre_prevSlot_roots_early`, and
`hsame` from `sameSlotJointLock_roots`. Named input: `hcasts`, every honest ballot of the
proposal's slot emitted before this cast targets the proposal (the replay's conclusion at
earlier casts). -/
theorem parentViable_of_cast_drained [Nonempty V] {g aR z : Time} (hH : HealthyRun r g)
    {i₀ s u : Nat} {B : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR u z)
    (hu : u ≤ B.slot)
    {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hB : HonestProposal r (i₀ + 1) B) (hs : B.slot = s + 1) (hBH : B ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key B.proposer) (i₀ + 1))
    (hpy : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r (i₀ + 1)))
    (hcz : slotStart r B.slot + r.1.ΔAC ≤ z)
    {y : V} {j : Nat}
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hhs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hBq : B ∈ q.frame.tree) :
    ∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads := by
  have hv := hH.1.1
  have hnc := hH.1.2
  have hDB : DrainedAt ep r g aR B.slot z := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
    refine ⟨h1, h2.trans ?_, h3, h4, h5.trans (by omega), h6⟩
    have : (u : Int) ≤ B.slot := by exact_mod_cast (by omega : u ≤ B.slot)
    nlinarith [r.1.ΔAC_pos]
  have hz : evtTime r (i₀ + 1) ≤ z := by
    rw [Proposed.evtTime_eq_slotStart hB.1]
    linarith [r.1.ΔAC_pos]
  have hnextC := nextSlotFastCarry_of_drained hv hnc hDB hAdm hB.1 hs rfl hBH hcut hpy hz
  have htick := tickPre_prevSlot_roots_early hv hnc hDB hAdm hB.1 hs rfl hBH hcut hpy hz
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hcutj : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, hevj] using hevt
  have hHalf := committeeHonestHalf_iff.mp (committeeHonestHalf_of_drained hv hDB) B.slot
    (Nat.sub_le _ _) (by
      have := hD.2.2.2.2.2
      change 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC ≤ z at hcz
      linarith [r.1.ΔAC_pos])
  have hsame : ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      n ≤ j → n ≤ r.2.events.length → r.2.cutTime n ≤ slotStart r B.slot + r.1.ΔAC →
      l.slot = B.slot → RootsComparable r l.target.root B.root :=
    fun l n hl hN hn hnt hls => sameSlotJointLock_roots hv hnc hBH hHalf (highLock_iff.mp hl).1
      hn hnt (fun a ja ha has hja => hcasts a ja ha has (by omega)) hls
  have hlines := lockLines_of_drained hv hnc hDB hAdm hB.1 hs rfl hBH hcut hpy hz hcz
    (youngLockLines_of_parts hv hnc hBH hnextC htick hsame)
  intro R hRq hpar
  obtain ⟨R0, hR0, rfl⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hRq
  have hR0e : eraseBlock R0 = R0 := by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp ((Family.store_header_retained r y (j + 1) R0).mp hR0)
    have h' := ((Family.headers_iff _).mp (Family.headers_atCut r y (j + 1)) e' he').2.1
    obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, ev'⟩⟩, _⟩ := e'
    change ev' = [] at h'
    subst h'
    rfl
  rw [hR0e] at hRq hpar ⊢
  have hR0H : R0 ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hjl (hcutj ▸ hy) hR0
  obtain ⟨X, hXH, hXh, hXR⟩ :=
    parent_highAnchor_of_drained hv hnc hD hAdm hB hu (by linarith [r.1.ΔAC_pos]) hR0H hpar
  refine parentViable_of_cast_lockLines hH (attSourcedByLock_of_drained hv hnc hDB) hBH hq hh hhs
    hy hBq (fun k hk l hl => hlines l (k + 1) hl (by omega) (by omega) ?_) R0 hRq hpar
    (height_lt_of_highAnchor hv hnc hXH hXh hXR hR0)
  rw [← ht, ← hcutj]
  exact cutTime_le hv (by omega) (by omega)

end Consensus.EpbsGoldilocks

end
