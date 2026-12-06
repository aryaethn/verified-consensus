module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocksEff
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTargetLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastLive
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotRoots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws

/-! # The deadline cast's stored locks lie below a warm proposal

Item 10's lock-line conjunct of the deadline replay (`DeadlineCastInputsSubset`): every unexpired
lock of the cast witness rooted in the cast frame lies below `⟨Q, PENDING⟩`, for the honest
proposal `Q` of the cast's slot. Stock proves the same bound on the voter's read point
(`read_locks_below_of_earlier_heads_at`, Goldilocks Growing/Healing/Report/FreshVotesAnchor.lean),
splitting current-slot locks from older ones (`current_lock_passage_of_regular_base_primed_at'`,
CurrentLock.lean).

Here a lock of a slot before `Q`'s is carried unchanged in kind and slot from the last cut before
`ts(Q.slot)`, since no read between `ts(Q.slot)` and the deadline writes one
(`locks_carried_since`). -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A confirming read in the first two delays of slot `c` reads slot `c` or later**: an
optimistic read reads its own slot, and a regular read of slot `s` is at `ts(s + 1) + 2Δ`. -/
private theorem read_slot_ge (hv : (epbsSystem ep V).Valid r) {v : V} {n c : Nat}
    (hnl : n < r.2.events.length) {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v n)
    (hk : q.kind = .regular ∨ q.kind = .optimistic) (hlo : slotStart r c ≤ evtTime r n)
    (hhi : evtTime r n < slotStart r c + 2 * r.1.ΔAC) : c ≤ q.slot := by
  by_contra hlc
  have hqt : q.time = evtTime r n := (tally_frame_retained r.2 hv v n hnl q hq).1
  rw [← hqt] at hlo hhi
  have hΔ := r.1.ΔAC_pos
  have hd : (Family.params (Reads.atCut r v n)).Δ = r.1.ΔAC := rfl
  have hlc' : ((q.slot + 1 : Nat) : Int) ≤ (c : Int) := by exact_mod_cast (by omega)
  change 4 * r.1.ΔAC * (c : Int) ≤ q.time at hlo
  change q.time < 4 * r.1.ΔAC * (c : Int) + 2 * r.1.ΔAC at hhi
  have hmul := mul_le_mul_of_nonneg_left hlc' (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
  rcases hk with hk | hk
  · obtain ⟨-, -, -, -, A, hreg, -⟩ := Family.regular_event hv v hq hk
    have hT' := (AC.regTally_iff.mp hreg).1
    simp only [Goldilocks.AC.ACParams.ts, hd] at hT'
    -- `q.time = ts(q.slot + 1) + 2Δ` is either before `ts(c)` or at `ts(c) + 2Δ`
    rcases (show q.slot + 1 < c ∨ q.slot + 1 = c by omega) with hlt | heq
    · have hlt' : ((q.slot + 1 : Nat) : Int) + 1 ≤ (c : Int) := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_left hlt' (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
      push_cast at this hT'
      linarith
    · rw [heq] at hT'
      linarith
  · have h2 := (AC.optTally_iff.mp (Family.optimistic_event hv v hq hk)).2.1
    simp only [Goldilocks.AC.ACParams.ts, hd] at h2
    push_cast at hmul h2
    linarith

/-- **Locks of earlier slots are carried through the first two delays of a slot.** If every event
from cut `n₀` to cut `n` lies in `[ts(c), ts(c) + 2Δ)`, every lock of slot below `c` held by `v`
at cut `n` is a lock held at cut `n₀`, of the same kind and slot, moved down in the store at `n`
(`read_slot_ge`). -/
theorem locks_carried_since (hv : (epbsSystem ep V).Valid r) (v : V) {n₀ c : Nat} :
    ∀ n, n₀ ≤ n → n ≤ r.2.events.length →
      (∀ m, n₀ ≤ m → m < n →
        slotStart r c ≤ evtTime r m ∧ evtTime r m < slotStart r c + 2 * r.1.ΔAC) →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.slot < c →
        ∃ l₀ ∈ (Reads.atCut r v n₀).node.ac.locks, l₀.fast = l.fast ∧ l₀.slot = l.slot ∧
          LocalExtends (Reads.atCut r v n) l.target l₀.target := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ _ l hl _ => ⟨l, hl, rfl, rfl, .refl _⟩
  | succ n hn ih =>
    intro hlen hT l hl hlc
    have hnl : n < r.2.events.length := by omega
    obtain ⟨qs, hqs, hS⟩ := Compat.wMoved_iff.mp (wMoved_atCut_succ (r := r) v (j := n))
    have hgrow : (Reads.atCut r v n).node.fg.tree ⊆ (Reads.atCut r v (n + 1)).node.fg.tree :=
      store_grows_atCut_succ v
    rcases hS l hl with ⟨l₁, h₁, hf₁, hs₁, hx⟩ | ⟨q, hq, hqs', -, ⟨x, hc, -⟩, -, -⟩
    · obtain ⟨l₀, h₀, hf₀, hs₀, hx₀⟩ := ih hnl.le (fun m h1 h2 => hT m h1 (by omega)) l₁ h₁
        (hs₁ ▸ hlc)
      exact ⟨l₀, h₀, hf₀.trans hf₁, hs₀.trans hs₁, hx.trans (hx₀.mono hgrow)⟩
    · obtain ⟨hlo, hhi⟩ := hT n hn (by omega)
      have hk : q.kind = .regular ∨ q.kind = .optimistic := by
        rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
        · exact Or.inl hk
        · exact Or.inr hk
      have := read_slot_ge hv hnl ((mem_talliesAt_of_append hqs).mpr hq) hk hlo hhi
      omega

/-- **The carried older lock.** At a deadline cast of `Q`'s slot, a lock of the witness of slot
below `Q.slot`, unexpired at `Q.slot`, is a lock of the cut before the cast (no read in the cast's
event writes one, `read_slot_ge`), hence one held at the last cut before `ts(Q.slot)` moved down
(`locks_carried_since`), of the same kind and slot, at least `Q.slot - k` (it expires at most `k`
slots after it, `lockExpiry_atCut`). No node at that lock's target root is above `⟨Q, PENDING⟩`:
the root is named by a block held before `ts(Q.slot)`, of slot below `Q.slot`
(`lockSlot_atCut`). -/
private theorem older_cast_lock_carried (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Beacon (Fintype.card V)} (hpos : 0 < Q.slot)
    (hQH : Q ∈ HonestBlocks r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    {A : State (Fintype.card V)} (hCL : CastLocks r y j h A)
    {l : Lock} (hl : l ∈ A.locks) (hexp : Q.slot ≤ l.expiry) (hls : l.slot < Q.slot) :
    ∃ n₀ l₁, n₀ ≤ r.2.events.length ∧ r.2.point.HonestAt y (r.2.cutTime n₀) ∧
      r.2.cutTime n₀ < slotStart r Q.slot ∧ l₁ ∈ (Reads.atCut r y n₀).node.ac.locks ∧
      l₁.fast = l.fast ∧ l₁.slot = l.slot ∧
      Q.slot - (Family.params (Reads.atCut r y n₀)).k ≤ l₁.slot ∧
      RunExtends r l.target l₁.target ∧
      ∀ z : Node, z.root = l₁.target.root → ¬ RunExtends r ⟨Q.root, .pending⟩ z := by
  classical
  have hΔ := r.1.ΔAC_pos
  obtain ⟨e, he, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : evtTime r j = q.time := by
    change r.2.cutTime (j + 1) = q.time
    simpa only [Model.Run.cutTime, he] using het
  have hlo : slotStart r Q.slot ≤ evtTime r j := by rw [hcut, ht]; linarith
  have hhi : evtTime r j < slotStart r Q.slot + 2 * r.1.ΔAC := by rw [hcut, ht]; linarith
  rcases (castLocks_iff.mp hCL).2 l hl with ⟨l₀, hl₀, hs₀, hf₀, he₀, hx₀⟩ |
      ⟨q', hq', hqs', -, ⟨x, hc, -⟩, -, -⟩
  swap
  · have hk : q'.kind = .regular ∨ q'.kind = .optimistic := by
      rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
      · exact Or.inl hk
      · exact Or.inr hk
    have := read_slot_ge hv hjl hq' hk hlo hhi
    omega
  -- the last cut before `ts(Q.slot)`
  let P : Nat → Prop := fun m => ∀ m', m ≤ m' → m' < j → slotStart r Q.slot ≤ evtTime r m'
  have hPj : P j := fun m' h1 h2 => absurd h2 (by omega)
  have hex : ∃ m, P m := ⟨j, hPj⟩
  set n₀ := Nat.find hex with hn₀def
  have hPn₀ : P n₀ := Nat.find_spec hex
  have hn₀j : n₀ ≤ j := Nat.find_min' hex hPj
  have hcut₀ : r.2.cutTime n₀ < slotStart r Q.slot := by
    by_cases h0 : n₀ = 0
    · rw [h0]
      change (0 : Time) < 4 * r.1.ΔAC * (Q.slot : Int)
      have : (1 : Int) ≤ Q.slot := by exact_mod_cast hpos
      nlinarith
    · have hm := Nat.find_min hex (show n₀ - 1 < n₀ by omega)
      simp only [P, not_forall, not_le] at hm
      obtain ⟨m', hm1, hm2, hm3⟩ := hm
      have hm' : m' = n₀ - 1 := by
        by_contra hne
        exact absurd (hPn₀ m' (by omega) hm2) (not_le.mpr hm3)
      have hn₀e : n₀ = (n₀ - 1) + 1 := by omega
      rw [hn₀e]
      change evtTime r (n₀ - 1) < _
      rw [← hm']
      exact hm3
  have hwin : ∀ m, n₀ ≤ m → m < j →
      slotStart r Q.slot ≤ evtTime r m ∧ evtTime r m < slotStart r Q.slot + 2 * r.1.ΔAC :=
    fun m h1 h2 => ⟨hPn₀ m h1 h2, (Family.evtTime_le_evtTime hv h2.le hjl).trans_lt hhi⟩
  obtain ⟨l₁, hl₁, hf₁, hs₁, hx₁⟩ :=
    locks_carried_since hv y j hn₀j hjl.le hwin l₀ hl₀ (hs₀ ▸ hls)
  have hjn₀ : r.2.cutTime n₀ ≤ q.time := by
    rw [← hcut]; exact cutTime_le hv (by omega) hjl
  have hyn₀ : r.2.point.HonestAt y (r.2.cutTime n₀) := fun hf => hy (r.2.faultyAt_mono hjn₀ hf)
  have hn₀l : n₀ ≤ r.2.events.length := by omega
  have hK : Q.slot - (Family.params (Reads.atCut r y n₀)).k ≤ l₁.slot := by
    have h1 := Family.lockExpiry_atCut r y j l₀ hl₀
    have h2 : (Family.params (Reads.atCut r y j)).k = (Family.params (Reads.atCut r y n₀)).k :=
      rfl
    omega
  -- `l.target` lies below `l₁.target`
  have hyj1 : r.2.point.HonestAt y (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt y (evtTime r j); rw [hcut]; exact hy
  have hyj : r.2.point.HonestAt y (r.2.cutTime j) := fun hf =>
    hyj1 (r.2.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hjl) hf)
  have toRun : ∀ k, k ≤ r.2.events.length → r.2.point.HonestAt y (r.2.cutTime k) →
      ∀ {x z : Node}, LocalExtends (Reads.atCut r y k) x z → RunExtends r x z := by
    intro k hk hyk x z hxz
    have hsub := store_subset_honestBlocks hv hk hyk
    exact runExtends_of_local hsub (hsub (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1).1) hxz
  have hll₁ : RunExtends r l.target l₁.target :=
    runExtends_trans (toRun (j + 1) hjl hyj1 hx₀) (toRun j hjl.le hyj hx₁)
  refine ⟨n₀, l₁, hn₀l, hyn₀, hcut₀, hl₁, hf₁.trans hf₀, hs₁.trans hs₀, hK, hll₁, ?_⟩
  -- `⟨Q, PENDING⟩` is not below a node at `l₁.target`'s root, a block of slot below `Q.slot`
  intro z hz h'
  have hcoh := heldBlocks_coherent hv hnc
  have hHsub : HonestBlocks r ⊆ HeldBlocks r := by
    rintro E ⟨v, l, _, _, _, _, _, hE⟩
    exact FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, l, hE⟩
  have hinjH : Set.InjOn Goldilocks.Block.root (HonestBlocks r) :=
    fun X hX Y hY h => hcoh.1 (hHsub hX) (hHsub hY) h
  obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y n₀)).2.2.1 l₁ hl₁
  have hLS := Family.lockSlot_atCut r hv y hn₀l (Q.slot - 1) fun m hm e he _ _ => by
    have h1 : evtTime r m ≤ r.2.cutTime n₀ := cutTime_le hv hm hn₀l
    rw [evtTime_of_getElem he] at h1
    have h2 : (((Q.slot - 1 + 1 : Nat)) : Int) = Q.slot := by
      exact_mod_cast (show Q.slot - 1 + 1 = Q.slot by omega)
    change e.time < 4 * r.1.ΔAC * (((Q.slot - 1 + 1 : Nat)) : Int)
    rw [h2]
    exact h1.trans_lt hcut₀
  have hXs := (AC.lockSlot_iff.mp hLS).1 X hX
  obtain ⟨F0, -, hext⟩ := runExtends_iff.mp h'
  obtain ⟨C, hC, hCr, hQC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinjH hQH hext
  have hXH := store_subset_honestBlocks hv hn₀l hyn₀ hX
  obtain rfl : C = X := hinjH hC hXH (hCr.trans (hz.trans hXr.symm))
  have hle := (Goldilocks.Anc.slot_le hcoh (Goldilocks.Anc.mono hHsub hQC)).1
  omega


/-- **A cast-witness lock of an earlier slot lies below the proposal.** At a deadline
cast of `Q`'s slot, a lock of the witness of slot below `Q.slot`, unexpired at `Q.slot`, is a lock
of the cut before the cast (no read in the cast's event writes one, `read_slot_ge`), hence one
held at the last cut before `ts(Q.slot)` moved down (`locks_carried_since`). There a fast lock is
comparable with `⟨Q, PENDING⟩` (`FastLocksComparable`); a slow lock of slot `Q.slot - 1` is not yet
written (`no_prevSlot_slowLock`), and an older one lies below `⟨Q, PENDING⟩` (`hSlow`, the shape
of `OlderSlowCarry`). Its slot is at least `Q.slot - k` since it expires at most `k` slots after
it (`lockExpiry_atCut`). It is not above `⟨Q, PENDING⟩`: the carried lock's target is named by a
block held before `ts(Q.slot)`, of slot below `Q.slot` (`lockSlot_atCut`). -/
theorem olderCastLock_below (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Beacon (Fintype.card V)} (hpos : 0 < Q.slot)
    (hQH : Q ∈ HonestBlocks r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    {A : State (Fintype.card V)} (hCL : CastLocks r y j h A)
    (hFast : FastLocksComparable r Q)
    (hSlow : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
        Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ Q.slot →
        RunExtends r l.target ⟨Q.root, .pending⟩)
    {l : Lock} (hl : l ∈ A.locks) (hexp : Q.slot ≤ l.expiry) (hls : l.slot < Q.slot) :
    RunExtends r l.target ⟨Q.root, .pending⟩ := by
  obtain ⟨n₀, l₁, hn₀l, hyn₀, hcut₀, hl₁, hf, hs, hK, hll₁, hnot⟩ :=
    older_cast_lock_carried hv hnc hpos hQH hq hh ht hy hCL hl hexp hls
  have hcmp : NodesComparable r ⟨Q.root, .pending⟩ l₁.target := by
    cases hfl : l.fast with
    | true =>
      exact fastLocksComparable_iff.mp hFast y n₀ hn₀l hyn₀ hcut₀ l₁ hl₁ (hf.trans hfl) hK
    | false =>
      by_cases h1 : l₁.slot + 1 = Q.slot
      · exact (no_prevSlot_slowLock hv hn₀l (by linarith [r.1.ΔAC_pos]) hl₁ (hf.trans hfl)
          h1).elim
      · exact nodesComparable_iff.mpr (Or.inr
          (hSlow y n₀ hn₀l hyn₀ hcut₀ l₁ hl₁ (hf.trans hfl) hK (by omega)))
  rcases nodesComparable_iff.mp hcmp with h' | h'
  · exact (hnot _ rfl h').elim
  · exact runExtends_trans hll₁ h'

/-- **A cast-witness lock of an earlier slot lies below the proposal in effect**: its effective
target is below `⟨Q, PENDING⟩`. As `olderCastLock_below`, from the effective fast-lock
comparability (`FastLocksComparableEff`) and the effective older slow carry
(`OlderSlowCarryEff`); the effective target moves down with the raw one
(`effTarget_extends_of_below`). -/
theorem olderCastLock_below_eff (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Beacon (Fintype.card V)} (hpos : 0 < Q.slot)
    (hQH : Q ∈ HonestBlocks r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    {A : State (Fintype.card V)} (hCL : CastLocks r y j h A)
    (hFast : FastLocksComparableEff r Q)
    (hSlow : OlderSlowCarryEff r Q)
    {l : Lock} (hl : l ∈ A.locks) (hexp : Q.slot ≤ l.expiry) (hls : l.slot < Q.slot) :
    RunExtends r (effTarget r l) ⟨Q.root, .pending⟩ := by
  obtain ⟨n₀, l₁, hn₀l, hyn₀, hcut₀, hl₁, hf, hs, hK, hll₁, hnot⟩ :=
    older_cast_lock_carried hv hnc hpos hQH hq hh ht hy hCL hl hexp hls
  have hcmp : NodesComparable r ⟨Q.root, .pending⟩ (effTarget r l₁) := by
    cases hfl : l.fast with
    | true =>
      exact fastLocksComparableEff_iff.mp hFast y n₀ hn₀l hyn₀ hcut₀ l₁ hl₁ (hf.trans hfl) hK
    | false =>
      by_cases h1 : l₁.slot + 1 = Q.slot
      · exact (no_prevSlot_slowLock hv hn₀l (by linarith [r.1.ΔAC_pos]) hl₁ (hf.trans hfl)
          h1).elim
      · exact nodesComparable_iff.mpr (Or.inr
          (olderSlowCarryEff_iff.mp hSlow y n₀ hn₀l hyn₀ hcut₀ l₁ hl₁ (hf.trans hfl) hK (by omega)))
  rcases nodesComparable_iff.mp hcmp with h' | h'
  · exact (hnot _ effTarget_root h').elim
  obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y n₀)).2.2.1 l₁ hl₁
  obtain ⟨F0, hF0, hext⟩ := runExtends_iff.mp hll₁
  obtain ⟨F1, hF1, hext₁⟩ := runExtends_iff.mp h'
  have hXH := store_subset_honestBlocks hv hn₀l hyn₀ hX
  exact runExtends_iff.mpr ⟨F0, hF0, effTarget_extends_of_below hs.symm hext ⟨X, hXH, hXr⟩
    hext₁⟩

open Classical in
/-- **An optimistic confirmation in a read before the deadline cast is below the proposal**,
given that the honest HEADs of `Q`'s slot emitted before event `j` target `⟨Q, PENDING⟩`: the
read's quorum has an honest supporter emitted no later than the read
(`optimistic_supporter_emitted`), whose target is above the confirmation. A supporter emitted
in the read's own event `j` would be the cast's ballot `h` (one ballot per slot and signer),
which the pool `heads` does not hold. -/
private theorem optimistic_confirm_below (hv : (epbsSystem ep V).Valid r)
    {Q : Beacon (Fintype.card V)} {d : Time}
    (hHalf : 2 * ((r.2.sel (.c1 Q.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d).card < min (Fintype.card V) ep.headSeats)
    {y : V} {j₁ j : Nat} (hj₁ : j₁ ≤ j) (hjl₁ : j₁ < r.2.events.length)
    (hjd : r.2.cutTime (j₁ + 1) ≤ d)
    (hy₁ : r.2.point.HonestAt y (r.2.cutTime (j₁ + 1)))
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r y j₁) (hk : q'.kind = .optimistic)
    (hqs : q'.slot = Q.slot) {x : Node}
    (hc : Compat.Confirms (Family.params (Reads.atCut r y j₁)) q' x)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j →
      a.target = ⟨Q.root, .pending⟩)
    (hown : j₁ = j → ∀ a, EmittedAt r a j → a.slot = Q.slot → a ∈ q'.heads.support → False) :
    RunExtends r x ⟨Q.root, .pending⟩ := by
  obtain ⟨hS3, hSm⟩ := optimistic_quorum (r := r) hk hc
  obtain ⟨a, j', hj', ha, has, hxa, hasup, -⟩ := optimistic_supporter_emitted hv hjl₁ hy₁ hq' hk
    hjd (by rw [hqs]; exact hHalf) hS3 hSm
  rcases Nat.lt_or_ge j' j with hlt | hge
  · rw [hcasts a j' ha (has.trans hqs) hlt] at hxa
    exact hxa
  · have h1 : j' = j := by omega
    have h2 : j₁ = j := by omega
    subst h1
    exact (hown h2 a ha (has.trans hqs) hasup).elim

open Classical in
/-- **A cast-witness lock of the proposal's own slot lies below the proposal**, given that the
honest HEADs of `Q`'s slot emitted before the cast's event target `⟨Q, PENDING⟩` (stock's
current-slot passage, `current_lock_write_readPoint_at` with earlier same-slot heads). Before
the deadline such a lock is written by an optimistic read (a regular read of the slot is at the
next slot's `+ 2Δ`), whose confirmation is below the proposal (`optimistic_confirm_below`): for
a lock of the cut before the event through its writing read (`lock_writer_atCut_fast`), for a
read of the event itself directly, with the cast's own ballot outside the witness's pool. -/
theorem sameSlotCastLock_below_at (hv : (epbsSystem ep V).Valid r)
    {Q : Beacon (Fintype.card V)} {d : Time}
    (hHalf : 2 * ((r.2.sel (.c1 Q.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d).card < min (Fintype.card V) ep.headSeats)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hqd : q.time ≤ d)
    {A : State (Fintype.card V)} (hCL : CastLocks r y j h A)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j →
      a.target = ⟨Q.root, .pending⟩)
    {l : Lock} (hl : l ∈ A.locks) (hls : l.slot = Q.slot) :
    RunExtends r l.target ⟨Q.root, .pending⟩ := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨e, he, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : evtTime r j = q.time := by
    change r.2.cutTime (j + 1) = q.time
    simpa only [Model.Run.cutTime, he] using het
  have hjd : ∀ j₁ ≤ j, r.2.cutTime (j₁ + 1) ≤ d := fun j₁ hj₁ =>
    (cutTime_le hv (by omega) hjl).trans ((show r.2.cutTime (j + 1) = q.time from hcut) ▸ hqd)
  have hyj1 : r.2.point.HonestAt y (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt y (evtTime r j); rw [hcut]; exact hy
  have hyj : r.2.point.HonestAt y (r.2.cutTime j) := fun hf =>
    hyj1 (r.2.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hjl) hf)
  have toRun : ∀ k, k ≤ r.2.events.length → r.2.point.HonestAt y (r.2.cutTime k) →
      ∀ {x z : Node}, LocalExtends (Reads.atCut r y k) x z → RunExtends r x z := by
    intro k hk hyk x z hxz
    have hsub := store_subset_honestBlocks hv hk hyk
    exact runExtends_of_local hsub (hsub (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1).1) hxz
  -- a regular read of `Q`'s slot is at `ts(Q.slot + 1) + 2Δ`, after the cast
  have notReg : ∀ {v' j₁} {q' : Tally (Fintype.card V)}, j₁ ≤ j → q' ∈ Reads.talliesAt r v' j₁ →
      q'.kind = .regular → q'.slot = Q.slot → False := by
    intro v' j₁ q' hj₁ hq' hk hqs
    obtain ⟨-, -, -, hqt, A₂, hreg, -⟩ := Family.regular_event hv v' hq' hk
    have hT := (AC.regTally_iff.mp hreg).1
    have hd : (Family.params (Reads.atCut r v' j₁)).Δ = r.1.ΔAC := rfl
    simp only [Goldilocks.AC.ACParams.ts, hd, hqs] at hT
    have hle := Family.evtTime_le_evtTime hv hj₁ hjl
    rw [hcut, ht] at hle
    rw [hT] at hqt
    change 4 * r.1.ΔAC * (((Q.slot + 1 : Nat)) : Int) + 2 * r.1.ΔAC ≤ evtTime r j₁ at hqt
    change evtTime r j₁ ≤ 4 * r.1.ΔAC * (Q.slot : Int) + r.1.ΔAC at hle
    push_cast at hqt
    linarith
  rcases (castLocks_iff.mp hCL).2 l hl with ⟨l₀, hl₀, hs₀, -, -, hx₀⟩ |
      ⟨q', hq', hqs', -, ⟨x, hc, hlx⟩, -, hcnt⟩
  · -- a lock of the cut before the event, through its writing read
    obtain ⟨v', j₁, q', x, hW, -⟩ := lock_writer_atCut hv hjl.le hyj hl₀
    obtain ⟨hjn, hjl₁, hvj, hq', hqs, -, hc, hlx⟩ := writtenBy_iff.mp hW
    have hqs' : q'.slot = Q.slot := hqs.trans (hs₀.trans hls)
    have hk : q'.kind = .optimistic := by
      rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
      · exact (notReg hjn.le hq' hk hqs').elim
      · exact hk
    have hxQ := optimistic_confirm_below hv hHalf hjn.le hjl₁ (hjd _ hjn.le) hvj hq' hk hqs' hc
      hcasts (fun h => by omega)
    exact runExtends_trans (toRun (j + 1) hjl hyj1 hx₀) (runExtends_trans hlx hxQ)
  · -- a read of the cast's own event
    have hk : q'.kind = .optimistic := by
      rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
      · exact (notReg le_rfl hq' hk (hqs'.trans hls)).elim
      · exact hk
    have hown : j = j → ∀ a, EmittedAt r a j → a.slot = Q.slot → a ∈ q'.heads.support →
        False := by
      intro _ a ha has hasup
      obtain ⟨-, u, hu⟩ := hcnt a (Finset.mem_union_right _ hasup)
      have hhE : EmittedAt r h j :=
        emittedAt_iff.mpr ⟨q, emitted_signer_key hv hq hh ▸ hq, hh,
          (emitted_signer_key hv hq hh).symm ▸ hy⟩
      obtain ⟨qa, hqa, hea, -⟩ := emittedAt_iff.mp ha
      have hka : r.2.key a.signer = y :=
        (talliesAt_node hqa e he).symm.trans (talliesAt_node hq e he)
      have hah : a = h := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a h j j ha hhE
        (r.2.key.injective (hka.trans (emitted_signer_key hv hq hh).symm)) (has.trans hs.symm)
      exact (castLocks_iff.mp hCL).1 u (hah ▸ hu)
    exact runExtends_trans (toRun (j + 1) hjl hyj1 hlx)
      (optimistic_confirm_below hv hHalf le_rfl hjl (hjd _ le_rfl) hyj1 hq' hk (hqs'.trans hls) hc
        hcasts hown)

open Classical in
/-- `sameSlotCastLock_below_at` with the faults charged at the horizon. -/
theorem sameSlotCastLock_below (hv : (epbsSystem ep V).Valid r) {Q : Beacon (Fintype.card V)}
    (hHalf : 2 * ((r.2.sel (.c1 Q.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    {A : State (Fintype.card V)} (hCL : CastLocks r y j h A)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j →
      a.target = ⟨Q.root, .pending⟩)
    {l : Lock} (hl : l ∈ A.locks) (hls : l.slot = Q.slot) :
    RunExtends r l.target ⟨Q.root, .pending⟩ := by
  obtain ⟨e, he, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hhor : r.2.cutTime (j + 1) ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j + 1) hjl
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, he] using het
  rw [hcut] at hhor
  exact sameSlotCastLock_below_at hv hHalf hq hh hs ht hy hhor hCL hcasts hl hls

/-- **Named input: a kept demoted lock lies below the proposal.** At an honest deadline cast of
the honest proposal `Q`'s slot, a lock of the post-unlock live set the cast anchor reads, of a
slot before `Q`'s, whose target is not its own effective target (an EMPTY target demoted by
`effTarget`), lies below `⟨Q, PENDING⟩` in the cast frame. Over the pre-cast stored locks the
corresponding claim is false (a late EMPTY child can make the raw EMPTY target domain-valid at
the cast); over the post-unlock set, a kept lock has fewer than half the committee in FULL
conflicts, so `Q` is on its EMPTY side. -/
def KeptDemotedLockBelow (r : (epbsSystem ep V).Run) (Q : Beacon (Fintype.card V)) : Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V))
    (A : State (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
    q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time → Q ∈ q.frame.tree →
    let sp := Family.params (Reads.atCut r y j)
    WalkInput sp q false A → CastLocks r y j h A →
    ∀ k ∈ AC.live sp (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
      (sp.slot q.time - 1)) q.frame q.time, k.slot < Q.slot → effTarget r k ≠ k.target →
      Extends q.frame k.target ⟨Q.root, .pending⟩

theorem keptDemotedLockBelow_iff {Q : Beacon (Fintype.card V)} : KeptDemotedLockBelow r Q ↔
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V))
      (A : State (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time → Q ∈ q.frame.tree →
      let sp := Family.params (Reads.atCut r y j)
      WalkInput sp q false A → CastLocks r y j h A →
      ∀ k ∈ AC.live sp (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
        (sp.slot q.time - 1)) q.frame q.time, k.slot < Q.slot → effTarget r k ≠ k.target →
        Extends q.frame k.target ⟨Q.root, .pending⟩ := Iff.rfl

/-- A post-unlock live lock comes from an unexpired stored lock rooted in the frame, of the same
slot, with its target below that lock's target or below the finalized root's PENDING node. -/
private theorem castLive_source {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {D : Declaration sp.n Node} {batch : Nat} {k : Lock}
    (hk : k ∈ AC.live sp (AC.unlock sp A Φ t D batch) Φ t) :
    ∃ l ∈ A.locks, sp.slot t ≤ l.expiry ∧ (∃ B ∈ Φ.tree, B.root = l.target.root) ∧
      k.slot = l.slot ∧
      (Extends Φ k.target l.target ∨ Extends Φ k.target ⟨Φ.F.root, .pending⟩) := by
  obtain ⟨k₀, hk₀, -, -, hs₀, -, -, -, hkk₀⟩ := AC.mem_live hk
  obtain ⟨k₁, hk₁, hs₁, -, -, hsame, hmove⟩ := AC.unlock_locks hk₀
  obtain ⟨l, hl, he, hr, hs₂, -, -, -, hk₁l⟩ := AC.mem_live hk₁
  refine ⟨l, hl, he, hr, hs₀.trans (hs₁.trans hs₂), ?_⟩
  by_cases hb : batch ≤ k₁.slot
  · rw [hsame hb] at hkk₀; exact Or.inl (hkk₀.trans hk₁l)
  · rcases hmove (by omega) with h | ⟨x, hx, -, hxk, -⟩
    · rw [h] at hkk₀; exact Or.inr hkk₀
    · rw [hx] at hkk₀; exact Or.inl (hkk₀.trans (hxk.trans hk₁l))

/-- The cast frame facts the lock lines use: the slot of the cast, run ancestry moved into the
cast frame (an erased store of honest blocks), the finalized root's PENDING node below the
proposal, and no lock of the witness of a later slot. -/
private theorem cast_frame_facts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Beacon (Fintype.card V)}
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hMem : Q ∈ q.frame.tree) {A : State (Fintype.card V)} (hCL : CastLocks r y j h A) :
    (Family.params (Reads.atCut r y j)).slot q.time = Q.slot ∧
      (∀ a : Node, (∃ C ∈ q.frame.tree, C.root = a.root) → RunExtends r a ⟨Q.root, .pending⟩ →
        Extends q.frame a ⟨Q.root, .pending⟩) ∧
      Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨Q.root, .pending⟩ ∧
      ∀ l ∈ A.locks, l.slot ≤ Q.slot := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨e, he, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : evtTime r j = q.time := by
    change r.2.cutTime (j + 1) = q.time
    simpa only [Model.Run.cutTime, he] using het
  have hyj1 : r.2.point.HonestAt y (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt y (evtTime r j); rw [hcut]; exact hy
  have hspQ : (Family.params (Reads.atCut r y j)).slot q.time = Q.slot := by
    obtain ⟨-, -, -, hsl, -⟩ := walkInput_of_head_cast_locks r hv hq hh
    exact hsl.symm.trans hs
  refine ⟨hspQ, ?_, ?_, ?_⟩
  · intro a ha hrun
    obtain ⟨-, -, -, hfa⟩ := Family.mem_talliesAt hv hq hh
    obtain ⟨st, hst, hT, -, -, hreach⟩ := Family.frameAbove_iff.mp hfa
    have hsubH := store_subset_honestBlocks hv hjl hyj1
    have hcoh := heldBlocks_coherent hv hnc
    have hHsub : HonestBlocks r ⊆ HeldBlocks r := by
      rintro E ⟨v, l, _, _, _, _, _, hE⟩
      exact FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, l, hE⟩
    have hinjH : Set.InjOn Goldilocks.Block.root (HonestBlocks r) :=
      fun X hX Y hY h => hcoh.1 (hHsub hX) (hHsub hY) h
    have hMem' := hMem
    rw [hst] at ha hMem' ⊢
    exact frame_extends_of_runExtends hinjH
      (hreach _ (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1)
      (fun X hX => hsubH (hT X hX)) ha ⟨Q, hMem', rfl⟩ hrun
  · have hFQ := deadline_cast_frame_ok hv hq hh
    have hCastBound : BoundTree q.frame.tree := by
      have hKeep := (tally_frame_retained r.2 hv y j hjl q hq).2
      have hBound := boundTree_erase
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
      exact boundTree_iff.mpr fun C hC D hD => boundTree_iff.mp hBound C (hKeep hC) D (hKeep hD)
    exact anchored_of_bound hFQ.rooted.2 hCastBound ⟨Q, hMem, rfl⟩
  · intro l hl
    have hLS := Family.lockSlot_atCut r hv y hjl.le Q.slot fun m hm e' he' _ _ => by
      have h1 := Family.evtTime_le_evtTime hv hm.le hjl
      rw [evtTime_of_getElem he', hcut, ht] at h1
      change e'.time ≤ 4 * r.1.ΔAC * (Q.slot : Int) + r.1.ΔAC at h1
      push_cast
      linarith
    rcases (castLocks_iff.mp hCL).2 l hl with ⟨l₀, hl₀, hs₀, -⟩ |
        ⟨q', hq', hqs', -, ⟨x, hc, -⟩, -, -⟩
    · exact hs₀ ▸ ((AC.lockSlot_iff.mp hLS).2 l₀ hl₀).1
    · rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
      · obtain ⟨-, -, -, hqt, A₂, hreg, -⟩ := Family.regular_event hv y hq' hk
        have hT := (AC.regTally_iff.mp hreg).1
        have hd : (Family.params (Reads.atCut r y j)).Δ = r.1.ΔAC := rfl
        simp only [Goldilocks.AC.ACParams.ts, hd] at hT
        rw [hT] at hqt
        change _ ≤ evtTime r j at hqt
        rw [hcut, ht] at hqt
        change _ ≤ 4 * r.1.ΔAC * (Q.slot : Int) + r.1.ΔAC at hqt
        by_contra hgt
        have h' : ((Q.slot : Nat) : Int) + 1 ≤ ((q'.slot + 1 : Nat) : Int) := by
          exact_mod_cast (by omega)
        have := mul_le_mul_of_nonneg_left h' (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
        push_cast at this hqt
        linarith
      · exact hqs' ▸ (optimistic_slot_le_cast hv hq hh hq' hk).trans hspQ.le

open Classical in
/-- **Item 10's lock lines** (`DeadlineCastInputsSubset`): at an honest deadline cast of the
honest proposal `Q`'s slot, every lock of the post-unlock live set the cast anchor reads lies
below `⟨Q, PENDING⟩` in the cast frame (`CastLiveBelow`). Each comes from an unexpired stored
lock `l` of the same slot, with its target below `l`'s or below the finalized root. For `l` of
`Q`'s slot, `l`'s target is below the proposal (`sameSlotCastLock_below`); for an earlier slot,
`l`'s effective target is (`olderCastLock_below_eff`), hence the live lock's effective target
(`effTarget_extends_of_below`), which is its target unless it is a demoted EMPTY target, kept
below the proposal by the named input `KeptDemotedLockBelow`. -/
theorem castLockLines (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    (hHalf : 2 * ((r.2.sel (.c1 Q.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hMem : Q ∈ q.frame.tree) {A : State (Fintype.card V)}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A) (hCL : CastLocks r y j h A)
    (hFast : FastLocksComparableEff r Q)
    (hSlow : OlderSlowCarryEff r Q)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j →
      a.target = ⟨Q.root, .pending⟩)
    (hKept : KeptDemotedLockBelow r Q) :
    CastLiveBelow (sp := Family.params (Reads.atCut r y j)) A q ⟨Q.root, .pending⟩ := by
  refine castLiveBelow_iff.mpr fun k hk => ?_
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
  obtain ⟨hspQ, toFrame, hFQ, hle⟩ := cast_frame_facts hv hnc hq hh hs ht hy hMem hCL
  obtain ⟨l, hl, hexp, hroot, hkl, hline | hF⟩ := castLive_source hk
  swap
  · exact hF.trans hFQ
  rcases (hle l hl).lt_or_eq with hlt | heq
  · have heff := olderCastLock_below_eff hv hnc hpos hQH hq hh ht hy hCL hFast hSlow hl
      (hspQ ▸ hexp) hlt
    have hroot' : ∃ C ∈ q.frame.tree, C.root = (effTarget r l).root := by
      rw [effTarget_root]; exact hroot
    have hk' := effTarget_extends_of_below hkl hline hroot (toFrame _ hroot' heff)
    by_cases he : effTarget r k = k.target
    · rw [he] at hk'; exact hk'
    · exact keptDemotedLockBelow_iff.mp hKept y j q h A hq hh hs ht hy hMem hA hCL k hk
        (hkl ▸ hlt) he
  · exact hline.trans (toFrame _ hroot
      (sameSlotCastLock_below hv hHalf hq hh hs ht hy hCL hcasts hl heq))

/-- **`KeptDemotedLockBelow` from raw fast-lock comparability**: with `FastLocksComparable` an
earlier-slot stored lock's raw target is below the proposal (`olderCastLock_below`), and so is
every live lock below it. -/
theorem keptDemotedLockBelow_of_raw (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot) (hFast : FastLocksComparable r Q)
    (hSlow : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
        Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ Q.slot →
        RunExtends r l.target ⟨Q.root, .pending⟩) :
    KeptDemotedLockBelow r Q := by
  rw [keptDemotedLockBelow_iff]
  intro y j q h A hq hh hs ht hy hMem _ _ hCL k hk hks _
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
  obtain ⟨hspQ, toFrame, hFQ, -⟩ := cast_frame_facts hv hnc hq hh hs ht hy hMem hCL
  obtain ⟨l, hl, hexp, hroot, hkl, hline | hF⟩ := castLive_source hk
  · exact hline.trans (toFrame _ hroot (olderCastLock_below hv hnc hpos hQH hq hh ht hy hCL
      hFast hSlow hl (hspQ ▸ hexp) (hkl ▸ hks)))
  · exact hF.trans hFQ

open Classical in
/-- **Item 10's lock lines from raw comparability** (the Sleepy form of `castLockLines`): with
raw `FastLocksComparable` and the raw older slow carry, every earlier-slot stored lock's raw
target is below the proposal (`olderCastLock_below`), so every live lock below it is; a lock of
`Q`'s slot is below it by `sameSlotCastLock_below_at`, whose fault charge `hHalf` is at any time
`d` after the cast. No effective targets and no `KeptDemotedLockBelow` enter. -/
theorem castLockLines_raw (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {d : Time}
    (hHalf : 2 * ((r.2.sel (.c1 Q.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d).card < min (Fintype.card V) ep.headSeats)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hqd : q.time ≤ d) (hMem : Q ∈ q.frame.tree) {A : State (Fintype.card V)}
    (hCL : CastLocks r y j h A)
    (hFast : FastLocksComparable r Q)
    (hSlow : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
        Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ Q.slot →
        RunExtends r l.target ⟨Q.root, .pending⟩)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j →
      a.target = ⟨Q.root, .pending⟩) :
    CastLiveBelow (sp := Family.params (Reads.atCut r y j)) A q ⟨Q.root, .pending⟩ := by
  refine castLiveBelow_iff.mpr fun k hk => ?_
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
  obtain ⟨hspQ, toFrame, hFQ, hle⟩ := cast_frame_facts hv hnc hq hh hs ht hy hMem hCL
  obtain ⟨l, hl, hexp, hroot, hkl, hline | hF⟩ := castLive_source hk
  swap
  · exact hF.trans hFQ
  rcases (hle l hl).lt_or_eq with hlt | heq
  · exact hline.trans (toFrame _ hroot (olderCastLock_below hv hnc hpos hQH hq hh ht hy hCL
      hFast hSlow hl (hspQ ▸ hexp) hlt))
  · exact hline.trans (toFrame _ hroot
      (sameSlotCastLock_below_at hv hHalf hq hh hs ht hy hqd hCL hcasts hl heq))

end Consensus.EpbsGoldilocks

end
