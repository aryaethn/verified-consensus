module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws

/-! # The previous slot's fast locks up to the cast, at root level

`NextSlotFastCarry` compares the fast locks of slot `C.slot - 1` held before `ts(C.slot)` with
the proposal `C`. Up to the deadline cast `ts(C.slot) + Δ` no new lock of that slot is written
(an optimistic write of a slot is in it, a regular write is at the next slot's `+ 2Δ`,
`Compat.WriteKind`), and a carried lock only moves down to a store ancestor of the same slot.
Block-level comparability with `C` survives such a move, since the ancestors of a block form a
line; refined comparability need not. -/

public section

namespace Consensus.EpbsGoldilocks

open Model FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- One event's fast locks against the state before it (`OnCarrier`'s step, kept with its write
kind). -/
private theorem moved_atCut_succ' (hv : (epbsSystem ep V).Valid r) (v : V) {j : Nat}
    (hj : j < r.2.events.length) :
    Compat.Moved r (Reads.atCut r v j) (r.2.cutTime (j + 1)) (Reads.atCut r v (j + 1)) := by
  have hc0 := Family.nodeChain_atCut r v j
  by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
  · obtain ⟨t, he⟩ := hr
    obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
    refine Compat.moved_iff.mpr fun l hl hf => ?_
    rw [hn] at hl ⊢
    obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp hc0).2.2.1 l hl
    exact Or.inl ⟨l, hl, hf, rfl, X, hX, hXr, X, hX, hXr, .refl⟩
  · have hmem : 0 ≤ r.2.cutTime (j + 1) ∧ r.2.cutTime (j + 1) ≤ r.2.horizon := by
      have hv' : r.2.ExecutionValid := hv
      simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj]
      exact hv'.in_horizon _ (List.getElem_mem hj)
    have h := Family.nodeStepOn_succ_exact r hv
      (Compat.moved_step r _ hmem.1 _) v j ?_ (fun t h => hr ⟨t, h⟩)
      ⟨Compat.moved_refl hc0, Compat.grows_refl _, Compat.stamp_iff.mpr fun e he => Or.inl he⟩
    · exact h.1
    · intro e he _
      simp only [Model.Run.cutTime, he]

/-- Refined comparability with a proposal's PENDING node gives root-level comparability. -/
private theorem roots_of_nodes (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {C : Beacon (Fintype.card V)}
    (hC : C ∈ HonestBlocks r) {x : Node} (h : NodesComparable r ⟨C.root, .pending⟩ x) :
    RootsComparable r x.root C.root := by
  have hcoh := heldBlocks_coherent hv hnc
  have hHsub : HonestBlocks r ⊆ HeldBlocks r := by
    rintro E ⟨v, l, _, _, _, _, _, hE⟩
    exact mem_heldBlocks.mpr ⟨v, l, hE⟩
  have hinjH : Set.InjOn Goldilocks.Block.root (HonestBlocks r) :=
    fun X hX Y hY h => hcoh.1 (hHsub hX) (hHsub hY) h
  refine rootsComparable_iff.mpr fun X hX hXr Y hY hYr => ?_
  obtain rfl : Y = C := hcoh.1 hY (hHsub hC) hYr
  rcases nodesComparable_iff.mp h with ⟨B, -, hext⟩ | ⟨B, -, hext⟩
  · obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hinjH hC hext
    obtain rfl : X = D := hcoh.1 hX (hHsub hD) (hXr.trans hDr.symm)
    exact Or.inr (Goldilocks.Anc.mono hHsub hCD)
  · obtain ⟨D, hD, hDr⟩ := root_of_extends_left (Φ := ⟨HonestBlocks r, B, ∅⟩) ⟨Y, hC, rfl⟩ hext
    have hext' : Extends ⟨HonestBlocks r, B, ∅⟩ ⟨D.root, x.status⟩ ⟨Y.root, .pending⟩ := by
      rw [hDr]; exact hext
    obtain ⟨E, hE, hEr, hDE⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hinjH hD hext'
    obtain rfl : E = Y := hinjH hE hC hEr
    obtain rfl : X = D := hcoh.1 hX (hHsub hD) (hXr.trans hDr.symm)
    exact Or.inl (Goldilocks.Anc.mono hHsub hDE)

/-- **The previous slot's fast locks are on the proposal's line up to the cast**, at root level:
from `NextSlotFastCarry` before `ts(C.slot)`, through the events up to `ts(C.slot) + Δ`, which
write no lock of slot `C.slot - 1` and only move such locks down to store ancestors. -/
theorem nextSlotFastRootsComparable_upto (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {C : Beacon (Fintype.card V)}
    (hC : C ∈ HonestBlocks r) (hnext : NextSlotFastCarry r C) :
    ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n ≤ slotStart r C.slot + r.1.ΔAC →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → l.slot + 1 = C.slot →
        RootsComparable r l.target.root C.root := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hHsub : HonestBlocks r ⊆ HeldBlocks r := by
    rintro E ⟨v, l, _, _, _, _, _, hE⟩
    exact mem_heldBlocks.mpr ⟨v, l, hE⟩
  have hinjH : Set.InjOn Goldilocks.Block.root (HonestBlocks r) :=
    fun X hX Y hY h => hcoh.1 (hHsub hX) (hHsub hY) h
  intro v n
  induction n with
  | zero =>
    intro hn hvn _ l hl hlf hls
    have h0 : r.2.cutTime 0 < slotStart r C.slot := by
      change (0 : Time) < 4 * r.1.ΔAC * (C.slot : Int)
      have : (1 : Int) ≤ C.slot := by exact_mod_cast (show 1 ≤ C.slot by omega)
      nlinarith
    exact roots_of_nodes hv hnc hC (nextSlotFastCarry_iff.mp hnext v 0 hn hvn h0 l hl hlf hls)
  | succ m ih =>
    intro hn hvn hb l hl hlf hls
    by_cases hlt : r.2.cutTime (m + 1) < slotStart r C.slot
    · exact roots_of_nodes hv hnc hC (nextSlotFastCarry_iff.mp hnext v _ hn hvn hlt l hl hlf hls)
    have hm : m < r.2.events.length := by omega
    have hle := cutTime_le hv (Nat.le_succ m) hn
    have hcs : (C.slot : Int) = l.slot + 1 := by exact_mod_cast hls.symm
    rcases Compat.moved_iff.mp (moved_atCut_succ' hv v hm) l hl hlf with
      ⟨l₀, hl₀, hf₀, hs₀, R, hR, hRr, R₀, hR₀, hR₀r, hRR₀⟩ | ⟨-, hW⟩
    · -- a carried lock moved down to a store ancestor
      have ih' := ih (by omega) (honestAt_of_le hle hvn) (hle.trans hb) l₀ hl₀ hf₀ (hs₀ ▸ hls)
      have hsub : (Reads.atCut r v (m + 1)).node.fg.tree ⊆ HeldBlocks r :=
        fun X hX => mem_heldBlocks.mpr ⟨v, m + 1, hX⟩
      have hRR₀' := Goldilocks.Anc.mono hsub hRR₀
      refine rootsComparable_iff.mpr fun X hX hXr Y hY hYr => ?_
      obtain rfl : X = R := hcoh.1 hX (hsub hR) (hXr.trans hRr.symm)
      rcases rootsComparable_iff.mp ih' R₀ (hsub hR₀) hR₀r Y hY hYr with h | h
      · exact Or.inl (hRR₀'.trans h)
      · exact Goldilocks.Anc.total hcoh hRR₀' h
    · -- no lock of the previous slot is written between its slot's end and the cast
      exfalso
      rcases Compat.writeKind_iff.mp hW with hT | ⟨hT, -⟩
      · change ¬ r.2.cutTime (m + 1) < 4 * r.1.ΔAC * (C.slot : Int) at hlt
        rw [hcs] at hlt
        linarith
      · change r.2.cutTime (m + 1) ≤ 4 * r.1.ΔAC * (C.slot : Int) + r.1.ΔAC at hb
        rw [hcs] at hb
        linarith

/-- **A slow lock is written no earlier than its next slot's `+ 2Δ`.** Slow locks come only
from regular writes (`writer_atCut`, an optimistic writer writes fast locks), and a regular tally
of slot `s` is read at `ts(s + 1) + 2Δ` (`AC.RegTally`). -/
theorem slowLock_late (hv : (epbsSystem ep V).Valid r) {v : V} {n : Nat}
    (hn : n ≤ r.2.events.length) {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks)
    (hf : l.fast = false) : slotStart r (l.slot + 1) + 2 * r.1.ΔAC ≤ r.2.cutTime n := by
  obtain ⟨j, hj, q, hq, hqs, -, hopt, x, hc, -⟩ := writer_atCut v n l hl
  have hk : q.kind = .regular := by
    rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
    · exact hk
    · rw [hopt hk] at hf; cases hf
  obtain ⟨hjl, -, -, hqt, A, hreg, -⟩ := Family.regular_event hv v hq hk
  have hT := (AC.regTally_iff.mp hreg).1
  have hd : (Family.params (Reads.atCut r v j)).Δ = r.1.ΔAC := rfl
  simp only [Goldilocks.AC.ACParams.ts, hd, hqs] at hT
  have hle := cutTime_le hv (show j + 1 ≤ n by omega) hn
  change r.2.cutTime (j + 1) ≤ r.2.cutTime n at hle
  change q.time ≤ r.2.cutTime (j + 1) at hqt
  change 4 * r.1.ΔAC * ((l.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ _
  rw [hT] at hqt
  linarith

/-- **No slow lock of the previous slot is held before the slot's `+ 2Δ`** (`slowLock_late`). -/
theorem no_prevSlot_slowLock (hv : (epbsSystem ep V).Valid r) {v : V} {n : Nat}
    (hn : n ≤ r.2.events.length) {b : Beacon (Fintype.card V)}
    (hnb : r.2.cutTime n < slotStart r b.slot + 2 * r.1.ΔAC) {l : Lock}
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hf : l.fast = false) (hs : l.slot + 1 = b.slot) :
    False := by
  have h := slowLock_late hv hn hl hf
  rw [hs] at h
  exact absurd hnb (not_lt.mpr h)

open Classical in
/-- **A lock of the proposal's slot held by the cast is on the proposal's line**, at root level,
given that the honest HEADs of that slot emitted before the cut target the proposal (the deadline
replay's conclusion at the earlier casts of the same instant). Up to `ts(C.slot) + Δ` such a lock
is written by an optimistic read (a regular read of the slot is at the next slot's `+ 2Δ`), whose
quorum has an honest supporter emitted no later than the read (`optimistic_supporter_emitted`,
with fewer than half of the slot's seats faulty at the horizon); the lock's target is below the
confirmed node, which is below that supporter's target. -/
theorem sameSlotLock_roots (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {C : Beacon (Fintype.card V)} (hC : C ∈ HonestBlocks r)
    (hHalf : 2 * ((r.2.sel (.c1 C.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {v : V} {n : Nat} (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hb : r.2.cutTime n ≤ slotStart r C.slot + r.1.ΔAC)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = C.slot → ja < n →
      a.target = ⟨C.root, .pending⟩)
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hs : l.slot = C.slot) :
    RootsComparable r l.target.root C.root := by
  obtain ⟨v', j, q, x, hW, -, -⟩ := lock_writer_atCut_fast hv hn hvn hl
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
  have hhor := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) hjl
  obtain ⟨a, j', hj', ha, has, hxa, -, -⟩ := optimistic_supporter_emitted hv hjl hvj hq hk hhor
    (by rw [hqs, hs]; exact hHalf) hS hm
  have hat := hcasts a j' ha (has.trans (hqs.trans hs)) (by omega)
  rw [hat] at hxa
  exact roots_of_nodes hv hnc hC (nodesComparable_iff.mpr (Or.inr (runExtends_trans hlx hxa)))

end Consensus.EpbsGoldilocks

end
