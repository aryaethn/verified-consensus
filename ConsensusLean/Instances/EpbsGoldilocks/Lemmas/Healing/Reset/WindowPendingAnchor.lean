module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowWarmCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastLockOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The PENDING cast anchor in a warm window

For the written locks of the warm floor `s₀ + k`, an honest HEAD cast above a lock records a walk
anchor comparable with the lock's PENDING projection (`ConfAnchorPendingNode`). Labels below the
cast's batch are clipped by the unlock's half cover; labels at or above it come from earlier
ballots of the cast slot or from older honest writers, all on the same cast state. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The lock origins of a cast state**: each lock is below an earlier ballot of the cast slot,
or below a recorded confirmation of a strictly older slot by an honest writer, whose lock was
held at the cast's cut (same slot, kind and expiry) or written in the cast's own event. -/
def CastLockOrigins (r : (epbsSystem ep V).Run) (v : V) (j : Nat) (a : HeadVote (Fintype.card V))
    (A : State (Fintype.card V)) : Prop :=
  ∀ l ∈ A.locks,
    (∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = a.slot ∧ RunExtends r l.target b.target) ∨
    (l.slot < a.slot ∧ ∃ i p x, WrittenBy r l (j + 1) v i p x ∧
      (p.kind = .regular → l.slot + 2 ≤ a.slot) ∧ (p.kind = .optimistic → l.fast = true) ∧
      ((∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
        i = j))

theorem castLockOrigins_iff {v : V} {j : Nat} {a : HeadVote (Fintype.card V)}
    {A : State (Fintype.card V)} : CastLockOrigins r v j a A ↔
    ∀ l ∈ A.locks,
      (∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = a.slot ∧ RunExtends r l.target b.target) ∨
      (l.slot < a.slot ∧ ∃ i p x, WrittenBy r l (j + 1) v i p x ∧
        (p.kind = .regular → l.slot + 2 ≤ a.slot) ∧ (p.kind = .optimistic → l.fast = true) ∧
        ((∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
          l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
          i = j)) := Iff.rfl

open Classical in
/-- **Cast state with lock origins.** One state is both the cast state of an emitted HEAD and a
walk input whose locks are each below an earlier ballot of the cast slot or below a recorded
confirmation of a strictly older slot (`walkInput_of_head_cast_lock_origins` on the same
witness). -/
theorem castState_lock_origins (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    (hF : 2 * ((r.2.sel (.c1 a.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats) :
    ∃ A, CastState r v j q a A ∧ CastLockOrigins r v j a A := by
  let sp := Family.params (Reads.atCut r v j)
  obtain ⟨A, hOwn, hK, h1, h2, h3, h4, h5, hA, hPool, h7, h8, h9, h10, h11, h12, h13, h14,
    -, hOrigin, -⟩ := walkInput_of_head_cast_locks_own hv hq ha hy
  have hCS : CastState r v j q a A := castState_iff.mpr
    ⟨hK, h1, h2, h3, h4, h5, hA, hPool, h7, h8, h9, h10, h11, h12, h13, h14⟩
  obtain ⟨e, he, -⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, -, -, hhi⟩ := head_cast_sends hv hq ha
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy
  have toRun {x y : Node} (h : LocalExtends (Reads.atCut r v (j + 1)) x y) : RunExtends r x y :=
    runExtends_of_local hsub (hsub (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).1) h
  have bound {i : Nat} (hij : i ≤ j) {p : Tally (Fintype.card V)}
      (hp : p ∈ Reads.talliesAt r v i) {x : Node} (hc : Compat.Confirms sp p x) :
      p.slot ≤ a.slot ∧ (p.kind = .regular → p.slot + 2 ≤ a.slot) := by
    have hi := hij.trans_lt hj
    have hΔ : (0 : Time) < r.1.ΔAC := r.1.ΔAC_pos
    have ht := Family.evtTime_le_evtTime hv hij hj
    rcases Compat.confirms_iff.mp hc with ⟨hr, -⟩ | ⟨ho, -⟩
    · obtain ⟨-, -, -, hpt, B, hB, -⟩ := Family.regular_event hv v hp hr
      have hpr := (AC.regTally_iff.mp hB).1
      change p.time = 4 * r.1.ΔAC * (p.slot + 1 : Nat) + 2 * r.1.ΔAC at hpr
      have hgap : p.slot + 2 ≤ a.slot := by
        by_contra hn
        have hle : (a.slot : Int) ≤ (p.slot : Int) + 1 := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * r.1.ΔAC by positivity)
        push_cast at hpr
        linarith only [hpr, hpt, ht, hhi, hm, hΔ]
      exact ⟨by omega, fun _ => hgap⟩
    · refine ⟨?_, fun hr => by rw [ho] at hr; cases hr⟩
      by_contra hn
      have hle : (a.slot : Int) + 1 ≤ p.slot := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * r.1.ΔAC by positivity)
      rw [Int.mul_add, Int.mul_one] at hm
      have hps := (AC.optTally_iff.mp (Family.optimistic_event hv v hp ho)).1
      have hpt := (tally_frame_retained r.2 hv v i hi p hp).1
      have h0 := (hv.in_horizon _ (List.mem_of_getElem? (List.getElem?_eq_getElem hi))).1
      rw [← Family.evtTime_of (List.getElem?_eq_getElem hi)] at h0
      rw [hpt] at hps
      let spi := Family.params (Reads.atCut r v i)
      have hts := (ProtocolBlocks.ts_le_iff_le_slot spi h0 p.slot).mpr
        (Int.ofNat_le.mpr hps.le)
      change 4 * r.1.ΔAC * p.slot ≤ evtTime r i at hts
      linarith only [hts, ht, hhi, hm, hΔ]
  have older {l : Lock} {i : Nat} (hij : i ≤ j) {p : Tally (Fintype.card V)}
      (hp : p ∈ Reads.talliesAt r v i) (hs : p.slot = l.slot) (hpool : ReadPooled r v i p)
      {x : Node} (hc : Compat.Confirms sp p x) (hpath : RunExtends r l.target x) :
      WrittenBy r l (j + 1) v i p x ∧ (p.kind = .regular → l.slot + 2 ≤ a.slot) :=
    ⟨writtenBy_iff.mpr ⟨by omega, hij.trans_lt hj,
      fun hf => hy (r.2.point.faultyAt_mono (Family.evtTime_le_evtTime hv hij hj) hf),
      hp, hs, hpool, hc, hpath⟩, fun hr => hs ▸ (bound hij hp hc).2 hr⟩
  refine ⟨A, hCS, fun l hl => ?_⟩
  rcases hOrigin l hl with ⟨l₀, hl₀, hs₀, hf₀, hexp, hpath⟩ |
    ⟨p, hp, hps, hfast, ⟨x, hc, hpath⟩, -, hpool⟩
  · obtain ⟨i, hij, p, hp, hps, hpool, hfast, x, hc, hx⟩ := writer_atCut v j l₀ hl₀
    have hps' := hps.trans hs₀
    have hpath' := toRun (hpath.trans (hx.mono (store_grows_atCut_succ v)))
    rcases (bound hij.le hp hc).1.lt_or_eq with hlt | hEq
    · obtain ⟨hw, hg⟩ := older hij.le hp hps' hpool hc hpath'
      exact Or.inr ⟨hps' ▸ hlt, i, p, x, hw, hg, hf₀ ▸ hfast,
        Or.inl ⟨l₀, hl₀, hs₀, hf₀, hexp, hpath⟩⟩
    · obtain ⟨b, k, hk, hb, hbs, hbx⟩ := castSlot_confirmation_earlier_support hv hq ha hy
        hij.le hp hEq hc hF (fun _ h => h) (fun heq => (hij.ne heq).elim)
        (fun b hb => (readPooled_iff.mp hpool) b (Finset.mem_union_right _ hb))
      exact Or.inl ⟨b, k, hk, hb, hbs, runExtends_trans hpath' hbx⟩
  · rcases (bound le_rfl hp hc).1.lt_or_eq with hlt | hEq
    · have hpool' : ReadPooled r v j p := readPooled_iff.mpr fun b hb => by
        obtain ⟨hbs, u, hu⟩ := hpool b hb
        exact ⟨hbs, u, hPool hu⟩
      obtain ⟨hw, hg⟩ := older le_rfl hp hps hpool' hc (toRun hpath)
      exact Or.inr ⟨hps ▸ hlt, j, p, x, hw, hg, hfast, Or.inr rfl⟩
    · obtain ⟨b, k, hk, hb, hbs, hbx⟩ := castSlot_confirmation_earlier_support hv hq ha hy
        le_rfl hp hEq hc hF hPool (fun _ => hOwn)
        (fun b hb => hpool b (Finset.mem_union_right _ hb))
      exact Or.inl ⟨b, k, hk, hb, hbs, runExtends_trans (toRun hpath) hbx⟩

/-- A retained label with a writer in the preceding slot is comparable with the
PENDING source: the writer's earlier counted ballot, or same-slot writer comparison,
supplies the comparison. Regular writers cannot have this recent a label. -/
private theorem retainedPending_of_olderWriter {g z : Time} {σ n j : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ) (hgσ : g ≤ slotStart r (σ - 1))
    {l old : Lock} (hl : WrittenAny r σ z l n)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hjz : evtTime r j ≤ z)
    (hla : l.slot < a.slot) (hold : old.slot + 1 = a.slot)
    {i : Nat} {p : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r old (j + 1) (r.2.key a.signer) i p x)
    (hgap : p.kind = .regular → old.slot + 2 ≤ a.slot)
    (hfast : p.kind = .optimistic → old.fast = true)
    (hprior : ∀ c k, k < j → EmittedAt r c k → l.slot < c.slot → BallotAbove r l.target.root c) :
    NodesComparable r ⟨l.target.root, .pending⟩ old.target := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hnreg : p.kind ≠ .regular := fun hp => by have := hgap hp; omega
  have hσl := hl.2.1
  have hw' : WrittenAny r σ z old (j + 1) :=
    ⟨⟨_, i, p, x, hw, hfast, fastWriter_iff.mpr fun hp => (hnreg hp).elim⟩,
      by omega, emittedAt_lt_length hv ha, hjz⟩
  have hΔ := r.1.ΔAC_pos
  have hnonneg : (0 : Time) ≤ 4 * r.1.ΔAC := by positivity
  rcases Nat.lt_or_eq_of_le (show l.slot ≤ old.slot by omega) with hs | hs
  · obtain ⟨-, b, k, -, hb, hbs, hExt, -, -⟩ :=
      writtenAny_counted hv hnc hn hzH hh.2.2 hCH hσ1 hgσ hw'
    have hkj : k < j := by
      by_contra! h
      exact (emittedAt_time_lt hv hb ha (by omega)).not_ge
        (cutTime_le hv (by omega) (emittedAt_lt_length hv hb))
    exact nodesComparable_of_common hv hnc (ballotAbove_pending hv hnc
      (hprior b k hkj hb (by omega))) hExt
  · have hgσ' : g ≤ slotStart r σ := hgσ.trans
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le σ 1)) hnonneg)
    have hsz : slotStart r l.slot + 3 * r.1.ΔAC ≤ z := by
      have ht := (emittedAt_time hv ha).1
      have ha' : (a.slot : Int) = (l.slot : Int) + 1 := by omega
      rw [ha', mul_add, mul_one] at ht
      change slotStart r l.slot + 4 * r.1.ΔAC ≤ evtTime r j at ht
      linarith only [ht, hjz, hΔ]
    obtain ⟨P, hP, hPr⟩ := (writtenAny_counted hv hnc hn hzH hh.2.2 hCH hσ1 hgσ hl).1
    have hP' : RunExtends r ⟨l.target.root, .pending⟩ l.target := by
      have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hP (.refl : Anc _ P P)
        l.target.status
      rwa [hPr] at h
    rcases nodesComparable_iff.mp
        (writtenAny_sameSlot_nodes hv hnc hn hzH hCH hgσ' l n old (j + 1) hl hw' hs hsz) with h | h
    · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hP' h))
    · exact nodesComparable_of_common hv hnc hP' h

open Classical in
/-- **The first-successor clip for a source lock** `l`: at an honest cast of slot `l.slot + 1`
above `l`, on a cast state with its lock origins, every older label of the actual unlock compares
with `l`'s PENDING prefix. -/
def FirstClipFor (r : (epbsSystem ep V).Run) (z : Time) (l : Lock) : Prop :=
  ∀ P ∈ HonestBlocks r, P.root = l.target.root →
  ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → a.slot = l.slot + 1 →
  (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
  ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
  ∀ A, CastState r (r.2.key a.signer) j q a A → CastLockOrigins r (r.2.key a.signer) j a A →
    Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∀ old ∈ (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
        (sp.slot q.time - 1)).locks, old.slot < sp.slot q.time - 1 →
      Extends q.frame old.target ⟨l.target.root, .pending⟩ ∨
        Extends q.frame ⟨l.target.root, .pending⟩ old.target

/-- **The slow first-successor clip for every slow written lock** (open in general): a slow
`WrittenAny` source carries only its confirming regular read, not the saved rows of a held slow
lock, so `firstClipFor_heldSlow` does not apply to it. -/
def SlowFirstClip (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) : Prop :=
  ∀ l n, WrittenAny r σ z l n → l.fast = false → FirstClipFor r z l

/-- **A held lock**: in an honest node's AC state at a cut. A held slow lock carries the saved
regular rows of its window (`slowLock_window_atCut`). -/
def HeldLock (r : (epbsSystem ep V).Run) (l : Lock) (n : Nat) : Prop :=
  ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
    l ∈ (Reads.atCut r v n).node.ac.locks

theorem heldLock_iff {l : Lock} {n : Nat} : HeldLock r l n ↔
    ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
      l ∈ (Reads.atCut r v n).node.ac.locks := Iff.rfl

/-- **The written locks with saved-row provenance for slow sources**: written locks of floor `σ`
held by `z` whose slow members are held locks. Every slow written lock the window callers build
comes from a held lock (`lock_writer_atCut_fast`, `slowLock_regular_writer`). -/
abbrev WrittenAnyHeld (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) : Lock → Nat → Prop :=
  fun l n => WrittenAny r σ z l n ∧ (l.fast = false → HeldLock r l n)

open Classical in
/-- **The first-successor clip of a held slow lock.** An older label of the unlock comes from a
live caster lock. Its origin is an earlier cast-slot ballot (above the source by `hprior`), or a
lock held at the cast's cut, which `heldSlow_comparable_with_prefloor_castLock` compares with the
source through its saved rows; a lock written in the cast's own event is not older than its
slot. -/
theorem firstClipFor_heldSlow {g z : Time} {s₀ : Nat} (hh : HealthyRun r g)
    (hn : NetService r g z) (hg : g ≤ slotStart r s₀) {l : Lock} {n : Nat}
    (hHeld : HeldLock r l n) (hf : l.fast = false) (hwarm : s₀ + ep.k ≤ l.slot) :
    FirstClipFor r z l := by
  intro P hP hPr a j ha hjz has hprior q hq hqa A hA hOrigins hF sp old hold hOld
  obtain ⟨v, hnL, hvL, hl⟩ := hHeld
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hj := emittedAt_lt_length hv ha
  obtain ⟨-, -, hslot, -, -, hInj, -⟩ := castState_iff.mp hA
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree := hInj
  have hqt : evtTime r j = q.time := (head_cast_sends hv hq hqa).2.1
  obtain ⟨q₀, hq₀, hqa₀, hqh₀⟩ := emittedAt_iff.mp ha
  have hHon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j)
    rwa [(head_cast_sends hv hq₀ hqa₀).2.1]
  obtain ⟨B, hB, hBr⟩ := root_of_extends ⟨q.frame.F, cast_frame_F_mem r hv hq hqa, rfl⟩ hF
  change B.root = l.target.root at hBr
  -- the unlocked label comes from a live caster lock older than the source
  obtain ⟨l₀, hl₀, hs0, -, -, -, hmove⟩ := AC.unlock_locks hold
  obtain ⟨l₁, hl₁, hexp1, hr1, hs1, -, -, -, hpath1⟩ := AC.mem_live hl₀
  have hlt1 : l₁.slot < l.slot := by
    change old.slot < sp.slot q.time - 1 at hOld
    rw [← hslot] at hOld
    omega
  -- run-level facts
  have hxl : RunExtends r ⟨l.target.root, .pending⟩ l.target := by
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hP (.refl : Anc _ P P)
      l.target.status
    rwa [hPr] at h
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hHon
  have toRun {x y : Node} (h : LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) x y) :
      RunExtends r x y :=
    runExtends_of_local hsub (hsub (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (j + 1))).1).1) h
  have hc1 : NodesComparable r ⟨l.target.root, .pending⟩ l₁.target := by
    rcases hOrigins l₁ hl₁ with ⟨b, i, hi, hb, hbs, hExt⟩ |
      ⟨-, i, p, x, hw, -, -, ⟨L0, hL0, hsL, -, hexpL, hloc⟩ | hij⟩
    · exact nodesComparable_of_common hv hnc (ballotAbove_pending hv hnc
        (hprior b i hi hb (by omega))) hExt
    · have hLive : a.slot ≤ L0.expiry := by rw [hexpL, hslot]; exact hexp1
      have hcmp := heldSlow_comparable_with_prefloor_castLock hh hn hg hnL hvL hl hf hwarm ha hjz
        (by omega) hL0 (by omega) hLive
      have h1L := toRun hloc
      rcases nodesComparable_iff.mp hcmp with h | h
      · exact nodesComparable_of_common hv hnc (runExtends_trans hxl h) h1L
      · exact nodesComparable_of_common hv hnc hxl (runExtends_trans h1L h)
    · -- a lock written in the cast's own event has the cast's slot
      exfalso
      rw [hij] at hw
      obtain ⟨-, -, -, hp, hps, -, hc, -⟩ := writtenBy_iff.mp hw
      have hat := (emittedAt_time hv ha).1
      change 4 * r.1.ΔAC * a.slot ≤ evtTime r j at hat
      have hpt := (tally_frame_retained r.2 hv _ j hj p hp).1
      rcases Compat.confirms_iff.mp hc with ⟨hr, -⟩ | ⟨ho, -⟩
      · obtain ⟨-, -, -, -, C, hC, -⟩ := Family.regular_event hv _ hp hr
        have hpr := (AC.regTally_iff.mp hC).1
        change p.time = 4 * r.1.ΔAC * (p.slot + 1 : Nat) + 2 * r.1.ΔAC at hpr
        have hle : ((p.slot + 1 : Nat) : Int) + 1 ≤ a.slot := by
          have : p.slot + 2 ≤ a.slot := by omega
          exact_mod_cast this
        have hm := mul_le_mul_of_nonneg_left hle (show (0 : Int) ≤ 4 * r.1.ΔAC by positivity)
        rw [mul_add, mul_one] at hm
        change p.time = evtTime r j at hpt
        linarith
      · have hpo := (AC.optTally_iff.mp (Family.optimistic_event hv _ hp ho)).2.1
        change p.time < 4 * r.1.ΔAC * p.slot + 2 * r.1.ΔAC at hpo
        have hle : (p.slot : Int) + 1 ≤ a.slot := by
          exact_mod_cast (show p.slot + 1 ≤ a.slot by omega)
        have hm := mul_le_mul_of_nonneg_left hle (show (0 : Int) ≤ 4 * r.1.ΔAC by positivity)
        rw [mul_add, mul_one] at hm
        change p.time = evtTime r j at hpt
        linarith
  -- into the cast frame
  have hc1' : Extends q.frame l₁.target ⟨l.target.root, .pending⟩ ∨
      Extends q.frame ⟨l.target.root, .pending⟩ l₁.target := by
    rcases nodesComparable_iff.mp hc1 with h | h
    · exact Or.inr (runExtends_in_cast hv hnc hq hqa hj hHon h ⟨B, hB, hBr⟩ hr1)
    · exact Or.inl (runExtends_in_cast hv hnc hq hqa hj hHon h hr1 ⟨B, hB, hBr⟩)
  have hc0 := comparable_of_extends hRoot hc1'.symm hpath1
  rcases hmove (by rw [← hs0]; exact hOld) with h | ⟨x, hx, -, hx0, -⟩
  · rw [h]; exact Or.inl hF
  · rw [hx]; exact (comparable_of_extends hRoot hc0 hx0).symm

open Classical in
/-- **The anchor comparison for one written source**, given its first-successor clip when slow:
an honest cast above the source records a walk anchor comparable with the source's PENDING
projection. Needs neither earlier-node carry nor earlier source lines. -/
theorem anchor_of_firstClip {g z : Time} {s₀ : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) {l : Lock} {n : Nat}
    (hl : WrittenAny r (s₀ + ep.k) z l n) (hslowCase : l.fast = false → FirstClipFor r z l)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hla : l.slot < a.slot)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq))
    (hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩) :
    Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
      Extends q.frame ⟨l.target.root, .pending⟩ aq := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have : Nonempty V := ⟨r.2.key a.signer⟩
  have hnonneg : (0 : Time) ≤ 4 * r.1.ΔAC := by positivity
  -- the floor is after GST
  have hs₀ : 1 ≤ s₀ := by
    by_contra h0
    have : s₀ = 0 := by omega
    subst this
    simp only [slotStart, Nat.cast_zero, mul_zero] at hg
    have := le_max_right g 0
    linarith
  have hσ1 : 1 ≤ s₀ + ep.k := by omega
  have hgσ1 : g ≤ slotStart r (s₀ + ep.k - 1) := by
    have h1 : slotStart r (s₀ - 1) + 4 * r.1.ΔAC = slotStart r s₀ := by
      simp only [slotStart]; push_cast [Nat.cast_sub hs₀]; ring
    have h2 : slotStart r (s₀ - 1) ≤ slotStart r (s₀ + ep.k - 1) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) hnonneg
    have := le_max_left g 0
    linarith
  have hgσ : g ≤ slotStart r (s₀ + ep.k) := hgσ1.trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le _ 1)) hnonneg)
  have hCH : CommitteeHonestHalf r (s₀ + ep.k) := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgσ
  -- the caster and its cast state with lock origins
  have hσl := hl.2.1
  have hj := emittedAt_lt_length hv ha
  have hqt : evtTime r j = q.time := (head_cast_sends hv hq hqa).2.1
  obtain ⟨q₀, hq₀, hqa₀, hqh₀⟩ := emittedAt_iff.mp ha
  have hHon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j)
    rwa [(head_cast_sends hv hq₀ hqa₀).2.1]
  have hqh : r.2.point.HonestAt (r.2.key a.signer) q.time := by rw [← hqt]; exact hHon
  have hjz' : evtTime r j ≤ z := hjz
  have hhalf := committeeHonestHalf_iff.mp hCH a.slot (by omega)
    ((emittedAt_time hv ha).1.trans (hjz.trans hzH))
  obtain ⟨A, hA, hOrigins⟩ := castState_lock_origins hv hq hqa hHon hhalf
  obtain ⟨-, -, hslot, -, -, hInj, hWI, -⟩ := castState_iff.mp hA
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree := hInj
  obtain ⟨B, hB, hBr⟩ := root_of_extends ⟨q.frame.F, cast_frame_F_mem r hv hq hqa, rfl⟩ hF
  change B.root = l.target.root at hBr
  refine walk_anchor_comparable_of_clipping hWI hRoot hd hF ?_ ?_
  · -- older labels: clipping
    intro old hold hOld
    rcases Nat.lt_or_ge (l.slot + 1) a.slot with hs | hs
    · have h := later_unlock_comparable_pending hh hn hzH hCH hgσ hσl ha hjz hs hq hqa hqh hA
        hP hB (hBr.trans hPr.symm) (by rw [hPr]; exact hF)
        (fun c i hi hc hcs => hPr ▸ hprior c i hi hc hcs) old hold hOld
      rwa [hPr] at h
    have has : a.slot = l.slot + 1 := by omega
    cases hfast : l.fast with
    | false =>
      exact hslowCase hfast P hP hPr a j ha hjz has hprior q hq hqa A hA hOrigins hF old hold hOld
    | true =>
      obtain ⟨⟨v, k, p, x, hW, -, hFW⟩, -, hnl, hnz⟩ := hl
      have hWL : WrittenLock r (s₀ + ep.k) z l n := ⟨⟨v, k, p, x, hW, hFW⟩, hfast, hσl, hnl, hnz⟩
      have hpl : Extends q.frame ⟨l.target.root, .pending⟩ l.target := by
        by_cases hst : l.target.status = .pending
        · have : (⟨l.target.root, .pending⟩ : Node) = l.target := by
            rw [← hst]
          rw [this]
        · exact Relation.ReflTransGen.single ⟨B, hB, hBr, Or.inl ⟨rfl, hBr.symm, hst⟩⟩
      have h := writtenFast_first_unlock_comparable hh hn hzH hCH hgσ hWL ha hjz has hq hqa hqh hA
        hP hPr hB (hBr.trans hPr.symm) (hF.trans hpl) old hold hOld
      rcases h with h | h
      · exact comparable_of_extends hRoot (Or.inl h) hpl
      · exact Or.inr (hpl.trans h)
  · -- retained labels: origins
    intro old hold hkeep _ hOldRoot
    rw [← hslot] at hkeep
    have hc : NodesComparable r ⟨l.target.root, .pending⟩ old.target := by
      rcases hOrigins old hold with ⟨b, i, hi, hb, hbs, hExt⟩ |
        ⟨hs, i, p, x, hw, hgap, hfast, -⟩
      · exact nodesComparable_of_common hv hnc (ballotAbove_pending hv hnc
          (hprior b i hi hb (by omega))) hExt
      · exact retainedPending_of_olderWriter hh hn hzH hCH hσ1 hgσ1 hl
          ha hjz' hla (by omega) hw hgap hfast hprior
    rcases nodesComparable_iff.mp hc with h | h
    · exact Or.inr (runExtends_in_cast hv hnc hq hqa hj hHon h ⟨B, hB, hBr⟩ hOldRoot)
    · exact Or.inl (runExtends_in_cast hv hnc hq hqa hj hHon h hOldRoot ⟨B, hB, hBr⟩)

/-- **The PENDING cast anchor of one written source with a held slow member**, with no
earlier-node or earlier-line premise (the content of `confAnchorPendingNode_writtenAnyHeld`). -/
theorem pendingAnchor_of_writtenAnyHeld {g z : Time} {s₀ : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) {l : Lock} {n : Nat}
    (hl : WrittenAnyHeld r (s₀ + ep.k) z l n)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hla : l.slot < a.slot)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq))
    (hF : Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩) :
    Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
      Extends q.frame ⟨l.target.root, .pending⟩ aq := by
  have hg0 : g ≤ slotStart r s₀ := by
    have := le_max_left g 0; have := r.1.ΔAC_pos; linarith
  exact anchor_of_firstClip hh hn hzH hg hl.1
    (fun hf => firstClipFor_heldSlow hh hn hg0 (hl.2 hf) hf hl.1.2.1)
    hP hPr ha hjz hla hprior hq hqa hd hF

/-- **I2 for the written locks with held slow sources**: an honest cast above a written lock of
floor `s₀ + k`, slow only if held, records a walk anchor comparable with the lock's PENDING
projection. No further premise. -/
theorem confAnchorPendingNode_writtenAnyHeld {g z : Time} {s₀ : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) :
    ConfAnchorPendingNode r z (WrittenAnyHeld r (s₀ + ep.k) z) := by
  rw [confAnchorPendingNode_iff]
  rintro l n hl P hP hPr a j ha hjz hla - hprior - q hq hqa aq dq hd hF
  exact pendingAnchor_of_writtenAnyHeld hh hn hzH hg hl hP hPr ha hjz hla hprior hq hqa hd hF

/-- **I2 for all written locks, given the slow first-successor clip** (`SlowFirstClip`, open for
slow sources without saved rows). -/
theorem confAnchorPendingNode_writtenAny_of_slowFirst {g z : Time} {s₀ : Nat}
    (hh : HealthyRun r g) (hn : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hslow : SlowFirstClip r (s₀ + ep.k) z) :
    ConfAnchorPendingNode r z (WrittenAny r (s₀ + ep.k) z) := by
  rw [confAnchorPendingNode_iff]
  intro l n hl P hP hPr a j ha hjz hla _ hprior _ q hq hqa aq dq hd hF
  exact anchor_of_firstClip hh hn hzH hg hl (hslow l n hl) hP hPr ha hjz hla hprior hq hqa hd hF

end Consensus.EpbsGoldilocks

end
