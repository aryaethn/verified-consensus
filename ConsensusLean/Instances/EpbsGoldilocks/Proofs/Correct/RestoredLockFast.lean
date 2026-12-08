module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SelectionTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window

/-! # Fast and optimistic lock supporters at honest casts

Every lock of an honest cut has a target below an honest HEAD emitted at a strictly earlier
event, and so has every lock in the pre-state of an honest call that casts a HEAD. A regular
fast lock is below a holder of its half-committee score, an earlier cast
(`outage_regular_fast_writer_cast`); an optimistic lock is below a holder of its
three-quarter quorum, emitted no later than the writer. An optimistic lock written earlier in
the casting event is below a strictly earlier cast, since the caster's own ballot is not in
that tally's support (`optimistic_supporter_before_cast`). Carried locks only move down.
Slow locks of honest cuts are an input (`slowCut`); a regular tally never shares an event
with a HEAD cast. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- An optimistic writer may use a same-event HEAD, before the voting deadline. -/
private theorem optimistic_writer_cast' {r : (epbsSystem ep V).Run}
    {T b₀ b₁ z : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hz : z ≤ r.2.horizon)
    {l : Lock} {n : Nat} {y : V} {i : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r l n y i q x) (hk : q.kind = .optimistic) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot →
    4 * r.1.ΔAC * q.slot ≤ z → evtTime r i ≤ z →
    ∃ a ∈ q.heads.support, ∃ j ≤ i, a.slot = q.slot ∧ r.2.key a.signer ∈ R ∧
      EmittedAt r a j ∧ RunExtends r l.target a.target := by
  intro η c R hstart hvote htime_le
  let sp := Family.params (Reads.atCut r y i)
  obtain ⟨_, hi, hy, hq, _, pool, hconfirm, hlx⟩ := writtenBy_iff.mp hw
  obtain ⟨_, join, veto, hselect⟩ := (Compat.confirms_iff.mp hconfirm).resolve_left
    (fun h => by rw [hk] at h; cases h.1)
  let D := {q.heads with held := q.heads.support}
  let K := r.2.sel (.c1 q.slot)
  let B := K.filter fun k => r.2.key k ∈
    ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
  have hcard := hv.selValid (.c1 q.slot)
  change K.card = min ep.headSeats (Fintype.card V) at hcard
  have hne : K.Nonempty := Finset.card_pos.mp
    (hcard ▸ lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have counts : 2 * B.card < K.card := (outage_signer_counts_in_slot hout q.slot z hz hne
    ⟨le_rfl, lt_add_of_pos_right _ (Int.mul_pos (by decide) r.1.ΔAC_pos)⟩ ⟨hstart, hvote⟩).2
  have hquorum := Confirmation.actual_quorum_of_optimisticSelect hselect
    (.refl : Extends q.frame x x)
  have hseats : K.card = sp.committeeSize := hcard.trans (min_comm ..)
  change 3 * sp.committeeSize ≤ 4 * (Confirmation.actual q.frame D x).card at hquorum
  have outside : ∃ k ∈ Confirmation.actual q.frame D x, k ∉ B := by
    by_contra! h
    have hs := Finset.card_le_card h
    omega
  obtain ⟨k, hk, hkB⟩ := outside
  obtain ⟨a, ha, rfl, hxa, _⟩ := Compat.mem_actual hk
  have backed b (hb : b ∈ D.held) :
      b.slot = q.slot ∧ (Reads.atCut r y (i + 1)).node.ac.heads.counts b := by
    obtain ⟨hs, u, hu⟩ := readPooled_iff.mp pool b (Finset.mem_union_right _ hb)
    exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(b, u), hu, rfl⟩)⟩
  obtain ⟨parts, emits⟩ := outage_declaration_signers hv hi backed hstart htime_le
  have hR := ((Finset.mem_filter.mp
    ((Finset.mem_union.mp (parts (Finset.mem_image_of_mem _ ha))).resolve_right hkB)).2)
  obtain ⟨j, hj, hE⟩ := emits a ha hkB
  exact ⟨a, ha, j, Nat.le_of_lt_succ hj, (backed a ha).1, hR, hE,
    hlx.trans (runExtends_of_tally hv hi hy hq hxa)⟩

/-- A writer's tally lies in its own slot's first six `Δ`. -/
private theorem writer_window' {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {l : Lock} {n j : Nat} {y : V} {q : Tally (Fintype.card V)} {x : Node}
    (written : WrittenBy r l n y j q x) :
    4 * r.1.ΔAC * q.slot ≤ evtTime r j ∧
      (q.kind = .regular → 4 * r.1.ΔAC * q.slot + r.1.ΔAC ≤ evtTime r j) ∧
      evtTime r j ≤ 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC := by
  let sp := Family.params (Reads.atCut r y j)
  obtain ⟨_, hj, _, hq, _, _, hconfirm, _⟩ := writtenBy_iff.mp written
  have ht : q.time = evtTime r j := (tally_frame_retained r.2 hv y j hj q hq).1
  have hΔ : 0 < sp.Δ := r.1.ΔAC_pos
  have hnon := evtTime_nonneg hv j
  have regularPhase (hk : q.kind = .regular) : sp.ts q.slot + sp.Δ ≤ evtTime r j := by
    obtain ⟨_, _, _, _, _, hr, _, _, _, _⟩ := Family.regular_event hv y hq hk
    rw [← ht, (AC.regTally_iff.mp hr).1]
    simp only [Goldilocks.AC.ACParams.ts, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith
  have start : sp.ts q.slot ≤ evtTime r j := by
    rcases Compat.confirms_iff.mp hconfirm with ⟨hk, _⟩ | ⟨hk, _⟩
    · exact (le_add_of_nonneg_right hΔ.le).trans (regularPhase hk)
    · have hslot := (AC.optTally_iff.mp (Family.optimistic_event hv y hq hk)).1
      rw [hslot, ht]
      exact (ProtocolBlocks.ts_le_iff_le_slot sp hnon _).2 le_rfl
  have delay : evtTime r j ≤ sp.ts q.slot + 6 * sp.Δ := by
    rw [← ht]
    rcases Compat.confirms_iff.mp hconfirm with ⟨hk, _⟩ | ⟨hk, _⟩
    · obtain ⟨_, _, _, _, _, hr, _, _, _, _⟩ := Family.regular_event hv y hq hk
      rw [(AC.regTally_iff.mp hr).1]
      simp only [Goldilocks.AC.ACParams.ts, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith
    · exact (AC.optTally_iff.mp (Family.optimistic_event hv y hq hk)).2.1.le.trans
        (by change sp.ts q.slot + 2 * sp.Δ ≤ sp.ts q.slot + 6 * sp.Δ; linarith)
  exact ⟨start, regularPhase, delay⟩

open Classical in
/-- A fresh fast lock is below a holder's cast, emitted no later than its writer, and strictly
earlier for a regular writer. -/
private theorem written_fast_supporter {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    {l : Lock} {n : Nat} {y : V} {i : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r l n y i q x) (hfast : FastWriter r l y i q)
    (hf : q.kind = .regular → l.fast = true) :
    ∃ b m, m ≤ i ∧ (q.kind = .regular → m < i) ∧ EmittedAt r b m ∧
      RunExtends r l.target b.target := by
  obtain ⟨_, hi, _, _, _, _, hconfirm, _⟩ := writtenBy_iff.mp hw
  obtain ⟨start, regular, delay⟩ := writer_window' hv hw
  have hz : evtTime r i ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (i + 1) hi
  have hΔ := r.1.ΔAC_pos
  have hstart : max 0 (evtTime r i - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤
      4 * r.1.ΔAC * q.slot := by
    apply max_le (by positivity)
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    nlinarith
  rcases Compat.confirms_iff.mp hconfirm with ⟨hk, _⟩ | ⟨hk, _⟩
  · obtain ⟨_, _, j, hj, _, _, hE, path⟩ := outage_regular_fast_writer_cast hv hout hz hw hfast
      hk (hf hk) hstart (regular hk) le_rfl
    exact ⟨_, j, hj.le, fun _ => hj, hE, path⟩
  · obtain ⟨_, _, j, hj, _, _, hE, path⟩ := optimistic_writer_cast' hv hout hz hw hk hstart start
      le_rfl
    exact ⟨_, j, hj, (fun h => by rw [hk] at h; cases h), hE, path⟩

/-- The tally that emits a logged HEAD is new in that same entry. -/
private theorem head_tally_delta' {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p : Nat} {v : HeadVote (Fintype.card V)} (h : HonestHeadAt r y i p v)
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e) :
    ∃ q ∈ tallyDelta e, q.emittedHead = some v := by
  obtain ⟨-, -, e', he', ℓ, hcut, em, hem, hm⟩ := honestHeadAt_iff.mp h
  obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
  have heL := List.mem_of_getElem? he
  obtain ⟨self, hs⟩ := eventLog_ac_step r hv heL hcut
  have hem' : em ∈ ((epbsAC (Family.params (Reads.atCut r y i))).step self e'.acPre ℓ.frame
      (evtTime r i) ℓ.call).2 := by rw [hs]; exact hem
  obtain ⟨A, hA, ys, hys⟩ := AC.head_input_tallies hem' hm
  rw [hA] at hem' hs
  obtain ⟨q, hrp, hqv, -⟩ := AC.tryHead_head_tally hem' hm
  obtain ⟨qs, hqs⟩ := tryHead_tallies_append hem'
  have hpost : e'.acPost.tallies = (qs ++ q :: ys) ++ e'.acPre.tallies := by
    rw [← congrArg (fun w => w.1.tallies) hs, hqs, hrp, hys]
    simp
  refine ⟨q, ?_, hqv⟩
  rw [tallyDelta_eq, hpost, List.length_append, Nat.add_sub_cancel, List.take_left]
  simp

/-- Tallies of an earlier entry come first in the event's tally list. -/
private theorem tally_index_lt {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p' p : Nat} {e' e : LogEntry (Family.params (Reads.atCut r y i))}
    (he' : (eventLog r y i)[p']? = some e') (he : (eventLog r y i)[p]? = some e) (hlt : p' < p)
    {q Q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta e') (hQ : Q ∈ tallyDelta e) :
    ∃ a c : Nat, a < c ∧ (Reads.talliesAt r y i)[a]? = some q ∧
      (Reads.talliesAt r y i)[c]? = some Q := by
  rw [talliesAt_eq_eventLog hv, ← List.take_append_drop p (eventLog r y i), List.flatMap_append]
  have hqA : q ∈ ((eventLog r y i).take p).flatMap fun e => (tallyDelta e).reverse :=
    List.mem_flatMap.mpr ⟨e', List.mem_iff_getElem?.mpr ⟨p', by
      rw [List.getElem?_take_of_lt hlt]; exact he'⟩, List.mem_reverse.mpr hq⟩
  have hQB : Q ∈ ((eventLog r y i).drop p).flatMap fun e => (tallyDelta e).reverse :=
    List.mem_flatMap.mpr ⟨e, List.mem_iff_getElem?.mpr ⟨0, by
      rw [List.getElem?_drop]; simpa using he⟩, List.mem_reverse.mpr hQ⟩
  have key {α : Type} (X Y : List α) {u w : α} (hu : u ∈ X) (hw : w ∈ Y) :
      ∃ a c : Nat, a < c ∧ (X ++ Y)[a]? = some u ∧ (X ++ Y)[c]? = some w := by
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp hu
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hw
    have haL := (List.getElem?_eq_some_iff.mp ha).1
    refine ⟨a, X.length + c, by omega, by rw [List.getElem?_append_left haL]; exact ha, ?_⟩
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hc
  exact key _ _ hqA hQB

open Classical in
/-- **Every honest lock, and every lock before an honest cast, is below an earlier honest
HEAD**, given the same for the slow locks of honest cuts (`slowCut`). -/
theorem restored_lock_supporters {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    (slowCut : ∀ (y : V) (i : Nat), HonestCut r y i →
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, l.fast = false →
      ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < i ∧ EmittedAt r b m ∧
        RunExtends r l.target b.target) :
    (∀ y i, HonestCut r y i → ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      ∃ b m, m < i ∧ EmittedAt r b m ∧ RunExtends r l.target b.target) ∧
    ∀ (y : V) (i p : Nat) (v : HeadVote (Fintype.card V)), HonestHeadAt r y i p v →
      ∀ e : LogEntry (Family.params (Reads.atCut r y i)), (eventLog r y i)[p]? = some e →
      ∀ l ∈ e.acPre.locks, ∃ b m, m < i ∧ EmittedAt r b m ∧ RunExtends r l.target b.target := by
  have hv := clean.1
  have event (y : V) (i : Nat) (hy : HonestCut r y (i + 1))
      (h0 : ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
        ∃ b m, m < i ∧ EmittedAt r b m ∧ RunExtends r l.target b.target) :
      let Old := fun l : Lock => ∃ b m, m < i ∧ EmittedAt r b m ∧ RunExtends r l.target b.target
      let Weak := fun l : Lock => ∃ b m, m ≤ i ∧ EmittedAt r b m ∧
        RunExtends r l.target b.target
      let New := fun (p : Nat) (l : Lock) => ∃ p' < p,
        ∃ (e' : LogEntry (Family.params (Reads.atCut r y i))) (q : Tally (Fintype.card V))
          (x : Node), (eventLog r y i)[p']? = some e' ∧ q ∈ tallyDelta e' ∧
          q.kind = .optimistic ∧ Compat.Confirms (Family.params (Reads.atCut r y i)) q x ∧
          RunExtends r l.target x
      let Reg := fun p : Nat => ∃ p' < p,
        ∃ (e' : LogEntry (Family.params (Reads.atCut r y i))) (q : Tally (Fintype.card V)),
          (eventLog r y i)[p']? = some e' ∧ q ∈ tallyDelta e' ∧ q.kind = .regular
      let Good := fun (p : Nat) (l : Lock) =>
        Old l ∨ (Weak l ∧ New p l) ∨ (l.fast = false ∧ Reg p)
      (∀ l ∈ (Reads.atCut r y (i + 1)).node.ac.locks, Good (eventLog r y i).length l) ∧
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks, Good p l := by
    intro Old Weak New Reg Good
    have mono {p : Nat} {l : Lock} (h : Good p l) : Good (p + 1) l := by
      rcases h with h | ⟨hw, p', hp', rest⟩ | ⟨hf, p', hp', rest⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hw, p', Nat.lt_succ_of_lt hp', rest⟩)
      · exact Or.inr (Or.inr ⟨hf, p', Nat.lt_succ_of_lt hp', rest⟩)
    have down {p : Nat} {l l' : Lock} (h : RunExtends r l'.target l.target)
        (hfl : l.fast = l'.fast) (hl : Good p l) : Good p l' := by
      rcases hl with ⟨b, m, hm, hb, hp⟩ | ⟨⟨b, m, hm, hb, hp⟩, p', hp', e', q, x, he', hq, hk, hx,
        hpx⟩ | ⟨hf, hreg⟩
      · exact Or.inl ⟨b, m, hm, hb, h.trans hp⟩
      · exact Or.inr (Or.inl ⟨⟨b, m, hm, hb, h.trans hp⟩, p', hp', e', q, x, he', hq, hk, hx,
          h.trans hpx⟩)
      · exact Or.inr (Or.inr ⟨hfl ▸ hf, hreg⟩)
    apply eventLog_locks_forward (P := fun p ls => ∀ l ∈ ls, Good p l)
      (fun l hl => Or.inl (h0 l hl))
    intro p e he ih
    have hmem := List.mem_of_getElem? he
    cases hc : e.cut with
    | fg f => rw [eventLog_fg_locks hmem hc]; exact fun l hl => mono (ih l hl)
    | ac ℓ =>
      obtain ⟨self, hr⟩ := eventLog_ac_step r hv hmem hc
      by_cases hres : ℓ.call = .restart
      · rw [hres] at hr
        rw [← congrArg (fun z => z.1.locks) hr]
        exact fun l hl => mono (ih l hl)
      have hfr := acCall_frame_eq_replay he hc
      let st := fgBeforeCall r y i p
      have hb : BoundTree st.tree := by
        have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).2.1
        have hsub := (fgBeforeCall_tree_bounds (r := r) y i p).2
        exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hN C (hsub hC) P (hsub hP)
      have hil : i < r.2.events.length := hy.1
      have lift {x z : Node} (hx : Extends (eraseFrame ℓ.frame) x z) : RunExtends r x z := by
        have hsub := fgBeforeCall_honestBlocks hv hil hy.2 (p := p)
        have hF := (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1
        exact ⟨st.F, hsub hF, extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1)
          (hfr ▸ hx)⟩
      have hwrite := Compat.writeStep_step (t := evtTime r i) (AC.erase_anchored hb)
        (congrArg eraseFrame hfr.symm) e.acPre self ℓ.call hres
      rw [hr] at hwrite
      obtain ⟨_, qs, hqs, hw⟩ := Compat.writeStep_iff.mp hwrite
      intro l hl
      rcases hw l hl with ⟨k, hk, hfk, -, hx, -⟩ | ⟨q, hq, hqf, hqa, hopt, hw', hfast, hpool⟩
      · exact down (lift (hfr.symm ▸ hx)) hfk (mono (ih k hk))
      have hdelta : q ∈ tallyDelta e := by
        rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left]
        exact hq
      have hq' : q ∈ Reads.talliesAt r y i := (mem_talliesAt_iff hv).mpr ⟨p, e, he, hdelta⟩
      obtain ⟨x, hx, hcx⟩ := Compat.writes_iff.mp hw'
      have hpooled : ReadPooled r y i q := readPooled_iff.mpr fun b hb => by
        obtain ⟨hs, u, hu⟩ := hpool b hb
        exact ⟨hs, u, entry_heads_cut hv y hmem _ hu⟩
      have hEq : q.frame = eraseFrame ℓ.frame := hqf.trans (congrArg eraseFrame hfr.symm)
      have written : WrittenBy r l (i + 1) y i q x := writtenBy_iff.mpr
        ⟨Nat.lt_succ_self i, hil, hy.2, hq', hqa, hpooled, hcx, lift (hEq ▸ hx)⟩
      have fast : FastWriter r l y i q := fastWriter_iff.mpr fun hk hf' => by
        obtain ⟨f, x', hf', hfx, hcx', hsc, hB, hne⟩ := Compat.fastWrites_iff.mp (hfast hk hf')
        exact ⟨f, x', lift (hEq ▸ hf'), hfx, hcx', hsc, hB, hne⟩
      rcases Compat.confirms_iff.mp hcx with ⟨hk, -⟩ | ⟨hk, -⟩
      · cases hf : l.fast
        · exact Or.inr (Or.inr ⟨hf, p, Nat.lt_succ_self p, e, q, he, hdelta, hk⟩)
        · obtain ⟨b, m, -, hm, hb, hpath⟩ := written_fast_supporter hv hout written fast
            (fun _ => hf)
          exact Or.inl ⟨b, m, hm hk, hb, hpath⟩
      · obtain ⟨b, m, hm, -, hb, hpath⟩ := written_fast_supporter hv hout written fast
          (fun h => by rw [hk] at h; cases h)
        exact Or.inr (Or.inl ⟨⟨b, m, hm, hb, hpath⟩, p, Nat.lt_succ_self p, e, q, x, he, hdelta,
          hk, hcx, lift (hEq ▸ hx)⟩)
  have atCut : ∀ i y, HonestCut r y i → ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      ∃ b m, m < i ∧ EmittedAt r b m ∧ RunExtends r l.target b.target := by
    intro i
    induction i with
    | zero =>
      intro y _ l hl
      obtain ⟨j, hj, _⟩ := writer_atCut y 0 l hl
      omega
    | succ i ih =>
      intro y hy l hl
      cases hf : l.fast
      · exact slowCut y (i + 1) hy l hl hf
      rcases (event y i hy (ih y (honestCut_of_le hv (Nat.le_succ i) hy))).1 l hl with
        ⟨b, m, hm, hb, hp⟩ | ⟨⟨b, m, hm, hb, hp⟩, -⟩ | ⟨hf', -⟩
      · exact ⟨b, m, by omega, hb, hp⟩
      · exact ⟨b, m, by omega, hb, hp⟩
      · rw [hf] at hf'; cases hf'
  refine ⟨fun y i hy => atCut i y hy, ?_⟩
  intro y i p v cast e he l hl
  obtain ⟨hi, honest, -⟩ := honestHeadAt_iff.mp cast
  have hy : HonestCut r y (i + 1) := ⟨Nat.succ_le_of_lt hi, honest⟩
  obtain ⟨Q, hQ, hQv⟩ := head_tally_delta' hv cast he
  rcases (event y i hy (atCut i y (honestCut_of_le hv (Nat.le_succ i) hy))).2 p e he l hl with
    hold | ⟨-, p', hp', e', q, x, he', hq, hk, hcx, hpath⟩ | ⟨-, p', -, e', q, he', hq, hk⟩
  · exact hold
  · obtain ⟨a, c, hac, hqa, hQc⟩ := tally_index_lt hv he' he hp' hq hQ
    have hqm : q ∈ Reads.talliesAt r y i := (mem_talliesAt_iff hv).mpr ⟨p', e', he', hq⟩
    obtain ⟨b, m, hm, hb, -, hxb⟩ := optimistic_supporter_before_cast hv
      (outage_optimistic_committee_budget hv hout) hqm hk honest hcx
      (emittedAt_of_honestHeadAt hv cast) le_rfl
      (fun _ => own_head_absent_of_tally_lt hv honest hQc hQv hqa hac hk)
    exact ⟨b, m, hm, hb, hpath.trans hxb⟩
  · -- a regular tally runs at `+2Δ` of a slot, a HEAD cast in its slot's first `Δ`
    exfalso
    obtain ⟨ℓ', hℓ'⟩ := tallyDelta_ac he' hq
    have hreg := logged_regular_time hv he' hℓ' ((tallyDelta_eq e').symm ▸ hq) hk
    have hQm : Q ∈ Reads.talliesAt r y i := (mem_talliesAt_iff hv).mpr ⟨p, e, he, hQ⟩
    obtain ⟨_, _, lo, hi'⟩ := head_cast_sends hv hQm hQv
    change 4 * r.1.ΔAC * v.slot ≤ evtTime r i at lo
    change evtTime r i ≤ 4 * r.1.ΔAC * v.slot + r.1.ΔAC at hi'
    rw [hreg] at lo hi'
    have hΔ := r.1.ΔAC_pos
    push_cast at lo hi'
    rcases Nat.lt_or_ge (q.slot + 1) v.slot with h | h
    · have h' : ((q.slot : Time) + 1) + 1 ≤ v.slot := by exact_mod_cast h
      nlinarith
    · have h' : (v.slot : Time) ≤ (q.slot : Time) + 1 := by exact_mod_cast h
      nlinarith

end Consensus.EpbsGoldilocks.Correct

end
