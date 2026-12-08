module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageArmedCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window

set_option linter.style.longFile 3100

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- A declaration backed by the actual pool counts only holders or opponents in the
outage band. For a non-opponent, every held name is its honest cast: the alternative
pair backing would contradict uniqueness of honest emissions. -/
theorem outage_declaration_signers {r : (epbsSystem ep V).Run} {z : Time}
    (hv : (epbsSystem ep V).Valid r) {y : V} {i s : Nat}
    (hi : i ≤ r.2.events.length) {D : Declaration (Fintype.card V) Node}
    (backed : ∀ a ∈ D.held, a.slot = s ∧ (Reads.atCut r y i).node.ac.heads.counts a) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let K := r.2.sel (.c1 s)
    let H := K.filter fun k => r.2.key k ∈ R
    let B := K.filter fun k => r.2.key k ∈ O
    max 0 (z - η) ≤ 4 * r.1.ΔAC * s → r.2.cutTime i ≤ z →
    D.participants ⊆ H ∪ B ∧ ∀ a ∈ D.held, a.signer ∉ B → ∃ j < i, EmittedAt r a j := by
  intro η c R O K H B hws hiz
  let pool := (Reads.atCut r y i).node.ac.heads
  have emit {a : HeadVote (Fintype.card V)} {u : Time} (ha : (a, u) ∈ pool)
      (honest : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i)) :
      ∃ j < i, EmittedAt r a j := pool_ballot_emitted hv hi ha honest
  have seats {a : HeadVote (Fintype.card V)} {u : Time} (ha : (a, u) ∈ pool)
      (hs : a.slot = s) : a.signer ∈ K := by
    change a.signer ∈ r.2.sel (.c1 s)
    rw [← hs]
    exact (Compat.seated_iff.mp (Compat.seated_atCut hv y i)).2 _ ha
  have classify {a : HeadVote (Fintype.card V)} {u : Time} (ha : (a, u) ∈ pool)
      (hs : a.slot = s) : a.signer ∈ H ∪ B := by
    have hseat := seats ha hs
    by_cases hf : r.2.key a.signer ∈ r.2.point.faultyAt z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hseat, Finset.mem_union_right _ hf⟩)
    obtain ⟨j, hji, hj⟩ := emit ha (fun h => hf (r.2.point.faultyAt_mono hiz h))
    obtain ⟨q, hq, hqa, _⟩ := emittedAt_iff.mp hj
    have ht := (head_cast_sends hv hq hqa).2.2.1
    have hcast : Family.Sends r (r.2.key a.signer) j := by
      obtain ⟨qs, hqs, hqs'⟩ := Family.tallies_event hv (r.2.key a.signer) j
      unfold Reads.talliesAt at hq
      simp only [hqs, List.length_append, Nat.add_sub_cancel, List.take_left,
        List.mem_reverse] at hq
      obtain ⟨⟨e, he, ℓ, hℓ, em, hem, hmsg⟩, _⟩ := hqs' q hq a hqa
      exact Family.sends_of_entry he fun h =>
        Family.Silent.head h a (Family.headEntry_iff.mpr ⟨ℓ, hℓ, Or.inr ⟨em, hem, hmsg⟩⟩)
    have haw : r.1.awake (r.2.key a.signer) (evtTime r j) = true := by
      obtain ⟨t, h | ⟨o, h⟩⟩ := Family.sends_iff.mp hcast
      · rw [Family.evtTime_of h]
        exact hv.tick_awake _ _ (List.mem_of_getElem? h)
      · rw [Family.evtTime_of h]
        exact hv.deliver_awake _ _ _ (List.mem_of_getElem? h)
    have hm := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have hjz : evtTime r j ≤ z := (hm.cutTime_mono (j + 1) i (by omega) hi).trans hiz
    by_cases hr : r.2.key a.signer ∈ R
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hseat, hr⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hseat, Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, evtTime r j, hws.trans (hs ▸ ht), hjz, hf, haw⟩, hr⟩)⟩)
  have witness {a : HeadVote (Fintype.card V)} (ha : a ∈ pool.map Prod.fst) :
      ∃ u, (a, u) ∈ pool := by
    obtain ⟨⟨_, u⟩, hu, rfl⟩ := List.mem_map.mp ha
    exact ⟨u, hu⟩
  have parts : D.participants ⊆ H ∪ B := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hs, hc⟩ := backed a ha
    rcases hc with h | ⟨_, h, _, _, _, hvs, _, hvk, _⟩
    · obtain ⟨_, hu⟩ := witness h
      exact classify hu hs
    · obtain ⟨_, hu⟩ := witness h
      exact hvk ▸ classify hu (hvs.trans hs)
  refine ⟨parts, fun a ha hB => ?_⟩
  have hin := (Finset.mem_union.mp (parts (Finset.mem_image_of_mem _ ha))).resolve_right hB
  have hr : (r.2.point.retain z).Ready c (r.2.key a.signer) z :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hin).2).2
  have honest : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i) :=
    fun hf => hr.1 (r.2.point.faultyAt_mono hiz hf)
  rcases (backed a ha).2 with h | ⟨v, hb, v', hb', hne, hvs, hvs', hvk, hvk'⟩
  · obtain ⟨_, hu⟩ := witness h
    exact emit hu honest
  · obtain ⟨_, hu⟩ := witness hb
    obtain ⟨_, hu'⟩ := witness hb'
    obtain ⟨j, _, hj⟩ := emit hu (hvk.symm ▸ honest)
    obtain ⟨j', _, hj'⟩ := emit hu' (hvk'.symm ▸ honest)
    exact (hne ((honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) v v' j j' hj hj'
      (hvk.trans hvk'.symm) (hvs.trans hvs'.symm))).elim

open Classical in
/-- A half-committee score cannot consist only of opponents. The chosen
supporter is an actual earlier cast, not the name of an equivocation pair. -/
private theorem outage_half_score_cast {r : (epbsSystem ep V).Run} {T b₀ b₁ z : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hz : z ≤ r.2.horizon) {y : V} {i s : Nat} (hi : i ≤ r.2.events.length)
    {D : Declaration (Fintype.card V) Node} {P : Node → Prop}
    (backed : ∀ a ∈ D.held, a.slot = s ∧ (Reads.atCut r y i).node.ac.heads.counts a) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let K := r.2.sel (.c1 s)
    max 0 (z - η) ≤ 4 * r.1.ΔAC * s → 4 * r.1.ΔAC * s + r.1.ΔAC ≤ z →
    r.2.cutTime i ≤ z →
    K.Nonempty → K.card ≤ 2 * D.score P →
    ∃ a ∈ D.support, ∃ j < i, a.slot = s ∧ P a.target ∧
      r.2.key a.signer ∈ R ∧ EmittedAt r a j := by
  intro η c R K hws hvote hiz hne hscore
  let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
  let H := K.filter fun k => r.2.key k ∈ R
  let B := K.filter fun k => r.2.key k ∈ O
  obtain ⟨parts, emitted⟩ := outage_declaration_signers hv hi backed hws hiz
  have counts : 2 * B.card < K.card := (outage_vote_signer_counts hout s z hz hne
    ⟨hws.trans (le_add_of_nonneg_right r.1.ΔAC_pos.le), hvote⟩).2
  obtain ⟨S, hS, hpart, hballot⟩ := Compat.exists_score_set (D := D) (P := P)
  have outside : ∃ k ∈ S, k ∉ B := by
    by_contra! h
    have hs := Finset.card_le_card h
    omega
  obtain ⟨k, hk, hkB⟩ := outside
  obtain ⟨a, ha, rfl, hs, hp, _⟩ := hballot k hk
  have haR := (Finset.mem_union.mp (parts (hpart hk))).resolve_right hkB
  obtain ⟨j, hj, hjE⟩ := emitted a ha hkB
  exact ⟨a, hs, j, hj, (backed a ha).1, hp, (Finset.mem_filter.mp (show _ ∈ H from haR)).2, hjE⟩

open Classical in
/-- The fast target of a regular writer is below a holder's supporting cast.
It is the half-committee fast score, not the regular result's majority, that
provides a holder even when only a few seats participate. -/
theorem outage_regular_fast_writer_cast {r : (epbsSystem ep V).Run} {T b₀ b₁ z : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hz : z ≤ r.2.horizon)
    {l : Lock} {n : Nat} {y : V} {i : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r l n y i q x) (hfast : FastWriter r l y i q)
    (hk : q.kind = .regular) (hf : l.fast = true) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot →
    4 * r.1.ΔAC * q.slot + r.1.ΔAC ≤ z → evtTime r i ≤ z →
    ∃ a ∈ q.heads.support, ∃ j < i, a.slot = q.slot ∧ r.2.key a.signer ∈ R ∧
      EmittedAt r a j ∧ RunExtends r l.target a.target := by
  intro η c R hstart hvote htime_le
  let sp := Family.params (Reads.atCut r y i)
  obtain ⟨_, hi, hy, hq, _, pool, _, _⟩ := writtenBy_iff.mp hw
  obtain ⟨f, _, hlf, _, _, hscore, _, _⟩ := fastWriter_iff.mp hfast hk hf
  have hcard := hv.selValid (.c1 q.slot)
  change (r.2.sel (.c1 q.slot)).card = min ep.headSeats (Fintype.card V) at hcard
  have hne : (r.2.sel (.c1 q.slot)).Nonempty := Finset.card_pos.mp
    (hcard ▸ lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have backed a (ha : a ∈ q.heads.held) :
      a.slot = q.slot ∧ (Reads.atCut r y (i + 1)).node.ac.heads.counts a := by
    obtain ⟨hs, u, hu⟩ := readPooled_iff.mp pool a (Finset.mem_union_left _ ha)
    exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(a, u), hu, rfl⟩)⟩
  have hseats : (r.2.sel (.c1 q.slot)).card = sp.committeeSize := hcard.trans (min_comm ..)
  obtain ⟨a, ha, j, hji, hs, path, hR, hE⟩ := outage_half_score_cast hv hout
    hz hi backed (P := Extends q.frame f) hstart hvote htime_le hne (hseats ▸ hscore)
  have hji' : j < i := by
    refine (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hji)).resolve_right fun eq => ?_
    subst j
    obtain ⟨_, _, _, htime, _, hr, _, _, _⟩ := Family.regular_event hv y hq hk
    have ht := (AC.regTally_iff.mp hr).1
    have hvote := (emittedAt_time hv hE).2
    rw [hs] at hvote
    change evtTime r i ≤ 4 * r.1.ΔAC * (q.slot : Time) + r.1.ΔAC at hvote
    change q.time = 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC at ht
    have hΔ := r.1.ΔAC_pos
    push_cast at ht
    rw [mul_add, mul_one] at ht
    linarith only [htime, hvote, ht, hΔ]
  exact ⟨a, ha, j, hji', hs, hR, hE, hlf.trans (runExtends_of_tally hv hi hy hq path)⟩

open Classical in
/-- An optimistic writer may use a same-event HEAD, before the voting deadline. -/
private theorem outage_optimistic_writer_cast_before_deadline {r : (epbsSystem ep V).Run}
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

open Classical in
/-- An optimistic writer's actual quorum contains a holder, possibly emitted
in the same event. -/
theorem outage_optimistic_writer_cast {r : (epbsSystem ep V).Run} {T b₀ b₁ z : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hz : z ≤ r.2.horizon)
    {l : Lock} {n : Nat} {y : V} {i : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r l n y i q x) (hk : q.kind = .optimistic) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot →
    4 * r.1.ΔAC * q.slot + r.1.ΔAC ≤ z → evtTime r i ≤ z →
    ∃ a ∈ q.heads.support, ∃ j ≤ i, a.slot = q.slot ∧ r.2.key a.signer ∈ R ∧
      EmittedAt r a j ∧ RunExtends r l.target a.target :=
  fun start vote => outage_optimistic_writer_cast_before_deadline hv hout hz hw hk start
    ((le_add_of_nonneg_right r.1.ΔAC_pos.le).trans vote)

/-- A post-stop writer's tally cannot reach back past the lower window bound:
even the delayed regular tally is at most six Δ after its voting slot starts. -/
private theorem outage_post_stop_writer_window {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁)
    (hv : (epbsSystem ep V).Valid r) {l : Lock} {n j : Nat} {y : V}
    {q : Tally (Fintype.card V)} {x : Node} (written : WrittenBy r l n y j q x)
    (afterStop : b₀ < evtTime r j) :
    let sp := Family.params (Reads.atCut r y j)
    T < sp.ts q.slot ∧ ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts q.slot ∧
      sp.ts q.slot ≤ evtTime r j ∧ (q.kind = .regular → sp.ts q.slot + sp.Δ ≤ evtTime r j) ∧
      evtTime r j ≤ sp.ts q.slot + 6 * sp.Δ := by
  intro sp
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
  have hΔAC := r.1.ΔAC_pos
  have hk : 0 ≤ (4 * (ep.k : Time)) * r.1.ΔAC := by positivity
  have lag := hout.1.2.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at lag
  push_cast at lag
  change evtTime r j ≤ 4 * r.1.ΔAC * (q.slot : Int) + 6 * r.1.ΔAC at delay
  refine ⟨?_, ?_, start, regularPhase, delay⟩
  · change T < 4 * r.1.ΔAC * (q.slot : Int)
    linarith only [lag, afterStop, delay, hk]
  rw [ProtocolBlocks.outageWinStart_eq]
  apply (min_le_left _ _).trans
  apply max_le
  · change 0 ≤ 4 * r.1.ΔAC * (q.slot : Int)
    positivity
  · change b₀ - (4 * (ep.k : Time) + 6) * r.1.ΔAC ≤ 4 * r.1.ΔAC * (q.slot : Int)
    linarith only [afterStop, delay, hk]

/-- Compare an anchored node at a cut through the stop against the source
origin. The genesis case and the logged origin case do not require a tally. -/
private theorem outage_pre_stop_anchored_compatible {r : (epbsSystem ep V).Run} {b₀ : Time}
    (clean : CleanRun r) (kernel : PrefixKernel r b₀) {s i : Nat} {a P x : Node}
    (source : OriginBy r b₀ s P) (below : RunExtends r a P)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (hi : i ≤ r.2.events.length) (ht : r.2.cutTime i ≤ b₀)
    (anchored : Anchored r i x) : CompatibleNodes r a x := by
  rcases anchored with h | ⟨Q, ⟨y, j, p, hj, hy, hQ⟩, hxQ⟩
  · exact Or.inr (h.symm ▸ genesis)
  obtain ⟨s', hs'⟩ := confirmedEvent_iff_exists_slot.mp hQ
  have htime := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  have origin : OriginBy r b₀ s' Q := originBy_iff.mpr
    ⟨y, j, p, hj.trans_le hi, (htime.cutTime_mono (j + 1) i hj hi).trans ht, hy, hs'⟩
  exact kernel.compatible_below_origins clean source origin below hxQ

/-- At any pre-stop FG call, even a lock written earlier in the same event
already has a bounded origin. No bound on a later use of that lock is assumed. -/
private theorem outage_pre_stop_entry_lock_compatible {r : (epbsSystem ep V).Run} {b₀ : Time}
    (clean : CleanRun r) (kernel : PrefixKernel r b₀) {s i p : Nat} {y : V} {a P : Node}
    (source : OriginBy r b₀ s P) (below : RunExtends r a P)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (hi : HonestCut r y (i + 1)) (ht : evtTime r i ≤ b₀)
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {l : Lock} (hl : l ∈ e.acPre.locks) : CompatibleNodes r a l.target :=
  outage_pre_stop_anchored_compatible clean kernel source below genesis hi.1 ht
    (entry_locks_anchored clean.1 hi he hl)

open Classical in
/-- Replay compatibility for the selected lock kinds. Carried or clipped locks
inherit compatibility; only a fresh writer needs a new proof. -/
theorem outage_stored_of_writers {r : (epbsSystem ep V).Run} {b₀ : Time}
    (clean : CleanRun r) {a : Node} {cut : Nat}
    (kernel : PrefixKernel r b₀) {s : Nat} {P : Node}
    (source : OriginBy r b₀ s P) (below : RunExtends r a P)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (stop_nonneg : 0 ≤ b₀) (selected : Bool → Prop)
    (writers : ∀ {y i l q x}, b₀ < evtTime r i → WrittenBy r l cut y i q x →
      FastWriter r l y i q → (q.kind = .optimistic → l.fast = true) → selected l.fast →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
        (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
        (eventLog r y i)[p]? = some e → e.cut = .ac ℓ → q ∈ tallyDelta e →
        q.frame = eraseFrame ℓ.frame → l ∈ e.acPost.locks →
        (∀ k ∈ e.acPre.locks, selected k.fast → CompatibleNodes r a k.target) →
        CompatibleNodes r a l.target) :
    (∀ y i, i ≤ cut → HonestCut r y i →
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, selected l.fast → CompatibleNodes r a l.target) ∧
    (∀ y i, i < cut → HonestCut r y (i + 1) →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks, selected l.fast →
        CompatibleNodes r a l.target) := by
  let stop := ((epbsSystem ep V).trace r).endCut b₀
  have hstop := cutTime_endCut_le clean.1 stop_nonneg
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  have ltStop {i : Nat} (hi : i < r.2.events.length) (ht : evtTime r i ≤ b₀) : i < stop :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_findGreatest (Nat.succ_le_of_lt hi) ht)
  have down {x y : Node} (h : RunExtends r x y) :
      CompatibleNodes r a y → CompatibleNodes r a x := by
    rintro (ha | ha)
    · exact run_extends_total clean ha h
    · exact Or.inr (h.trans ha)
  have event (y : V) (i : Nat) (hi : i < cut) (hy : HonestCut r y (i + 1))
      (afterStop : b₀ < evtTime r i)
      (h0 : ∀ l ∈ (Reads.atCut r y i).node.ac.locks, selected l.fast →
        CompatibleNodes r a l.target) :
      (∀ l ∈ (Reads.atCut r y (i + 1)).node.ac.locks, selected l.fast →
        CompatibleNodes r a l.target) ∧
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks, selected l.fast →
        CompatibleNodes r a l.target := by
    let Good (ls : List Lock) := ∀ l ∈ ls, selected l.fast → CompatibleNodes r a l.target
    apply eventLog_locks_forward (P := fun _ => Good) h0
    intro p e he ih
    have hmem := List.mem_of_getElem? he
    cases hc : e.cut with
    | fg f => rw [eventLog_fg_locks hmem hc]; exact ih
    | ac ℓ =>
      obtain ⟨self, hr⟩ := eventLog_ac_step r clean.1 hmem hc
      by_cases hres : ℓ.call = .restart
      · rw [hres] at hr
        rw [← congrArg (fun z => z.1.locks) hr]
        exact ih
      have hfr := acCall_frame_eq_replay he hc
      let st := fgBeforeCall r y i p
      have hb : BoundTree st.tree := by
        have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).2.1
        have hsub := (fgBeforeCall_tree_bounds (r := r) y i p).2
        exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hN C (hsub hC) P (hsub hP)
      have hil : i < r.2.events.length := hy.1
      have lift {x z : Node} (hx : Extends (eraseFrame ℓ.frame) x z) : RunExtends r x z := by
        have hsub := fgBeforeCall_honestBlocks clean.1 hil hy.2 (p := p)
        have hF := (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1
        exact ⟨st.F, hsub hF, extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1)
          (hfr ▸ hx)⟩
      have hwrite := Compat.writeStep_step (t := evtTime r i) (AC.erase_anchored hb)
        (congrArg eraseFrame hfr.symm) e.acPre self ℓ.call hres
      rw [hr] at hwrite
      obtain ⟨_, qs, hqs, hw⟩ := Compat.writeStep_iff.mp hwrite
      intro l hl hf
      rcases hw l hl with ⟨k, hk, hfk, _, hx, -⟩ | ⟨q, hq, hqf, hqa, hopt, hw', hfast, hpool⟩
      · exact down (lift (hfr.symm ▸ hx)) (ih k hk (hfk.symm ▸ hf))
      have hdelta : q ∈ tallyDelta e := by
        rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left]
        exact hq
      have hq' : q ∈ Reads.talliesAt r y i := (mem_talliesAt_iff clean.1).mpr ⟨p, e, he, hdelta⟩
      obtain ⟨x, hx, hcx⟩ := Compat.writes_iff.mp hw'
      have hpooled : ReadPooled r y i q := readPooled_iff.mpr fun b hb => by
        obtain ⟨hs, u, hu⟩ := hpool b hb
        exact ⟨hs, u, entry_heads_cut clean.1 y hmem _ hu⟩
      have hEq : q.frame = eraseFrame ℓ.frame := hqf.trans (congrArg eraseFrame hfr.symm)
      have written : WrittenBy r l cut y i q x := writtenBy_iff.mpr
        ⟨hi, hil, hy.2, hq', hqa, hpooled, hcx, lift (hEq ▸ hx)⟩
      have fast : FastWriter r l y i q := fastWriter_iff.mpr fun hk hf' => by
        obtain ⟨f, x', hf', hfx, hcx', hsc, hB, hne⟩ := Compat.fastWrites_iff.mp (hfast hk hf')
        exact ⟨f, x', lift (hEq ▸ hf'), hfx, hcx', hsc, hB, hne⟩
      exact writers afterStop written fast hopt hf p e ℓ he hc hdelta hEq hl ih
  have preCut (y : V) (i : Nat) (hy : HonestCut r y i) (ht : r.2.cutTime i ≤ b₀) :
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, selected l.fast → CompatibleNodes r a l.target := by
    intro l hl _
    obtain ⟨j, hj, p, w, hw, _, _, _, hlL, hLw⟩ := lockOrigin_slotted_held_atCut clean.1 i hy l hl
    have hyj := honestCut_of_le clean.1 (Nat.succ_le_of_lt hj) hy
    have htime := (laws.cutTime_mono (j + 1) i (Nat.succ_le_of_lt hj) hy.1).trans ht
    exact kernel.compatible_below_origins clean source
      (originBy_iff.mpr ⟨y, j, p, hyj.1, htime, hyj.2, hw⟩) below (hlL.trans hLw)
  have atCut (y : V) (i : Nat) (hi : stop ≤ i) (hic : i ≤ cut) (hy : HonestCut r y i) :
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, selected l.fast → CompatibleNodes r a l.target := by
    induction i, hi using Nat.le_induction with
    | base => exact preCut y _ hy hstop
    | succ i hi ih =>
      have hil : i < r.2.events.length := hy.1
      have ht : b₀ < evtTime r i := lt_of_not_ge fun h => (ltStop hil h).not_ge hi
      exact (event y i (by omega) hy ht (ih (by omega)
        (honestCut_of_le clean.1 (Nat.le_succ i) hy))).1
  refine ⟨?_, ?_⟩
  · intro y i hi hy
    rcases le_total stop i with h | h
    · exact atCut y i h hi hy
    · exact preCut y i hy ((laws.cutTime_mono i stop h (Nat.findGreatest_le _)).trans hstop)
  · intro y i hi hy p e hp l hl hf
    by_cases hstop' : evtTime r i ≤ b₀
    · exact outage_pre_stop_entry_lock_compatible clean kernel source below genesis hy hstop' hp hl
    have hcut : stop ≤ i := by
      by_contra! h
      exact hstop' ((laws.cutTime_mono (i + 1) stop h (Nat.findGreatest_le _)).trans hstop)
    exact (event y i hi hy (lt_of_not_ge hstop')
      (atCut y i hcut hi.le (honestCut_of_le clean.1 (Nat.le_succ i) hy))).2 p e hp l hl hf

theorem outage_live_fast_of_entry_locks {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {a : Node} {cut : Nat}
    (stored : ∀ y i, i < cut → HonestCut r y (i + 1) →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks, l.fast = true →
        CompatibleNodes r a l.target) : OutageLiveFastCompatible r a cut := by
  apply outageLiveFastCompatible_of_stored clean
  intro y i hi hy e he ℓ hℓ _
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hil := (isCall_of_log_index (List.getElem?_eq_some_iff.mp hp).1).1
  have hsub := fgBeforeCall_honestBlocks clean.1 hil hy (p := p)
  constructor
  · rw [acCall_frame_eq_replay hp hℓ]
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hsub hC.1, rfl⟩
  · exact fun l hl hf _ => stored y i hi ⟨hil, hy⟩ p e hp l hl hf

open Classical in
/-- The fast specialization also covers the projected fast locks at FG calls. -/
theorem outage_live_fast_of_writers {r : (epbsSystem ep V).Run} {b₀ : Time}
    (clean : CleanRun r) {a : Node} {cut : Nat}
    (kernel : PrefixKernel r b₀) {s : Nat} {P : Node}
    (source : OriginBy r b₀ s P) (below : RunExtends r a P)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (stop_nonneg : 0 ≤ b₀)
    (writers : ∀ {y i l q x}, b₀ < evtTime r i → WrittenBy r l cut y i q x →
      FastWriter r l y i q → l.fast = true → CompatibleNodes r a l.target) :
    (∀ y i, i < cut → HonestCut r y (i + 1) →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks, l.fast = true →
        CompatibleNodes r a l.target) ∧ OutageLiveFastCompatible r a cut := by
  have stored := (outage_stored_of_writers clean kernel source below genesis stop_nonneg (· = true)
    (fun h w f _ hf _ _ _ _ _ _ _ _ _ => writers h w f hf)).2
  exact ⟨stored, outage_live_fast_of_entry_locks clean stored⟩

open Classical in
/-- A fixed-window writer puts its fast target below an actual holder cast. -/
theorem outage_window_fast_writer_compatible {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) {a : Node}
    {cut i : Nat} {y : V} {l : Lock} {q : Tally (Fintype.card V)} {x : Node}
    (stop : b₀ < evtTime r i) (written : WrittenBy r l cut y i q x)
    (fast : FastWriter r l y i q) (hf : l.fast = true) :
    let sp := Family.params (Reads.atCut r y i)
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    evtTime r i ≤ z →
    (T < sp.ts q.slot → ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts q.slot →
      ∀ k ≤ i, ∀ b : HeadVote (Fintype.card V), b.slot = q.slot → r.2.key b.signer ∈ R →
        EmittedAt r b k → RunExtends r a b.target) → CompatibleNodes r a l.target := by
  intro sp z η c R hz line
  obtain ⟨_, _, _, _, _, _, hcx, _⟩ := writtenBy_iff.mp written
  obtain ⟨later, hw₀, start, phase, _⟩ := outage_post_stop_writer_window hout clean.1 written stop
  have hlook := (outage_window_start_le hout (Fintype.card_pos_iff.mpr ⟨y⟩)
    clean.1.horizon_nonneg).trans hw₀
  have hhor := ProtocolBlocks.outageWinEnd_le_horizon sp b₁ r.2.horizon
  rcases Compat.confirms_iff.mp hcx with h | h
  · obtain ⟨b, _, k, hki, hb, hR, hE, hbelow⟩ :=
      outage_regular_fast_writer_cast clean.1 hout hhor written fast h.1 hf hlook
        ((phase h.1).trans hz) hz
    exact run_extends_total clean (line later hw₀ k hki.le b hb hR hE) hbelow
  · obtain ⟨b, _, k, hki, hb, hR, hE, hbelow⟩ :=
      outage_optimistic_writer_cast_before_deadline clean.1 hout hhor written h.1 hlook
        (start.trans hz) hz
    exact run_extends_total clean (line later hw₀ k hki b hb hR hE) hbelow

open Classical in
private theorem outage_live_fast_of_lines {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) {a : Node} {cut : Nat}
    (kernel : PrefixKernel r b₀) {s : Nat} {P : Node}
    (source : OriginBy r b₀ s P) (below : RunExtends r a P)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (stop_nonneg : 0 ≤ b₀)
    (window : ∀ y i, i < cut → b₀ < evtTime r i →
      let sp := Family.params (Reads.atCut r y i)
      evtTime r i ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon)
    (line : ∀ (v : V) (j s : Nat), j < cut → j < r.2.events.length → b₀ < evtTime r j →
      let sp := Family.params (Reads.atCut r v j)
      let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      let R := (r.2.point.retain z).readyAt c z
      T < sp.ts s → ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts s →
      ∀ k ≤ j, ∀ b : HeadVote (Fintype.card V), b.slot = s → r.2.key b.signer ∈ R →
        EmittedAt r b k → RunExtends r a b.target) :
    (∀ y i, i < cut → HonestCut r y (i + 1) →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks, l.fast = true →
        CompatibleNodes r a l.target) ∧ OutageLiveFastCompatible r a cut := by
  apply outage_live_fast_of_writers clean kernel source below genesis stop_nonneg
  intro y i l q x afterStop written fast hf
  obtain ⟨hi, hil, _, _, _, _, _, _⟩ := writtenBy_iff.mp written
  exact outage_window_fast_writer_compatible clean hout afterStop written fast hf
    (window y i hi afterStop) (line y i q.slot hi hil afterStop)

open Classical ProtocolBlocks in
/-- A writer beyond the arming window must score a strictly later restored slot.
Count at the writing event itself; the supporting cast is no later than that event. -/
theorem outage_late_fast_writer_compatible {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {a : Node} {cut i : Nat} {y : V} {l : Lock} {q : Tally (Fintype.card V)} {x : Node}
    (written : WrittenBy r l cut y i q x) (fast : FastWriter r l y i q) (hf : l.fast = true)
    (stop : b₀ < evtTime r i) :
    let sp := clock ep (Model.pubOf r.1) hn
    let j₁ := outageRestoredLabel sp b₁
    sp.ts j₁ + 6 * sp.Δ ≤ b₁ + (4 * (ep.k : Time) + 6) * sp.Δ →
    outageWinEnd sp b₁ r.2.horizon < evtTime r i →
    (∀ k ≤ i, ∀ b : HeadVote (Fintype.card V), EmittedAt r b k → j₁ < b.slot →
      RunExtends r a b.target) → CompatibleNodes r a l.target := by
  intro sp j₁ gate late casts
  obtain ⟨_, hi, _, _, _, _, hcx, _⟩ := writtenBy_iff.mp written
  have hor := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1).cutTime_le_horizon
    (i + 1) (Nat.succ_le_of_lt hi)
  have above : b₁ + (4 * (ep.k : Time) + 6) * sp.Δ < evtTime r i := by
    rw [outageWinEnd_eq] at late
    exact (min_lt_iff.mp late).resolve_right (not_lt_of_ge hor)
  obtain ⟨_, _, start, phase, delay⟩ := outage_post_stop_writer_window hout clean.1 written stop
  have slot : j₁ < q.slot := by
    by_contra! h
    have hts := (ts_le_iff sp).2 (show (q.slot : Int) ≤ j₁ by exact_mod_cast h)
    exact (not_lt_of_ge (delay.trans ((add_le_add_left hts _).trans gate))) above
  have hlook : max 0 (evtTime r i - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤
      4 * r.1.ΔAC * q.slot := by
    have hΔ := r.1.ΔAC_pos
    refine max_le (by positivity) ?_
    change evtTime r i ≤ 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC at delay
    have hk : 0 ≤ (12 * (ep.k : Time)) * r.1.ΔAC := by positivity
    linarith only [delay, hk, hΔ]
  rcases Compat.confirms_iff.mp hcx with h | h
  · obtain ⟨b, _, k, hki, hb, _, hE, hbelow⟩ :=
      outage_regular_fast_writer_cast clean.1 hout hor written fast h.1 hf hlook (phase h.1) le_rfl
    exact run_extends_total clean (casts k hki.le b hE (hb ▸ slot)) hbelow
  · obtain ⟨b, _, k, hki, hb, _, hE, hbelow⟩ :=
      outage_optimistic_writer_cast_before_deadline clean.1 hout hor written h.1 hlook start le_rfl
    exact run_extends_total clean (casts k hki b hE (hb ▸ slot)) hbelow

open Classical in
/-- The holder casts needed by the lock replay, through a strict event cut. -/
def OutageHolderLine {r : (epbsSystem ep V).Run} (hn : 0 < (Model.pubOf r.1).n)
    (T b₀ b₁ : Time) (a : Node) (cut : Nat) : Prop :=
  let sp := clock ep (Model.pubOf r.1) hn
  let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
  let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let R := (r.2.point.retain z).readyAt c z
  ∀ i < cut, ∀ b : HeadVote (Fintype.card V), EmittedAt r b i → r.2.key b.signer ∈ R →
    T < sp.ts b.slot → w ≤ sp.ts b.slot → evtTime r i ≤ z → RunExtends r a b.target

open Classical in
theorem outageHolderLine_iff {r : (epbsSystem ep V).Run} {hn : 0 < (Model.pubOf r.1).n}
    {T b₀ b₁ : Time} {a : Node} {cut : Nat} :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    OutageHolderLine (r := r) hn T b₀ b₁ a cut ↔
      ∀ i < cut, ∀ b : HeadVote (Fintype.card V), EmittedAt r b i →
        r.2.key b.signer ∈ (r.2.point.retain z).readyAt c z →
        T < sp.ts b.slot → w ≤ sp.ts b.slot → evtTime r i ≤ z → RunExtends r a b.target := by
  exact Iff.rfl

theorem OutageHolderLine.mono {r : (epbsSystem ep V).Run} {hn : 0 < (Model.pubOf r.1).n}
    {T b₀ b₁ : Time} {a : Node} {cut cut' : Nat} (h : OutageHolderLine (r := r) hn T b₀ b₁ a cut)
    (hle : cut' ≤ cut) : OutageHolderLine (r := r) hn T b₀ b₁ a cut' :=
  fun i hi => h i (hi.trans_le hle)

open Classical in
/-- The strict cut excludes the current event but includes every previous
actual holder ballot in the arming band, including transitional slots. -/
theorem OutageHolderLine.cast_extends {r : (epbsSystem ep V).Run}
    {hn : 0 < (Model.pubOf r.1).n} {T b₀ b₁ : Time} {a : Node} {cut : Nat}
    (line : OutageHolderLine (r := r) hn T b₀ b₁ a cut)
    {i : Nat} {b : HeadVote (Fintype.card V)} (hi : i < cut) (hem : EmittedAt r b i) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    r.2.key b.signer ∈ (r.2.point.retain z).readyAt c z →
      T < sp.ts b.slot → w ≤ sp.ts b.slot → evtTime r i ≤ z → RunExtends r a b.target :=
  line i hi b hem

open Classical in
/-- First extend the current holder cast from strictly earlier FG sources. Then use that
cast, including one emitted in the writing event itself, to extend the FG-source invariant. -/
theorem outage_holder_and_fast_lines {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {a P : Node} {s cut : Nat} (kernel : PrefixKernel r b₀) (source : OriginBy r b₀ s P)
    (sourceStart : 4 * r.1.ΔAC * s ≤ T) (below : RunExtends r a P)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a) (stop_nonneg : 0 ≤ b₀)
    (window : ∀ y i, i < cut → b₀ < evtTime r i →
      let sp := Family.params (Reads.atCut r y i)
      evtTime r i ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon)
    (step : ∀ i < cut, b₀ < evtTime r i → OutageHolderLine (r := r) hn T b₀ b₁ a i →
      (∀ k ≤ i, OutageLiveFastCompatible r a k) →
      let sp := clock ep (Model.pubOf r.1) hn
      let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
      let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      let R := (r.2.point.retain z).readyAt c z
      ∀ b : HeadVote (Fintype.card V), EmittedAt r b i → r.2.key b.signer ∈ R →
        T < sp.ts b.slot → w ≤ sp.ts b.slot → evtTime r i ≤ z → RunExtends r a b.target) :
    OutageHolderLine (r := r) hn T b₀ b₁ a cut ∧ OutageLiveFastCompatible r a cut := by
  have fast {n : Nat} (hnc : n ≤ cut) (line : OutageHolderLine (r := r) hn T b₀ b₁ a n) :
      OutageLiveFastCompatible r a n := by
    exact (outage_live_fast_of_lines clean hout kernel source below genesis stop_nonneg
      (fun y i hi => window y i (hi.trans_le hnc)) (by
        intro y i j hi hil afterStop sp z η c R later hw k hki b hb hR hem
        have ht := evtTime_mono clean.1 hki hil
        exact line k (hki.trans_lt hi) b hem hR (hb ▸ later) (hb ▸ hw)
          (ht.trans (window y i (hi.trans_le hnc) afterStop)))).2
  suffices all : ∀ n ≤ cut, OutageHolderLine (r := r) hn T b₀ b₁ a n ∧
      (∀ k ≤ n, OutageLiveFastCompatible r a k) from
    ⟨(all cut le_rfl).1, (all cut le_rfl).2 cut le_rfl⟩
  intro n
  induction n with
  | zero =>
    intro h
    have empty : OutageHolderLine (r := r) hn T b₀ b₁ a 0 := by
      intro i hi
      omega
    exact ⟨empty, fun k hk => (Nat.eq_zero_of_le_zero hk).symm ▸ fast h empty⟩
  | succ n ih =>
    intro h
    obtain ⟨prev, locks⟩ := ih ((Nat.le_succ n).trans h)
    have line : OutageHolderLine (r := r) hn T b₀ b₁ a (n + 1) := by
      intro i hi b hem hR later hw hz
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
      · exact prev i hi' b hem hR later hw hz
      by_cases stop : evtTime r i ≤ b₀
      · obtain ⟨q, hq, hqb, hh⟩ := emittedAt_iff.mp hem
        obtain ⟨p, hp⟩ := honestHeadAt_of_recorded clean.1 hq hqb hh
        have hs : s < b.slot := by
          by_contra! hle
          have hts := (ProtocolBlocks.ts_le_iff (clock ep (Model.pubOf r.1) hn)).2
            (show (b.slot : Int) ≤ s by exact_mod_cast hle)
          exact (not_lt_of_ge (hts.trans sourceStart)) later
        exact below.trans (kernel.voteLine s P source _ i p b hp stop hs)
      exact step i (hi.trans_le h) (lt_of_not_ge stop) prev locks b hem hR later hw hz
    refine ⟨line, fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le hk with hkn | rfl
    · exact locks k (Nat.le_of_lt_succ hkn)
    · exact fast h line

open Classical in
/-- A sub-half unlock count at a real pool cut follows from compatibility of the
resolved non-opponent casts. No non-equivocation premise on the declaration is needed. -/
private theorem outage_unlock_count {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {y : V} {i s : Nat}
    (hi : i ≤ r.2.events.length) {D : Declaration (Fintype.card V) Node}
    {Φ : Frame (Fintype.card V)} {a : Node}
    (backed : ∀ v ∈ D.held, v.slot = s ∧ (Reads.atCut r y i).node.ac.heads.counts v)
    (support : D.support ⊆ D.held) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let B := (r.2.sel (.c1 s)).filter fun k => r.2.key k ∈ O
    w ≤ sp.ts s → sp.ts s + sp.Δ ≤ z → r.2.cutTime i ≤ z →
    (∀ v ∈ D.support, v.signer ∉ B → ∀ j < i, EmittedAt r v j →
      Extends Φ a v.target ∨ Extends Φ v.target a) →
    2 * (D.participants.filter fun k =>
      1 < (D.held.filter fun v => v.signer = k).card ∨ ∃ v ∈ D.support, v.signer = k ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize := by
  intro sp w z η c R O B hws hvz hiz hcompat
  have hcard := hv.selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hcard
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (hcard ▸
    lt_min ep.headSeats_pos hn)
  have hl : max 0 (z - η) ≤ w :=
    (outage_window_start_le (r := r) hout hn hv.horizon_nonneg)
  have hΔ : sp.Δ ≥ 0 := r.1.ΔAC_pos.le
  have hvw : max 0 (z - η) ≤ sp.ts s + sp.Δ :=
    (hl.trans hws).trans (le_add_of_nonneg_right hΔ)
  have hc := (outage_vote_signer_counts hout s z
    (ProtocolBlocks.outageWinEnd_le_horizon sp b₁ r.2.horizon) hne ⟨hvw, hvz⟩).2
  have emit := (outage_declaration_signers hv hi backed (hl.trans hws) hiz).2
  refine AC.unlock_count_lt_of_holders (sp := sp) (opponents := B) ?_ ?_ ?_
  · change 2 * B.card < min (Fintype.card V) ep.headSeats
    rw [min_comm, ← hcard]
    exact hc
  · intro k _ hB v hv' v' hv'' hk hk'
    obtain ⟨j, _, hj⟩ := emit v hv' (hk ▸ hB)
    obtain ⟨j', _, hj'⟩ := emit v' hv'' (hk' ▸ hB)
    exact (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) v v' j j' hj hj'
      (hk.trans hk'.symm) ((backed v hv').1.trans (backed v' hv'').1.symm)
  · intro k _ hB v hs hk
    obtain ⟨j, hji, hj⟩ := emit v (support hs) (hk ▸ hB)
    exact hcompat v hs (hk ▸ hB) j hji hj

open Classical in
/-- Bound the previous-batch conflicts of the actual call input, even if the
attempt emits no HEAD. A previous-batch vote cannot originate in this event. -/
private theorem outage_call_unlock_count {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} {A : State (Fintype.card V)}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ)
    (hinput : (A = eraseState e.acPre ∧ ℓ.call ≠ .restart) ∨ ∃ self,
      AC.tryHead (Family.params (Reads.atCut r y j)) A (eraseFrame ℓ.frame) (evtTime r j) self =
        (e.acPost, ℓ.emits)) {a : Node} :
    let sp := Family.params (Reads.atCut r y j)
    let t := evtTime r j
    let s := sp.slot t - 1
    let Φ := eraseFrame ℓ.frame
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let B := (r.2.sel (.c1 s)).filter fun k => r.2.key k ∈ O
    let D := AC.views sp A Φ t false
    w ≤ sp.ts s → t ≤ z →
    (∀ v ∈ D.support, v.slot = s → v.signer ∉ B → ∀ i < j, EmittedAt r v i →
      Extends Φ a v.target ∨ Extends Φ v.target a) →
    2 * (D.participants.filter fun k =>
      1 < (D.held.filter fun v => v.signer = k).card ∨ ∃ v ∈ D.support, v.signer = k ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize := by
  intro sp t s Φ w z η c R O B D hw hz hcompat
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  by_cases hs : sp.slot t = 0
  · have hD₀ : D.held = ∅ := by simp [D, AC.views, hs]
    simpa [Declaration.participants, hD₀, sp, clock] using lt_min hn ep.headSeats_pos
  have hj := (isCall_of_log_index (r := r) (List.getElem?_eq_some_iff.mp he).1).1
  have hem := List.mem_of_getElem? he
  have hmono : A.heads ⊆ e.acPost.heads := by
    rcases hinput with ⟨rfl, hc⟩ | ⟨self, hstep⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hem hℓ
      have h := (AC.headStep_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hc).1
      rw [hstep] at h
      exact fun x hx => (AC.headStep_iff.mp h).1 x hx
    · change AC.tryHead sp A Φ t self = (e.acPost, ℓ.emits) at hstep
      have h := (AC.headStep_tryHead A Φ t self).1
      rw [hstep] at h
      exact fun x hx => (AC.headStep_iff.mp h).1 x hx
  have sub : A.heads.map Prod.fst ⊆
      (Reads.atCut r y (j + 1)).node.ac.heads.map Prod.fst := by
    intro v hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨x, entry_heads_cut hv y hem x (hmono hx), rfl⟩
  have backed : ∀ v ∈ D.held, v.slot = s ∧ (Reads.atCut r y (j + 1)).node.ac.heads.counts v := by
    intro v hv'
    obtain ⟨hslot, hcount⟩ := AC.views_held_counts hv'
    refine ⟨hslot, ?_⟩
    rcases hcount with h | ⟨v₁, h₁, v₂, h₂, hrest⟩
    · exact Or.inl (sub h)
    · exact Or.inr ⟨v₁, sub h₁, v₂, sub h₂, hrest⟩
  have support : D.support ⊆ D.held := by
    have merge {base : Declaration (Fintype.card V) Node}
        (hb : base.support ⊆ base.held) (ds : List (Declaration (Fintype.card V) Node))
        (va res : HeadVote (Fintype.card V) → Prop) (b : Nat) :
        (base.merge b ds va res).support ⊆ (base.merge b ds va res).held := by
      let _ : DecidableEq Node := Classical.decEq _
      unfold Declaration.merge
      induction ds generalizing base with
      | nil => exact hb
      | cons d ds ih =>
        apply ih
        intro v hv'
        rcases Finset.mem_union.mp hv' with hv' | hv'
        · exact Finset.mem_union_left _ (hb hv')
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp (Finset.mem_filter.mp hv').1).1
    unfold D AC.views
    simp only [hs, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    apply merge
    exact Finset.filter_subset _ _
  have hlaw := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have h0 : 0 ≤ t := hlaw.cutTime_mono 0 (j + 1) (Nat.zero_le _) (Nat.succ_le_of_lt hj)
  have hbefore : sp.ts s + sp.Δ < t := by
    have hts := (ProtocolBlocks.ts_le_iff_le_slot sp h0 (sp.slot t)).2 le_rfl
    have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
    change 4 * r.1.ΔAC * (sp.slot t : Int) ≤ t at hts
    have hstep : (s : Int) + 1 = (sp.slot t : Int) := by dsimp [s]; omega
    change 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC < t
    rw [← hstep, mul_add, mul_one] at hts
    linarith
  refine outage_unlock_count (Φ := Φ) (a := a) hv hout hn (Nat.succ_le_of_lt hj)
    backed support hw (hbefore.le.trans hz) hz ?_
  intro v hv' hB i hi hem
  have hlt : i < j := by
    have hne : i ≠ j := by
      intro hij
      have hhi := (emittedAt_time hv hem).2
      rw [hij, (backed v (support hv')).1] at hhi
      exact hbefore.not_ge hhi
    omega
  exact hcompat v hv' (backed v (support hv')).1 hB i hlt hem

open Classical in
/-- The lock carries across the indexed call, including an attempt that did not
vote. The surrounding induction supplies compatibility of earlier holder votes
in the call's frame and domain membership before the call. -/
private theorem outage_logged_lock_carry {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ) {a : Node} {l : Lock} :
    let sp := Family.params (Reads.atCut r y j)
    let t := evtTime r j
    let s := sp.slot t - 1
    let Φ := eraseFrame ℓ.frame
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let B := (r.2.sel (.c1 s)).filter fun k => r.2.key k ∈ O
    w ≤ sp.ts s → t ≤ z →
    (∀ U : State sp.n, (U = eraseState e.acPre ∨ ∃ self,
      AC.tryHead sp U Φ t self = (e.acPost, ℓ.emits)) → ∀ v ∈ (AC.views sp U Φ t false).support,
      v.slot = s → v.signer ∉ B → ∀ i < j, EmittedAt r v i →
      Extends Φ a v.target ∨ Extends Φ v.target a) →
    Φ.tree.Finite → Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree →
    Φ.F ∈ Φ.tree → Extends Φ ⟨Φ.F.root, .pending⟩ a →
    AC.domain sp (eraseState e.acPre) Φ Φ.tree a →
    l ∈ e.acPre.locks → sp.slot t ≤ l.expiry → Extends Φ a l.target →
    ∃ x, Extends Φ a x ∧ {l with target := x} ∈ e.acPost.locks := by
  intro sp t s Φ w z η c R O B hw hz hcompat hTree hRoot hF hFa hDomain hl hExpiry hal
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
  have h := AC.step_keeps_armed_lock (pre := e.acPre) (Ψ := ℓ.frame) (t := t) self ℓ.call
    hTree hRoot hF hFa hDomain hl hExpiry hal ?_
  · rw [hr] at h
    exact h
  · intro U hU _
    have hinput : (U = eraseState e.acPre ∧ ℓ.call ≠ .restart) ∨ ∃ k,
        AC.tryHead sp U Φ t k = (e.acPost, ℓ.emits) := by
      rcases hU with ⟨hA, ht, _⟩ | heq
      · exact Or.inl ⟨hA, fun h => by rw [ht] at h; cases h⟩
      · exact Or.inr ⟨self, heq.trans hr⟩
    exact outage_call_unlock_count hv hout he hℓ hinput hw hz
      (hcompat U (hinput.imp And.left id))

open Classical in
/-- Resolved support, whether read from the pool or merged from a declaration,
names a block in the same frame that is used for the unlock test. -/
private theorem outage_support_root {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {v : HeadVote sp.n}
    (hv : v ∈ (AC.views sp A Φ t false).support) : ∃ B ∈ Φ.tree, B.root = v.target.root := by
  let _ : DecidableEq Node := Classical.decEq _
  by_cases hs : sp.slot t = 0
  · simp [AC.views, hs] at hv
  have stamp : A.headStamp Φ v < ⊤ := by
    have merge {base : Declaration sp.n Node} (hb : v ∈ base.support → A.headStamp Φ v < ⊤)
        (ds : List (Declaration sp.n Node)) (s : Nat) :
        v ∈ (base.merge s ds A.heads.counts (fun a => A.headStamp Φ a < ⊤)).support →
          A.headStamp Φ v < ⊤ := by
      unfold Declaration.merge
      induction ds generalizing base with
      | nil => exact hb
      | cons d ds ih =>
        apply ih
        intro h
        have hu := (@Finset.mem_union _ (inferInstance : DecidableEq (HeadVote sp.n)) ..).mp h
        rcases hu with h | h
        · exact hb h
        · exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) .. |>.mp h).2
    simp only [AC.views, hs, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hv
    refine merge ?_ _ _ hv
    intro h
    unfold State.headView Pool.read at h
    exact (Finset.mem_filter.mp h).2.trans_le le_top
  unfold State.headStamp at stamp
  split at stamp
  · rename_i h
    obtain ⟨B, hB, hr, _, _⟩ := h
    exact ⟨B, hB, hr⟩
  · exact (lt_irrefl _ stamp).elim

/-- Restrict run ancestry to a replayed call frame. A path from its finalized
tip provides the first endpoint for descent through the frame's held parents. -/
private theorem outage_call_extends {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ) (hj : HonestCut r y (j + 1))
    {a b : Node} (hb : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = b.root)
    (hab : RunExtends r a b) (source : (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root) ∨
      RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a) :
    Extends (eraseFrame ℓ.frame) a b := by
  let st := fgBeforeCall r y j p
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hf : ℓ.frame = st.toFrame := acCall_frame_eq_replay he hℓ
  rw [hf] at hb source ⊢
  have honest {B : Beacon (Fintype.card V)} (hB : B ∈ st.tree) :=
    store_honest_erased clean.1 hj ((fgBeforeCall_tree_bounds y j p).2 hB)
  obtain ⟨G, _, hpath⟩ := hab
  have h := extends_pullback (Φ := ⟨HonestBlocks r, G, ∅⟩)
    (Ψ := ⟨eraseBlock '' st.tree, eraseBlock st.F, ∅⟩) ?_ ?_ ?_ hpath
  · have ha : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = a.root := by
      rcases source with ha | ⟨F, _, hFa⟩
      · exact ha
      obtain ⟨_, ⟨E, hE, rfl⟩, hDr⟩ := h.2
      have hsub : st.tree ⊆ HonestBlocks r := fun E hE => (honest hE).2 ▸ (honest hE).1
      obtain ⟨W, hW, hWr, hFW⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
        (honestBlocks_root_inj clean) (hsub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1) hFa
      have hWE := honestBlocks_root_inj clean hW (hsub hE) (hWr.trans hDr.symm)
      subst W
      have hFE := ProtocolBlocks.anc_of_anc_universe hr (honestBlocks_coherent clean) hsub hFW hE
      exact ⟨eraseBlock E, ⟨E, ⟨hE, hFE⟩, rfl⟩, hDr⟩
    refine (extends_transport ?_ ?_ ha h.1).1
    · intro X hX Y hY hXY
      obtain ⟨X, hX, rfl⟩ := hX
      obtain ⟨Y, hY, rfl⟩ := hY
      exact honestBlocks_root_inj clean (honest hX).1 (honest hY.1).1 hXY
    · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hp
      exact ⟨Y, ⟨hY, hX.2.tail ⟨hX.1, hY, hp⟩⟩, rfl⟩
  · rintro X hX _ ⟨Y, hY, rfl⟩ hXY
    exact honestBlocks_root_inj clean hX (honest hY).1 hXY
  · rintro _ ⟨Y, hY, rfl⟩ X hX hp
    obtain ⟨D, hD, hDr⟩ := Store.parent_held hr hY hp
    exact ⟨D, hD, honestBlocks_root_inj clean (honest hD).1 hX hDr⟩
  · obtain ⟨_, ⟨B, hB, rfl⟩, hBr⟩ := hb
    exact ⟨eraseBlock B, ⟨B, hB.1, rfl⟩, hBr⟩

private theorem outage_replay_faults_lt_q {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁) {y : V} {j : Nat}
    (hj : HonestCut r y (j + 1)) :
    let t := r.2.cutTime (j + 1)
    ({k | r.2.point.HonestAt (r.2.key k) t} : Set (Fin (Fintype.card V)))ᶜ.ncard <
      (Family.params (Reads.atCut r y j)).toParams.fg.q := by
  intro t
  have hEq : ({k | r.2.point.HonestAt (r.2.key k) t} : Set (Fin (Fintype.card V)))ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt t) : Set V) := by
    ext k
    simp [EnvPoint.HonestAt]
  rw [hEq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
  · have tr := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    exact outage_fg_faults_lt hout (tr.cutTime_mono 0 (j + 1) (Nat.zero_le _) hj.1)
      (tr.cutTime_le_horizon (j + 1) hj.1)
  · rw [r.2.key.surjective.range_eq]
    exact Set.subset_univ _

/-- A non-PENDING prefix can stop at its viable beacon or proceed through a
viable child binding its status. An equal-root row only witnesses the beacon. -/
private theorem outage_stopping_witness {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hj : HonestCut r y (j + 1)) {a : Node}
    (rows : ∀ Y ∈ (fgBeforeCall r y j p).tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (j + 1)) →
      CompatibleNodes r a ⟨row.T, .pending⟩)
    (hs : a.status ≠ .pending) :
    let Φ := eraseFrame ℓ.frame
    ∀ B ∈ Φ.tree, B.root = a.root →
      B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C a.status := by
  let st := fgBeforeCall r y j p
  have hr := reachable_fgBeforeCall (r := r) y j p
  have sub : st.tree ⊆ HonestBlocks r := fun _ h =>
    honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j p).2 h)
  have coh := honestBlocks_coherent clean
  have inj := honestBlocks_root_inj clean
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) (r.2.cutTime (j + 1))}
  have hq : Hᶜ.ncard < (Family.params (Reads.atCut r y j)).toParams.fg.q :=
    outage_replay_faults_lt_q clean.1 hout hj
  intro Φ D hD hDr
  have hf : Φ = eraseFrame st.toFrame := congrArg eraseFrame (acCall_frame_eq_replay he hc)
  rw [hf] at hD ⊢
  obtain ⟨B, ⟨hB, hFB⟩, hBD⟩ := hD
  rw [← hBD] at hDr ⊢
  have hBr : B.root = a.root := hDr
  have ht : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload, row.val ∈ H → 0 < row.h →
      ∀ E ∈ st.tree, E.root = row.T → st.Anc E B ∨
        ∃ C ∈ st.tree, ChildBinds B C a.status ∧ st.Anc C E := by
    intro Y hY row hrow hH _ E hE hEr
    by_cases hsame : E.root = B.root
    · exact Or.inl (inj (sub hE) (sub hB) hsame ▸ .refl)
    have ha : a = ⟨B.root, a.status⟩ := by cases a; cases hBr; rfl
    rcases rows Y hY row hrow hH with ⟨G, _, hpath⟩ | ⟨G, _, hpath⟩
    · right
      rw [← hEr, ha] at hpath
      change Extends ⟨HonestBlocks r, G, ∅⟩ ⟨B.root, a.status⟩ ⟨E.root, .pending⟩ at hpath
      obtain ⟨status, C, hC, hbind, hstatus, hCE⟩ := extends_child inj (sub hB) hpath hsame
      obtain ⟨E', hE', hE'r, hCE'⟩ := anc_of_extends inj hC hCE
      obtain rfl : E' = E := inj hE' (sub hE) hE'r
      have hheld := ProtocolBlocks.anc_of_anc_universe hr coh sub hCE' hE
      have hCst : C ∈ st.tree := by
        rcases hheld.cases_head with eq | ⟨_, edge, _⟩
        · exact eq ▸ hE
        · exact edge.1
      exact ⟨C, hCst, hstatus.resolve_left hs ▸ hbind, hheld⟩
    · left
      rw [← hEr, ha] at hpath
      obtain ⟨B', hB', hB'r, hEB⟩ := anc_of_extends inj (sub hE) hpath
      obtain rfl : B' = B := inj hB' (sub hB) hB'r
      exact ProtocolBlocks.anc_of_anc_universe hr coh sub hEB hB
  rcases viable_or_child hr hq 0 ht hB (Store.entry_input hr B.root).1 with
    hV | ⟨C, hC, hbind, E, hE, hCE, _, hV, _⟩
  · exact Or.inl ⟨B, ⟨hB, hFB, hV⟩, rfl⟩
  · have hFC := hFB.tail ⟨hB, hC, hbind.1⟩
    have lift {A D : Beacon (Fintype.card V)} (hFA : st.Anc st.F A) (hAD : st.Anc A D) :
        st.toFrame.Anc A D := by
      induction hAD with
      | refl => exact .refl
      | tail hAB hBD ih =>
        exact ih.tail ⟨⟨hBD.1, hFA.trans hAB⟩, ⟨hBD.2.1, (hFA.trans hAB).tail hBD⟩, hBD.2.2⟩
    exact Or.inr ⟨eraseBlock C, ⟨⟨C, ⟨hC, hFC⟩, rfl⟩, anc_erase (lift .refl hFC),
      eraseBlock E, ⟨E, ⟨hE, hFC.trans hCE⟩, rfl⟩, ⟨E, ⟨hE, hFC.trans hCE, hV⟩, rfl⟩,
      anc_erase (lift hFC hCE)⟩, hbind⟩

open Classical in
/-- Every target written by a successful regular call is below its confirmation;
targets inherited from `live` already pass the input domain check. -/
private theorem regular_lock_targets_ready {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {x : Node}
    (hR : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hc : Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
      support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some x)
    (ready : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x → ReadyPayload B A.holds A.sampled id) :
    ∀ l ∈ (AC.regular sp A Φ t s).locks, FullReadyIn Φ A l.target := by
  intro l hl
  unfold AC.regular at hl
  dsimp only at hl
  rw [hc] at hl
  dsimp only at hl
  have onResult {z : Node} (hz : Extends Φ z x) : FullReadyIn Φ A z := by
    rw [fullReadyIn_iff]
    intro hs B hB hBr
    have eq : z = ⟨B.root, .full⟩ := by cases z; subst_vars; rfl
    exact ready B hB (eq ▸ hz)
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · cases h : Confirmation.deepest Φ _ with
      | none => rw [h] at hl; simp at hl
      | some z =>
        rw [h] at hl
        obtain rfl := List.mem_singleton.mp hl
        exact onResult (Confirmation.deepest_spec h).1.1.2.2.1
    · cases h : Confirmation.deepest Φ _ with
      | none => rw [h] at hl; simp at hl
      | some z =>
        rw [h] at hl
        obtain rfl := List.mem_singleton.mp hl
        exact onResult (Confirmation.deepest_spec h).1.1.2.2.1
  · obtain ⟨-, -, -, -, -, -, -, hd, -⟩ := AC.mem_live hl
    rw [fullReadyIn_iff]
    intro hs B hB hBr
    obtain ⟨C, hC, hCr, hp | ⟨hf, -⟩⟩ := hd
    · rw [hs] at hp; cases hp
    · obtain rfl : C = B := hR hC.1 hB (hCr.trans hBr.symm)
      exact hf hs

open Classical in
/-- Seed FULL readiness starts at the regular call that writes the locks. A
supporting honest HEAD supplies the envelope and availability even if its own
target is strictly above the regular result. -/
private theorem outage_arming_ready {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    (clean : CleanRun r) (adm : Relayed r avail) {b₀ : Time} (pre : ACServiceBefore r b₀)
    {y : V} {j s : Nat} {t w T : Time} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t = true)
    (hlog : (eventLog r y j)[0]? = some e) (hcut : e.cut = .ac ℓ)
    (honest : r.2.point.HonestAt y (evtTime r j)) (hw : 0 ≤ w)
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w)
    (stop : max T w + r.1.ΔAC ≤ b₀) (call : max T w + r.1.ΔAC ≤ evtTime r j)
    (awake : r.2.point.AwakeOnClosed y w (evtTime r j))
    (consumes : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes e (evtTime r j) (.envelope P))
    {c : Node} {i : Nat} {v : HeadVote (Fintype.card V)}
    (hv : EmittedAt r v i) (hiT : evtTime r i ≤ T) :
    let sp := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    e.acPost.locks = (AC.regular sp A Φ (evtTime r j) s).locks →
    Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
      support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some c →
    Extends Φ c v.target →
    (∀ l ∈ e.acPost.locks, FullReadyIn Φ e.acPost l.target) ∧
      ∀ D ∈ Φ.tree, Extends Φ ⟨D.root, .full⟩ c →
        ReadyPayload D e.acPre.holds (fun b => ∃ τ < evtTime r j,
          (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
  intro sp A Φ hwrite hc hcv
  have hj : HonestCut r y (j + 1) := ⟨(List.getElem?_eq_some_iff.mp he).1, honest⟩
  have hr := reachable_fgBeforeCall (r := r) y j 0
  have hf : ℓ.frame = (fgBeforeCall r y j 0).toFrame := acCall_frame_eq_replay hlog hcut
  have hR : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := by
    change Set.InjOn _ (eraseFrame ℓ.frame).tree
    rw [hf]
    exact AC.erase_injOn hr
  have ht := (Family.evtTime_of he).symm ▸ (clean.1.in_horizon _ (List.mem_of_getElem? he)).2
  have hT : T ≤ r.2.horizon := by
    have := r.1.ΔAC_pos
    exact (le_max_left T w).trans (by linarith)
  obtain ⟨q, hq, hqv, ho⟩ := emittedAt_iff.mp hv
  have hqh : r.2.point.HonestAt (r.2.key v.signer) (evtTime r i) := by
    obtain ⟨ev, hev, het⟩ := cast_event r clean.1 hq hqv
    rwa [(Family.evtTime_of hev).trans het]
  have hsub : ℓ.frame.tree ⊆ HonestBlocks r := by
    rw [hf]
    exact fun _ h => honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j 0).2 h.1)
  have hF : ℓ.frame.F ∈ HonestBlocks r := by
    rw [hf]
    exact honestBlocks_of_cut clean.1 hj
      ((fgBeforeCall_tree_bounds y j 0).2 (Store.cache_invariants _ _ _ _ hr).1)
  have hReady : ∀ D ∈ Φ.tree, Extends Φ ⟨D.root, .full⟩ c →
      ReadyPayload D e.acPre.holds (fun b => ∃ τ < evtTime r j,
        (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
    rintro _ ⟨B, hB, rfl⟩ hBc
    have path : RunExtends r ⟨B.root, .full⟩ v.target :=
      ⟨_, hF, extends_of_erase hsub (hBc.trans hcv)⟩
    obtain ⟨P, k, hb, hav, hsource⟩ :=
      full_source_of_head_tally_run clean.1 clean.2 adm hq hqv hqh hiT hT (hsub hB) path
    obtain ⟨P', hP', ⟨hbs, hbd, hbr, hbp⟩, u, htime, hu⟩ :=
      full_ready_pre_tick_of_service clean.1 adm.1 pre hb hav hsource he haw hlog
        (consumes B hB P hb) honest hw restart stop call awake
    exact ⟨P', hP', ⟨hbs, hbd, hbr, hbp⟩, u, htime, hu⟩
  refine ⟨fun l hl => ?_, hReady⟩
  have hready := regular_lock_targets_ready hR hc (fun D hD hDc => by
    obtain ⟨P, hp, hb, τ, _, hτ⟩ := hReady D hD hDc
    exact ⟨P, hp, hb, τ, hτ⟩) l (hwrite ▸ hl)
  obtain ⟨henv, hobs⟩ := entry_payload_step clean.1 y (List.mem_of_getElem? hlog)
  exact hready.mono henv hobs

open Classical in
/-- At the regular writer itself, either FG already covers the prefix or the
resolved holder casts certify the actual result and every written lock's readiness. -/
private theorem outage_writer_cover_or_ready {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {b₀ : Time} (pre : ACServiceBefore r b₀)
    {y : V} {j s : Nat} {t w T : Time} {a : Node} {H O : Finset (Fin (Fintype.card V))}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t = true)
    (hlog : (eventLog r y j)[0]? = some e) (hcut : e.cut = .ac ℓ)
    (hy : HonestCut r y j) (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w) (hw : 0 ≤ w)
    (hT : T ≤ r.2.horizon) (stop : max T w + r.1.ΔAC ≤ b₀)
    (awake : r.2.point.AwakeOnClosed y w (evtTime r j))
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hFrame : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node)
    (hcount : O.card < H.card)
    (holders : ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) (r.2.cutTime j))
    (participants : ((eraseState e.acPre).headView (eraseFrame ℓ.frame) s ⊤).participants ⊆ H ∪ O)
    (headCall : ∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes e (evtTime r j) (.head v))
    (consume : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes e (evtTime r j) (.envelope P))
    (casts : ∀ k ∈ H, ∃ (i : Nat) (v : HeadVote (Fintype.card V)) (q : Tally (Fintype.card V)),
      v.signer = k ∧ v.slot = s ∧ q ∈ Reads.talliesAt r (r.2.key v.signer) i ∧
      q.emittedHead = some v ∧ r.2.point.HonestAt (r.2.key v.signer) (evtTime r i) ∧
      evtTime r i ≤ T ∧ RunExtends r a v.target ∧
      (∃ B ∈ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.fg.tree,
        B.root = v.target.root ∧ B.slot ≤ v.slot) ∧
      (∀ B ∈ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.fg.tree,
        B.root = v.target.root → B.slot = v.slot → v.target.status = .pending)) :
    let sp := Family.params (Reads.atCut r y j)
    let c := sp.ts s + 2 * sp.Δ
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    max T w + r.1.ΔAC ≤ c → c ≤ evtTime r j →
    e.acPost.locks = (AC.regular sp A Φ (evtTime r j) s).locks →
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      (∃ x, Confirmation.Candidate Φ s a ∧ Confirmation.getConfirmation Φ s
        { A.headView Φ s ⊤ with support := (A.headView Φ s (.of c)).support } = some x ∧
        Extends Φ a x ∧
        (∀ l ∈ e.acPost.locks, FullReadyIn Φ e.acPost l.target) ∧
        ∀ D ∈ Φ.tree, Extends Φ ⟨D.root, .full⟩ a →
          ReadyPayload D e.acPre.holds (fun b => ∃ τ < evtTime r j,
            (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id) := by
  intro sp c A Φ early call hwrite
  have hr := reachable_fgBeforeCall (r := r) y j 0
  have hf := acCall_frame_eq_replay hlog hcut
  rcases regular_gate_cover_or_result_of_holder_casts clean.1 clean.2 adm pre he haw hlog hcut
      hy honest restart hw hT stop early call compare (hf.symm ▸ AC.erase_finite hr)
      (hf.symm ▸ AC.erase_injOn hr) hFrame hcount holders participants headCall consume
      casts with
    h | ⟨x, hcan, hx, hax, v, i, hv, hiT, hxv⟩
  · exact Or.inl h
  · obtain ⟨locks, ready⟩ := outage_arming_ready clean adm pre he haw hlog hcut honest hw
      restart stop (early.trans call) awake consume hv hiT hwrite hx hxv
    exact Or.inr ⟨x, hcan, hx, hax, locks, fun D hD hDa => ready D hD (hDa.trans hax)⟩

open Classical ProtocolBlocks in
/-- Use the pre-stop ballot deadline and a count retained through the call, for a caller
awake and not restarted since `w ≤ ts s` and honest through the call. The counted
seats' look-back at `d` is independent of the caller's wake interval. -/
theorem outage_prefix_gate_result_of_awake {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ s j : Nat} {a P : Node} {y : V} {d w : Time}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P)
    (below : RunExtends r a P) (later : σ < s)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hlog : (eventLog r y j)[0]? = some e) (hcut : e.cut = .ac ℓ)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node)
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (headCall : ∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes e (evtTime r j) (.head v))
    (consume : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes e (evtTime r j) (.envelope P)) :
    let sp := clock ep (Model.pubOf r.1) hn
    let z := outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    0 ≤ w → w ≤ sp.ts s → sp.ts s + 2 * sp.Δ ≤ b₀ → evtTime r j ≤ d → d ≤ z →
    max 0 (d - η) ≤ sp.ts (s - 1 : Nat) →
    (∀ u, lastRestart r y j = some u → u ≤ w) → r.2.point.AwakeOnClosed y w (evtTime r j) →
    (∀ u ≤ evtTime r j, r.2.point.HonestAt y u) →
    let p := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    e.acPost.locks = (AC.regular p A Φ (evtTime r j) s).locks →
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x, Confirmation.Candidate Φ s a ∧ Confirmation.getConfirmation Φ s
        { A.headView Φ s ⊤ with support := (A.headView Φ s (.of (p.ts s + 2 * p.Δ))).support } =
          some x ∧ Extends Φ a x ∧ (∀ l ∈ e.acPost.locks, FullReadyIn Φ e.acPost l.target) ∧
        ∀ D ∈ Φ.tree, Extends Φ ⟨D.root, .full⟩ a →
          ReadyPayload D e.acPre.holds (fun b => ∃ τ < evtTime r j,
            (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
  intro sp z η hw₀ hw hd hjd hdz hprev hrestart awake honest p A Φ hwrite
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let R := (r.2.point.retain d).readyAt c d
  let O := ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \ R) ∪ r.2.point.faultyAt d
  let K := r.2.sel (.c1 s)
  let H := K.filter fun k => r.2.key k ∈ R
  let B := K.filter fun k => r.2.key k ∈ O
  let u := sp.ts s + sp.Δ
  have hΔ := r.1.ΔAC_pos
  have ht := Family.evtTime_of he
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have huj : u ≤ evtTime r j := by
    rw [ht]
    change 4 * r.1.ΔAC * s + r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
    linarith
  have hud := huj.trans hjd
  have hjz := hjd.trans hdz
  have hprevs : max 0 (d - η) ≤ sp.ts s :=
    hprev.trans ((ts_le_iff sp).2 (by exact_mod_cast Nat.sub_le s 1))
  have hwu : w ≤ u := hw.trans (le_add_of_nonneg_right hΔ.le)
  have haw := ht ▸ awake (evtTime r j) (hwu.trans huj) le_rfl
  have hc : r.2.cutTime j ≤ evtTime r j :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1).cutTime_mono
      j (j + 1) (Nat.le_succ j) hj
  have hne : K.Nonempty := by
    have hc := clean.1.selValid (.c1 s)
    change K.card = min ep.headSeats (Fintype.card V) at hc
    exact Finset.card_pos.mp (hc ▸ lt_min ep.headSeats_pos hn)
  have hz := outageWinEnd_le_horizon sp b₁ r.2.horizon
  have hdh := hdz.trans hz
  have hcount : B.card < H.card := (outage_vote_signer_counts hout s d hdh hne
    ⟨hprevs.trans (le_add_of_nonneg_right hΔ.le), hud⟩).1
  have hparts : (A.headView Φ s ⊤).participants ⊆ H ∪ B := by
    have backed : ∀ v ∈ (A.headView Φ s ⊤).held,
        v.slot = s ∧ (Reads.atCut r y j).node.ac.heads.counts v := by
      intro v hv
      obtain ⟨t, hvt, hvs⟩ := AC.mem_headView_held (A := A) (Φ := Φ) (cut := ⊤) hv
      have hh := (tick_first_payload_state clean.1 he haw hlog).2.2.2
      exact ⟨hvs, Or.inl (List.mem_map.mpr ⟨(v, t), hh ▸ hvt, rfl⟩)⟩
    exact (outage_declaration_signers clean.1 hj.le backed hprevs (hc.trans hjd)).1
  have hcall : p.ts s + 2 * p.Δ ≤ evtTime r j := by
    rw [ht]
    change 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
    linarith
  have hearly : max u w + r.1.ΔAC ≤ p.ts s + 2 * p.Δ := by
    rw [max_eq_left hwu]
    change 4 * r.1.ΔAC * s + r.1.ΔAC + r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC
    linarith
  have hready (k) (hk : k ∈ H) : (r.2.point.retain d).Ready c (r.2.key k) d :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2
  have hh (k) (hk : k ∈ H) (t : Time) (ht : t ≤ d) : r.2.point.HonestAt (r.2.key k) t :=
    fun hf => (hready k hk).1 (r.2.point.faultyAt_mono ht hf)
  have hcastWake : max 0 (d - c - 1) ≤ sp.ts (s - 1 : Nat) := by
    refine (max_le_max_left 0 ?_).trans hprev
    have hη : η - 1 ≤ c := le_max_right _ _
    linarith
  have huStop : u ≤ b₀ := by
    change sp.ts s + sp.Δ ≤ b₀
    have hΔ' := sp.toParams.hΔ
    linarith
  exact outage_writer_cover_or_ready clean adm pre he haw hlog hcut
    ⟨hj.le, honest _ hc⟩ (honest _ le_rfl) hrestart hw₀ (hud.trans hdh)
    (hearly.trans hd) awake compare hframe hcount
    (fun k hk => hh k hk _ (hc.trans hjd)) hparts headCall consume
    (fun k hk => outage_prefix_seat_cast clean.1 kernel origin below later
      (Finset.mem_filter.mp hk).1 (by omega) (hud.trans hdh) huStop (hh k hk _ hud)
      (fun t ht htu => (hready k hk).2 t (hcastWake.trans ht) (htu.trans hud)))
    hearly hcall hwrite

private theorem outage_last_restart_le_of_awake {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat} {w : Time}
    (hj : j < r.2.events.length) (awake : r.2.point.AwakeOnClosed y w (evtTime r j)) :
    ∀ t, lastRestart r y j = some t → t ≤ w := by
  intro t h
  obtain ⟨i, hij, hi, hit⟩ := lastRestart_spec h
  obtain ⟨q, hq⟩ := Family.restart_event hv hi
  have hqt : evtTime r i = q := Family.evtTime_of hq
  have hqj := hqt.symm.trans_le (evtTime_mono hv hij hj)
  rw [hqt] at hit
  subst t
  by_contra! hlt
  have hp : w ≤ q - 1 := by unfold Time at *; omega
  have hbad := (hv.restart_at_wake y q (List.mem_of_getElem? hq)).2.2
  change r.1.awake y (q - 1) = false at hbad
  have hgood : r.1.awake y (q - 1) = true := awake _ hp ((sub_le_self _ (by decide)).trans hqj)
  rw [hgood] at hbad
  cases hbad

open Classical ProtocolBlocks in
/-- Use the pre-stop ballot deadline and a count retained through the call.
The caller's wake interval and the counted seats' look-back may start at
different times, as happens at the earliest saved-row gate. -/
theorem outage_prefix_gate_result {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ s j : Nat} {a P : Node} {y : V} {d : Time}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P)
    (below : RunExtends r a P) (later : σ < s)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hlog : (eventLog r y j)[0]? = some e) (hcut : e.cut = .ac ℓ)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node)
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (headCall : ∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes e (evtTime r j) (.head v))
    (consume : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes e (evtTime r j) (.envelope P)) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    let z := outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    w ≤ sp.ts s → sp.ts s + 2 * sp.Δ ≤ b₀ → evtTime r j ≤ d → d ≤ z →
    max 0 (d - η) ≤ sp.ts (s - 1 : Nat) →
    y ∈ (r.2.point.retain z).readyAt c z →
    let p := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    e.acPost.locks = (AC.regular p A Φ (evtTime r j) s).locks →
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x, Confirmation.Candidate Φ s a ∧ Confirmation.getConfirmation Φ s
        { A.headView Φ s ⊤ with support := (A.headView Φ s (.of (p.ts s + 2 * p.Δ))).support } =
          some x ∧ Extends Φ a x ∧ (∀ l ∈ e.acPost.locks, FullReadyIn Φ e.acPost l.target) ∧
        ∀ D ∈ Φ.tree, Extends Φ ⟨D.root, .full⟩ a →
          ReadyPayload D e.acPre.holds (fun b => ∃ τ < evtTime r j,
            (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
  intro sp w z η c hw hd hjd hdz hprev hy p A Φ hwrite
  have hjz := hjd.trans hdz
  have hw₀ : 0 ≤ w := by
    change 0 ≤ outageWinStart sp b₀ r.2.horizon
    rw [outageWinStart_eq]
    exact le_min (le_max_left ..) clean.1.horizon_nonneg
  obtain ⟨awake, honest⟩ := outage_holder_window hout hn clean.1.horizon_nonneg hy
  have ha : r.2.point.AwakeOnClosed y w (evtTime r j) :=
    fun u hwu huj => awake u hwu (huj.trans hjz)
  exact outage_prefix_gate_result_of_awake clean adm hout hn pre kernel origin below later hlog
    hcut hframe he compare headCall consume hw₀ hw hd hjd hdz hprev
    (outage_last_restart_le_of_awake clean.1 (List.getElem?_eq_some_iff.mp he).1 ha)
    ha (fun u hu => honest u (hu.trans hjz)) hwrite

open Classical ProtocolBlocks in
/-- Below the writer's finalized tip there is nothing to arm. Otherwise each
required row is the result of an earlier pre-stop call, retained through the
writer and still on the line in its current frame. -/
private theorem outage_writer_saved_rows {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ s j : Nat} {a P : Node} {y : V}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P) (below : RunExtends r a P)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hlog : (eventLog r y j)[0]? = some e) (hcut : e.cut = .ac ℓ)
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    let z := outageWinEnd sp b₁ r.2.horizon
    b₀ ≤ r.2.horizon → sp.ts σ ≤ T → coverLabel sp b₀ - 1 ≤ s → s ≤ coverLabel sp b₀ →
    evtTime r j ≤ z → r.2.point.AwakeOnClosed y w (evtTime r j) →
    (∀ u ≤ evtTime r j, r.2.point.HonestAt y u) →
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∀ m : Int, (s : Int) - ep.k < m → m < s → ∃ x,
        (eraseState e.acPre).saved m = some x ∧ Extends (eraseFrame ℓ.frame) a x := by
  intro sp w z horizon hσ hs₀ hs₁ hjz awake honest
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hHon : HonestCut r y (j + 1) := ⟨hj, honest _ le_rfl⟩
  have hpreHon := honestCut_of_le clean.1 (Nat.le_succ j) hHon
  by_cases hcover : RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩
  · exact Or.inl hcover
  have hFa := compare.resolve_left hcover
  have targets :=
    (finalized_cover_or_target_ancestor clean.1 clean.2 hpreHon compare).resolve_left hcover
  right
  intro m hm₀ hm₁
  have hm : 0 ≤ m := by
    have hks : ep.k ≤ coverLabel sp b₀ - 1 := by
      obtain ⟨hT, hlag, _, _⟩ := hout.1
      change T + ((4 * ep.k + 6 : Nat) : Time) * sp.Δ ≤ b₀ at hlag
      push_cast at hlag
      have hk : ep.k < coverLabel sp b₀ :=
        (armed_label_lt (sp := sp) (σ := σ) hT hlag hσ).2
      omega
    omega
  let q := m.toNat
  have hmq : (q : Int) = m := Int.toNat_of_nonneg hm
  have hq₀ : (s : Int) - ep.k < q := hmq.symm ▸ hm₀
  have hq₁ : q < s := by omega
  obtain ⟨hσq, hq, hgStop, i, hij, f, ℓ', hi, hli, hci, hai, hframe, hhead, henv, hlocks, hsv⟩ :=
    outage_saved_row_logged clean.1 hout hn he horizon hσ hs₀ hs₁ hq₀ hq₁ awake (honest _ le_rfl)
  obtain ⟨_, _, hw, _, _⟩ := outage_saved_row_window hout hn horizon hσ hs₀ hs₁ hq₀ hq₁
  let g : Time := 4 * r.1.ΔAC * q + 6 * r.1.ΔAC
  have hti : evtTime r i = g := Family.evtTime_of hi
  have hijt := evtTime_mono clean.1 hij.le hj
  have hgz : g ≤ z := hti ▸ hijt.trans hjz
  have hΔ := r.1.ΔAC_pos
  have hd : sp.ts q + 2 * sp.Δ ≤ b₀ := by
    change 4 * r.1.ΔAC * q + 2 * r.1.ΔAC ≤ b₀
    change g ≤ b₀ at hgStop
    dsimp only [g] at hgStop
    linarith
  have hprev : max 0 (g - η) ≤ sp.ts (q - 1 : Nat) := by
    have hcast : ((q - 1 : Nat) : Time) = (q : Time) - 1 := by
      exact_mod_cast (show ((q - 1 : Nat) : Int) = (q : Int) - 1 by omega)
    apply max_le (by change 0 ≤ 4 * r.1.ΔAC * ↑(q - 1); positivity)
    change g - η ≤ 4 * r.1.ΔAC * ↑(q - 1)
    rw [hcast]
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    dsimp only [g, η]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hΔ.le]
  have hFi := finalized_pending_runExtends clean.1 clean.2 (Nat.le_of_lt hij) hpreHon
  have hw₀ : 0 ≤ w := (outage_source_deadline hout hn horizon).1
  have hai' : r.2.point.AwakeOnClosed y w (evtTime r i) := fun u hwu hui =>
    awake u hwu (hui.trans hijt)
  rcases outage_prefix_gate_result_of_awake clean adm hout hn pre kernel origin below hσq
      hli hci hframe hi
      (Or.inr (hFi.trans hFa)) (hti.symm ▸ hhead) (hti.symm ▸ henv) hw₀ hw hd hti.le hgz hprev
      (outage_last_restart_le_of_awake clean.1 (List.getElem?_eq_some_iff.mp hi).1 hai') hai'
      (fun u hu => honest u (hu.trans hijt))
      (hti.symm ▸ hlocks) with hf | ⟨x, _, hresult, hax, _, _⟩
  · exact (hcover (hf.trans hFi)).elim
  have hiHon := honestCut_of_le clean.1 hij.le hpreHon
  have htree : ℓ'.frame.tree ⊆ HonestBlocks r := by
    rw [hframe]
    exact fun _ h => honestBlocks_of_cut clean.1 hiHon h.1
  have hfloor : ℓ'.frame.F ∈ HonestBlocks r := by
    rw [hframe]
    exact honestBlocks_of_cut clean.1 hiHon (Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1).1
  have hr : RunExtends r a x := ⟨ℓ'.frame.F, hfloor, extends_of_erase htree hax⟩
  obtain ⟨B, ⟨B', hB', rfl⟩, _, hroot, _⟩ := (Confirmation.deepest_spec hresult).1.1
  have hheld : B' ∈ (Reads.atCut r y i).node.fg.tree := by
    rw [hframe] at hB'
    exact hB'.1
  have hxHeld := store_tree_mono_le (r := r) (v := y) hij.le hj.le hheld
  have htime := Family.evtTime_of he
  have hws := hw.trans ((ts_le_iff sp).2 (show (q : Int) ≤ s by exact_mod_cast hq₁.le))
  have hgs : sp.ts s ≤ evtTime r j := by
    rw [htime]
    exact le_add_of_nonneg_right (by positivity)
  have haj := htime ▸ awake _ (hws.trans hgs) le_rfl
  have hrow := regular_result_at_later_gate clean.1 hq hij hj.le hi hai he haj hli hlog hsv hresult
  exact ⟨x, hmq ▸ hrow, run_extends_in_tick_frame clean.1 clean.2
    he haj hlog hcut hpreHon targets hr ⟨B', hxHeld, hroot⟩⟩

open Classical ProtocolBlocks in
/-- A slow lock already held at the selected writer's first call has a pre-stop
regular origin, even when the writer itself runs after the stop. -/
private theorem outage_writer_prior_slow_compatible {r : (epbsSystem ep V).Run}
    {T b₀ b₁ : Time} (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {y : V} {j s σ : Nat} {a P : Node}
    (kernel : PrefixKernel r b₀) (source : OriginBy r b₀ σ P) (below : RunExtends r a P)
    (hj : HonestCut r y j)
    (tick : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)))
    (label : s ≤ coverLabel (clock ep (Model.pubOf r.1) hn) b₀)
    {l : Lock} (hl : l ∈ (Reads.atCut r y j).node.ac.locks) (slow : l.fast = false) :
    CompatibleNodes r a l.target := by
  obtain ⟨i, hij, q, hq, _, _, opt, x, hx, hlocal⟩ := writer_atCut y j l hl
  have hi : HonestCut r y (i + 1) := honestCut_of_le clean.1 (by omega) hj
  obtain ⟨hk, hx⟩ : q.kind = .regular ∧ _ := (Compat.confirms_iff.mp hx).resolve_right
    (fun h => by rw [slow] at opt; exact Bool.false_ne_true (opt h.1))
  obtain ⟨t, m, htick, _, hs, ht, _⟩ := regularTally_native
    ((mem_talliesAt_iff clean.1).trans (by simp only [tallyDelta_eq]))
    (fun {e} he {ℓ} hℓ => eventLog_ac_step r clean.1 he hℓ) hq hk
  rw [hs] at ht
  have hit : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * (m + 1 : Nat) + 2 * r.1.ΔAC)) :=
    ht ▸ htick
  have pre := outage_earlier_regular_pre_stop hout clean.1 hn hij hit tick label
  obtain ⟨p, e, he, hqe⟩ := (mem_talliesAt_iff clean.1).mp hq
  obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he hqe
  have hsub := store_subset_honestBlocks clean.1 hj.1 hj.2
  obtain ⟨B, hB, -⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).2.2.1 l hl
  exact kernel.compatible_below_origins clean source
    (originBy_iff.mpr ⟨y, i, p, hi.1, pre, hi.2,
      SlottedConfirmation.of_regular he hcut (tallyDelta_eq e ▸ hqe) hk rfl hx⟩)
    below (runExtends_of_local hsub (hsub hB) hlocal)

open Classical in
/-- Veto compares the protected node with the receiver's actual live target,
which lies below a stored lock in the honest call frame. -/
private theorem outage_writer_not_veto_of_stored {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) {y : V} {j s : Nat} {a : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hj : HonestCut r y (j + 1)) (hlog : (eventLog r y j)[0]? = some e)
    (hcut : e.cut = .ac ℓ) :
    let p := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    Confirmation.Candidate Φ s a → RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a →
    (∀ l ∈ A.locks, CompatibleNodes r a l.target) →
    ¬ AC.veto p A Φ (evtTime r j) a := by
  intro p A Φ ha hFa stored
  obtain ⟨B, hB, _, hBr, _⟩ := ha
  have haRoot : ∃ B ∈ Φ.tree, B.root = a.root := ⟨B, hB, hBr⟩
  unfold AC.veto AC.anchor
  cases h : Confirmation.deepest Φ (fun x => ∃ l ∈ AC.live p A Φ (evtTime r j), l.target = x) with
  | none =>
    simp only [Option.getD_none]
    have hF : Φ.F ∈ Φ.tree := by
      rw [show Φ = eraseFrame ℓ.frame from rfl, acCall_frame_eq_replay hlog hcut]
      exact AC.erase_F_mem (reachable_fgBeforeCall (r := r) y j 0)
    exact fun hv => hv.2 (outage_call_extends clean hlog hcut hj haRoot hFa
      (Or.inl ⟨Φ.F, hF, rfl⟩))
  | some z =>
    simp only [Option.getD_some]
    obtain ⟨l, hl, rfl⟩ := (Confirmation.deepest_spec h).1
    obtain ⟨k, hk, _, _, _, _, _, ⟨D, hD, hDr, _⟩, hdown⟩ := AC.mem_live hl
    let st := fgBeforeCall r y j 0
    have hsub := fgBeforeCall_honestBlocks clean.1 hj.1 hj.2 (p := 0)
    have hF := (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y j 0)).1
    have hpath : RunExtends r l.target k.target := ⟨st.F, hsub hF,
      extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1)
        (acCall_frame_eq_replay hlog hcut ▸ hdown)⟩
    have live : CompatibleNodes r a l.target := (stored k hk).elim
      (fun h => run_extends_total clean h hpath) (fun h => Or.inr (hpath.trans h))
    rcases live with h | h
    · exact fun hv => hv.1 (outage_call_extends clean hlog hcut hj ⟨D, hD.1, hDr⟩ h
        (Or.inl haRoot))
    · exact fun hv => hv.2 (outage_call_extends clean hlog hcut hj haRoot h
        (Or.inl ⟨D, hD.1, hDr⟩))

open ProtocolBlocks in
/-- The first predecessor/cover call has only pre-stop slow origins and fast
locks already accounted for by the prior cast replay. -/
private theorem outage_writer_not_veto {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {y : V} {j s σ : Nat} {a P : Node} (kernel : PrefixKernel r b₀)
    (source : OriginBy r b₀ σ P) (below : RunExtends r a P)
    (hj : HonestCut r y (j + 1))
    (tick : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)))
    (label : s ≤ coverLabel (clock ep (Model.pubOf r.1) hn) b₀)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hlog : (eventLog r y j)[0]? = some e) (hcut : e.cut = .ac ℓ)
    (pre : e.acPre.locks = (Reads.atCut r y j).node.ac.locks)
    (fast : ∀ l ∈ e.acPre.locks, l.fast = true → CompatibleNodes r a l.target)
    (candidate : Confirmation.Candidate (eraseFrame ℓ.frame) s a)
    (finalized : RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a) :
    ¬ AC.veto (Family.params (Reads.atCut r y j)) (eraseState e.acPre)
      (eraseFrame ℓ.frame) (evtTime r j) a := by
  apply outage_writer_not_veto_of_stored clean hj hlog hcut candidate finalized
  intro l hl
  cases h : l.fast with
  | true => exact fast l hl h
  | false =>
    exact outage_writer_prior_slow_compatible clean hout hn kernel source below
      (honestCut_of_le clean.1 (Nat.le_succ j) hj) tick label (pre ▸ hl) h

/-- Arming uses the saved rows and veto in the writer's pre-state. The newly
written lock and its payload readiness come from that same call's post-state. -/
private theorem outage_slow_writer_of_result {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) {y : V} {j s : Nat} {a x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hj : HonestCut r y (j + 1)) (hlog : (eventLog r y j)[0]? = some e)
    (hcut : e.cut = .ac ℓ) :
    let p := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    e.acPost.locks = (AC.regular p A Φ (evtTime r j) s).locks →
    Confirmation.Candidate Φ s a → a ≠ ⟨ep.genesisRoot, .pending⟩ →
    Confirmation.getConfirmation Φ s
      { A.headView Φ s ⊤ with support := (A.headView Φ s (.of (p.ts s + 2 * p.Δ))).support } =
      some x → Extends Φ a x → ¬ AC.veto p A Φ (evtTime r j) a →
    (∀ m : Int, (s : Int) - ep.k < m → m < s → ∃ q, A.saved m = some q ∧ Extends Φ a q) →
    ∃ q, RunExtends r a q ∧ (⟨q, s, false, s + ep.k⟩ : Lock) ∈ e.acPost.locks := by
  intro p A Φ hwrite hcan hgen hresult hax hVeto hSaved
  have hr := reachable_fgBeforeCall (r := r) y j 0
  have hf := acCall_frame_eq_replay hlog hcut
  have hΦ : Φ = eraseFrame (fgBeforeCall r y j 0).toFrame := congrArg eraseFrame hf
  obtain ⟨q, haq, _, hlock⟩ := AC.regular_arms_slow_lock
    (hΦ.symm ▸ AC.erase_finite hr) (hΦ.symm ▸ AC.erase_injOn hr)
    hresult hcan hgen hax hVeto hSaved
  have hsub : ℓ.frame.tree ⊆ HonestBlocks r := by
    rw [hf]
    exact fun _ h => honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j 0).2 h.1)
  have hF : ℓ.frame.F ∈ HonestBlocks r := by
    rw [hf]
    exact honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j 0).2
      (Store.cache_invariants _ _ _ _ hr).1)
  exact ⟨q, ⟨ℓ.frame.F, hF, extends_of_erase hsub haq⟩, hwrite.symm ▸ hlock⟩

open Classical ProtocolBlocks in
/-- The selected regular gate either already covers the source by finality or
installs a slow lock. Result, saved rows and veto all refer to this call. -/
private theorem outage_arm_selected_writer {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ s j : Nat} {a P : Node} {y : V}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P)
    (below : RunExtends r a P) (hsT : 4 * r.1.ΔAC * σ ≤ T) (hgen : a ≠ ⟨ep.genesisRoot, .pending⟩)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hlog : (eventLog r y j)[0]? = some e) (hcut : e.cut = .ac ℓ)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node)
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (hpre : e.acPre.locks = (Reads.atCut r y j).node.ac.locks)
    (hwrite : e.acPost.locks = (AC.regular (Family.params (Reads.atCut r y j))
      (eraseState e.acPre) (eraseFrame ℓ.frame) (evtTime r j) s).locks)
    (headCall : ∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes e (evtTime r j) (.head v))
    (consume : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes e (evtTime r j) (.envelope P))
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (fast : ∀ l ∈ e.acPre.locks, l.fast = true → CompatibleNodes r a l.target) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    let z := outageWinEnd sp b₁ r.2.horizon
    b₀ ≤ r.2.horizon → coverLabel sp b₀ - 1 ≤ s → s ≤ coverLabel sp b₀ → T < sp.ts s →
    evtTime r j ≤ z → r.2.point.AwakeOnClosed y w (evtTime r j) →
    (∀ u ≤ evtTime r j, r.2.point.HonestAt y u) →
    let Φ := eraseFrame ℓ.frame
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      (∃ x, RunExtends r a x ∧ (⟨x, s, false, s + ep.k⟩ : Lock) ∈ e.acPost.locks) ∧
      (∀ l ∈ e.acPost.locks, FullReadyIn Φ e.acPost l.target) ∧
      (∃ B ∈ Φ.tree, B.root = a.root) ∧
      ∀ D ∈ Φ.tree, Extends Φ ⟨D.root, .full⟩ a →
        ReadyPayload D e.acPre.holds (fun b => ∃ τ < evtTime r j,
          (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
  intro sp w z horizon hs₀ hs₁ later hjz awake honest Φ
  obtain ⟨_, hwprev, hdeadline⟩ := outage_writer_vote_window hout hn hs₀ hs₁
  have hw : outageWinStart sp b₀ r.2.horizon ≤ sp.ts s :=
    hwprev.trans ((ts_le_iff sp).2 (by exact_mod_cast Nat.sub_le s 1))
  have hlook := (outage_window_start_le hout hn clean.1.horizon_nonneg).trans hwprev
  have hσs : σ < s := by
    by_contra! h
    exact (not_lt_of_ge (((ts_le_iff sp).2 (by exact_mod_cast h)).trans hsT)) later
  by_cases cover : RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩
  · exact Or.inl cover
  have hj : HonestCut r y (j + 1) := ⟨(List.getElem?_eq_some_iff.mp he).1, honest _ le_rfl⟩
  rcases outage_prefix_gate_result_of_awake clean adm hout hn pre kernel origin below hσs
    hlog hcut hframe he compare headCall consume (outage_source_deadline hout hn horizon).1
    hw hdeadline hjz le_rfl hlook (outage_last_restart_le_of_awake clean.1 hj.1 awake)
    awake honest hwrite with
      cover | ⟨x, candidate, result, hax, ready, line⟩
  · exact Or.inl cover
  rcases outage_writer_saved_rows clean adm hout hn pre kernel origin below hlog hcut he compare
    horizon hsT hs₀ hs₁ hjz awake honest with cover | saved
  · exact Or.inl cover
  have hFa : RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a := by
    rw [hframe]
    exact compare.resolve_left cover
  have hphase : (4 * r.1.ΔAC * s + 6 * r.1.ΔAC : Time) =
      4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC := by push_cast; ring
  have hVeto := outage_writer_not_veto clean hout hn kernel origin below hj (hphase ▸ he)
    hs₁ hlog hcut hpre fast candidate hFa
  have armed := outage_slow_writer_of_result clean hj hlog hcut hwrite candidate hgen
    result hax hVeto saved
  obtain ⟨B, hB, _, hBr, _⟩ := candidate
  exact Or.inr ⟨armed, ready, ⟨B, hB, hBr⟩, line⟩

/-- Pool growth carries a FULL target's readiness from its held beacon to the
same root in a later honest call frame. The beacon need not be viable. -/
private theorem outage_ready_in_call {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {y : V} {j p : Nat} (hj : HonestCut r y (j + 1))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {A : State (Fintype.card V)} {Ψ : Frame (Fintype.card V)} {a : Node}
    (hready : FullReadyIn (sp := Family.params (Reads.atCut r y j)) Ψ A a)
    (held : ∀ B ∈ Ψ.tree, ∃ C ∈ HonestBlocks r, eraseBlock C = B)
    (root : ∃ B ∈ Ψ.tree, B.root = a.root)
    (henv : ∀ x ∈ A.envelopes, x ∈ e.acPre.envelopes)
    (hobs : ∀ x ∈ A.observations, x ∈ e.acPre.observations) :
    FullReadyIn (eraseFrame ℓ.frame) e.acPre a := by
  rw [fullReadyIn_iff]
  intro hs _ hD hDr
  obtain ⟨B, hB, hBr⟩ := root
  obtain ⟨C, hC, rfl⟩ := held B hB
  obtain ⟨D, hDt, rfl⟩ := hD
  have hD' : D ∈ HonestBlocks r := by
    rw [acCall_frame_eq_replay he hc] at hDt
    exact honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j p).2 hDt.1)
  obtain rfl : C = D := honestBlocks_root_inj clean hC hD' (hBr.trans hDr.symm)
  exact fullReadyIn_iff.mp (hready.mono henv hobs) hs _ hB hBr

/-- Readiness at the start of an event supplies the same lock in every call
that still holds it, even when the FG frame has advanced. -/
private theorem outage_ready_from_cut {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {y : V} {j p : Nat} (hj : HonestCut r y (j + 1))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {a : Node}
    (hready : let L := Reads.atCut r y j
      FullReadyIn (eraseFrame L.node.fg.toFrame) L.node.ac a)
    (hroot : ∃ B ∈ (Reads.atCut r y j).node.fg.toFrame.tree, B.root = a.root) :
    FullReadyIn (eraseFrame ℓ.frame) e.acPre a := by
  have hy := honestCut_of_le clean.1 (Nat.le_succ j) hj
  obtain ⟨env, obs⟩ := payload_before_entry clean.1 y j p e he
  refine outage_ready_in_call clean hj he hc hready ?_ ?_ env obs
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨B, honestBlocks_of_cut clean.1 hy hB.1, rfl⟩
  · obtain ⟨B, hB, hBr⟩ := hroot
    exact ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr⟩

/-- At the next log index the lock list and both payload pools are exactly
the preceding output, including when that index ends the event. -/
private theorem outage_adjacent_call_state {r : (epbsSystem ep V).Run} {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : (eventLog r y j)[p]? = some e) :
    let same := fun A : State (Fintype.card V) => A.locks = e.acPost.locks ∧
      A.envelopes = e.acPost.envelopes ∧ A.observations = e.acPost.observations
    (∀ f, (eventLog r y j)[p + 1]? = some f → same f.acPre) ∧
      ((eventLog r y j).length = p + 1 → same (Reads.atCut r y (j + 1)).node.ac) := by
  intro same
  have hl := (eventLog_locks_forward (r := r) (y := y) (j := j)
    (P := fun k ls => k = p + 1 → ls = e.acPost.locks)
    (fun h => by omega) (fun k a ha _ hk => by
      obtain rfl : k = p := Nat.add_right_cancel hk
      rw [he] at ha
      cases ha
      rfl))
  have hp := (eventLog_payload_forward (r := r) y j
    (P := fun k es os => k = p + 1 → es = e.acPost.envelopes ∧ os = e.acPost.observations)
    (fun h => by omega) (fun k a ha _ hk => by
      obtain rfl : k = p := Nat.add_right_cancel hk
      rw [he] at ha
      cases ha
      exact ⟨rfl, rfl⟩))
  exact ⟨fun f hf => ⟨hl.2 _ f hf rfl, hp.2 _ f hf rfl⟩, fun h => ⟨hl.1 h, hp.1 h⟩⟩

/-- A target held before a replay step and still above finality after it was
above the earlier finalized root as well. Payload readiness is therefore not
lost when the later frame restricts the store to its new finalized subtree. -/
private theorem outage_replay_frame_of_held {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {y : V} {j p q : Nat} (hj : HonestCut r y (j + 1)) (hpq : p ≤ q)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (fgBeforeCall r y j q).toFrame.tree)
    (held : ∃ C ∈ (fgBeforeCall r y j p).tree, C.root = B.root) :
    B ∈ (fgBeforeCall r y j p).toFrame.tree := by
  let st := fgBeforeCall r y j p
  let U := fgBeforeCall r y j q
  have sub (k : Nat) : (fgBeforeCall r y j k).tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j k).2 h)
  obtain ⟨C, hC, hCr⟩ := held
  have eq : C = B := honestBlocks_root_inj clean (sub p hC) (sub q hB.1) hCr
  subst C
  have hanc : Goldilocks.Anc U.tree st.F B :=
    (fgBeforeCall_mono (r := r) y j hpq).2.trans hB.2
  exact ⟨hC, ProtocolBlocks.anc_of_anc_universe (reachable_fgBeforeCall (r := r) y j p)
    (honestBlocks_coherent clean) (sub p) (hanc.mono (sub q)) hC⟩

/-- The lock chain holds in the actual replay frame before each logged call.
FG may restrict the frame, but cannot introduce a previously unknown lock root. -/
private theorem outage_entry_lock_chain {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {y : V} {j p : Nat} (hj : HonestCut r y (j + 1))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ) :
    AC.LockChain (eraseFrame ℓ.frame) e.acPre := by
  let st := fgBeforeCall r y j
  let sp := Family.params (Reads.atCut r y j)
  let P := fun k ls => AC.LocksComparable (sp := sp) (eraseFrame (st k).toFrame) ls
  rw [acCall_frame_eq_replay he hc, AC.lockChain_iff]
  apply (eventLog_locks_forward (P := P) ?_ ?_).2 p e he
  · have h := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).2
    have h0 : st 0 = (Reads.atCut r y j).node.fg := by simp [st, fgBeforeCall]
    change AC.LocksComparable (sp := sp) (eraseFrame (st 0).toFrame)
      (Reads.atCut r y j).node.ac.locks
    rw [h0]
    exact AC.lockChain_iff.mp h.2.2
  · intro k f hf ih
    have hpre : AC.LockChain (eraseFrame (st k).toFrame) f.acPre := AC.lockChain_iff.mpr ih
    have hmem := List.mem_of_getElem? hf
    have sub (n : Nat) : (st n).tree ⊆ HonestBlocks r :=
      fun _ h => honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j n).2 h)
    have grow := (fgBeforeCall_mono (r := r) y j (Nat.le_succ k)).1
    cases hcut : f.cut with
    | fg lab =>
      rw [eventLog_fg_locks hmem hcut]
      apply (AC.lockChain_iff (A := f.acPre)).mp
      apply AC.lockChain_transport (Φ := eraseFrame (st k).toFrame) _ _ _ hpre
      · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ h
        rw [honestBlocks_root_inj clean (sub k hB.1) (sub (k + 1) hC.1) h]
      · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ hpar
        exact ⟨C, ⟨grow hC.1, hB.2.tail ⟨hB.1, grow hC.1, hpar⟩⟩, rfl⟩
      · rintro l hl _ ⟨B, hB, rfl⟩ hBr
        exact ⟨B, outage_replay_frame_of_held clean hj (Nat.le_succ k) hB
          (hBr ▸ entry_lock_held clean.1 y j k f hf l hl), rfl⟩
    | ac lab =>
      have hframe := acCall_frame_eq_replay hf hcut
      have hst : st (k + 1) = st k := by
        have hindex := List.getElem?_eq_some_iff.mp hf
        simp only [st, fgBeforeCall, List.take_succ_eq_append_getElem hindex.1, List.foldl_append,
          hindex.2, List.foldl_cons, List.foldl_nil, hcut]
      have hb : BoundTree (st k).tree := by
        have H := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
        have hs := (fgBeforeCall_tree_bounds (r := r) y j k).2
        exact boundTree_iff.mpr fun C hC B hB => boundTree_iff.mp H C (hs hC) B (hs hB)
      have hr := reachable_fgBeforeCall (r := r) y j k
      obtain ⟨self, hstep⟩ := eventLog_ac_step r clean.1 hmem hcut
      apply (AC.lockChain_iff (A := f.acPost)).mp
      have hpost : ((epbsAC sp).step self f.acPre lab.frame (evtTime r j) lab.call).1 = f.acPost :=
        congrArg Prod.fst hstep
      rw [hst, ← hframe, ← hpost]
      rw [hframe]
      exact AC.lockChain_step (AC.erase_finite hr) (AC.erase_injOn hr) (AC.erase_anchored hb)
        hpre self lab.call

/-- Carry readiness from the cut or from a writer to every subsequent call and
the end of the event. FG entries only change the frame and grow the pools. -/
private theorem outage_event_ready {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {y : V} {j σ : Nat} (hj : HonestCut r y (j + 1)) (writer : Option Nat)
    (initial : match writer with
      | none => let L := Reads.atCut r y j
        ∀ l ∈ L.node.ac.locks, l.slot = σ →
          FullReadyIn (eraseFrame L.node.fg.toFrame) L.node.ac l.target
      | some i => ∃ seed, (eventLog r y j)[i]? = some seed ∧
        ∀ l ∈ seed.acPost.locks, l.slot = σ →
          FullReadyIn (eraseFrame (fgBeforeCall r y j i).toFrame) seed.acPost l.target)
    (keep : ∀ p ≥ (writer.map (· + 1)).getD 0, ∀ e : LogEntry (Family.params (Reads.atCut r y j)),
      (eventLog r y j)[p]? = some e →
      ∀ ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j))), e.cut = .ac ℓ →
      (∀ l ∈ e.acPre.locks, l.slot = σ → FullReadyIn (eraseFrame ℓ.frame) e.acPre l.target) →
      ∀ l ∈ e.acPost.locks, l.slot = σ → FullReadyIn (eraseFrame ℓ.frame) e.acPost l.target) :
    (∀ p ≥ (writer.map (· + 1)).getD 0, ∀ e : LogEntry (Family.params (Reads.atCut r y j)),
      (eventLog r y j)[p]? = some e →
      ∀ l ∈ e.acPre.locks, l.slot = σ →
        FullReadyIn (eraseFrame (fgBeforeCall r y j p).toFrame) e.acPre l.target) ∧
    (let L := Reads.atCut r y (j + 1)
     ∀ l ∈ L.node.ac.locks, l.slot = σ →
       FullReadyIn (eraseFrame L.node.fg.toFrame) L.node.ac l.target) := by
  let log := eventLog r y j
  let frame := fun p => eraseFrame (fgBeforeCall r y j p).toFrame
  let ready := fun p (A : State (Fintype.card V)) =>
    ∀ l ∈ A.locks, l.slot = σ → FullReadyIn (frame p) A l.target
  have transfer {p q : Nat} (hpq : p ≤ q) {A C : State (Fintype.card V)}
      (h : ready p A) (hl : C.locks = A.locks)
      (henv : ∀ x ∈ A.envelopes, x ∈ C.envelopes)
      (hobs : ∀ x ∈ A.observations, x ∈ C.observations)
      (held : ∀ l ∈ C.locks, ∃ B ∈ (fgBeforeCall r y j p).tree, B.root = l.target.root) :
      ready q C := by
    intro l hm hs
    refine fullReadyIn_iff.mpr ?_
    rintro hstatus _ ⟨B, hB, rfl⟩ hroot
    obtain ⟨X, hX, hXr⟩ := held l hm
    have hB' := outage_replay_frame_of_held clean hj hpq hB ⟨X, hX, hXr.trans hroot.symm⟩
    exact fullReadyIn_iff.mp ((h l (hl ▸ hm) hs).mono henv hobs) hstatus _ ⟨B, hB', rfl⟩ hroot
  have postHeld {p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
      (he : log[p]? = some e) :
      ∀ l ∈ e.acPost.locks, ∃ B ∈ (fgBeforeCall r y j p).tree, B.root = l.target.root := by
    have old := entry_lock_held clean.1 y j p e he
    cases hc : e.cut with
    | fg f => rw [eventLog_fg_locks (List.mem_of_getElem? he) hc]; exact old
    | ac ℓ =>
      obtain ⟨self, hstep⟩ := eventLog_ac_step r clean.1 (List.mem_of_getElem? he) hc
      have hf := acCall_frame_eq_replay he hc
      have hR : ∀ X ∈ (eraseFrame ℓ.frame).tree,
          ∃ Y ∈ (fgBeforeCall r y j p).tree, Y.root = X.root := by
        rw [hf]
        rintro _ ⟨B, hB, rfl⟩
        exact ⟨B, hB.1, rfl⟩
      have hF := hf.symm ▸ AC.erase_F_mem (reachable_fgBeforeCall (r := r) y j p)
      have ht := AC.step_targets (A := e.acPre) (Φ := ℓ.frame) (t := evtTime r j)
        (R := fun ρ => ∃ X ∈ (fgBeforeCall r y j p).tree, X.root = ρ) hR hF old self ℓ.call
      rw [hstep] at ht
      exact ht
  have before_of_post {p q : Nat} (hpq : p + 1 = q) {A : State (Fintype.card V)}
      {e : LogEntry (Family.params (Reads.atCut r y j))} (he : log[p]? = some e)
      (hpost : ready p e.acPost)
      (same : A.locks = e.acPost.locks ∧ A.envelopes = e.acPost.envelopes ∧
        A.observations = e.acPost.observations) : ready q A :=
    transfer (by omega) hpost same.1 (fun _ hx => same.2.1.symm ▸ hx)
      (fun _ hx => same.2.2.symm ▸ hx) (fun l hl => postHeld he l (same.1 ▸ hl))
  let start := (writer.map (· + 1)).getD 0
  have ls := eventLog_locks_forward (r := r) (y := y) (j := j)
    (P := fun p ls => p = 0 → ls = (Reads.atCut r y j).node.ac.locks) (fun _ => rfl)
    (fun p _ _ _ hp => by omega)
  have ps := eventLog_payload_forward (r := r) y j
    (P := fun p es os => p = 0 → es = (Reads.atCut r y j).node.ac.envelopes ∧
      os = (Reads.atCut r y j).node.ac.observations) (fun _ => ⟨rfl, rfl⟩)
    (fun p _ _ _ hp => by omega)
  have noWriter (h : start = 0) : writer = none := by
    cases hw : writer with
    | none => rfl
    | some i => simp [start, hw] at h
  have first {A : State (Fintype.card V)}
      (hl : A.locks = (Reads.atCut r y j).node.ac.locks)
      (he : A.envelopes = (Reads.atCut r y j).node.ac.envelopes)
      (ho : A.observations = (Reads.atCut r y j).node.ac.observations) (hn : writer = none) :
      ready 0 A := by
    rw [hn] at initial
    intro l hm hs
    have h := initial l (hl ▸ hm) hs
    exact h.mono (fun _ hx => he.symm ▸ hx) (fun _ hx => ho.symm ▸ hx)
  have entry0 (e : LogEntry (Family.params (Reads.atCut r y j))) (he : log[0]? = some e)
      (hp : start ≤ 0) : ready 0 e.acPre :=
    let pools := ps.2 0 e he rfl
    first (ls.2 0 e he rfl) pools.1 pools.2 (noWriter (Nat.le_zero.mp hp))
  have post : ∀ p, ∀ e, log[p]? = some e → start ≤ p + 1 → ready p e.acPost := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro e he hip
      by_cases hp : start ≤ p
      swap
      · cases hw : writer with
        | none => exact (hp (by simp [start, hw])).elim
        | some i =>
          have hstart : start = i + 1 := by simp [start, hw]
          obtain rfl : i = p := by omega
          rw [hw] at initial
          obtain ⟨seed, hi, hseed⟩ := initial
          rw [he] at hi
          cases hi
          exact hseed
      have pre : ready p e.acPre := by
        cases p with
        | zero => exact entry0 e he hp
        | succ k =>
          have hlen := List.getElem?_eq_some_iff.mp he |>.1
          have hk : k < log.length := by omega
          have ha : log[k]? = some log[k] := List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩
          exact before_of_post rfl ha (ih k (by omega) _ ha hp)
            ((outage_adjacent_call_state ha).1 e he)
      cases hc : e.cut with
      | fg f =>
        obtain ⟨henv, hobs⟩ := entry_payload_step clean.1 y (List.mem_of_getElem? he)
        have hl := eventLog_fg_locks (List.mem_of_getElem? he) hc
        intro l hm hs
        exact (pre l (hl ▸ hm) hs).mono henv hobs
      | ac ℓ =>
        have hf := acCall_frame_eq_replay he hc
        simpa only [frame, hf] using keep p hp e he ℓ hc (hf.symm ▸ pre)
  have atEntry : ∀ p ≥ start, ∀ e, log[p]? = some e → ready p e.acPre := by
    intro p hp e he
    cases p with
    | zero => exact entry0 e he hp
    | succ k =>
      have hlen := List.getElem?_eq_some_iff.mp he |>.1
      have hk : k < log.length := by omega
      have ha : log[k]? = some log[k] := List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩
      exact before_of_post rfl ha (post k _ ha hp) ((outage_adjacent_call_state ha).1 e he)
  refine ⟨atEntry, ?_⟩
  have hil : start ≤ log.length := by
    cases hw : writer with
    | none => simp [start, hw]
    | some i =>
      rw [hw] at initial
      obtain ⟨e, he, _⟩ := initial
      simpa only [start, hw, Option.map_some, Option.getD_some] using
        Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp he).1
  by_cases h0 : log.length = 0
  · have hn := noWriter (by omega)
    have pools := ps.1 h0
    have hf := CallReplayFull (r := r) y j
    rw [show (eventLog r y j).length = 0 from h0] at hf
    simpa only [ready, frame, hf] using first (ls.1 h0) pools.1 pools.2 hn
  have last : log.length - 1 < log.length := by omega
  have ha : log[log.length - 1]? = some log[log.length - 1] :=
    List.getElem?_eq_some_iff.mpr ⟨last, rfl⟩
  have hend : log.length = log.length - 1 + 1 := by omega
  have endReady := before_of_post (q := log.length) (by omega) ha
    (post _ _ ha (hend ▸ hil)) ((outage_adjacent_call_state ha).2 hend)
  simpa only [ready, frame, log, CallReplayFull] using endReady

/-- After the real regular writer, neither a current-slot write nor another
regular-phase write can replace the seed slot's ready targets. -/
private theorem outage_keep_after_writer {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {i j p s : Nat} {u : Time}
    (hi : r.2.events[i]? = some (.tick y u))
    (hu : u = 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (later : i < j ∨ i = j ∧ 0 < p) (hj : j < r.2.events.length)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    (pre : ∀ l ∈ e.acPre.locks, l.slot = s → FullReadyIn (eraseFrame ℓ.frame) e.acPre l.target) :
    ∀ l ∈ e.acPost.locks, l.slot = s → FullReadyIn (eraseFrame ℓ.frame) e.acPost l.target :=
  entry_keeps_ready_target_of_tick hv he hc
    (outage_writer_slot_lt hv hi hu (by rcases later with h | ⟨h, _⟩ <;> omega) hj).ne
    (fun hs ht => outage_after_writer_not_regular_tick hv hi hu later
      (eventLog_tick_index he hc ht) hs) pre

/-- Finality lies below a justified target. If that target is not genesis,
an honest FG row in the replay supplies its comparability with the prefix. -/
theorem outage_finalized_compatible {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hj : HonestCut r y (j + 1)) {a : Node}
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (locks : OutageLiveFastCompatible r a j) :
    CompatibleNodes r a ⟨ℓ.frame.F.root, .pending⟩ := by
  rw [acCall_frame_eq_replay he hc]
  let st := fgBeforeCall r y j p
  change CompatibleNodes r a ⟨st.F.root, .pending⟩
  have hr := reachable_fgBeforeCall (r := r) y j p
  obtain ⟨hF, hJ, hFJ, -⟩ := Store.cache_invariants _ _ _ _ hr
  have sub : st.tree ⊆ HonestBlocks r := fun _ h =>
    honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j p).2 h)
  have hpath := runExtends_pending_of_anc (honestChildBinds clean.1 clean.2)
    (sub hF) (hFJ.mono sub) .pending
  by_cases h0 : st.hj = 0
  · have hJ0 := ProtocolBlocks.J_self_entry hr
    have hJg := hJ0.resolve_right (fun h => by
      have h1 : 1 ≤ (st.σ st.J.root).h := (Store.entry_input hr st.J.root).1
      have hh : (st.σ st.J.root).h = st.hj := h.1
      exact Nat.not_succ_le_zero _ (hh.trans h0 ▸ h1))
    have hg : st.J.root = ep.genesisRoot := congrArg (·.root) hJg.1
    rw [hg] at hpath
    exact Or.inr (runExtends_trans hpath genesis)
  · obtain ⟨Y, hY, row, hrow, hH, _, hT⟩ :=
      ProtocolBlocks.J_honest_att hr (outage_replay_faults_lt_q clean.1 hout hj) (H := 0)
        (Nat.pos_of_ne_zero h0)
    rcases outage_replayed_row_pending_compatible clean hj.1 locks hY hrow hH with ha | ha
    · rw [hT] at ha
      exact (run_extends_total clean hpath ha).symm
    · rw [hT] at ha
      exact Or.inr (runExtends_trans hpath ha)

open Classical in
private def OutageCarryCasts (r : (epbsSystem ep V).Run) (b₁ : Time) (a : Node) (y : V)
    (j : Nat) : Prop :=
  let sp := Family.params (Reads.atCut r y j)
  let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let R := (r.2.point.retain z).readyAt c z
  let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
  let s := sp.slot (evtTime r j) - 1
  let B := (r.2.sel (.c1 s)).filter fun k => r.2.key k ∈ O
  ∀ i < j, ∀ v, v.slot = s → v.signer ∉ B → EmittedAt r v i → CompatibleNodes r a v.target

open Classical in
/-- The unlock count needs no assumption on casts by opponents. Before the stop,
the prefix vote line suffices; afterwards only actual holder emissions matter. -/
private theorem outage_carry_casts_of_lines {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    {a : Node} {y : V} {j : Nat} (hj : j < r.2.events.length) {σ : Nat}
    (pre : ∀ w i p v, HonestHeadAt r w i p v → evtTime r i ≤ b₀ → σ < v.slot →
      RunExtends r a v.target)
    (window : let sp := Family.params (Reads.atCut r y j)
      let s := sp.slot (evtTime r j) - 1
      σ < s ∧ ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts s ∧
      evtTime r j ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon)
    (holder : let sp := Family.params (Reads.atCut r y j)
      let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      let R := (r.2.point.retain z).readyAt c z
      ∀ i < j, ∀ v, v.slot = sp.slot (evtTime r j) - 1 → b₀ < evtTime r i →
        r.2.key v.signer ∈ R → EmittedAt r v i → RunExtends r a v.target) :
    OutageCarryCasts r b₁ a y j := by
  unfold OutageCarryCasts
  intro sp z η c R O s B i hij v hs hB hem
  obtain ⟨hσ, hw, hz⟩ := window
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hem
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hq hqa hhon
  by_cases hb : evtTime r i ≤ b₀
  · exact Or.inl (pre _ i p v hp hb (hs.symm ▸ hσ))
  · obtain ⟨_, _, e, he, ℓ, hcut, hemit⟩ := honestHeadAt_iff.mp hp
    have hsend := Family.sends_of_entry (List.mem_of_getElem? he) fun h =>
      Family.Silent.head h v (Family.headEntry_iff.mpr ⟨ℓ, hcut, Or.inr hemit⟩)
    have haw : r.1.awake (r.2.key v.signer) (evtTime r i) = true := by
      obtain ⟨u, h | ⟨o, h⟩⟩ := Family.sends_iff.mp hsend
      · rw [Family.evtTime_of h]
        exact hv.tick_awake _ _ (List.mem_of_getElem? h)
      · rw [Family.evtTime_of h]
        exact hv.deliver_awake _ _ _ (List.mem_of_getElem? h)
    have htimez := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i + 1) (j + 1) (by omega) (by omega : j + 1 ≤ r.2.events.length)
    have htime : sp.ts s ≤ evtTime r i := by
      rw [← hs]
      exact (head_cast_sends hv hq hqa).2.2.1
    have classified : r.2.key v.signer ∈ R ∪ O :=
      outage_caster_classified hout (Fintype.card_pos_iff.mpr ⟨y⟩) hv.horizon_nonneg
        (hw.trans htime) (htimez.trans hz) haw
    have hR := (Finset.mem_union.mp classified).resolve_right fun hO =>
      hB (Finset.mem_filter.mpr ⟨hs ▸ emittedAt_seated hv hem, hO⟩)
    exact Or.inl (holder i hij v hs (lt_of_not_ge hb) hR hem)

open Classical in
/-- The carry uses only older casts. Their voting slot is at least the writer's slot,
so the holder line covers them if that writer's slot starts after the source read. -/
private theorem outage_carry_inputs_of_holder_line {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {a P : Node} {σ s i j : Nat} {y : V} {u : Time}
    (kernel : PrefixKernel r b₀) (source : OriginBy r b₀ σ P) (below : RunExtends r a P)
    (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (hi : r.2.events[i]? = some (.tick y u)) (hu : u = 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (hj : j < r.2.events.length) (line : OutageHolderLine (r := r) hn T b₀ b₁ a j)
    (locks : ∀ k ≤ j, OutageLiveFastCompatible r a k)
    (bounds : let sp := clock ep (Model.pubOf r.1) hn
      T < sp.ts s ∧ ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts s ∧
        evtTime r j ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon) :
    ∀ k, i ≤ k → k ≤ j → OutageLiveFastCompatible r a k ∧ OutageCarryCasts r b₁ a y k := by
  intro k hik hkj
  refine ⟨locks k hkj, ?_⟩
  have hk := hkj.trans_lt hj
  let sp := Family.params (Reads.atCut r y k)
  let b := sp.slot (evtTime r k) - 1
  have hs : s ≤ b := Nat.le_sub_one_of_lt (outage_writer_slot_lt hv hi hu hik hk)
  have hb : sp.ts s ≤ sp.ts b := (ProtocolBlocks.ts_le_iff sp).2 (by exact_mod_cast hs)
  have later : T < sp.ts b := bounds.1.trans_le hb
  have hw : ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts b := bounds.2.1.trans hb
  have hz : evtTime r k ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon :=
    (evtTime_mono hv hkj hj).trans bounds.2.2
  have hσ : σ < b := by
    by_contra! hle
    have ht := (ProtocolBlocks.ts_le_iff sp).2 (show (b : Int) ≤ σ by exact_mod_cast hle)
    exact (not_lt_of_ge (ht.trans sourceStart)) later
  apply outage_carry_casts_of_lines hv hout hk (σ := σ)
    (fun z m p v hv htime hslot => below.trans (kernel.voteLine σ P source z m p v hv htime hslot))
    ⟨hσ, hw, hz⟩
  intro sp' z η c R m hm v hs' _ hR he
  exact line m (hm.trans_le hkj) v he hR (hs' ▸ later) (hs' ▸ hw)
    ((evtTime_mono hv hm.le hk).trans hz)

open Classical in
/-- Carry an armed lock and its slot's FULL readiness from the writer output
or the start of a later event. Finality covering the prefix replaces the lock. -/
private theorem outage_event_lock_carry {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j : Nat} (hj : HonestCut r y (j + 1)) {a : Node} {seed : Lock}
    (seed_live : (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ seed.expiry)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (locks : OutageLiveFastCompatible r a j)
    (hw : let sp := Family.params (Reads.atCut r y j)
      let s := sp.slot (evtTime r j) - 1
      ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts s)
    (hz : let sp := Family.params (Reads.atCut r y j)
      evtTime r j ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon)
    (casts : OutageCarryCasts r b₁ a y j)
    {i : Nat} {u : Time} (hi : r.2.events[i]? = some (.tick y u)) (hij : i ≤ j)
    (hu : u = 4 * r.1.ΔAC * (seed.slot + 1 : Nat) + 2 * r.1.ΔAC) :
    let armed := fun ls => RunExtends r a ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ ∨
      ∃ x, RunExtends r a x ∧ { seed with target := x } ∈ ls
    let start := if i = j then 1 else 0
    (if i = j then
      ∃ e, (eventLog r y j)[0]? = some e ∧
        (∃ x, RunExtends r a x ∧ {seed with target := x} ∈ e.acPost.locks) ∧
        ∀ l ∈ e.acPost.locks, l.slot = seed.slot →
          FullReadyIn (eraseFrame (fgBeforeCall r y j 0).toFrame) e.acPost l.target
    else let L := Reads.atCut r y j
      (∃ x, RunExtends r a x ∧ {seed with target := x} ∈ L.node.ac.locks) ∧
      ∀ l ∈ L.node.ac.locks, l.slot = seed.slot →
        FullReadyIn (eraseFrame L.node.fg.toFrame) L.node.ac l.target) →
      armed (Reads.atCut r y (j + 1)).node.ac.locks ∧
      (∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
        start ≤ p → (eventLog r y j)[p]? = some e →
        (RunExtends r a ⟨(fgBeforeCall r y j p).F.root, .pending⟩ ∨
          ∃ x, RunExtends r a x ∧ {seed with target := x} ∈ e.acPre.locks) ∧
        ∀ l ∈ e.acPre.locks, l.slot = seed.slot →
          FullReadyIn (eraseFrame (fgBeforeCall r y j p).toFrame) e.acPre l.target) ∧
      (let L := Reads.atCut r y (j + 1)
       ∀ l ∈ L.node.ac.locks, l.slot = seed.slot →
         FullReadyIn (eraseFrame L.node.fg.toFrame) L.node.ac l.target) := by
  intro armed start initial
  let protectedAt := fun (p : Nat) (ls : List Lock) =>
    RunExtends r a ⟨(fgBeforeCall r y j p).F.root, .pending⟩ ∨
      ∃ x, RunExtends r a x ∧ {seed with target := x} ∈ ls
  have advance {p : Nat} (h : RunExtends r a ⟨(fgBeforeCall r y j p).F.root, .pending⟩) :
      RunExtends r a ⟨(fgBeforeCall r y j (p + 1)).F.root, .pending⟩ := by
    have hs (k : Nat) : (fgBeforeCall r y j k).tree ⊆ HonestBlocks r :=
      fun _ h => honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j k).2 h)
    have hp := (fgBeforeCall_mono (r := r) y j (Nat.le_succ p)).2.mono (hs (p + 1))
    exact h.trans (runExtends_pending_of_anc (honestChildBinds clean.1 clean.2)
      (hs p (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y j p)).1) hp .pending)
  let writer := if i = j then some 0 else none
  have hstart : (writer.map (· + 1)).getD 0 = start := by
    by_cases h : i = j <;> simp [writer, start, h]
  have hready : (match (generalizing := false) writer with
      | none => let L := Reads.atCut r y j
        ∀ l ∈ L.node.ac.locks, l.slot = seed.slot →
          FullReadyIn (eraseFrame L.node.fg.toFrame) L.node.ac l.target
      | some p => ∃ e, (eventLog r y j)[p]? = some e ∧
        ∀ l ∈ e.acPost.locks, l.slot = seed.slot →
          FullReadyIn (eraseFrame (fgBeforeCall r y j p).toFrame) e.acPost l.target) := by
    by_cases h : i = j
    · simp only [writer, h, ↓reduceIte] at initial ⊢
      exact initial.imp fun _ he => ⟨he.1, he.2.2⟩
    · simp only [writer, h, ↓reduceIte] at initial ⊢
      exact initial.2
  obtain ⟨preReady, endReady⟩ := outage_event_ready clean (σ := seed.slot) hj writer hready
    (fun p hp e he ℓ hc => outage_keep_after_writer clean.1 hi hu (by
      by_cases h : i = j
      · rw [hstart] at hp
        simp only [start, h, ↓reduceIte] at hp
        exact Or.inr ⟨h, by omega⟩
      · exact Or.inl (hij.lt_of_ne h)) (by have := hj.1; omega) he hc)
  rw [hstart] at preReady
  have carry (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
      (hp : start ≤ p) (he : (eventLog r y j)[p]? = some e) (hpre : protectedAt p e.acPre.locks) :
      protectedAt (p + 1) e.acPost.locks := by
   rcases hpre with hcov | ⟨x, hax, hx⟩
   · exact Or.inl (advance hcov)
   cases hc : e.cut with
   | fg f => rw [eventLog_fg_locks (List.mem_of_getElem? he) hc]; exact Or.inr ⟨x, hax, hx⟩
   | ac ℓ =>
    have hFcmp := outage_finalized_compatible clean hout he hc hj genesis locks
    have rows : ∀ Y ∈ (fgBeforeCall r y j p).tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (j + 1)) →
        CompatibleNodes r a ⟨row.T, .pending⟩ :=
      fun _ hY _ hrow hh => outage_replayed_row_pending_compatible clean hj.1 locks hY hrow hh
    have hf := acCall_frame_eq_replay he hc
    have readyAt l (hl : l ∈ e.acPre.locks) (hs : l.slot = seed.slot) :
        FullReadyIn (eraseFrame ℓ.frame) e.acPre l.target :=
      hf.symm ▸ preReady p hp e he l hl hs
    rcases outage_armed_call_replay clean hout hj p e he ℓ hc x hax hx rows hFcmp
        (fun eq hs B hB hBr => fullReadyIn_iff.mp
          (readyAt { seed with target := a } (eq.symm ▸ hx) rfl) hs B hB hBr)
        (fun hs => outage_stopping_witness clean hout he hc hj rows hs) with
      hcov | ⟨hFa, hLocal, hDomain, hxRoot⟩
    · rw [hf] at hcov
      exact Or.inl (advance hcov)
    have hr := reachable_fgBeforeCall (r := r) y j p
    have hF := hf.symm ▸ AC.erase_F_mem hr
    obtain ⟨z, haz, hzLock⟩ := outage_logged_lock_carry clean.1 hout he hc hw hz
      (fun _ _ v hv hs hB i hi hem => (casts i hi v hs hB hem).imp
        (fun h => outage_call_extends clean he hc hj (outage_support_root hv) h (Or.inr hFa))
        (fun h => outage_call_extends clean he hc hj
          (root_of_extends ⟨_, hF, rfl⟩ hLocal) h (Or.inl (outage_support_root hv))))
      (hf.symm ▸ AC.erase_finite hr) (hf.symm ▸ AC.erase_injOn hr) hF hLocal hDomain
      hx seed_live (outage_call_extends clean he hc hj hxRoot hax (Or.inr hFa))
    have hsub : ℓ.frame.tree ⊆ HonestBlocks r := by
      rw [hf]
      exact fun _ h => honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j p).2 h.1)
    have hFH : ℓ.frame.F ∈ HonestBlocks r := by
      rw [hf]
      exact honestBlocks_of_cut clean.1 hj
        ((fgBeforeCall_tree_bounds y j p).2 (Goldilocks.Store.cache_invariants _ _ _ _ hr).1)
    exact Or.inr ⟨z, ⟨ℓ.frame.F, hFH, extends_of_erase hsub haz⟩, hzLock⟩
  have h0 : start ≤ 0 → protectedAt 0 (Reads.atCut r y j).node.ac.locks := by
    intro h0
    have h : i ≠ j := by intro h; simp [start, h] at h0
    simp only [h, ↓reduceIte] at initial
    exact Or.inr initial.1
  have step (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
      (he : (eventLog r y j)[p]? = some e) (hpre : start ≤ p → protectedAt p e.acPre.locks)
      (hn : start ≤ p + 1) : protectedAt (p + 1) e.acPost.locks := by
    by_cases hp : start ≤ p
    · exact carry p e hp he (hpre hp)
    · have h : i = j := by by_contra h; simp [start, h] at hp
      have hstart : start = 1 := by simp [start, h]
      obtain rfl : p = 0 := by omega
      simp only [h, ↓reduceIte] at initial
      obtain ⟨seedEntry, hentry, hArmed, _⟩ := initial
      rw [he] at hentry
      cases hentry
      exact Or.inr hArmed
  obtain ⟨last, each⟩ := eventLog_locks_forward
    (P := fun p ls => start ≤ p → protectedAt p ls) h0 step
  have hlen : start ≤ (eventLog r y j).length := by
    by_cases h : i = j
    · simp only [h, ↓reduceIte] at initial
      obtain ⟨e, he, _⟩ := initial
      simpa only [start, h, ↓reduceIte] using Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp he).1
    · simp [start, h]
  have exit : armed (Reads.atCut r y (j + 1)).node.ac.locks := by
    have h := last hlen
    dsimp only [protectedAt] at h
    rwa [CallReplayFull y j] at h
  exact ⟨exit, fun p e hp he => ⟨each p e he hp, preReady p hp e he⟩, endReady⟩

/-- Carry one writer's protection across honest cuts. Retain the slot payload
invariant only while a lock is needed; finality cover is monotone by itself. -/
private theorem outage_lock_carry_to_cut {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) {y : V} {i m : Nat}
    (hy : HonestCut r y m) (him : i < m) {a : Node} {seed : Lock} {u : Time}
    (hi : r.2.events[i]? = some (.tick y u))
    (hu : u = 4 * r.1.ΔAC * (seed.slot + 1 : Nat) + 2 * r.1.ΔAC)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (window : let sp := Family.params (Reads.atCut r y m)
      ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts seed.slot ∧
      r.2.cutTime m ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon ∧
      sp.slot (r.2.cutTime m) ≤ seed.expiry)
    (inputs : ∀ j, i ≤ j → j < m → OutageLiveFastCompatible r a j ∧ OutageCarryCasts r b₁ a y j)
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[0]? = some e)
    (armed : ∃ x, RunExtends r a x ∧ { seed with target := x } ∈ e.acPost.locks)
    (ready : ∀ l ∈ e.acPost.locks, l.slot = seed.slot →
      FullReadyIn (eraseFrame (fgBeforeCall r y i 0).toFrame) e.acPost l.target) :
    let L := Reads.atCut r y m
    RunExtends r a ⟨L.node.fg.F.root, .pending⟩ ∨
      (∃ x, RunExtends r a x ∧ {seed with target := x} ∈ L.node.ac.locks) ∧
      ∀ l ∈ L.node.ac.locks, l.slot = seed.slot →
        FullReadyIn (eraseFrame L.node.fg.toFrame) L.node.ac l.target := by
  let protectedAt := fun k =>
    let L := Reads.atCut r y k
    RunExtends r a ⟨L.node.fg.F.root, .pending⟩ ∨
      (∃ x, RunExtends r a x ∧ {seed with target := x} ∈ L.node.ac.locks) ∧
      ∀ l ∈ L.node.ac.locks, l.slot = seed.slot →
        FullReadyIn (eraseFrame L.node.fg.toFrame) L.node.ac l.target
  have carry (j : Nat) (hij : i ≤ j) (hjm : j < m) := by
    let sp := Family.params (Reads.atCut r y j)
    let s := sp.slot (evtTime r j) - 1
    have ht : evtTime r j ≤ r.2.cutTime m :=
      ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1).cutTime_mono
        (j + 1) m (by omega) hy.1
    have live : sp.slot (evtTime r j) ≤ seed.expiry :=
      (Family.clock_slot_mono (L := Reads.atCut r y j) ht).trans window.2.2
    have hw' : ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts s := by
      have h := outage_writer_slot_lt clean.1 hi hu hij (hjm.trans_le hy.1)
      have hs : seed.slot ≤ s := Nat.le_sub_one_of_lt h
      exact window.1.trans ((ProtocolBlocks.ts_le_iff sp).2 (by exact_mod_cast hs))
    obtain ⟨locks, casts⟩ := inputs j hij hjm
    exact outage_event_lock_carry clean hout (honestCut_of_le clean.1 (by omega) hy)
      (seed := seed) live genesis locks hw' (ht.trans window.2.1) casts hi hij hu
  suffices hall : ∀ k, i < k → k ≤ m → protectedAt k from hall m him le_rfl
  intro k
  induction k with
  | zero => omega
  | succ j ih =>
    intro hij hjm
    have hc := carry j (by omega) (by omega)
    by_cases h : i = j
    · subst j
      have hinit := hc (by simp only [↓reduceIte]; exact ⟨e, he, armed, ready⟩)
      exact hinit.1.imp_right fun h => ⟨h, hinit.2.2⟩
    · rcases ih (by omega) (by omega) with done | ⟨hold, payload⟩
      · exact Or.inl (done.trans (finalized_pending_runExtends clean.1 clean.2 (Nat.le_succ j)
          (honestCut_of_le clean.1 hjm hy)))
      have hinit := hc (by simp only [h, ↓reduceIte]; exact ⟨hold, payload⟩)
      exact hinit.1.imp_right fun h => ⟨h, hinit.2.2⟩

open Classical in
/-- The replayed call, not the event's exit state, determines the protected cast. -/
private theorem outage_logged_head_extends {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j p : Nat} (hj : HonestCut r y (j + 1))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {em : AC.Em (Family.params (Reads.atCut r y j))} {v : HeadVote (Fintype.card V)}
    (hem : em ∈ ℓ.emits) (hm : em.msg = .head v) {a : Node} {l : Lock} :
    let sp := Family.params (Reads.atCut r y j)
    let t := evtTime r j
    let Φ := eraseFrame ℓ.frame
    let s := sp.slot t - 1
    ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts s →
    t ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon → OutageCarryCasts r b₁ a y j →
    RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a → Extends Φ ⟨Φ.F.root, .pending⟩ a →
    AC.domain sp (eraseState e.acPre) Φ Φ.tree a → l ∈ e.acPre.locks →
    sp.slot t ≤ l.expiry → Extends Φ a l.target →
    (t = sp.ts (sp.slot t) + sp.Δ →
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a →
      ReadyPayload B e.acPre.holds (fun b => ∃ τ < t,
        (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id) →
    RunExtends r a v.target := by
  intro sp t Φ s hw hz casts hFa hLocal hDomain hl hExpiry hal hReady
  have hf := acCall_frame_eq_replay he hc
  have hΦ := congrArg eraseFrame hf
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hF := hΦ.symm ▸ AC.erase_F_mem hr
  have hb : BoundTree (fgBeforeCall r y j p).tree := by
    have H := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    have hs := (fgBeforeCall_tree_bounds (r := r) y j p).2
    exact boundTree_iff.mpr fun C hC B hB => boundTree_iff.mp H C (hs hC) B (hs hB)
  obtain ⟨self, hstep⟩ := eventLog_ac_step r clean.1 (List.mem_of_getElem? he) hc
  have hem' : em ∈ ((epbsAC sp).step self e.acPre ℓ.frame t ℓ.call).2 := by
    rw [hstep]; exact hem
  have hcast := AC.step_head_extends_of_armed_lock hem' hm (l := l)
    (hΦ.symm ▸ AC.erase_finite hr) (hΦ.symm ▸ AC.erase_injOn hr)
    (outage_entry_lock_chain clean hj he hc) hF hLocal (hΦ.symm ▸ AC.erase_anchored hb)
    hDomain hl hExpiry hal (fun U h => ?_) hReady
  · have hsub : ℓ.frame.tree ⊆ HonestBlocks r := by
      rw [hf]
      exact fun _ h => honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j p).2 h.1)
    have hFH : ℓ.frame.F ∈ HonestBlocks r := by
      rw [hf]
      exact honestBlocks_of_cut clean.1 hj
        ((fgBeforeCall_tree_bounds y j p).2 (Store.cache_invariants _ _ _ _ hr).1)
    exact ⟨ℓ.frame.F, hFH, extends_of_erase hsub hcast⟩
  · apply outage_call_unlock_count clean.1 hout he hc (Or.inr ⟨self, h.trans hstep⟩) hw hz
    intro b hb hslot hH i hi hem
    exact (casts i hi b hslot hH hem).imp
      (fun h => outage_call_extends clean he hc hj (outage_support_root hb) h (Or.inr hFa))
      (fun h => outage_call_extends clean he hc hj
        (root_of_extends ⟨_, hF, rfl⟩ hLocal) h (Or.inl (outage_support_root hb)))

/-- Payload evidence already present at a strictly earlier cut is timely at
the call, regardless of timestamp ties between entries of the current event. -/
private theorem outage_call_ready_of_early_cut {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {j k p : Nat}
    (hj : j < r.2.events.length) (hkj : k ≤ j) (ht : r.2.cutTime k < evtTime r j)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {B : Beacon (Fintype.card V)}
    (ready : let A := (Reads.atCut r y k).node.ac; ReadyPayload B A.holds A.sampled id) :
    ReadyPayload B e.acPre.holds (fun b => ∃ τ < evtTime r j,
      (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
  obtain ⟨P, ⟨u, hu⟩, hb, τ, hτ⟩ := ready
  obtain ⟨henv, hobs⟩ := payload_before_entry hv y j p e he
  exact ⟨P, ⟨u, henv _ (envelope_mono r.2 hv y hkj hj.le hu)⟩, hb, τ,
    (sample_time_le_cut r.2 hv y (hkj.trans hj.le) hτ).trans_lt ht,
    hobs _ (samples_mono r.2 y hkj hτ)⟩

/-- Unlike ordinary readiness at a cut, the writer's strict timestamp remains
strict even if a later call has the same event time. -/
private theorem outage_call_ready_of_writer {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {i j q p : Nat}
    (hij : Earlier i q j p) (hj : j < r.2.events.length)
    {f : LogEntry (Family.params (Reads.atCut r y i))}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    (hf : (eventLog r y i)[q]? = some f) (he : (eventLog r y j)[p]? = some e)
    {B : Beacon (Fintype.card V)}
    (ready : ReadyPayload B f.acPre.holds (fun b => ∃ τ < evtTime r i,
      (⟨b.slot, b.root, b.payload⟩, τ) ∈ f.acPre.observations) id) :
    ReadyPayload B e.acPre.holds (fun b => ∃ τ < evtTime r j,
      (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
  obtain ⟨P, ⟨u, hu⟩, hb, τ, ht, hτ⟩ := ready
  rcases hij with hi | ⟨rfl, hp⟩
  · let Q := fun k (es : List (Envelope (Fintype.card V) × Time)) (os : List (SampleObs × Time)) =>
      q < k → (P, u) ∈ es ∧ (⟨P.slot, P.root, P.payload⟩, τ) ∈ os
    have hcut := (eventLog_payload_forward (r := r) y i (P := Q) (fun h => by omega) (by
      intro k a ha ih hq
      have ⟨hE, hO⟩ := entry_payload_step hv y (List.mem_of_getElem? ha)
      by_cases h : q < k
      · exact ⟨hE _ (ih h).1, hO _ (ih h).2⟩
      · obtain rfl : q = k := by omega
        rw [hf] at ha
        cases ha
        exact ⟨hE _ hu, hO _ hτ⟩)).1
    have hBefore := payload_before_entry hv y j p e he
    obtain ⟨henv, hobs⟩ := hcut (List.getElem?_eq_some_iff.mp hf).1
    exact ⟨P, ⟨u, hBefore.1 _ (envelope_mono r.2 hv y hi hj.le henv)⟩, hb, τ,
      ht.trans_le (Family.evtTime_le_evtTime hv hi.le hj),
      hBefore.2 _ (samples_mono r.2 y hi hobs)⟩
  · obtain ⟨henv, hobs⟩ := payload_entry_mono hv y i hf p e he hp.le
    exact ⟨P, ⟨u, henv _ hu⟩, hb, τ, ht, hobs _ hτ⟩

/-- Restrict the later FULL line to the writer frame. The writer already held
the protected tip and hence held its parents, even if later finality has
clipped the line to a smaller subtree. -/
private theorem outage_call_line_ready_of_writer {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) {y : V} {i j q p : Nat}
    (earlier : Earlier i q j p) (hj : HonestCut r y (j + 1))
    {f : LogEntry (Family.params (Reads.atCut r y i))}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {κ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hf : (eventLog r y i)[q]? = some f) (hκ : f.cut = .ac κ)
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ) {a : Node}
    (root : ∃ A ∈ (eraseFrame κ.frame).tree, A.root = a.root)
    (ready : ∀ B ∈ (eraseFrame κ.frame).tree, Extends (eraseFrame κ.frame) ⟨B.root, .full⟩ a →
      ReadyPayload B f.acPre.holds (fun b => ∃ τ < evtTime r i,
        (⟨b.slot, b.root, b.payload⟩, τ) ∈ f.acPre.observations) id) :
    ∀ B ∈ (eraseFrame ℓ.frame).tree, Extends (eraseFrame ℓ.frame) ⟨B.root, .full⟩ a →
      ReadyPayload B e.acPre.holds (fun b => ∃ τ < evtTime r j,
        (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
  intro D hD hDa
  let S := fgBeforeCall r y i q
  let U := fgBeforeCall r y j p
  have hi := honestCut_of_le clean.1 (show i + 1 ≤ j + 1 by
    rcases earlier with h | ⟨h, _⟩ <;> omega) hj
  have hs : κ.frame = S.toFrame := acCall_frame_eq_replay hf hκ
  have hu : ℓ.frame = U.toFrame := acCall_frame_eq_replay he hℓ
  have subS : S.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut clean.1 hi ((fgBeforeCall_tree_bounds y i q).2 h)
  have subU : U.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j p).2 h)
  have hF : Anc (HonestBlocks r) S.F U.F := by
    rcases earlier with hij | ⟨rfl, hqp⟩
    · have h₀ := (fgBeforeCall_F_anc (r := r) y q hij).2
      have h₁ := fgBeforeCall_mono (r := r) y j (Nat.zero_le p)
      exact (h₀.mono (h₁.1.trans subU)).trans (h₁.2.mono subU)
    · exact ((fgBeforeCall_mono (r := r) y i hqp.le).2).mono subU
  rw [hu] at hD hDa
  obtain ⟨B, hB, rfl⟩ := hD
  have hpath := extends_of_erase (Ψ := U.toFrame) (Φ := ⟨HonestBlocks r, U.F, ∅⟩)
    (fun _ h => subU h.1) hDa
  rw [hs] at root
  obtain ⟨_, ⟨A, hA, rfl⟩, hAr⟩ := root
  have hBr : (eraseBlock B).root = B.root := by cases B; rfl
  have hpath' : Extends ⟨HonestBlocks r, U.F, ∅⟩ ⟨B.root, .full⟩ a :=
    hBr ▸ hpath
  obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends (honestBlocks_root_inj clean) (subU hB.1) hpath'
  have eq : C = A := honestBlocks_root_inj clean hC (subS hA.1) (hCr.trans hAr.symm)
  subst C
  have hr := reachable_fgBeforeCall (r := r) y i q
  have hBS := mem_tree_of_anc (st := S) (U := HonestBlocks r)
    (fun _ hX _ hY heq => honestBlocks_root_inj clean hX hY heq) hr subS hBC hA.1
  have hBFrame : eraseBlock B ∈ (eraseFrame κ.frame).tree := by
    rw [hs]
    exact ⟨B, ⟨hBS, ProtocolBlocks.anc_of_anc_universe hr (honestBlocks_coherent clean) subS
      (hF.trans (hB.2.mono subU)) hBS⟩, rfl⟩
  apply outage_call_ready_of_writer clean.1 earlier hj.1 hf he
  exact ready _ hBFrame (outage_call_extends clean hf hκ hi (hs.symm ▸
    ⟨_, ⟨A, hA, rfl⟩, hAr⟩) ⟨U.F, subU (Store.cache_invariants _ _ _ _
      (reachable_fgBeforeCall (r := r) y j p)).1, hpath⟩ (Or.inl ⟨_, hBFrame, rfl⟩))

/-- A HEAD at an already covered call is rooted in that call's frame. This
does not use a tally attached to a different index or a later FG update. -/
private theorem outage_logged_head_of_cover {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {y : V} {j p : Nat} (hj : HonestCut r y (j + 1))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {em : AC.Em (Family.params (Reads.atCut r y j))} {v : HeadVote (Fintype.card V)}
    (hem : em ∈ ℓ.emits) (hm : em.msg = .head v) {a : Node}
    (cover : RunExtends r a ⟨(fgBeforeCall r y j p).F.root, .pending⟩) :
    RunExtends r a v.target := by
  let st := fgBeforeCall r y j p
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hf := acCall_frame_eq_replay he hc
  have sub : st.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j p).2 h)
  have hbound : BoundTree st.tree := by
    have H := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    have hs := (fgBeforeCall_tree_bounds (r := r) y j p).2
    exact boundTree_iff.mpr fun C hC B hB => boundTree_iff.mp H C (hs hC) B (hs hB)
  obtain ⟨self, hstep⟩ := eventLog_ac_step r clean.1 (List.mem_of_getElem? he) hc
  have hm' : em ∈ ((epbsAC (Family.params (Reads.atCut r y j))).step self e.acPre ℓ.frame
      (evtTime r j) ℓ.call).2 := hstep.symm ▸ hem
  obtain ⟨A, hs, _⟩ := AC.head_input_tallies hm' hm
  rw [hs, hf] at hm'
  have hroot := tryHead_target_root A _ _ self (AC.erase_F_mem hr) em hm' v hm
  have hpath := AC.erase_anchored hbound v.target hroot
  exact cover.trans ⟨st.F, sub (Store.cache_invariants _ _ _ _ hr).1,
    extends_of_erase (Ψ := st.toFrame) (fun _ h => sub h.1) hpath⟩

/-- Either branch of the indexed protection invariant constrains the actual HEAD. -/
private theorem outage_logged_head_of_protection {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j p : Nat} (hj : HonestCut r y (j + 1))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {em : AC.Em (Family.params (Reads.atCut r y j))} {v : HeadVote (Fintype.card V)}
    (hem : em ∈ ℓ.emits) (hm : em.msg = .head v) {a : Node} {seed : Lock}
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a) (locks : OutageLiveFastCompatible r a j)
    (protection : RunExtends r a ⟨(fgBeforeCall r y j p).F.root, .pending⟩ ∨
      ∃ x, RunExtends r a x ∧ { seed with target := x } ∈ e.acPre.locks)
    (ready : ∀ l ∈ e.acPre.locks, l.slot = seed.slot →
      FullReadyIn (eraseFrame (fgBeforeCall r y j p).toFrame) e.acPre l.target) :
    let sp := Family.params (Reads.atCut r y j)
    let t := evtTime r j
    let Φ := eraseFrame ℓ.frame
    let s := sp.slot t - 1
    ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts s →
    t ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon → OutageCarryCasts r b₁ a y j →
    sp.slot t ≤ seed.expiry →
    (t = sp.ts (sp.slot t) + sp.Δ →
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a →
      ReadyPayload B e.acPre.holds (fun b => ∃ τ < t,
        (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id) →
    RunExtends r a v.target := by
  intro sp t Φ s hw hz casts live hReady
  rcases protection with hcov | ⟨x, hax, hx⟩
  · exact outage_logged_head_of_cover clean hj he hc hem hm hcov
  have hf := acCall_frame_eq_replay he hc
  have rows : ∀ Y ∈ (fgBeforeCall r y j p).tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (j + 1)) →
      CompatibleNodes r a ⟨row.T, .pending⟩ :=
    fun _ hY _ hrow hh => outage_replayed_row_pending_compatible clean hj.1 locks hY hrow hh
  rcases outage_armed_call_replay clean hout hj p e he ℓ hc x hax hx rows
      (outage_finalized_compatible clean hout he hc hj genesis locks)
      (fun eq hs B hB hBr => fullReadyIn_iff.mp
        (hf.symm ▸ ready {seed with target := a} (eq.symm ▸ hx) rfl :
          FullReadyIn (eraseFrame ℓ.frame) e.acPre a) hs B hB hBr)
      (fun hs => outage_stopping_witness clean hout he hc hj rows hs) with
    hcov | ⟨hFa, hLocal, hDomain, hxRoot⟩
  · rw [hf] at hcov
    exact outage_logged_head_of_cover clean hj he hc hem hm hcov
  exact outage_logged_head_extends clean hout hj he hc hem hm hw hz casts hFa hLocal hDomain
    hx live (outage_call_extends clean he hc hj hxRoot hax (Or.inr hFa)) hReady

/-- From the actual writer to a later HEAD, conditional only on the two outer
induction inputs (prior FG sources and prior supporting casts). -/
private theorem outage_head_of_writer {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {i j p : Nat} (hj : HonestCut r y (j + 1)) (earlier : Earlier i 0 j p)
    {a : Node} {seed : Lock} {u : Time} (hi : r.2.events[i]? = some (.tick y u))
    (hu : u = 4 * r.1.ΔAC * (seed.slot + 1 : Nat) + 2 * r.1.ΔAC)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (window : let sp := Family.params (Reads.atCut r y (j + 1))
      ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts seed.slot ∧
      evtTime r j ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon ∧
      sp.slot (evtTime r j) ≤ seed.expiry)
    (inputs : ∀ k, i ≤ k → k ≤ j → OutageLiveFastCompatible r a k ∧ OutageCarryCasts r b₁ a y k)
    {f : LogEntry (Family.params (Reads.atCut r y i))}
    {κ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (hf : (eventLog r y i)[0]? = some f) (hκ : f.cut = .ac κ)
    (armed : ∃ x, RunExtends r a x ∧ { seed with target := x } ∈ f.acPost.locks)
    (ready : ∀ l ∈ f.acPost.locks, l.slot = seed.slot →
      FullReadyIn (eraseFrame (fgBeforeCall r y i 0).toFrame) f.acPost l.target)
    (root : ∃ B ∈ (eraseFrame κ.frame).tree, B.root = a.root)
    (line : ∀ B ∈ (eraseFrame κ.frame).tree, Extends (eraseFrame κ.frame) ⟨B.root, .full⟩ a →
      ReadyPayload B f.acPre.holds (fun b => ∃ τ < evtTime r i,
        (⟨b.slot, b.root, b.payload⟩, τ) ∈ f.acPre.observations) id)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {em : AC.Em (Family.params (Reads.atCut r y j))} {v : HeadVote (Fintype.card V)}
    (hem : em ∈ ℓ.emits) (hm : em.msg = .head v) : RunExtends r a v.target := by
  have hij : i ≤ j := by rcases earlier with h | ⟨h, _⟩ <;> omega
  have hl := outage_writer_slot_lt clean.1 hi hu hij (by have := hj.1; omega)
  let sp := Family.params (Reads.atCut r y j)
  let s := sp.slot (evtTime r j) - 1
  have hs : seed.slot ≤ s := Nat.le_sub_one_of_lt hl
  have hw : ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts s :=
    window.1.trans ((ProtocolBlocks.ts_le_iff sp).2 (by exact_mod_cast hs))
  obtain ⟨locks, casts⟩ := inputs j hij le_rfl
  have carry := outage_event_lock_carry clean hout hj window.2.2 genesis locks hw window.2.1
    casts hi hij hu
  have emit (h : (RunExtends r a ⟨(fgBeforeCall r y j p).F.root, .pending⟩ ∨
        ∃ x, RunExtends r a x ∧ {seed with target := x} ∈ e.acPre.locks) ∧
      ∀ l ∈ e.acPre.locks, l.slot = seed.slot →
        FullReadyIn (eraseFrame (fgBeforeCall r y j p).toFrame) e.acPre l.target) :
      RunExtends r a v.target :=
    outage_logged_head_of_protection clean hout hj he hc hem hm genesis locks
      h.1 h.2 hw window.2.1 casts window.2.2
      (fun _ => outage_call_line_ready_of_writer clean earlier hj hf hκ he hc root line)
  by_cases eq : i = j
  · subst j
    have h := carry (by simp only [↓reduceIte]; exact ⟨f, hf, armed, ready⟩)
    apply emit (h.2.1 p e ?_ he)
    rcases earlier with h | ⟨_, hp⟩
    · omega
    · simpa only [↓reduceIte] using Nat.succ_le_of_lt hp
  have htime := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1).cutTime_mono
    j (j + 1) (Nat.le_succ j) hj.1
  have pre := honestCut_of_le clean.1 (Nat.le_succ j) hj
  rcases outage_lock_carry_to_cut clean hout pre (hij.lt_of_ne eq) hi hu genesis
      ⟨window.1, htime.trans window.2.1,
        (Family.clock_slot_mono (L := Reads.atCut r y j) htime).trans window.2.2⟩
      (fun k hik hkj => inputs k hik hkj.le) hf armed ready with done | ⟨hold, payload⟩
  · apply outage_logged_head_of_cover clean hj he hc hem hm
    have sub : (fgBeforeCall r y j p).tree ⊆ HonestBlocks r :=
      fun _ h => honestBlocks_of_cut clean.1 hj ((fgBeforeCall_tree_bounds y j p).2 h)
    have hF := (fgBeforeCall_mono (r := r) y j (Nat.zero_le p)).2.mono sub
    have hF₀ := (Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1).1
    exact done.trans (runExtends_pending_of_anc (honestChildBinds clean.1 clean.2)
      (honestBlocks_of_cut clean.1 pre hF₀) hF .pending)
  have h := carry (by simp only [eq, ↓reduceIte]; exact ⟨hold, payload⟩)
  exact emit (h.2.1 p e (by simp only [eq, ↓reduceIte]; exact Nat.zero_le _) he)

open Classical in
/-- Use the actual emitting call to consume the holder's writer. An earlier finalized
cover needs no lock; otherwise the prior holder line supplies the carry across the logs. -/
theorem outage_holder_cast_of_writer {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {a P : Node} {σ j : Nat} (kernel : PrefixKernel r b₀) (source : OriginBy r b₀ σ P)
    (below : RunExtends r a P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (previous : OutageHolderLine (r := r) hn T b₀ b₁ a j)
    (locks : ∀ k ≤ j, OutageLiveFastCompatible r a k)
    {v : HeadVote (Fintype.card V)} (hem : EmittedAt r v j)
    (horizon : evtTime r j ≤
      ProtocolBlocks.outageWinEnd (clock ep (Model.pubOf r.1) hn) b₁ r.2.horizon)
    (writer : let y := r.2.key v.signer
      let sp := clock ep (Model.pubOf r.1) hn
      ∀ p, HonestHeadAt r y j p v →
        RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
        ∃ (s i : Nat) (f : LogEntry (Family.params (Reads.atCut r y i)))
          (κ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
          Earlier i 0 j p ∧
          r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)) ∧
          (eventLog r y i)[0]? = some f ∧ f.cut = .ac κ ∧
          T < sp.ts s ∧ ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts s ∧
          sp.slot (evtTime r j) ≤ s + ep.k ∧
          (∃ x, RunExtends r a x ∧ (⟨x, s, false, s + ep.k⟩ : Lock) ∈ f.acPost.locks) ∧
          (∀ l ∈ f.acPost.locks, l.slot = s →
            FullReadyIn (eraseFrame (fgBeforeCall r y i 0).toFrame) f.acPost l.target) ∧
          (∃ B ∈ (eraseFrame κ.frame).tree, B.root = a.root) ∧
          ∀ B ∈ (eraseFrame κ.frame).tree, Extends (eraseFrame κ.frame) ⟨B.root, .full⟩ a →
            ReadyPayload B f.acPre.holds (fun b => ∃ τ < evtTime r i,
              (⟨b.slot, b.root, b.payload⟩, τ) ∈ f.acPre.observations) id) :
    RunExtends r a v.target := by
  obtain ⟨q, hq, hv, hh⟩ := emittedAt_iff.mp hem
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded clean.1 hq hv hh
  rcases writer p hp with cover | ⟨s, i, f, κ, earlier, hi, hf, hκ, later, hw, live, armed,
      ready, root, line⟩
  · exact outage_cast_of_finalized_at_cut clean hem cover
  obtain ⟨hj, hy, e, he, ℓ, hc, em, hemit, hmsg⟩ := honestHeadAt_iff.mp hp
  have inputs := outage_carry_inputs_of_holder_line clean.1 hout hn kernel source below sourceStart
    hi rfl hj previous locks ⟨later, hw, horizon⟩
  exact outage_head_of_writer clean hout ⟨hj, hy⟩ earlier
    (seed := ⟨a, s, false, s + ep.k⟩) hi rfl genesis ⟨hw, horizon, live⟩ inputs
    hf hκ armed ready root line he hc hemit hmsg

open Classical ProtocolBlocks in
/-- A caster awake from the arming window uses its actual earlier regular writer.
Only the counted seats, not the caster, must satisfy readiness at the counting endpoint. -/
theorem outage_holder_writer_of_window {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {a P : Node} {σ j : Nat}
    (kernel : PrefixKernel r b₀) (source : OriginBy r b₀ σ P)
    (below : RunExtends r a P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (nonGenesis : a ≠ ⟨ep.genesisRoot, .pending⟩)
    (previous : OutageHolderLine (r := r) hn T b₀ b₁ a j)
    (locks : ∀ k ≤ j, OutageLiveFastCompatible r a k)
    {v : HeadVote (Fintype.card V)} (hem : EmittedAt r v j) (stop : b₀ < evtTime r j) :
    let y := r.2.key v.signer
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    let z := outageWinEnd sp b₁ r.2.horizon
    v.slot ≤ coverLabel sp b₀ + ep.k → evtTime r j ≤ z →
    r.2.point.AwakeOnClosed y w (evtTime r j) →
    (∀ u ≤ evtTime r j, r.2.point.HonestAt y u) →
    ∀ p, HonestHeadAt r y j p v →
      RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ (s i : Nat) (f : LogEntry (Family.params (Reads.atCut r y i)))
        (κ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
        Earlier i 0 j p ∧
        r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)) ∧
        (eventLog r y i)[0]? = some f ∧ f.cut = .ac κ ∧
        T < sp.ts s ∧ w ≤ sp.ts s ∧ sp.slot (evtTime r j) ≤ s + ep.k ∧
        (∃ x, RunExtends r a x ∧ (⟨x, s, false, s + ep.k⟩ : Lock) ∈ f.acPost.locks) ∧
        (∀ l ∈ f.acPost.locks, l.slot = s →
          FullReadyIn (eraseFrame (fgBeforeCall r y i 0).toFrame) f.acPost l.target) ∧
        (∃ B ∈ (eraseFrame κ.frame).tree, B.root = a.root) ∧
        ∀ B ∈ (eraseFrame κ.frame).tree, Extends (eraseFrame κ.frame) ⟨B.root, .full⟩ a →
          ReadyPayload B f.acPre.holds (fun b => ∃ τ < evtTime r i,
            (⟨b.slot, b.root, b.payload⟩, τ) ∈ f.acPre.observations) id := by
  intro y sp w z expires hz awake honest p hp
  obtain ⟨later, hw, live, i, f, κ, hij, htime, hi, hlog, hcut, _, _, hwrite, heads, payloads,
    hpre, hframe⟩ := outage_holder_writer_logged clean.1 hout hn hem stop awake honest expires
  let j₀ := coverLabel sp b₀
  let s := if v.slot ≤ j₀ - 1 + ep.k then j₀ - 1 else j₀
  have hs : j₀ - 1 ≤ s ∧ s ≤ j₀ := by dsimp only [s]; split <;> omega
  have hj : HonestCut r y (j + 1) := ⟨(honestHeadAt_iff.mp hp).1, honest _ le_rfl⟩
  have hit := evtTime_mono clean.1 hij.le hj.1
  have hiHon : HonestCut r y (i + 1) := honestCut_of_le clean.1 (by omega) hj
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  have hzH := outageWinEnd_le_horizon sp b₁ r.2.horizon
  have hb : b₀ ≤ r.2.horizon := stop.le.trans (hz.trans hzH)
  have compare := outage_finalized_compatible clean hout hlog hcut hiHon genesis (locks i hij.le)
  have compare' : CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ := by
    rw [hframe] at compare
    exact compare
  have hΔ : 0 < sp.Δ := r.1.ΔAC_pos
  have window (_ : V) (k : Nat) (hk : k < i + 1) (_ : b₀ < evtTime r k) :
      evtTime r k ≤ z := (evtTime_mono clean.1 (Nat.le_of_lt_succ hk) hil).trans (hit.trans hz)
  have stop₀ : 0 ≤ b₀ := (outage_source_deadline hout hn hb).1.trans
    ((le_max_right T w).trans ((le_add_of_nonneg_right hΔ.le).trans
      (outage_source_deadline hout hn hb).2.1))
  have stored := (outage_live_fast_of_lines clean hout kernel source below genesis stop₀
    window (by
      intro u k t hk hkl hstop sp' z' η c R later' hw' m hm b hbs hR hEm
      exact previous m (lt_of_le_of_lt (hm.trans (Nat.le_of_lt_succ hk)) hij) b hEm hR
        (hbs ▸ later') (hbs ▸ hw') ((evtTime_mono clean.1 hm hkl).trans (window u k hk hstop)))).1
  have tick : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) := by
    change r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * ↑(s + 1) + 2 * r.1.ΔAC)) at hi
    rw [← show (4 * r.1.ΔAC * ↑(s + 1) + 2 * r.1.ΔAC : Time) =
      4 * r.1.ΔAC * s + 6 * r.1.ΔAC by push_cast; ring]
    exact hi
  rcases outage_arm_selected_writer clean adm hout hn pre kernel source below sourceStart nonGenesis
    hlog hcut hframe tick hpre hwrite heads payloads compare'
    (stored y i (Nat.lt_succ_self i) hiHon 0 f hlog) hb hs.1 hs.2 later (hit.trans hz)
    (fun u hu hui => awake u hu (hui.trans hit)) (fun u hu => honest u (hu.trans hit)) with
      cover | ⟨armed, ready, root, line⟩
  · exact Or.inl (cover.trans (finalized_pending_runExtends clean.1 clean.2 hij.le
      (honestCut_of_le clean.1 (Nat.le_succ j) hj)))
  · refine Or.inr ⟨s, i, f, κ, Or.inl hij, hi, hlog, hcut, later, hw, live, armed, ?_, root, line⟩
    rw [← acCall_frame_eq_replay hlog hcut]
    exact fun l hl _ => ready l hl

private theorem confirmed_path_atCut (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    let L := Reads.atCut r v i
    let Φ := Goldilocks.Node.frame L.node
    Extends Φ ⟨Φ.F.root, .pending⟩ (confirmedReadAtCut r v i) ∧
      ((confirmedReadAtCut r v i).status = .full →
        Extends Φ (confirmedReadAtCut r v i) (headReadAtCut r v i)) := by
  intro L Φ
  let good := fun x => Extends Φ ⟨Φ.F.root, .pending⟩ x ∧
    Extends Φ x L.node.ac.latestConfirmed ∧ Extends Φ x (headReadAtCut r v i)
  change Extends Φ ⟨Φ.F.root, .pending⟩ ((Confirmation.deepest Φ good).getD _) ∧
    (((Confirmation.deepest Φ good).getD _).status = .full →
      Extends Φ ((Confirmation.deepest Φ good).getD _) (headReadAtCut r v i))
  cases h : Confirmation.deepest Φ good with
  | none => exact ⟨.refl, fun hf => by cases hf⟩
  | some x =>
    have hx := (Confirmation.deepest_spec h).1
    exact ⟨hx.1, fun _ => hx.2.2⟩

private theorem confirmed_full_envelope (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst)
    (hc : confirmedReadAtCut r v i = ⟨B.root, .full⟩) :
    ∃ e, (Reads.atCut r v i).node.ac.holds e ∧ e.Binds B id := by
  let L := Reads.atCut r v i
  let Φ := Goldilocks.Node.frame L.node
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hcoh := (Store.accepted_tree _ _ _ _ hr).2.1.1
  have inj : Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree :=
    fun _ hX _ hY he => hcoh hX.1 hY.1 he
  have hF : Φ.F ∈ Φ.tree := ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  obtain ⟨hpath, hhead⟩ := confirmed_path_atCut r v i
  obtain ⟨X, hX, hXr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ hpath
  rw [hc] at hXr
  obtain ⟨Y, hY, rfl⟩ := Family.retained_header_in_store r v i hB
  have he : Y = X := hcoh hY hX.1 hXr.symm
  subst Y
  have hp := hhead (congrArg (·.status) hc)
  rw [hc] at hp
  change Extends Φ ⟨X.root, .full⟩ (headReadAtCut r v i) at hp
  by_cases hs : (headReadAtCut r v i).root = X.root
  · have eq : headReadAtCut r v i = ⟨X.root, .full⟩ := by
      rcases hp.cases_head with eq | ⟨d, hd, hrest⟩
      · exact eq.symm
      · obtain ⟨C, hC, hCr, hsplit | ⟨_, D, hD, hDr, hb⟩⟩ := hd
        · cases hsplit.1
        · have hs' := slot_le_of_extends inj hrest hD hDr
          obtain ⟨E, hE, hEr, hle⟩ := hs'
          have hEX := inj hE hX (hEr.trans hs)
          have hCX := inj hC hX hCr
          rw [hCX] at hb
          rw [hEX] at hle
          exact (hb.2.1.not_ge hle).elim
    have eq' : AC.outputHead (Family.params L) L.node.ac Φ L.time = ⟨X.root, .full⟩ := eq
    have hdom := outputHead_full_in_domain (Family.params L) L.node.ac Φ L.time
      (congrArg (·.status) eq')
    rw [eq'] at hdom
    obtain ⟨C, hC, hCr, hstat | ⟨hready, _⟩⟩ := hdom
    · cases hstat
    · obtain rfl := inj hC.1 hX hCr
      obtain ⟨e, he, hb, _⟩ := hready rfl
      exact ⟨e, he, hb⟩
  · obtain ⟨st, D, hD, hb, hst, _⟩ := extends_child inj hX hp hs
    have eq : Status.full = st := hst.resolve_left (by decide)
    exact full_parent_envelope_atCut r v i (B := X) (C := D) hX.1 hD.1 (eq.symm ▸ hb)

/-- Compare the actual confirmed ledgers, including a terminal FULL payload, at
honest cuts linked by run-wide refined ancestry. -/
theorem confirmed_ledger_prefix {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    {v w : V} {i j : Nat} (hi : HonestCut r v i) (hj : HonestCut r w j)
    (h : RunExtends r (confirmedReadAtCut r v i) (confirmedReadAtCut r w j)) :
    Family.out (Reads.atCut r v i) .confirmed <+: Family.out (Reads.atCut r w j) .confirmed := by
  let a := confirmedReadAtCut r v i
  let b := confirmedReadAtCut r w j
  have rootHeld (z : V) (k : Nat) : ∃ C ∈ (Reads.atCut r z k).node.fg.tree,
      C.root = (confirmedReadAtCut r z k).root := by
    let Φ := Goldilocks.Node.frame (Reads.atCut r z k).node
    have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r z k)).1
    have hF : Φ.F ∈ Φ.tree := ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩
    obtain ⟨C, hC, hCr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ (confirmed_path_atCut r z k).1
    exact ⟨C, hC.1, hCr⟩
  have hb := rootHeld w j
  have he := run_extends_in_heldTree hv clean hj h hb
  obtain ⟨A, hA, hAr⟩ := rootHeld v i
  obtain ⟨D, hD, hDr⟩ := hb
  have hD' : ∃ C ∈ eraseBlock '' (Reads.atCut r w j).node.fg.tree, C.root = b.root :=
    ⟨eraseBlock D, ⟨D, hD, rfl⟩, hDr⟩
  obtain ⟨_, ⟨E, hE, rfl⟩, hEr⟩ := root_of_extends_left hD' he
  have hAE := honestBlocks_same_header hv clean (honestBlocks_of_cut hv hi hA)
    (honestBlocks_of_cut hv hj hE) (hAr.trans hEr.symm)
  rw [out_eq_canonical r v i .confirmed a rfl (fun _ => confirmed_full_envelope r v i),
      out_eq_canonical r w j .confirmed b rfl (fun _ => confirmed_full_envelope r w j)]
  refine compare_retained_ledgers r v w i j (eraseBlock_mem_retained r v i hA)
    (hAE ▸ eraseBlock_mem_retained r w j hE) hAr ?_ he
  intro B hB hBw p hp
  obtain ⟨P, hP, hPr, hPlt⟩ := retained_parent r v i hB hp
  obtain ⟨Q, hQ, hQr, _⟩ := retained_parent r w j hBw hp
  have hpq := honestBlocks_same_header hv clean (honestBlocks_of_cut hv hi hP)
    (honestBlocks_of_cut hv hj hQ) (hPr.trans hQr.symm)
  exact ⟨eraseBlock P, eraseBlock_mem_retained r v i hP,
    hpq ▸ eraseBlock_mem_retained r w j hQ, hPr, hPlt⟩

/-- The restored regular call leaves the record above the protected node, even
when a compatible anchor vetoes the selected result. -/
theorem restored_gate_record_extends {r : (epbsSystem ep V).Run}
    {y : V} {i s : Nat} {t : Time} {a x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (hlocks : e.acPre.locks = (Reads.atCut r y i).node.ac.locks)
    (hrecord : e.acPre.latestConfirmed = (Reads.atCut r y i).node.ac.latestConfirmed)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node) :
    let sp := Family.params (Reads.atCut r y i)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    e.acPost.latestConfirmed = (AC.regular sp A Φ t s).latestConfirmed →
    Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
      support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some x →
    Extends Φ a x → Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (Extends Φ a (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) a) →
    Extends Φ a e.acPost.latestConfirmed := by
  intro sp A Φ hpost hresult hax hFa hAnchor
  rw [hpost]
  apply AC.regular_record_extends_of_cover hresult hax hFa hAnchor
  change ∀ l ∈ e.acPre.locks, (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = l.target.root) →
    Extends (eraseFrame ℓ.frame) a l.target → Extends (eraseFrame ℓ.frame) a e.acPre.latestConfirmed
  rw [hlocks, hrecord, hframe]
  exact recordCovers_atCut (r := r) (v := y) (k := i) (x := a)

/-- A protected restored record reaches the actual read if subsequent writes
are comparable and the reader's head covers the prefix unless finality does. -/
private theorem outage_read_of_restored_record {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) {y : V} {g j : Nat} {t : Time}
    (he : r.2.events[g]? = some (.tick y t)) (haw : r.1.awake y t = true)
    {e : LogEntry (Family.params (Reads.atCut r y g))} (he0 : (eventLog r y g)[0]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y g)))} (hℓ : e.cut = .ac ℓ)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y g).node) {a : Node}
    (ha : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root)
    (hseed : Extends (eraseFrame ℓ.frame) a e.acPost.latestConfirmed)
    (hgj : g < j) (hy : HonestCut r y j)
    (hcmp : ∀ k p x, g ≤ k → k < j → (k = g → 0 < p) →
      ConfirmedEvent r y k p x → NodesComparable r a x)
    (hF : NodesComparable r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hhead : let Φ := Goldilocks.Node.frame (Reads.atCut r y j).node
      Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y j)) :
    RunExtends r a (confirmedReadAtCut r y j) := by
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from clean.1.selValid .localDuty]
    exact Finset.mem_univ _
  apply read_extends_of_cover clean.1 hy
  apply readCoversAt_iff.mpr
  rcases recordTransport_compat clean.1 clean.2 he haw hsel he0 hℓ hframe ha hseed hgj hy
    (fun p hp x hx => hcmp g p x le_rfl hgj (fun _ => hp) hx)
    (fun k hg hk p x hx => hcmp k p x hg.le hk (fun eq => (hg.ne eq.symm).elim) hx)
    hF with h | ⟨hFa, hrecord⟩
  · exact Or.inl h
  · exact Or.inr ⟨hFa, hrecord, hhead hFa⟩

private theorem honest_endCut {r : (epbsSystem ep V).Run} {v : V} {t : Time}
    (h : ReadyRead ep r v t) : HonestCut r v (((epbsSystem ep V).trace r).endCut t) := by
  change Nat.findGreatest (fun i => r.2.cutTime i ≤ t) r.2.events.length ≤ r.2.events.length ∧ _
  refine ⟨Nat.findGreatest_le _, fun hf => h.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
  exact Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ t) (Nat.zero_le _)
    (by simpa only [Model.Run.cutTime] using h.1)

/-- The outage read point protects the actual L0 stable ledger. -/
theorem persists_of_outageReadPoint (service : RegimeService ep V)
    (outage : OutageReadPoint ep V) : Persists ep V := by
  intro g hg T b₀ b₁ r hv hout
  change epbsSchema.output .stable = some g at hg
  have hg' : Output.confirmed = g := Option.some.inj hg
  subst g
  change (epbsSystem ep V).Valid r ∧ (∃ avail, Admissible ep r avail) at hv
  change OutagePolicy r T b₀ b₁ at hout
  obtain ⟨hv, avail, havail₀⟩ := hv
  have havail := havail₀.relayed
  by_cases hx : (epbsSystem ep V).Excuse r
  · exact Or.inr hx
  refine Or.inl ?_
  intro x hxT t ht hth y hyt
  change b₁ + 9 * r.1.ΔAC ≤ t at ht
  change t ≤ r.2.horizon at hth
  have hTt : T ≤ t := calc
    T ≤ T + ((epbsContract ep).params.lag : Time) * r.1.ΔAC := by
      exact le_add_of_nonneg_right (Int.mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le)
    _ ≤ b₀ := hout.1.2.1
    _ ≤ b₁ := hout.1.2.2.1
    _ ≤ b₁ + 9 * r.1.ΔAC := by
      exact le_add_of_nonneg_right (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
    _ ≤ t := ht
  have hsource : ReadyRead ep r x T := ⟨hout.1.1, hTt.trans hth, hxT⟩
  have hreader : ReadyRead ep r y t := ⟨hout.1.1.trans hTt, hth, hyt⟩
  obtain ⟨hpre, hpost⟩ := service.outage r T b₀ b₁ hv hx ⟨avail, havail⟩ hout
  exact confirmed_ledger_prefix hv hx (honest_endCut hsource) (honest_endCut hreader)
    (outage.protection r avail T b₀ b₁ hv hx havail hout hpre hpost x hsource t ht y hreader)

end Consensus.EpbsGoldilocks.Correct

end
