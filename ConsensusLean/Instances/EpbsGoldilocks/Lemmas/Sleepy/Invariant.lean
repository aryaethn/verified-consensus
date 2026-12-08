module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SelectionTally
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # The ePBS Sleepy invariant at engine cuts

Confirmation witnesses keep the tally's slot and refined node. The same engine event can
make more than one AC call, and a regular result can be vetoed without ceasing to be an event. -/

-- Keep read agreement and frame provenance alongside their consumers.
set_option linter.style.longFile 3700

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

open Classical in
/-- Observe the selected committee at `t`, charging faults through the Sleepy lookahead. -/
private theorem sleepy_budget_at (sleepy : SleepyRun r) (s : Nat) (t : Time)
    (ht0 : 0 ≤ t) (ht : t ≤ r.2.horizon)
    (hp : (Model.protoOf (epbsFamily ep) r.1).participationRole t = some (Role.c1 s))
    (hne : (r.2.sel (.c1 s)).Nonempty) :
    let d := r.2.point.lookAhead (5 * r.1.ΔAC) t
    let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
    let J := (r.2.point.retain d).readyAt (19 * r.1.ΔAC) t ∩ K
    let F := r.2.point.faultyAt d ∩ K
    F.card < J.card ∧ 2 * F.card < K.card := by
  classical
  let d := r.2.point.lookAhead (5 * r.1.ΔAC) t
  let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
  have hsel : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env
      ((epbsProgress ep V).ext r) t = K := by
    change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) t = K
    simp only [Model.sysExternal]
    rw [hp]
  have hb := sleepy.2.2.2.2 t ht0 ht
  rw [hsel] at hb
  specialize hb hne.map
  rw [ite_eq_left (le_refl (0 : Time))] at hb
  let J := (r.2.point.retain d).readyAt (19 * r.1.ΔAC) t ∩ K
  let F := r.2.point.faultyAt d ∩ K
  change (1 / 2 : ℚ) * ((J.card + F.card : Nat) : ℚ) < (J.card : ℚ) at hb
  have hJF : (F.card : ℚ) < J.card := by push_cast at hb; linarith
  have hdis : Disjoint J F := by
    rw [Finset.disjoint_left]
    intro v hv hF
    have hready : (r.2.point.retain d).Ready (19 * r.1.ΔAC) v t := by
      simpa [EnvPoint.readyAt] using (Finset.mem_inter.mp hv).1
    exact hready.1 (Finset.mem_inter.mp hF).1
  have hsum : (J ∪ F).card = J.card + F.card := Finset.card_union_of_disjoint hdis
  have hin : J ∪ F ⊆ K := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hle := Finset.card_le_card hin
  have hlt : F.card < J.card := by exact_mod_cast hJF
  change F.card < J.card ∧ 2 * F.card < K.card
  exact ⟨hlt, by omega⟩

open Classical in
/-- The slot committee is observed at the HEAD deadline and charged through the
regular tally time, clamped to the run horizon. -/
theorem sleepy_committee_budget (sleepy : SleepyRun r) (s : Nat)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (hne : (r.2.sel (.c1 s)).Nonempty) :
    let t := 4 * r.1.ΔAC * s + r.1.ΔAC
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
    let J := (r.2.point.retain d).readyAt (19 * r.1.ΔAC) t ∩ K
    let F := r.2.point.faultyAt d ∩ K
    F.card < J.card ∧ 2 * F.card < K.card := by
  let t := 4 * r.1.ΔAC * s + r.1.ΔAC
  let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  have hΔ := r.1.ΔAC_pos
  have ht0 : 0 ≤ t := add_nonneg (mul_nonneg (by linarith) (Int.natCast_nonneg s)) hΔ.le
  have hd : (t / (4 * r.1.ΔAC)).toNat = s := by
    dsimp only [t]
    rw [add_comm, Int.add_mul_ediv_left _ _ (by linarith),
      Int.ediv_eq_zero_of_lt hΔ.le (by linarith)]
    simp
  have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole t = some (Role.c1 s) := by
    change some (Role.c1 (t / (4 * r.1.ΔAC)).toNat) = _
    rw [hd]
  have hlook : r.2.point.lookAhead (5 * r.1.ΔAC) t = d := by
    unfold EnvPoint.lookAhead
    dsimp only [t, d]
    congr 1
    ring
  simpa only [hlook] using sleepy_budget_at sleepy s t ht0 ht hp hne

open Classical in
private theorem committee_faults_keys (hv : (epbsSystem ep V).Valid r) (s : Nat) (d : Time)
    (h : 2 * (r.2.point.faultyAt d ∩ (r.2.sel (.c1 s)).map r.2.key.toEmbedding).card <
      ((r.2.sel (.c1 s)).map r.2.key.toEmbedding).card) :
    2 * ((r.2.sel (.c1 s)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card <
      min (Fintype.card V) ep.headSeats := by
  classical
  let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
  have hcard : (r.2.point.faultyAt d ∩ K).card =
      ((r.2.sel (.c1 s)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card := by
    dsimp only [K]
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_map, Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro k _
    simp [EnvPoint.HonestAt]
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hsel
  change 2 * (r.2.point.faultyAt d ∩ K).card < K.card at h
  simpa only [hcard, K, Finset.card_map, hsel, min_comm ep.headSeats] using h

open Classical in
/-- The slot-local fault bound at the regular tally in the signers' key space. -/
theorem sleepy_committee_faults (sleepy : SleepyRun r) (s : Nat)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (hne : (r.2.sel (.c1 s)).Nonempty) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    2 * ((r.2.sel (.c1 s)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card <
      min (Fintype.card V) ep.headSeats :=
  committee_faults_keys sleepy.1.1 s _ (sleepy_committee_budget sleepy s ht hne).2

open Classical in
/-- The retained ready seats of a Sleepy batch outnumber its faulty seats and each
has a recorded cast. Retained readiness certifies honesty through the lookahead,
not just at the cast deadline. -/
theorem sleepy_counted_casts (sleepy : SleepyRun r) (s : Nat)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (hne : (r.2.sel (.c1 s)).Nonempty) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    let K := r.2.sel (.c1 s)
    ∃ S ⊆ K, (K.filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card < S.card ∧
      ∀ k ∈ S, r.2.point.HonestAt (r.2.key k) d ∧
        ∃ a i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s := by
  classical
  let t := 4 * r.1.ΔAC * s + r.1.ΔAC
  let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  let K := r.2.sel (.c1 s)
  let S := K.filter fun k => (r.2.point.retain d).Ready (19 * r.1.ΔAC) (r.2.key k) t
  let F := K.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d
  have hS : S.map r.2.key.toEmbedding =
      (r.2.point.retain d).readyAt (19 * r.1.ΔAC) t ∩ K.map r.2.key.toEmbedding := by
    ext v
    simp [S, EnvPoint.readyAt, and_comm]
  have hF : F.map r.2.key.toEmbedding = r.2.point.faultyAt d ∩ K.map r.2.key.toEmbedding := by
    ext v
    simp [F, EnvPoint.HonestAt, and_comm]
  have hbudget := (sleepy_committee_budget sleepy s ht hne).1
  change (r.2.point.faultyAt d ∩ K.map r.2.key.toEmbedding).card <
    ((r.2.point.retain d).readyAt (19 * r.1.ΔAC) t ∩ K.map r.2.key.toEmbedding).card at hbudget
  rw [← hF, ← hS, Finset.card_map, Finset.card_map] at hbudget
  refine ⟨S, Finset.filter_subset .., hbudget, ?_⟩
  intro k hk
  obtain ⟨hkK, hr⟩ := Finset.mem_filter.mp hk
  have htd : t ≤ d := le_min (by dsimp only [t]; linarith [r.1.ΔAC_pos]) ht
  exact ⟨hr.1, ready_seat_casts r sleepy.1.1 hkK
    ⟨fun hf => hr.1 (r.2.point.faultyAt_mono htd hf), hr.2⟩ ht⟩

open Classical in
/-- The two-Δ committee bound, including slots cut off before their HEAD deadline. -/
def OptimisticCommitteeBudget (r : (epbsSystem ep V).Run) : Prop :=
  ∀ (s : Nat) (d : Time), 4 * r.1.ΔAC * s ≤ d → d ≤ r.2.horizon →
    d ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC → (r.2.sel (.c1 s)).Nonempty →
    2 * ((r.2.sel (.c1 s)).filter (fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d)).card < min (Fintype.card V) ep.headSeats

open Classical in
theorem optimisticCommitteeBudget_iff : OptimisticCommitteeBudget r ↔
    ∀ (s : Nat) (d : Time), 4 * r.1.ΔAC * s ≤ d → d ≤ r.2.horizon →
      d ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC → (r.2.sel (.c1 s)).Nonempty →
      2 * ((r.2.sel (.c1 s)).filter (fun k =>
        ¬ r.2.point.HonestAt (r.2.key k) d)).card < min (Fintype.card V) ep.headSeats := by
  rfl

open Classical in
/-- The read's own time is a committee observation, even in a terminal partial slot. -/
theorem sleepy_optimistic_committee_budget (sleepy : SleepyRun r) :
    OptimisticCommitteeBudget r := by
  intro s d hlo hh hhi hne
  have hΔ := r.1.ΔAC_pos
  have hd0 : 0 ≤ d := (mul_nonneg (by linarith) (Int.natCast_nonneg s)).trans hlo
  have hquot : d / (4 * r.1.ΔAC) = (s : Int) :=
    (Int.ediv_eq_iff_of_pos (by linarith)).mpr ⟨by linarith, by linarith⟩
  have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole d = some (.c1 s) := by
    have hs := (congrArg Int.toNat hquot).trans (Int.toNat_natCast s)
    exact congrArg (fun n => some (Role.c1 n)) hs
  let e := r.2.point.lookAhead (5 * r.1.ΔAC) d
  have hde : d ≤ e := le_min (by linarith) hh
  have hF := (sleepy_budget_at sleepy s d hd0 hh hp hne).2
  apply committee_faults_keys sleepy.1.1 s d
  have hcard := Finset.card_le_card (Finset.inter_subset_inter (r.2.point.faultyAt_mono hde)
    (Finset.Subset.refl ((r.2.sel (.c1 s)).map r.2.key.toEmbedding)))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcard) hF

/-- Both kinds of event select an actual refined candidate in their own call frame.
The regular case supplies strict resolved support; the optimistic case supplies actual votes. -/
theorem SlottedConfirmation.support {y : V} {i p s : Nat} {x : Node}
    (h : SlottedConfirmation r y i p s x) :
    ∃ (Φ : Frame (Fintype.card V)) (D : Declaration (Fintype.card V) Node),
      Confirmation.Candidate Φ s x ∧
      (D.participants.card < 2 * D.score (Extends Φ x) ∨
        3 * (Family.params (Reads.atCut r y i)).committeeSize ≤
          4 * (Confirmation.actual Φ D x).card) := by
  classical
  obtain ⟨_, _, ℓ, _, h | h⟩ := slottedConfirmation_iff.mp h
  · obtain ⟨q, _, _, rfl, hs⟩ := h
    have hc := (Confirmation.deepest_spec hs).1
    exact ⟨q.frame, q.heads, hc.1, Or.inl hc.2⟩
  · obtain ⟨rfl, U, _, hs⟩ := h
    simp only [Confirmation.optimisticSelect] at hs
    split at hs
    · have hc := (Confirmation.deepest_spec hs).1
      exact ⟨_, _, hc.1, Or.inr hc.2.2⟩
    · contradiction

/-- A strict scored majority supplies an actual extending ballot from an honest seat
when more honest seats participate than there are faulty seats in the committee. -/
private theorem regular_honest_supporter {n : Nat} {Φ : Frame n} {D : Declaration n Node}
    {s : Nat} {x : Node} {seats faults : Finset (Fin n)}
    (h : Confirmation.getConfirmation Φ s D = some x) (hSeats : D.participants ⊆ seats)
    (hResolved : ∀ a ∈ D.support, ∃ B ∈ Φ.tree, B.root = a.target.root)
    (hFaults : (seats ∩ faults).card < (D.participants \ faults).card) :
    ∃ a ∈ D.held, a.signer ∉ faults ∧ Extends Φ x a.target ∧
      ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  have hMaj := Confirmation.actual_majority_of_getConfirmation h hResolved (.refl : Extends Φ x x)
  have hCard := Finset.card_sdiff_add_card_inter D.participants faults
  have hSub : D.participants ∩ faults ⊆ seats ∩ faults := by
    intro k hk
    exact Finset.mem_inter.mpr ⟨hSeats (Finset.mem_inter.mp hk).1, (Finset.mem_inter.mp hk).2⟩
  have hLe := Finset.card_le_card hSub
  obtain ⟨k, hk, hkF⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := D.participants ∩ faults) (t := Confirmation.actual Φ D x) (by omega)
  unfold Confirmation.actual at hk
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hh, hx, hRoot⟩ := Finset.mem_filter.mp ha
  exact ⟨a, hh, fun hf => hkF (Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨a, hh, rfl⟩, hf⟩), hx, hRoot⟩

/-- A bound on the labels of the honest confirmation events before the cut. The bound is
exclusive, so label zero supplies the empty seed of slot induction. -/
def EventsBelow (r : (epbsSystem ep V).Run) (i s : Nat) (x : Node) : Prop :=
  ∃ y j p k, j < i ∧ k < s ∧ r.2.point.HonestAt y (evtTime r j) ∧
    SlottedConfirmation r y j p k x

theorem eventWithin_iff_exists_eventsBelow {i : Nat} {x : Node} :
    EventWithin r i x ↔ ∃ s, EventsBelow r i s x := by
  constructor
  · rintro ⟨y, j, p, hj, hy, hx⟩
    obtain ⟨k, hk⟩ := confirmedEvent_iff_exists_slot.mp hx
    exact ⟨k + 1, y, j, p, k, hj, Nat.lt_succ_self k, hy, hk⟩
  · rintro ⟨_, y, j, p, k, hj, _, hy, hx⟩
    exact ⟨y, j, p, hj, hy, confirmedEvent_iff_exists_slot.mpr ⟨k, hx⟩⟩

theorem EventsBelow.mono {i j s t : Nat} {x : Node} (h : EventsBelow r i s x)
    (hij : i ≤ j) (hst : s ≤ t) : EventsBelow r j t x := by
  obtain ⟨y, k, p, l, hk, hl, hy, hx⟩ := h
  exact ⟨y, k, p, l, hk.trans_le hij, hl.trans_le hst, hy, hx⟩

theorem eventsBelow_zero {i : Nat} {x : Node} : ¬ EventsBelow r i 0 x := by
  rintro ⟨_, _, _, k, _, hk, _, _⟩
  exact Nat.not_lt_zero k hk

theorem compatible_of_eventsBelow {i : Nat}
    (h : ∀ s x y, EventsBelow r i s x → EventsBelow r i s y → CompatibleNodes r x y)
    {x y : Node} (hx : EventWithin r i x) (hy : EventWithin r i y) : CompatibleNodes r x y := by
  obtain ⟨s, hs⟩ := eventWithin_iff_exists_eventsBelow.mp hx
  obtain ⟨t, ht⟩ := eventWithin_iff_exists_eventsBelow.mp hy
  exact h (max s t) x y (hs.mono le_rfl (le_max_left _ _)) (ht.mono le_rfl (le_max_right _ _))

theorem RunExtends.trans {a b c : Node} (hab : RunExtends r a b) (hbc : RunExtends r b c) :
    RunExtends r a c := by
  obtain ⟨B, hB, hab⟩ := hab
  obtain ⟨_, _, hbc⟩ := hbc
  -- Refined edges depend on the honest tree, not the frame's final or viable heads.
  exact ⟨B, hB, hab.trans hbc⟩

/-- A slotted confirmation on the original run, through time `b` inclusive. -/
def OriginBy (r : (epbsSystem ep V).Run) (b : Time) (s : Nat) (x : Node) : Prop :=
  ∃ y i p, i < r.2.events.length ∧ evtTime r i ≤ b ∧
    r.2.point.HonestAt y (evtTime r i) ∧ SlottedConfirmation r y i p s x

theorem originBy_iff {b : Time} {s : Nat} {x : Node} : OriginBy r b s x ↔
    ∃ y i p, i < r.2.events.length ∧ evtTime r i ≤ b ∧
      r.2.point.HonestAt y (evtTime r i) ∧ SlottedConfirmation r y i p s x := by
  rfl

theorem OriginBy.mono {T b : Time} {s : Nat} {P : Node}
    (h : OriginBy r T s P) (hTb : T ≤ b) : OriginBy r b s P := by
  obtain ⟨y, i, p, hi, ht, hy, hx⟩ := h
  exact ⟨y, i, p, hi, ht.trans hTb, hy, hx⟩

private def OriginsThrough (b : Time) (s : Nat) : Prop :=
  ∀ k l x z, k ≤ s → l ≤ s → OriginBy r b k x → OriginBy r b l z → CompatibleNodes r x z

private def VotesThrough (b : Time) (s : Nat) : Prop :=
  ∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
    evtTime r i ≤ b → k < v.slot → v.slot ≤ s → RunExtends r x v.target

/-- Alternate agreement through label `s` and vote transfer through label `s+1`.
Within a label the three tally comparisons supply `same`. Across labels an actual
honest supporter supplies the common descendant; compatibility is not inferred
merely from agreement of the previous batch. -/
private theorem slotInduction {b : Time} (clean : CleanRun r)
    (same : ∀ s x z, OriginBy r b s x → OriginBy r b s z → CompatibleNodes r x z)
    (supporter : ∀ s z, OriginBy r b s z → ∃ y i p v, HonestHeadAt r y i p v ∧
      evtTime r i ≤ b ∧ v.slot = s ∧ RunExtends r z v.target)
    (carry : ∀ s, OriginsThrough (r := r) b s → VotesThrough (r := r) b s →
      VotesThrough (r := r) b (s + 1)) :
    ∀ s, OriginsThrough (r := r) b s ∧ VotesThrough (r := r) b s := by
  have compare {s k l : Nat} {x z : Node} (votes : VotesThrough (r := r) b s)
      (hl : l ≤ s) (hkl : k < l) (hx : OriginBy r b k x) (hz : OriginBy r b l z) :
      CompatibleNodes r x z := by
    obtain ⟨y, i, p, v, hv, ht, hs, hline⟩ := supporter l z hz
    exact run_extends_total clean (votes k x hx y i p v hv ht (hs ▸ hkl) (hs ▸ hl)) hline
  have agree {s : Nat} (votes : VotesThrough (r := r) b s) : OriginsThrough (r := r) b s := by
    intro k l x z hk hl hx hz
    rcases lt_trichotomy k l with h | rfl | h
    · exact compare votes hl h hx hz
    · exact same k x z hx hz
    · exact (compare votes hk h hz hx).symm
  intro s
  induction s with
  | zero =>
      have votes : VotesThrough (r := r) b 0 := by
        intro k x _ y i p v _ _ hk hs
        omega
      exact ⟨agree votes, votes⟩
  | succ s ih =>
      have votes := carry s ih.1 ih.2
      exact ⟨agree votes, votes⟩

/-- Sleepy safety inputs for clients reasoning through `b` on the original run.
`voteLine` preserves the direction and the refined status of the origin. -/
structure PrefixKernel (r : (epbsSystem ep V).Run) (b : Time) : Prop where
  origins : ∀ s t x z, OriginBy r b s x → OriginBy r b t z → CompatibleNodes r x z
  voteLine : ∀ s x, OriginBy r b s x → ∀ y i p v, HonestHeadAt r y i p v →
    evtTime r i ≤ b → s < v.slot → RunExtends r x v.target
  readOrigin : ∀ y T, T ≤ b → ReadyRead ep r y T →
    let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut T)
    let a := confirmedRead r y T
    let f : Node := ⟨L.node.fg.F.root, .pending⟩
    a = ⟨ep.genesisRoot, .pending⟩ ∨
      (∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r a x) ∨
      (RunExtends r a f ∧ (f = ⟨ep.genesisRoot, .pending⟩ ∨
        ∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r f x))

/-- Assemble the shared prefix kernel from same-slot agreement, honest supporters,
directed carry, and read provenance. The two regimes supply these on the original run. -/
theorem prefixKernel_of_steps {b : Time} (clean : CleanRun r)
    (same : ∀ s x z, OriginBy r b s x → OriginBy r b s z → CompatibleNodes r x z)
    (supporter : ∀ s z, OriginBy r b s z → ∃ y i p v, HonestHeadAt r y i p v ∧
      evtTime r i ≤ b ∧ v.slot = s ∧ RunExtends r z v.target)
    (carry : ∀ s,
      (∀ k l x z, k ≤ s → l ≤ s → OriginBy r b k x → OriginBy r b l z → CompatibleNodes r x z) →
      (∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
        evtTime r i ≤ b → k < v.slot → v.slot ≤ s → RunExtends r x v.target) →
      ∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
        evtTime r i ≤ b → k < v.slot → v.slot ≤ s + 1 → RunExtends r x v.target)
    (readOrigin : ∀ y T, T ≤ b → ReadyRead ep r y T →
      let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut T)
      let a := confirmedRead r y T
      let f : Node := ⟨L.node.fg.F.root, .pending⟩
      a = ⟨ep.genesisRoot, .pending⟩ ∨
        (∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r a x) ∨
        (RunExtends r a f ∧ (f = ⟨ep.genesisRoot, .pending⟩ ∨
          ∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r f x))) :
    PrefixKernel r b := by
  have h := slotInduction clean same supporter carry
  exact ⟨fun s t x z => (h (max s t)).1 s t x z (le_max_left ..) (le_max_right ..),
    fun s x hx y i p v hv ht hs => (h v.slot).2 s x hx y i p v hv ht hs le_rfl, readOrigin⟩

/-- Follow carried locks back to their writing event. An honest cut certifies honesty at
each earlier cut of the same validator, so the resulting writer is an `EventWithin`. -/
private theorem lock_origin_of_event_writers (hv : (epbsSystem ep V).Valid r) {y : V}
    (step : ∀ j, HonestCut r y (j + 1) → ∀ l ∈ (Reads.atCut r y (j + 1)).node.ac.locks,
      (∃ k ∈ (Reads.atCut r y j).node.ac.locks, RunExtends r l.target k.target) ∨
        ∃ p x, ConfirmedEvent r y j p x ∧ RunExtends r l.target x) :
    ∀ i, HonestCut r y i → ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      ∃ x, EventWithin r i x ∧ RunExtends r l.target x := by
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  intro i
  induction i with
  | zero =>
    intro _ l hl
    change l ∈ ([] : List Lock) at hl
    cases hl
  | succ j ih =>
    intro hh l hl
    rcases step j hh l hl with ⟨k, hk, hdown⟩ | ⟨p, x, hx, hdown⟩
    · have hlen : j ≤ r.2.events.length := (Nat.le_succ j).trans hh.1
      have ht := laws.cutTime_mono j (j + 1) (Nat.le_succ j) hh.1
      obtain ⟨x, ⟨w, a, q, ha, hw, hx⟩, hpath⟩ :=
        ih ⟨hlen, fun hf => hh.2 (r.2.point.faultyAt_mono ht hf)⟩ k hk
      exact ⟨x, ⟨w, a, q, ha.trans (Nat.lt_succ_self j), hw, hx⟩, hdown.trans hpath⟩
    · exact ⟨x, ⟨y, j, p, Nat.lt_succ_self j, hh.2, hx⟩, hdown⟩

/-- Restricting the observation time does not change event indices or ancestry. -/
theorem PrefixKernel.eventSafety {b : Time} (h : PrefixKernel r b) {i : Nat} {x z : Node}
    (hv : (epbsSystem ep V).Valid r) (hi : i ≤ r.2.events.length) (ht : r.2.cutTime i ≤ b)
    (hx : EventWithin r i x) (hz : EventWithin r i z) : CompatibleNodes r x z := by
  have origin {a : Node} (ha : EventWithin r i a) : ∃ s, OriginBy r b s a := by
    obtain ⟨y, j, p, hj, hy, ha⟩ := ha
    obtain ⟨s, hs⟩ := confirmedEvent_iff_exists_slot.mp ha
    have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    exact ⟨s, y, j, p, hj.trans_le hi,
      (laws.cutTime_mono (j + 1) i hj hi).trans ht, hy, hs⟩
  obtain ⟨s, hs⟩ := origin hx
  obtain ⟨t, h'⟩ := origin hz
  exact h.origins s t x z hs h'

theorem PrefixKernel.eventSafety_at_horizon (h : PrefixKernel r r.2.horizon)
    (hv : (epbsSystem ep V).Valid r) {i : Nat} {x z : Node} (hi : i ≤ r.2.events.length)
    (hx : EventWithin r i x) (hz : EventWithin r i z) : CompatibleNodes r x z :=
  h.eventSafety hv hi ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    |>.cutTime_le_horizon i hi) hx hz

private theorem runExtends_of_frame {Φ : Frame (Fintype.card V)}
    (hsub : Φ.tree ⊆ HonestBlocks r) (hF : Φ.F ∈ Φ.tree) {a b : Node}
    (h : Extends Φ a b) : RunExtends r a b := by
  refine ⟨Φ.F, hsub hF, Relation.ReflTransGen.mono ?_ a b h⟩
  rintro u v ⟨B, hB, hBu, he | ⟨hp, C, hC, hCv, hb⟩⟩
  · exact ⟨B, hsub hB, hBu, Or.inl he⟩
  · exact ⟨B, hsub hB, hBu, Or.inr ⟨hp, C, hsub hC, hCv, hb⟩⟩

/-- The read is either the finalized fallback, or a refined ancestor of the record.
This reduction does not require the read to equal the effective record. -/
private theorem confirmedReadAtCut_record_or_F {y : V} {i : Nat} :
    let L := Reads.atCut r y i
    confirmedReadAtCut r y i = ⟨L.node.fg.F.root, .pending⟩ ∨
      Extends (Goldilocks.Node.frame L.node) (confirmedReadAtCut r y i)
        L.node.ac.latestConfirmed := by
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  let f : Node := ⟨Φ.F.root, .pending⟩
  let good := fun z => Extends Φ f z ∧ Extends Φ z L.node.ac.latestConfirmed ∧
    Extends Φ z (headReadAtCut r y i)
  change (Confirmation.deepest Φ good).getD f = f ∨
    Extends Φ ((Confirmation.deepest Φ good).getD f) L.node.ac.latestConfirmed
  cases h : Confirmation.deepest Φ good with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Confirmation.deepest_spec h).1.2.1

/-- A durable record at an honest cut came from an earlier honest confirmation, unless it
still names genesis. Both kinds of write are interpreted in their actual AC call. -/
private theorem record_event_atCut (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    (hy : HonestCut r y i) :
    let c := (Reads.atCut r y i).node.ac.latestConfirmed
    c = ⟨ep.genesisRoot, .pending⟩ ∨ EventWithin r i c := by
  rcases Compat.latestConfirmed_writer r hv y i with h | ⟨j, hj, p, e, he, ℓ, hℓ, hw⟩
  · exact Or.inl h
  · have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have ht : evtTime r j ≤ r.2.cutTime i := laws.cutTime_mono (j + 1) i hj hy.1
    refine Or.inr ⟨y, j, p, hj, fun hf => hy.2 (r.2.point.faultyAt_mono ht hf), e, he, ℓ, hℓ, ?_⟩
    rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hs, -⟩ | ⟨q, hq, hk, -, hs, -, -⟩
    · exact Or.inr ⟨U, hU, hs⟩
    · exact Or.inl ⟨q, hq, hk, hs⟩

/-- Read provenance at a cut, before bounding the originating slot by a query time. -/
private theorem confirmedReadAtCut_anchored (hv : (epbsSystem ep V).Valid r)
    (frames : AnchoredFrames r) {y : V} {i : Nat} (hy : HonestCut r y i) :
    Anchored r i (confirmedReadAtCut r y i) := by
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  rcases confirmedReadAtCut_record_or_F (r := r) (y := y) (i := i) with h | h
  · rw [h]; exact (frames y i hy).1
  · rcases record_event_atCut hv hy with hg | he
    · rw [hg] at h
      rcases h.cases_tail with h | ⟨z, _, B, _, _, he | ⟨_, C, hC, hCr, hc⟩⟩
      · exact Or.inl h.symm
      · exact (he.2.2 rfl).elim
      · have ht := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2
        have heq := ht.1.1 hC.1 ht.2.1 hCr
        rw [heq] at hc
        have hnone : none = some B.root := hc.1
        cases hnone
    · have hF : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩
      have hsub : Φ.tree ⊆ HonestBlocks r := fun _ hB => honestBlocks_of_cut hv hy hB.1
      exact Or.inr ⟨_, he, runExtends_of_frame hsub hF h⟩

/-- A tally newly appended in a specific logged AC entry is classified in that call's
actual pre-state and at the enclosing event's time, not the pre-event cut's time. -/
private theorem regular_tally_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) :
    ℓ.call = .tick ∧ q.time = evtTime r i ∧
      AC.RegTally (sp := Family.params (Reads.atCut r y i)) e.acPre q := by
  obtain ⟨self, hstep⟩ := eventLog_ac_step (r := r) hv (List.mem_of_getElem? he) hℓ
  by_cases hr : ℓ.call = .restart
  · have h : e.acPost.tallies = e.acPre.tallies := by
      rw [hr] at hstep
      exact (congrArg (fun z => z.1.tallies) hstep).symm
    rw [h, Nat.sub_self, List.take_zero] at hq
    cases hq
  · obtain ⟨qs, hqs, hs⟩ := AC.regular_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hr
    rw [congrArg Prod.fst hstep] at hqs
    rw [hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
    exact hs q hq hk

/-- Call-indexed service gives the exact HEAD or a conflicting pair in the
consuming regular view. The result need not have written a lock. -/
private theorem regular_relay_at_call {x y : V} {i j p : Nat}
    {a : HeadVote (Fintype.card V)} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    {q : Tally (Fintype.card V)} {b : Time}
    (hv : (epbsSystem ep V).Valid r) (svc : ACServiceBefore r b)
    (hx : r.2.point.HonestAt x (evtTime r i)) (ha : SendOrAdmitAt r x i (.head a))
    (hi : 0 ≤ evtTime r i) (hy : r.2.point.HonestAt y (evtTime r j))
    (he : (eventLog r y j)[p]? = some e) (hl : e.cut = .ac ℓ)
    (hb : deadline r y j (evtTime r i) r.1.ΔAC ≤ b)
    (ht : deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j)
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) (hs : a.slot = q.slot) :
    a ∈ q.heads.held ∨ ∃ u ∈ q.heads.held, ∃ v ∈ q.heads.held, u ≠ v ∧ u ≠ a ∧ v ≠ a ∧
      u.signer = a.signer ∧ v.signer = a.signer ∧ u.slot = a.slot ∧ v.slot = a.slot := by
  classical
  obtain ⟨_, hqt, hreg⟩ := regular_tally_at_call hv he hl hq hk
  obtain ⟨_, hj, hh, _⟩ := AC.regTally_iff.mp hreg
  obtain ⟨use, huse, k, _, _, _, _, _, _, hKeep⟩ :=
    svc.message x i (.head a) hx ha hi y j p e ℓ hy he hl hb ht
  have hue : use = e := Option.some.inj (huse.symm.trans he)
  subst use
  have hc := hKeep ⟨ℓ, hl, hqt ▸ hj, Or.inl ⟨q, hq, hs.symm⟩⟩
  change Pool.counts (e.acPre.heads.filter fun a => decide
    (a.2 < deadline r y k (evtTime r i) r.1.ΔAC)) a at hc
  have held {v : HeadVote (Fintype.card V)} {d : Time}
      (hm : v ∈ ((e.acPre.heads.filter fun a => a.2 < d).map Prod.fst)) (hv : v.slot = q.slot) :
      v ∈ q.heads.held := by
    obtain ⟨⟨w, t⟩, hw, rfl⟩ := List.mem_map.mp hm
    exact hh w t (List.mem_filter.mp hw).1 hv
  rcases hc with h | ⟨u, hu, v, hv, hne, hus, hvs, huk, hvk⟩
  · exact Or.inl (held h hs)
  · by_cases hua : u = a
    · exact Or.inl (hua ▸ held hu (hus.trans hs))
    by_cases hva : v = a
    · exact Or.inl (hva ▸ held hv (hvs.trans hs))
    exact Or.inr
      ⟨u, held hu (hus.trans hs), v, held hv (hvs.trans hs), hne, hua, hva, huk, hvk, hus, hvs⟩

/-- A regular read occurs after the relay deadline for an early ballot if the
reader's last restart was no later than the start of the ballot's slot. -/
private theorem regular_relay_deadline {y : V} {j s : Nat} {sent : Time}
    (hread : evtTime r j = 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (hsent : sent < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hrst : ∀ i ≤ j, RestartAt r y i → evtTime r i ≤ 4 * r.1.ΔAC * s) :
    deadline r y j sent r.1.ΔAC ≤ evtTime r j := by
  have hΔ := r.1.ΔAC_pos
  have hd := Family.deadline_le (τ := sent) (δ := r.1.ΔAC) hrst
  have hm : max sent (4 * r.1.ΔAC * s) < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt hsent (by linarith)
  rw [hread]
  push_cast
  linarith

/-- At a successor HEAD cast, the previous-slot HEAD service deadline has already
passed and lies strictly before the freeze. -/
theorem nextSlot_head_relay_deadline (hv : (epbsSystem ep V).Valid r)
    {a c : HeadVote (Fintype.card V)} {i j : Nat} (ha : EmittedAt r a i)
    (hc : EmittedAt r c j) (hs : c.slot = a.slot + 1) {k : Nat} (hk : k ≤ j) :
    deadline r (r.2.key c.signer) k (evtTime r i) r.1.ΔAC <
      4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ∧
    4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC < evtTime r j := by
  obtain ⟨Q, hQ, hQa, _⟩ := emittedAt_iff.mp ha
  obtain ⟨R, hR, hRc, _⟩ := emittedAt_iff.mp hc
  obtain ⟨_, _, _, hia⟩ := head_cast_sends hv hQ hQa
  obtain ⟨_, _, hjc, _⟩ := head_cast_sends hv hR hRc
  have hr := head_cast_restarts hv hR hRc
  rw [hs, Nat.add_sub_cancel] at hr
  have hd := Family.deadline_le (r := r) (y := r.2.key c.signer) (k := k)
    (τ := evtTime r i) (δ := r.1.ΔAC) (fun l hl hR => hr l (hl.trans hk) hR)
  have hm : max (evtTime r i) (4 * r.1.ΔAC * a.slot) ≤
      4 * r.1.ΔAC * a.slot + r.1.ΔAC := max_le hia (by linarith [r.1.ΔAC_pos])
  rw [hs] at hjc
  push_cast at hjc
  constructor <;> linarith [r.1.ΔAC_pos]

private theorem nextSlot_early_head_relay_at_call (hv : (epbsSystem ep V).Valid r)
    {b : Time} (svc : ACServiceBefore r b)
    {a c : HeadVote (Fintype.card V)} {w : V} {i j p : Nat}
    (ha : SendOrAdmitAt r w i (.head a)) (hi : r.2.point.HonestAt w (evtTime r i))
    (hi0 : 0 ≤ evtTime r i) (hia : evtTime r i < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC)
    (hc : EmittedAt r c j) (hs : c.slot = a.slot + 1)
    (hjb : evtTime r j ≤ b)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key c.signer) j))}
    (he : (eventLog r (r.2.key c.signer) j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key c.signer) j)))}
    (hℓ : e.cut = .ac ℓ) (huse : Consumes e (evtTime r j) (.head a)) :
    RetainedBefore e.acPre (.head a) (4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC) := by
  obtain ⟨R, hR, hRc, hhonC⟩ := emittedAt_iff.mp hc
  obtain ⟨_, hj, hjc, _⟩ := head_cast_sends hv hR hRc
  have hΔ := r.1.ΔAC_pos
  have hr := head_cast_restarts hv hR hRc
  rw [hs, Nat.add_sub_cancel] at hr
  have hd {k : Nat} (hk : k ≤ j) : deadline r (r.2.key c.signer) k (evtTime r i) r.1.ΔAC <
      4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by
    have h := Family.deadline_le (τ := evtTime r i) (δ := r.1.ΔAC)
      (fun l hl hR => hr l (hl.trans hk) hR)
    have hm := max_lt hia (show 4 * r.1.ΔAC * a.slot < _ by linarith)
    linarith
  have hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC < evtTime r j := by
    rw [hs] at hjc
    push_cast at hjc
    linarith
  have hdj := ((hd le_rfl).trans hf).le
  obtain ⟨use, he', k, _, _, hkj, _, _, _, hKeep⟩ :=
    svc.message w i (.head a) hi ha hi0 _ j p e ℓ (hj ▸ hhonC) he hℓ
      (hdj.trans hjb) hdj
  have hue : use = e := Option.some.inj (he'.symm.trans he)
  subst use
  have hk : k ≤ j := hkj.elim (fun h => h.le) (fun h => h.1.le)
  have hdf := hd hk
  have hkeep := hKeep huse
  change Pool.counts (e.acPre.heads.filter fun z => decide
    (z.2 < deadline r (r.2.key c.signer) k (evtTime r i) r.1.ΔAC)) a at hkeep
  change Pool.counts (e.acPre.heads.filter fun z => decide
    (z.2 < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)) a
  have incl : ∀ v, v ∈ ((e.acPre.heads.filter fun z => decide
      (z.2 < deadline r (r.2.key c.signer) k (evtTime r i) r.1.ΔAC)).map Prod.fst) →
      v ∈ ((e.acPre.heads.filter fun z => decide
      (z.2 < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)).map Prod.fst) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hz, hst⟩ := List.mem_filter.mp hz
    have hf' := (of_decide_eq_true hst).trans hdf
    exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, decide_eq_true hf'⟩, rfl⟩
  rcases hkeep with h | ⟨u, hu, v, hv, hne, hus, hvs, huk, hvk⟩
  · exact Or.inl (incl _ h)
  · exact Or.inr ⟨u, incl _ hu, v, incl _ hv, hne, hus, hvs, huk, hvk⟩

/-- Call-indexed service retains the previous-slot ballot or its equivocation
evidence before the successor freeze, in the consuming entry's pre-state. -/
theorem nextSlot_head_relay_at_call (hv : (epbsSystem ep V).Valid r)
    (svc : ACServiceBefore r r.2.horizon)
    {a c : HeadVote (Fintype.card V)} {i j p : Nat} (ha : EmittedAt r a i)
    (hc : EmittedAt r c j) (hs : c.slot = a.slot + 1)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key c.signer) j))}
    (he : (eventLog r (r.2.key c.signer) j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key c.signer) j)))}
    (hℓ : e.cut = .ac ℓ) (huse : Consumes e (evtTime r j) (.head a)) :
    RetainedBefore e.acPre (.head a) (4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC) := by
  obtain ⟨Q, hQ, hQa, hhonA⟩ := emittedAt_iff.mp ha
  obtain ⟨hSend, hi, hlo, hhi⟩ := head_cast_sends hv hQ hQa
  have hjh := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) (emittedAt_lt_length hv hc)
  exact nextSlot_early_head_relay_at_call hv svc hSend (hi ▸ hhonA)
    ((mul_nonneg (by linarith [r.1.ΔAC_pos]) (Int.natCast_nonneg a.slot)).trans hlo)
    (hhi.trans_lt (by linarith [r.1.ΔAC_pos])) hc hs hjh he hℓ huse

/-- An envelope admitted before the predecessor's early cutoff has a pre-freeze
receipt at the actual successor call that consumes it. -/
theorem nextSlot_early_envelope_relay_at_call (hv : (epbsSystem ep V).Valid r)
    {b : Time} (svc : ACServiceBefore r b)
    {c : HeadVote (Fintype.card V)} {w : V} {s j m p : Nat}
    (hc : EmittedAt r c j) (hs : c.slot = s + 1)
    (hjb : evtTime r j ≤ b)
    (hmH : r.2.point.HonestAt w (evtTime r m)) (hm0 : 0 ≤ evtTime r m)
    (hmEarly : evtTime r m < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {P : Envelope (Fintype.card V)} (had : SendOrAdmitAt r w m (.envelope P))
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key c.signer) j))}
    (he : (eventLog r (r.2.key c.signer) j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key c.signer) j)))}
    (hℓ : e.cut = .ac ℓ) (huse : Consumes e (evtTime r j) (.envelope P)) :
    RetainedBefore e.acPre (.envelope P) (4 * r.1.ΔAC * s + 3 * r.1.ΔAC) := by
  obtain ⟨R, hR, hRc, hhonC⟩ := emittedAt_iff.mp hc
  obtain ⟨_, hj, hjlo, _⟩ := head_cast_sends hv hR hRc
  have hΔ := r.1.ΔAC_pos
  have hf : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ evtTime r j := by
    rw [hs, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hjlo
    linarith
  have hd k (hk : k ≤ j) :
      deadline r (r.2.key c.signer) k (evtTime r m) r.1.ΔAC <
        4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have hrs := head_cast_restarts hv hR hRc
    rw [hs, Nat.add_sub_cancel] at hrs
    have hd := Family.deadline_le (r := r) (y := r.2.key c.signer) (k := k)
      (τ := evtTime r m) (δ := r.1.ΔAC) (fun n hn hRst => hrs n (hn.trans hk) hRst)
    have hmax := max_lt hmEarly (show 4 * r.1.ΔAC * s < _ by linarith)
    linarith
  have hdj := (hd j le_rfl).le.trans hf
  obtain ⟨use, he', k, _, _, hkj, _, _, _, hKeep⟩ :=
    svc.message _ m (.envelope P) hmH had hm0 _ j p e ℓ (hj ▸ hhonC) he hℓ
      (hdj.trans hjb) hdj
  have hue : use = e := Option.some.inj (he'.symm.trans he)
  subst use
  have hk : k ≤ j := hkj.elim (fun h => h.le) (fun h => h.1.le)
  obtain ⟨u, hu, hmem⟩ := hKeep huse
  exact ⟨u, hu.trans (hd k hk), hmem⟩

/-- An envelope admitted by a predecessor voter by its voting deadline has a
pre-freeze receipt at a successor call which consumes that envelope. -/
theorem nextSlot_envelope_relay_at_call (hv : (epbsSystem ep V).Valid r)
    {b : Time} (svc : ACServiceBefore r b)
    {a c : HeadVote (Fintype.card V)} {i j m p : Nat} (ha : EmittedAt r a i)
    (hc : EmittedAt r c j) (hs : c.slot = a.slot + 1) (hm : m ≤ i)
    (hjb : evtTime r j ≤ b)
    {P : Envelope (Fintype.card V)} (had : SendOrAdmitAt r (r.2.key a.signer) m (.envelope P))
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key c.signer) j))}
    (he : (eventLog r (r.2.key c.signer) j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key c.signer) j)))}
    (hℓ : e.cut = .ac ℓ) (huse : Consumes e (evtTime r j) (.envelope P)) :
    RetainedBefore e.acPre (.envelope P) (4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC) := by
  obtain ⟨Q, hQ, hQa, hhonA⟩ := emittedAt_iff.mp ha
  obtain ⟨hSend, hi, _, hhi⟩ := head_cast_sends hv hQ hQa
  have hmi := Family.evtTime_le_evtTime hv hm hSend.2.1
  have hmH : r.2.point.HonestAt (r.2.key a.signer) (evtTime r m) :=
    fun hf => hhonA (r.2.point.faultyAt_mono (hi ▸ hmi) hf)
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hm0 : 0 ≤ evtTime r m := laws.cutTime_mono 0 (m + 1) (by omega) (hm.trans_lt hSend.2.1)
  exact nextSlot_early_envelope_relay_at_call hv svc hc hs hjb hmH hm0
    ((hmi.trans hhi).trans_lt (by linarith [r.1.ΔAC_pos])) had he hℓ huse

/-- The successor's recorded voter view reads a pool that retains every honest previous-slot
HEAD before the freeze. This is the pool of the tally's writing call, not the end of the event. -/
theorem nextSlot_voter_pool (hv : (epbsSystem ep V).Valid r)
    {b : Time} (svc : ACServiceBefore r b)
    {c : HeadVote (Fintype.card V)} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqc : q.emittedHead = some c) (hc : r.2.point.HonestAt (r.2.key c.signer) q.time) :
    let y := r.2.key c.signer
    let sp := Family.params (Reads.atCut r y j)
    ∃ W, q.heads = AC.views sp W q.frame q.time false ∧
      W.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads ∧
      (evtTime r j ≤ b →
        ∀ a w i, SendOrAdmitAt r w i (.head a) → r.2.point.HonestAt w (evtTime r i) →
        0 ≤ evtTime r i → evtTime r i < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC →
        c.slot = a.slot + 1 →
        RetainedBefore W (.head a) (4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)) ∧
      (Reads.atCut r y j).node.ac.blocks ⊆ W.blocks ∧
      ∃ (p : Nat) (e : LogEntry sp) (ℓ : Goldilocks.ACLabel (epbsAC sp)),
        (eventLog r y j)[p]? = some e ∧ e.cut = .ac ℓ ∧
        q.frame = eraseFrame ℓ.frame ∧ AC.joined sp e.acPre (evtTime r j) ∧
        q ∈ tallyDelta e ∧ e.acPre.envelopes ⊆ W.envelopes := by
  intro y sp
  obtain ⟨p, e, he, hdelta⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he hdelta
  have hem := List.mem_of_getElem? he
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv hem hcut
  have hnr : ℓ.call ≠ .restart := by
    intro h
    rw [h] at hr
    have ht : e.acPost.tallies = e.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
    rw [tallyDelta_eq, ht, Nat.sub_self, List.take_zero] at hdelta
    cases hdelta
  obtain ⟨_, hk, hs, _, _⟩ := walkInput_of_head_cast r hv hq hqc
  obtain ⟨qs, hqs, hV⟩ := AC.voter_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hqs hV
  have hq' := hdelta
  rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq'
  obtain ⟨hf, ht, W, hW, hrestart, hin, hout, henv, hblocks⟩ := hV q hq' hk
  have hj : AC.joined sp e.acPre (evtTime r j) := by
    have hj := (AC.voterTally_iff.mp hW).2.2
    unfold AC.joined at hj ⊢
    rwa [hrestart, ht] at hj
  refine ⟨W, (AC.voterTally_iff.mp hW).1, fun _ hx => entry_heads_cut hv y hem _ (hout _ hx),
    ?_, fun _ hx => hblocks _ (blocks_before_entry hv hem hx),
    p, e, ℓ, he, hcut, hf, hj, hdelta, fun _ hx => henv _ hx⟩
  intro hjb a w i ha hi hi0 hearly hslot
  have hqslot : q.slot = a.slot := by
    rw [(AC.voterTally_iff.mp hW).2.1, ← hs, hslot, Nat.add_sub_cancel]
  have huse : Consumes e (evtTime r j) (.head a) :=
    ⟨ℓ, hcut, hj, Or.inl ⟨q, (tallyDelta_eq e) ▸ hdelta, hqslot⟩⟩
  have hret := nextSlot_early_head_relay_at_call hv svc ha hi hi0 hearly
    (emittedAt_iff.mpr ⟨q, hq, hqc, hc⟩) hslot hjb he hcut huse
  exact AC.counts_mono hret fun x hx =>
    let hx' := List.mem_filter.mp hx
    List.mem_filter.mpr ⟨hin x hx'.1, hx'.2⟩

/-- In a subpool of the successor cut, an honest signer's counted ballot must be an
actual entry: the alternative would give two distinct honest emissions of one slot. -/
theorem nextSlot_counted_head (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j < r.2.events.length) {P : Pool (Fintype.card V) Node}
    (hP : P ⊆ (Reads.atCut r y (j + 1)).node.ac.heads) {a : HeadVote (Fintype.card V)}
    (hh : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)) (ha : P.counts a) :
    ∃ u, (a, u) ∈ P ∧ ∃ i < j + 1, EmittedAt r a i := by
  have emit {b : HeadVote (Fintype.card V)} (hb : b ∈ P.map Prod.fst)
      (hs : b.signer = a.signer) : ∃ u, (b, u) ∈ P ∧ ∃ i < j + 1, EmittedAt r b i := by
    obtain ⟨⟨b', u⟩, hb', hb⟩ := List.mem_map.mp hb
    change b' = b at hb
    subst b'
    exact ⟨u, hb', pool_ballot_emitted hv (Nat.succ_le_of_lt hj) (hP hb') (hs ▸ hh)⟩
  rcases ha with ha | ⟨b, hb, c, hc, hne, hbs, hcs, hbk, hck⟩
  · exact emit ha rfl
  · obtain ⟨_, _, i, _, hbi⟩ := emit hb hbk
    obtain ⟨_, _, k, _, hck'⟩ := emit hc hck
    exact (hne (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b c i k hbi hck'
      (hbk.trans hck.symm) (hbs.trans hcs.symm))).elim

/-- An honest, stamped ballot is held and supported by the merged voter view, and merging
cannot introduce a different ballot of that signer. -/
theorem nextSlot_supported_unique (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j < r.2.events.length) {q : Tally (Fintype.card V)}
    (W : State (Fintype.card V))
    (hview : q.heads = AC.views (Family.params (Reads.atCut r y j)) W q.frame q.time false)
    (hW : W.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads)
    {a : HeadVote (Fintype.card V)} (ha : ∃ i, EmittedAt r a i)
    (hh : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)) :
    let sp := Family.params (Reads.atCut r y j)
    let f := Goldilocks.AC.freeze sp (sp.slot q.time)
    a.slot + 1 = sp.slot q.time →
    Pool.counts (W.heads.filter fun z => decide (z.2 < f)) a →
    (∃ B ∈ q.frame.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending)) →
    (∃ B u, (B, u) ∈ W.blocks ∧ B.root = a.target.root ∧ u < f) →
    (a.target.status = .full → ∃ P p B u, (P, p) ∈ W.envelopes ∧ p < f ∧
      (B, u) ∈ W.blocks ∧ B.root = a.target.root ∧ P.Binds B id) →
    a ∈ q.heads.held ∧ a ∈ q.heads.support ∧
      ∀ b ∈ q.heads.held, b.signer = a.signer → b = a := by
  intro sp f hs hcounts hroot hblock hfull
  obtain ⟨u, hu, -⟩ := nextSlot_counted_head hv hj
    (fun _ hz => hW (List.mem_filter.mp hz).1) hh hcounts
  obtain ⟨huW, huf⟩ := List.mem_filter.mp hu
  have hslot : a.slot = sp.slot q.time - 1 := by omega
  rw [hview]
  obtain ⟨hheld, hsup⟩ := AC.views_mem_of_pool (by omega) hslot
    ⟨u, of_decide_eq_true huf, huW⟩ hroot hblock hfull
  refine ⟨hheld, hsup, fun b hb hk => ?_⟩
  obtain ⟨hbslot, hbcount⟩ := AC.views_held_counts hb
  obtain ⟨_, _, k, _, hbk⟩ := nextSlot_counted_head hv hj hW (hk ▸ hh) hbcount
  obtain ⟨i, hai⟩ := ha
  exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a k i hbk hai hk
    (hbslot.trans hslot.symm)

open Classical in
/-- The strict majority is of actual participants, not of the entire sampled committee.
Every ready cast supplies a participant; only seats faulty by the lookahead can remain outside
the retained honest subset of the view. -/
theorem nextSlot_participant_margin (sleepy : SleepyRun r) {s : Nat}
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (hne : (r.2.sel (.c1 s)).Nonempty) {D : Declaration (Fintype.card V) Node}
    (hseats : D.participants ⊆ r.2.sel (.c1 s)) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    (∀ a i, EmittedAt r a i → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) d →
      a ∈ D.held) →
    let H := D.participants.filter fun k => r.2.point.HonestAt (r.2.key k) d
    D.participants.card < 2 * H.card := by
  intro d hheld H
  obtain ⟨S, _, hcard, hcasts⟩ := sleepy_counted_casts sleepy s ht hne
  have hSH : S ⊆ H := by
    intro k hk
    obtain ⟨hh, a, i, hai, hak, has⟩ := hcasts k hk
    have ha := hheld a i hai has (hak ▸ hh)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, hak⟩, hh⟩
  have hbad : D.participants \ H ⊆ (r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d := by
    intro k hk
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hk
    exact Finset.mem_filter.mpr ⟨hseats hp, fun hh => hn (Finset.mem_filter.mpr ⟨hp, hh⟩)⟩
  have hH : H ⊆ D.participants := Finset.filter_subset ..
  have hsum := Finset.card_sdiff_add_card_eq_card hH
  have hlt := (Finset.card_le_card hbad).trans_lt (hcard.trans_le (Finset.card_le_card hSH))
  omega

open Classical in
/-- The recorded successor voter view supplies the majority interface of the carry walk,
once the retained honest targets are resolved before the freeze in that same view. -/
theorem nextSlot_view_certificate (hv : (epbsSystem ep V).Valid r)
    {b : Time} (svc : ACServiceBefore r b)
    {c : HeadVote (Fintype.card V)} {j s : Nat} (hs : c.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqc : q.emittedHead = some c) (hc : r.2.point.HonestAt (r.2.key c.signer) q.time)
    (hjb : evtTime r j ≤ b)
    (margin : let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
      q.heads.participants ⊆ r.2.sel (.c1 s) →
      (∀ a i, EmittedAt r a i → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) d →
        a ∈ q.heads.held) →
      (∀ k ∈ q.heads.participants, r.2.point.HonestAt (r.2.key k) d →
        ∃ a i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s) →
      q.heads.participants.card < 2 * (q.heads.participants.filter fun k =>
        r.2.point.HonestAt (r.2.key k) d).card)
    {x : Node} (hline : ∀ a i, EmittedAt r a i → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) → Extends q.frame x a.target)
    (hstamps : let sp := Family.params (Reads.atCut r (r.2.key c.signer) j)
      let f := Goldilocks.AC.freeze sp (sp.slot q.time)
      ∀ (W : State sp.n), (Reads.atCut r (r.2.key c.signer) j).node.ac.blocks ⊆ W.blocks →
        ∀ (p : Nat) (e : LogEntry sp) ℓ,
        (eventLog r (r.2.key c.signer) j)[p]? = some e → e.cut = .ac ℓ →
        q.frame = eraseFrame ℓ.frame → AC.joined sp e.acPre (evtTime r j) →
        q ∈ tallyDelta e → e.acPre.envelopes ⊆ W.envelopes →
        ∀ a i, EmittedAt r a i → a.slot = s →
          r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) →
          (∃ B ∈ q.frame.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
            (B.slot = a.slot → a.target.status = .pending)) ∧
          (∃ B u, (B, u) ∈ W.blocks ∧ B.root = a.target.root ∧ u < f) ∧
          (a.target.status = .full → ∃ P p B u, (P, p) ∈ W.envelopes ∧ p < f ∧
            (B, u) ∈ W.blocks ∧ B.root = a.target.root ∧ P.Binds B id)) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
        Extends q.frame x a.target ∧ ∀ b ∈ q.heads.held, b.signer = k → b = a := by
  obtain ⟨hSend, _, _, hhi⟩ := head_cast_sends hv hq hqc
  have hj := hSend.2.1
  have hhor := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) hj
  change evtTime r j ≤ r.2.horizon at hhor
  rw [hs] at hhi
  push_cast at hhi
  have hΔ := r.1.ΔAC_pos
  let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  have hjd : evtTime r j ≤ d := le_min (by linarith) hhor
  obtain ⟨hcslot, hfreeze, _⟩ := cast_times hv hq hqc (by omega)
  have hslot : (Family.params (Reads.atCut r (r.2.key c.signer) j)).slot q.time = s + 1 :=
    hcslot.trans hs
  rw [hs, Nat.add_sub_cancel] at hfreeze
  obtain ⟨W, hview, hW, hret, hbW, p, e, ℓ, he, hℓ, hf, hjoin, hrow, henv⟩ :=
    nextSlot_voter_pool hv svc hq hqc hc
  have hseats : q.heads.participants ⊆ r.2.sel (.c1 s) := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    rw [hview] at ha
    obtain ⟨haS, haP⟩ := AC.views_held_counts ha
    rw [hslot, Nat.add_sub_cancel] at haS
    have seat {b : HeadVote (Fintype.card V)} (hb : b ∈ W.heads.map Prod.fst) :
        b.signer ∈ r.2.sel (.c1 b.slot) := by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
      exact (Compat.seated_iff.mp (Compat.seated_atCut hv _ (j + 1))).2 z (hW hz)
    rcases haP with hm | ⟨b, hb, _, _, _, hbs, _, hbk, _⟩
    · exact haS ▸ seat hm
    · exact hbk ▸ (hbs.trans haS) ▸ seat hb
  have cert (a : HeadVote (Fintype.card V)) (i : Nat) (ha : EmittedAt r a i) (has : a.slot = s)
      (hah : r.2.point.HonestAt (r.2.key a.signer) d) :
      a ∈ q.heads.held ∧ a ∈ q.heads.support ∧
        ∀ b ∈ q.heads.held, b.signer = a.signer → b = a := by
    have hah' : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) :=
      fun hf => hah (r.2.point.faultyAt_mono hjd hf)
    obtain ⟨hroot, hblock, hfull⟩ := hstamps W hbW p e ℓ he hℓ hf hjoin hrow henv a i ha has hah'
    refine nextSlot_supported_unique hv hj W hview hW ⟨i, ha⟩ hah'
      (has ▸ hslot.symm) ?_ hroot hblock hfull
    rw [hfreeze, ← has]
    obtain ⟨Q, hQ, hQa, hhonA⟩ := emittedAt_iff.mp ha
    obtain ⟨hSend, hi, hia, hib⟩ := head_cast_sends hv hQ hQa
    exact hret hjb a _ i hSend (hi ▸ hhonA)
      ((mul_nonneg (by linarith) (Int.natCast_nonneg a.slot)).trans hia)
      (hib.trans_lt (by linarith)) (hs.trans (congrArg (· + 1) has).symm)
  let H := q.heads.participants.filter fun k => r.2.point.HonestAt (r.2.key k) d
  have emit k (hp : k ∈ q.heads.participants) (hh : r.2.point.HonestAt (r.2.key k) d) :
      ∃ a ∈ q.heads.held, ∃ i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    have haV := ha
    rw [hview] at haV
    obtain ⟨has, hcount⟩ := AC.views_held_counts haV
    rw [hslot, Nat.add_sub_cancel] at has
    obtain ⟨_, _, i, _, hei⟩ := nextSlot_counted_head hv hj hW
      (fun hf => hh (r.2.point.faultyAt_mono hjd hf)) hcount
    exact ⟨a, ha, i, hei, rfl, has⟩
  refine ⟨H, Finset.filter_subset .., margin hseats (fun a i ha has hah => (cert a i ha has hah).1)
    (fun k hp hh => by obtain ⟨a, _, i, ha⟩ := emit k hp hh; exact ⟨a, i, ha⟩), ?_⟩
  intro k hk
  obtain ⟨hp, hh⟩ := Finset.mem_filter.mp hk
  obtain ⟨a, ha, i, hei, hak, has⟩ := emit k hp hh
  obtain ⟨_, hsup, hu⟩ := cert a i hei has (hak ▸ hh)
  exact ⟨a, ha, hak, hsup, hline a i hei has
    (fun hf => hh (r.2.point.faultyAt_mono hjd (hak ▸ hf))),
    fun b hb hk => hu b hb (hk.trans hak.symm)⟩

section RestartTrace

open Family CallLog

variable {pub : Model.Public}

private def RestartTrace (L U : Local ep pub) (es : List (LogEntry (params L))) : Prop :=
  U.node.ac.restartTime = L.node.ac.restartTime ∧
    ∀ e ∈ es, e.acPre.restartTime = L.node.ac.restartTime

private theorem RestartTrace.empty {L U : Local ep pub}
    (h : U.node.ac.restartTime = L.node.ac.restartTime) : RestartTrace L U [] :=
  ⟨h, fun _ h => by cases h⟩

private theorem RestartTrace.trans {L U W : Local ep pub} {es fs : List (LogEntry (params L))}
    (h : RestartTrace L U es) (k : RestartTrace U W fs) : RestartTrace L W (es ++ fs) :=
  ⟨k.1.trans h.1, fun e he => (List.mem_append.mp he).elim (h.2 e) (fun he => (k.2 e he).trans h.1)⟩

private theorem RestartTrace.step (L : Local ep pub) (o : Origin pub.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (t : Time)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart)
    (pre : List (Goldilocks.Cut (epbsAC (params L)))) (U : Local ep pub)
    (hU : U.node = (Goldilocks.Node.acCall L.key nd t c).1) :
    RestartTrace L U (entries L o ((Goldilocks.Node.acCall L.key nd t c).1,
      pre ++ [(Goldilocks.Node.acCall L.key nd t c).2])) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [hU]
    change ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) t c).1.restartTime = _
    exact (AC.tallies_step nd.ac _ t L.key c hc).1.trans (congrArg State.restartTime hnd)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    rfl

private theorem RestartTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    RestartTrace L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  unfold ingestLog
  dsimp only
  split
  · exact .empty rfl
  split
  · exact .empty rfl
  split
  · exact .empty rfl
  split
  · exact .empty rfl
  split
  · split
    · exact .step _ origin _ rfl _ (.message _) nofun [] _ rfl
    · exact .empty rfl
  · split
    · exact ⟨rfl, fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl⟩
    · exact .empty rfl
  · exact .empty rfl
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · simp only [apply_ite Prod.snd, ite_self]
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let view := (⟨held, i.header.heads.support ∩ held⟩ : Declaration pub.n Node)
        let decl := Function.update L.node.ac.declarations B.root view
        let A := {L.node.ac with declarations := decl}
        let L' : Local ep pub := {L with
          seen := o :: L.seen
          node := {L.node with ac := A}}
        have h : RestartTrace L (publish L' (some o)
            (Goldilocks.Node.onBlock L'.key L'.node L'.time B))
            (entries L' origin (Goldilocks.Node.onBlock L'.key L'.node L'.time B)) := by
          unfold Goldilocks.Node.onBlock
          split
          · exact .empty rfl
          split
          · exact ⟨rfl, fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl⟩
          · rename_i fg' _
            exact .step L' origin {L'.node with fg := fg'} rfl _ (.block B) nofun [_] _ rfl
        split <;> exact h
      · exact .empty rfl
    · exact .empty rfl

private theorem RestartTrace.release (L : Local ep pub) : RestartTrace L (release L) [] := by
  apply RestartTrace.empty
  unfold Family.release
  dsimp only
  split <;> rfl

private theorem RestartTrace.retry (n : Nat) (L : Local ep pub) :
    RestartTrace L (retryLog n L).1 (retryLog n L).2 := by
  classical
  induction n generalizing L with
  | zero => exact .empty rfl
  | succ n ih =>
    rw [retryLog]
    split
    · exact .empty rfl
    · rename_i x _
      let S := {L with pending := L.pending.erase x}
      let A := ingestLog S x.1 x.2 (.retry x.1)
      exact (RestartTrace.ingest S x.1 x.2 _).trans
        ((RestartTrace.release A.1).trans (ih (Family.release A.1)))

private theorem RestartTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, RestartTrace (state b) (state (f b a).1) (f b a).2) :
    RestartTrace (state start) (state (foldLog f start xs).1) (foldLog f start xs).2 := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      RestartTrace (state start) (state u.1) u.2 →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      RestartTrace (state start) (state out.1) out.2 from this _ (.empty rfl)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.trans (hf u.1 a))

private theorem RestartTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    RestartTrace L (processLog L o ds origin).1 (processLog L o ds origin).2 := by
  unfold processLog
  have h := RestartTrace.fold (fun U : Local ep pub => U) (noteProposals L o.parts ds)
    (fun U x => let a := ingestLog U x ds origin; let v := Family.release a.1
      let b := retryLog v.pending.length v; (b.1, a.2 ++ b.2)) o.parts.reverse ?_
  · exact h
  intro U x
  let A := ingestLog U x ds origin
  let R := Family.release A.1
  exact (RestartTrace.ingest U x ds origin).trans
    ((RestartTrace.release A.1).trans (RestartTrace.retry R.pending.length R))

private theorem RestartTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    RestartTrace L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : RestartTrace L B.1 (A.2 ++ B.2) :=
    (RestartTrace.ingest (noteProposals L [o] ds) o ds _).trans
      ((RestartTrace.release A.1).trans (RestartTrace.retry _ R))
  unfold recordOwnLog
  dsimp only
  split
  · rename_i P _
    by_cases hcond : P.signer = L.key ∧ Wire.authentic o (.envelope P) ∧
      (∃ Y u, (Y, u) ∈ B.1.node.ac.blocks ∧ P.Binds Y id)
    · let c : (epbsAC (params L)).Call :=
        .message (.observation ⟨P.slot, P.root, P.payload⟩)
      let a := Goldilocks.Node.acCall B.1.key B.1.node B.1.time c
      let U := publish B.1 none (a.1, [a.2])
      dsimp only [B, R, A] at hcond
      simp only [hcond]
      exact (h.trans (RestartTrace.step B.1 (.own d o false) _ rfl _ c nofun [] U rfl)).trans
        (RestartTrace.retry _ U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem RestartTrace.act (L : Local ep pub) (d : Duty) :
    RestartTrace L (actLog L d).1.1 (actLog L d).2 := by
  classical
  have hr : (actLog L d).1.1.node.ac.restartTime = L.node.ac.restartTime :=
    (congrArg (fun z => z.1.node.ac.restartTime) (actLog_state L d)).trans (act_restartTime L d)
  refine ⟨hr, ?_⟩
  cases d with
  | retry => exact (RestartTrace.retry _ L).2
  | receive t =>
    exact (RestartTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => RestartTrace.process U x.1 x.2 (.duty (.receive t)))).2
  | tick t =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    rfl
  | release | offer => exact fun _ h => by cases h
  | propose s =>
    simp only [actLog]
    split <;> (intro e he; obtain rfl := List.mem_singleton.mp he; rfl)
  | attest =>
    simp only [actLog]
    split
    · exact fun _ h => by cases h
    · split
      · intro e he
        obtain rfl := List.mem_singleton.mp he
        rfl
      · split <;> intro e he <;> rcases List.mem_cons.mp he with rfl | he <;>
          first | rfl | (obtain rfl := List.mem_singleton.mp he; rfl)

set_option linter.unusedSectionVars false in
private theorem RestartTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Wire.Object (Fintype.card V))) :
    RestartTrace nd.st (releaseAllLog r.2 y d nd cs).1.1.st
      (releaseAllLog r.2 y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact .empty rfl
  | cons c cs ih =>
    simp only [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (RestartTrace.own nd.st c _ d).trans (ih _)
    · simp only [h]
      exact ih nd

private theorem RestartTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    RestartTrace nd.st (dutyStepLog r.2 y nd d).1.1.st (dutyStepLog r.2 y nd d).2 := by
  unfold dutyStepLog
  dsimp only
  split
  · exact (RestartTrace.act nd.st d).trans (RestartTrace.releaseAll y (some d) _ _)
  · exact .empty rfl

private theorem RestartTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    RestartTrace nd.st (runDutiesLog r.2 y nd ds).1.1.st (runDutiesLog r.2 y nd ds).2 :=
  RestartTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => RestartTrace.duty y b.1 d)

/-- A tick or delivery cannot change the restart stamp before any of its entries. -/
private theorem call_restartTime {y : V} {j : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : e ∈ eventLog r y j)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))}
    (hℓ : e.cut = .ac ℓ) (hc : ℓ.call = .tick) :
    e.acPre.restartTime = (Reads.atCut r y j).node.ac.restartTime := by
  unfold eventLog at he
  split at he
  · rename_i v t _
    split at he
    · unfold tickLog at he
      dsimp only at he
      let P := Model.protoOf (epbsFamily ep) r.1
      let nd := r.2.stateBefore j y
      let start : EngineNode ep r.1 :=
        ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
      have h := RestartTrace.duties (r := r) y start (P.duties t)
      split at he
      · rcases List.mem_append.mp he with he | he
        · exact h.2 e he
        · let U := (runDutiesLog r.2 y start (P.duties t)).1.1
          have g := RestartTrace.releaseAll (r := r) y none U (Model.gossipCandidates P U.st t)
          exact (g.2 e he).trans h.1
      · cases he
    · cases he
  · rename_i v o t _
    split at he
    · unfold deliverLog at he
      dsimp only at he
      let P := Model.protoOf (epbsFamily ep) r.1
      let nd := r.2.stateBefore j y
      let start : EngineNode ep r.1 :=
        ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
      have h := RestartTrace.duties (r := r) y start (P.deliverDuties t)
      rcases List.mem_append.mp he with he | he
      · exact h.2 e he
      · let U := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
        have g := RestartTrace.releaseAll (r := r) y none U (Model.gossipCandidates P U.st t)
        exact (g.2 e he).trans h.1
    · cases he
  · split at he
    · unfold restartLog entries at he
      obtain ⟨c, h, rfl⟩ := List.mem_map.mp he
      obtain rfl := List.mem_singleton.mp h
      cases hℓ
      cases hc
    · cases he
  · cases he

end RestartTrace

/-- Joinedness at this entry bounds all prior recipient restarts. -/
private theorem regular_restart_bound_at_call (hv : (epbsSystem ep V).Valid r)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) :
    ∀ i ≤ j, RestartAt r y i → evtTime r i ≤ 4 * r.1.ΔAC * q.slot := by
  obtain ⟨hc, _, hreg⟩ := regular_tally_at_call hv he hℓ hq hk
  obtain ⟨ht, hjn, _, _⟩ := AC.regTally_iff.mp hreg
  let sp := Family.params (Reads.atCut r y j)
  have hslot : sp.slot q.time = q.slot + 1 := by
    refine ProtocolBlocks.slot_of_mem sp (q.slot + 1) ?_ ?_
    · change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) ≤ q.time
      rw [ht]
      change _ ≤ 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC
      linarith [r.1.ΔAC_pos]
    · change q.time < 4 * r.1.ΔAC * ((q.slot + 1 + 1 : Nat) : Int)
      rw [ht]
      change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC < _
      push_cast
      linarith [r.1.ΔAC_pos]
  have hmax : e.acPre.restartTime ≤ ((4 * r.1.ΔAC * q.slot : Time) : WithBot Time) := by
    change e.acPre.restartTime ≤ ((sp.ts ((sp.slot q.time : Int) - 1) : Time) : WithBot Time) at hjn
    rw [hslot, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hjn
    exact hjn
  intro i hi hR
  obtain ⟨u, hu⟩ := Family.restart_event hv hR
  have hne : i ≠ j := by
    intro hij
    subst i
    have hmem := List.mem_of_getElem? he
    simp only [eventLog, hu, ite_true] at hmem
    unfold CallLog.restartLog CallLog.entries at hmem
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hmem
    obtain rfl := List.mem_singleton.mp hc'
    cases hℓ
    cases hc
  have hu' := restart_le_atCut r hv y (lt_of_le_of_ne hi hne) hu
  rw [← call_restartTime (List.mem_of_getElem? he) hℓ hc] at hu'
  rw [Family.evtTime_of hu]
  exact WithBot.coe_le_coe.mp (hu'.trans hmax)

/-- Consume an early HEAD in the actual regular view, with the service deadline
computed from that call's restart bound. -/
private theorem regular_early_relay_at_call {x y : V} {i j p : Nat}
    {a : HeadVote (Fintype.card V)} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    {q : Tally (Fintype.card V)} {b : Time}
    (hv : (epbsSystem ep V).Valid r) (svc : ACServiceBefore r b)
    (hx : r.2.point.HonestAt x (evtTime r i)) (ha : SendOrAdmitAt r x i (.head a))
    (hi : 0 ≤ evtTime r i) (hy : r.2.point.HonestAt y (evtTime r j))
    (he : (eventLog r y j)[p]? = some e) (hl : e.cut = .ac ℓ)
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) (hs : a.slot = q.slot) (hb : evtTime r j ≤ b)
    (hEarly : evtTime r i < 4 * r.1.ΔAC * q.slot + 2 * r.1.ΔAC) :
    a ∈ q.heads.held ∨ ∃ u ∈ q.heads.held, ∃ v ∈ q.heads.held, u ≠ v ∧ u ≠ a ∧ v ≠ a ∧
      u.signer = a.signer ∧ v.signer = a.signer ∧ u.slot = a.slot ∧ v.slot = a.slot := by
  obtain ⟨_, ht, hreg⟩ := regular_tally_at_call hv he hl hq hk
  have hr := regular_restart_bound_at_call hv he hl hq hk
  have hd := regular_relay_deadline (sent := evtTime r i)
    (ht.symm.trans (AC.regTally_iff.mp hreg).1) hEarly hr
  exact regular_relay_at_call hv svc hx ha hi hy he hl (hd.trans hb) hd hq hk hs

private theorem optimisticSlotStart (hv : (epbsSystem ep V).Valid r) {y : V} {i s : Nat}
    (hi : i < r.2.events.length) (hs : s = (Family.params (Reads.atCut r y i)).slot (evtTime r i)) :
    4 * r.1.ΔAC * s ≤ evtTime r i := by
  have ht : 0 ≤ evtTime r i := by
    have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    exact laws.cutTime_zero ▸ laws.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi
  subst s
  exact (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y i)) ht _).mpr le_rfl

/-- A logged regular tally occurs at the regular tally time of its label slot. -/
theorem logged_regular_time (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) :
    evtTime r i = 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC := by
  obtain ⟨_, hcallTime, hreg⟩ := regular_tally_at_call hv he hℓ hq hk
  exact hcallTime.symm.trans (AC.regTally_iff.mp hreg).1

/-- A regular selection happens in the next slot at `+2Δ`; an optimistic selection
is strictly before its own slot's `+2Δ` boundary. -/
theorem slottedConfirmation_time (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p s : Nat} {x : Node} (hx : SlottedConfirmation r y i p s x) :
    4 * r.1.ΔAC * s ≤ evtTime r i ∧
      (evtTime r i < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ∨
        evtTime r i = 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC) := by
  obtain ⟨e, he, ℓ, hℓ, h | h⟩ := slottedConfirmation_iff.mp hx
  · obtain ⟨q, hq, hk, rfl, _⟩ := h
    have ht := logged_regular_time hv he hℓ hq hk
    refine ⟨?_, Or.inr ht⟩
    rw [ht]
    push_cast
    linarith [r.1.ΔAC_pos]
  · obtain ⟨hs, U, _, hselect⟩ := h
    refine ⟨optimisticSlotStart hv hx.event_lt_length hs, Or.inl ?_⟩
    simp only [Confirmation.optimisticSelect] at hselect
    split at hselect
    · rename_i hgate
      rw [hs]
      exact hgate.2.2
    · contradiction

/-- Every origin older than the immediately preceding slot is already present in
the event prefix before a cast of the destination slot. -/
theorem older_confirmation_before_cast (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p j s t : Nat} {x : Node}
    (hx : SlottedConfirmation r y i p s x) (ht : 4 * r.1.ΔAC * t ≤ evtTime r j)
    (hs : s + 1 < t) : i < j := by
  have hΔ := r.1.ΔAC_pos
  have hslot : ((s + 2 : Nat) : Int) ≤ t := by exact_mod_cast (show s + 2 ≤ t by omega)
  have hmul := mul_le_mul_of_nonneg_left hslot (show 0 ≤ 4 * r.1.ΔAC by linarith)
  have hlt : evtTime r i < evtTime r j := by
    push_cast at hmul
    rcases (slottedConfirmation_time hv hx).2 with h | h <;>
      push_cast at h <;> linarith
  by_contra! hji
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  exact (not_lt_of_ge (laws.cutTime_mono (j + 1) (i + 1) (Nat.succ_le_succ hji)
    hx.event_lt_length)) hlt

/-- Move a cut origin to a ready query, retaining the exact originating slot. -/
private theorem confirmedRead_origin (hv : (epbsSystem ep V).Valid r) (frames : AnchoredFrames r)
    {y : V} {T : Time} (ready : ReadyRead ep r y T) :
    confirmedRead r y T = ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r (confirmedRead r y T) x := by
  let i := ((epbsSystem ep V).trace r).endCut T
  let laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hi : i ≤ r.2.events.length := Nat.findGreatest_le _
  have ht : r.2.cutTime i ≤ T :=
    Nat.findGreatest_spec (P := fun k => r.2.cutTime k ≤ T) (Nat.zero_le _)
      (by simpa [Model.Run.cutTime] using ready.1)
  have hy : HonestCut r y i := ⟨hi, fun hf => ready.2.2.1 (r.2.point.faultyAt_mono ht hf)⟩
  rcases confirmedReadAtCut_anchored hv frames hy with hg | ⟨x, ⟨v, j, p, hj, hvj, he⟩, hax⟩
  · exact Or.inl hg
  · obtain ⟨s, hs⟩ := confirmedEvent_iff_exists_slot.mp he
    have htime := (laws.cutTime_mono (j + 1) i hj hi).trans ht
    exact Or.inr ⟨s, x, ⟨v, j, p, hj.trans_le hi, htime, hvj, hs⟩,
      (slottedConfirmation_time hv hs).1.trans htime, hax⟩

private theorem eq_of_mem_guarded_singleton {α : Type} {q x : α} {c : Prop} [Decidable c]
    (h : q ∈ if c then [x] else []) : q = x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    exact List.mem_singleton.mp h
  · simp [hc] at h

/-- A new optimistic tally from `tryHead` uses the receive of the exact emitted HEAD. -/
private theorem tryHead_optimistic_tally {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    let R := AC.tryHead sp A Φ t self
    ∀ q ∈ R.1.tallies.take (R.1.tallies.length - A.tallies.length), q.kind = .optimistic →
      ∃ em ∈ R.2, ∃ a, em.msg = .head a ∧
        q = ⟨.optimistic, Φ, t, sp.slot t,
          (AC.receive sp em.readPoint t em.msg).headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · simp
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.kind = .voter := by
    rw [← hT]; exact ⟨_, rfl, rfl⟩
  obtain ⟨q₀, hUt, hk⟩ := hshape
  dsimp only
  split
  · simp
  split
  · rw [hUt]
    simp [hk]
  · intro q hq hkind
    rw [optimistic_tallies_eq] at hq
    have ht (B : State sp.n) (a : HeadVote sp.n) :
        (AC.receive sp B t (.head a)).tallies = B.tallies := rfl
    rw [ht] at hq
    dsimp only at hq
    have hm (f : Tally sp.n → Tally sp.n) :
        U.tallies.modifyHead f = [f q₀] ++ A.tallies := by rw [hUt]; rfl
    rw [hm, ← List.append_assoc, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
    rcases List.mem_append.mp hq with hq | hq
    · refine ⟨_, List.mem_singleton_self _, _, rfl, ?_⟩
      exact eq_of_mem_guarded_singleton hq
    · obtain rfl := List.mem_singleton.mp hq
      exact (TallyKind.noConfusion (hk.symm.trans hkind))

/-- A tally newly added by the inbound path came from its outer optimistic step or
the exact locally received HEAD of its inner step. -/
private theorem inbound_optimistic_tally {sp : Goldilocks.AC.ACParams} (A U : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (hU : U.tallies = A.tallies) :
    let R := AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self
    ∀ q ∈ R.1.tallies.take (R.1.tallies.length - A.tallies.length), q.kind = .optimistic →
      ∃ B, (B = U ∨ ∃ em ∈ R.2, ∃ a, em.msg = .head a ∧ B = AC.receive sp em.readPoint t em.msg) ∧
        q = ⟨.optimistic, Φ, t, sp.slot t, B.headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
  classical
  dsimp only
  intro q hq hk
  let W := AC.optimistic sp U Φ t
  let qs : List (Tally sp.n) :=
    if AC.joined sp U t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
      [⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩] else []
  have hw : W.tallies = qs ++ A.tallies := (optimistic_tallies_eq U Φ t).trans (by rw [hU])
  obtain ⟨ws, hws, -⟩ := tryHead_cast sp W Φ t self
  change q ∈ (AC.tryHead sp W Φ t self).1.tallies.take
    ((AC.tryHead sp W Φ t self).1.tallies.length - A.tallies.length) at hq
  rw [hws, hw, ← List.append_assoc, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have hq' : q ∈ (AC.tryHead sp W Φ t self).1.tallies.take
        ((AC.tryHead sp W Φ t self).1.tallies.length - W.tallies.length) := by
      rw [hws, List.length_append, Nat.add_sub_cancel, List.take_left]
      exact hq
    obtain ⟨em, hem, a, ha, heq⟩ := tryHead_optimistic_tally W Φ t self q hq' hk
    exact ⟨_, Or.inr ⟨em, hem, a, ha, rfl⟩, heq⟩
  · exact ⟨U, Or.inl rfl, eq_of_mem_guarded_singleton hq⟩

private theorem tick_optimistic_tally {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    let R := AC.tick sp A Φ t self
    ∀ q ∈ R.1.tallies.take (R.1.tallies.length - A.tallies.length), q.kind = .optimistic →
      ∃ em ∈ R.2, ∃ a, em.msg = .head a ∧
        q = ⟨.optimistic, Φ, t, sp.slot t,
          (AC.receive sp em.readPoint t em.msg).headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
  classical
  unfold AC.tick
  dsimp only
  split
  · simp
  split
  · exact tryHead_optimistic_tally A Φ t self
  split
  · have hU : ∃ xs : List (Tally sp.n),
        (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).tallies =
          xs ++ A.tallies ∧ ∀ q ∈ xs, q.kind ≠ .optimistic := by
      split
      · exact ⟨[], rfl, by simp⟩
      · unfold AC.regular AC.record
        dsimp only
        split <;> (try split_ifs) <;> exact ⟨[_], rfl, by simp⟩
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    obtain ⟨xs, hx, hxs⟩ := hU
    split
    · intro q hq hk
      change q ∈ (AC.walk sp U Φ t false true).1.tallies.take
        ((AC.walk sp U Φ t false true).1.tallies.length - A.tallies.length) at hq
      obtain ⟨p, hp, hpk⟩ : ∃ p, (AC.walk sp U Φ t false true).1.tallies = p :: U.tallies ∧
          p.kind = .voter := ⟨_, rfl, rfl⟩
      rw [hp, hx, ← List.singleton_append, ← List.append_assoc, List.length_append,
        Nat.add_sub_cancel, List.take_left] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (TallyKind.noConfusion (hpk.symm.trans hk))
      · exact (hxs q hq hk).elim
    · intro q hq hk
      dsimp only at hq
      rw [hx, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
      exact (hxs q hq hk).elim
  · simp

/-- Replay an optimistic tally from the exact input of the logged AC call.
Tally membership alone does not certify that selection succeeded. -/
private theorem optimistic_tally_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .optimistic) :
    let sp := Family.params (Reads.atCut r y j)
    let t := evtTime r j
    let Φ := eraseFrame ℓ.frame
    ∃ U, OptimisticInput e ℓ t U ∧
      q = ⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
  classical
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
  dsimp only
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  have inner {em : AC.Em sp} {a : HeadVote sp.n} (hem : em ∈ ℓ.emits) (ha : em.msg = .head a) :
      OptimisticInput e ℓ t (AC.receive sp em.readPoint t em.msg) :=
    Or.inl ⟨em, hem, a, ha, rfl⟩
  have emit {R : State sp.n × List (AC.Em sp)} (h : R = (e.acPost, ℓ.emits))
      {em : AC.Em sp} (hem : em ∈ R.2) : em ∈ ℓ.emits := by
    rw [h] at hem
    exact hem
  cases hc : ℓ.call with
  | message m =>
    let U := AC.receive sp A t m
    have hU : U.tallies = A.tallies := by
      cases m <;> simp only [U, AC.receive] <;> (try split) <;> rfl
    rw [hc] at hr
    have h : AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self = (e.acPost, ℓ.emits) := hr
    rw [← congrArg (fun z => z.1.tallies) h] at hq
    obtain ⟨B, rfl | ⟨em, hem, a, ha, rfl⟩, hB⟩ := inbound_optimistic_tally A U Φ t self hU q hq hk
    · exact ⟨U, Or.inr (Or.inl ⟨m, hc, rfl⟩), hB⟩
    · exact ⟨_, inner (emit h hem) ha, hB⟩
  | block B =>
    let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = (eraseBlock B).root then A else
      {A with blocks := (eraseBlock B, t) :: A.blocks}
    have hU : U.tallies = A.tallies := by dsimp only [U]; split <;> rfl
    rw [hc] at hr
    have h : AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self = (e.acPost, ℓ.emits) := hr
    rw [← congrArg (fun z => z.1.tallies) h] at hq
    obtain ⟨W, rfl | ⟨em, hem, a, ha, rfl⟩, hW⟩ := inbound_optimistic_tally A U Φ t self hU q hq hk
    · exact ⟨U, Or.inr (Or.inr ⟨B, hc, rfl⟩), hW⟩
    · exact ⟨_, inner (emit h hem) ha, hW⟩
  | tick =>
    rw [hc] at hr
    have h : AC.tick sp A Φ t self = (e.acPost, ℓ.emits) := hr
    rw [← congrArg (fun z => z.1.tallies) h] at hq
    obtain ⟨em, hem, a, ha, hq⟩ := tick_optimistic_tally A Φ t self q hq hk
    exact ⟨_, inner (emit h hem) ha, hq⟩
  | restart | toFG =>
    rw [hc] at hr
    have h : e.acPost.tallies = e.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
    rw [h, Nat.sub_self, List.take_zero] at hq
    cases hq
  | proposal =>
    rw [hc] at hr
    rw [← congrArg (fun z => z.1.tallies) hr] at hq
    change q ∈ (AC.proposal sp A Φ t).1.tallies.take
      ((AC.proposal sp A Φ t).1.tallies.length - A.tallies.length) at hq
    unfold AC.proposal at hq
    dsimp only at hq
    split at hq
    · change q ∈ A.tallies.take (A.tallies.length - A.tallies.length) at hq
      rw [Nat.sub_self, List.take_zero] at hq
      cases hq
    · change q ∈ (AC.walk sp A Φ t true).1.tallies.take
        ((AC.walk sp A Φ t true).1.tallies.length - A.tallies.length) at hq
      obtain ⟨p, hp, hpk⟩ : ∃ p, (AC.walk sp A Φ t true).1.tallies = p :: A.tallies ∧
          p.kind = .proposer := ⟨_, rfl, rfl⟩
      rw [hp, ← List.singleton_append, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
      obtain rfl := List.mem_singleton.mp hq
      exact (TallyKind.noConfusion (hpk.symm.trans hk))

/-- Unlike the tally-based writer witness, this dichotomy keeps the actual successful
selection after the emitted HEAD, or the pre-attempt ancestor of the lock. -/
private theorem tryHead_lock_writer {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x)
    {l : Lock} (hl : l ∈ (AC.tryHead sp A Φ t self).1.locks) :
    (∃ k ∈ A.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
      ∃ em ∈ (AC.tryHead sp A Φ t self).2, ∃ a, em.msg = .head a ∧ l.slot = sp.slot t ∧
        let U := AC.receive sp em.readPoint t em.msg
        Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some l.target := by
  have hw (k : Lock) (hk : k ∈ (AC.walk sp A Φ t false).1.locks) :
      ∃ k₀ ∈ A.locks, k₀.slot = k.slot ∧ Extends Φ k.target k₀.target := by
    rw [AC.walk_locks] at hk
    obtain ⟨live, hlive, hs₁, _, _, heq, hmove⟩ := AC.unlock_locks hk
    obtain ⟨old, hold, _, _, hs₂, _, _, _, hdown⟩ := AC.mem_live hlive
    refine ⟨old, hold, (hs₁.trans hs₂).symm, Relation.ReflTransGen.trans ?_ hdown⟩
    by_cases h : sp.slot t - 1 ≤ live.slot
    · rw [heq h]
    · rcases hmove (Nat.lt_of_not_ge h) with he | ⟨x, he, _, hx, _⟩
      · rw [he]
        exact hF _ (AC.live_root hlive)
      · exact he.symm ▸ hx
  revert hl
  unfold AC.tryHead
  dsimp only
  split
  · exact fun hl => Or.inl ⟨l, hl, rfl, .refl⟩
  generalize AC.walk sp A Φ t false = w at hw ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw ⊢
  split
  · exact fun hl => Or.inl ⟨l, hl, rfl, .refl⟩
  split
  · exact fun hl => Or.inl (hw l hl)
  intro hl
  have recv (R : State sp.n) (a : HeadVote sp.n) :
      (AC.receive sp R t (.head a)).locks = R.locks := rfl
  rcases AC.optimistic_locks hl with hl | hl | ⟨hls, hsel⟩
  · rw [recv] at hl
    exact Or.inl (hw l hl)
  · obtain ⟨k, hk, _, _, hks, _, _, _, hkDown⟩ := AC.mem_live hl
    rw [recv] at hk
    obtain ⟨old, hold, hos, hdown⟩ := hw k hk
    exact Or.inl ⟨old, hold, hos.trans hks.symm, hkDown.trans hdown⟩
  · exact Or.inr ⟨_, List.mem_singleton_self _, _, rfl, hls, hsel⟩

/-- The regular call's sole new tally is the one read by both lock writes. -/
private theorem regular_lock_writer {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ q, (AC.regular sp A Φ t s).tallies = q :: A.tallies ∧ q.kind = .regular ∧
      ∀ l ∈ (AC.regular sp A Φ t s).locks,
        (∃ k ∈ A.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
          l.slot = q.slot ∧ ∃ x, Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
            Extends Φ l.target x := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact ⟨_, rfl, rfl, fun l h => Or.inl ⟨l, h, rfl, .refl⟩⟩
  · rename_i x hx
    refine ⟨⟨.regular, Φ, t, s, {A.headView Φ s ⊤ with
      support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩,
      ?_, rfl, ?_⟩
    · simp only [AC.record]; split_ifs <;> rfl
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl <;>
          simp only [Option.mem_toList, Option.map_eq_some_iff] at hl <;>
          obtain ⟨z, hz, rfl⟩ := hl <;>
          exact Or.inr ⟨rfl, x, hx, (Confirmation.deepest_spec hz).1.1.2.2.1⟩
      · obtain ⟨k, hk, _, _, hks, _, _, _, h⟩ := AC.mem_live hl
        exact Or.inl ⟨k, hk, hks.symm, h⟩

private theorem tick_lock_writer {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x) :
    let R := AC.tick sp A Φ t self
    ∀ l ∈ R.1.locks, (∃ k ∈ A.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
      (∃ em ∈ R.2, ∃ a, em.msg = .head a ∧ l.slot = sp.slot t ∧
        let U := AC.receive sp em.readPoint t em.msg
        Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some l.target) ∨
      ∃ q ∈ R.1.tallies.take (R.1.tallies.length - A.tallies.length), q.kind = .regular ∧
        l.slot = q.slot ∧ ∃ x, Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
          Extends Φ l.target x := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact fun l hl => Or.inl ⟨l, hl, rfl, .refl⟩
  split
  · intro l hl
    exact (tryHead_lock_writer A Φ t self hF hl).imp_right Or.inl
  split
  · have hU : ∀ l ∈ (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).locks,
        (∃ k ∈ A.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
          ∃ q, (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).tallies =
            q :: A.tallies ∧ q.kind = .regular ∧ l.slot = q.slot ∧
            ∃ x, Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
              Extends Φ l.target x := by
      split
      · exact fun l hl => Or.inl ⟨l, hl, rfl, .refl⟩
      · obtain ⟨q, hq, hk, hw⟩ := regular_lock_writer A Φ t (sp.slot t - 1)
        intro l hl
        exact (hw l hl).imp_right fun ⟨hs, h⟩ => ⟨q, hq, hk, hs, h⟩
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · intro l hl
      change l ∈ U.locks at hl
      rcases hU l hl with h | ⟨q, hq, hk, hs, hw⟩
      · exact Or.inl h
      · refine Or.inr (Or.inr ⟨q, ?_, hk, hs, hw⟩)
        change q ∈ (AC.walk sp U Φ t false true).1.tallies.take
          ((AC.walk sp U Φ t false true).1.tallies.length - A.tallies.length)
        have ht : ∃ w, (AC.walk sp U Φ t false true).1.tallies = w :: U.tallies := ⟨_, rfl⟩
        obtain ⟨w, hw⟩ := ht
        rw [hw, hq]
        change q ∈ ([w, q] ++ A.tallies).take (([w, q] ++ A.tallies).length - A.tallies.length)
        rw [List.length_append, Nat.add_sub_cancel, List.take_left]
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · intro l hl
      rcases hU l hl with h | ⟨q, hq, hk, hs, hw⟩
      · exact Or.inl h
      · refine Or.inr (Or.inr ⟨q, ?_, hk, hs, hw⟩)
        change q ∈ U.tallies.take (U.tallies.length - A.tallies.length)
        rw [hq, ← List.singleton_append, List.length_append, Nat.add_sub_cancel, List.take_left]
        exact List.mem_singleton_self _
  · exact fun l hl => Or.inl ⟨l, hl, rfl, .refl⟩

/-- `lock_writer_at_call` keeping the lock's slot: a moved lock keeps it, and a written lock's
slot is its confirmation's. -/
private theorem lock_writer_at_call_slotted (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {l : Lock} (hl : l ∈ e.acPost.locks) :
    let Φ := eraseFrame ℓ.frame
    (∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x) →
    (∃ k ∈ e.acPre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
      ∃ x, SlottedConfirmation r y j p l.slot x ∧ Extends Φ l.target x := by
  classical
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
  dsimp only
  intro hF
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  have opt {U : State sp.n} {x : Node} {m : Nat} (hm : m = sp.slot t)
      (hu : OptimisticInput e ℓ t U)
      (hs : Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) : SlottedConfirmation r y j p m x :=
    slottedConfirmation_iff.mpr ⟨e, he, ℓ, hℓ, Or.inr ⟨hm, U, hu, hs⟩⟩
  have inner {R : State sp.n × List (AC.Em sp)} (h : R = (e.acPost, ℓ.emits))
      (hw : ∃ em ∈ R.2, ∃ a, em.msg = .head a ∧ l.slot = sp.slot t ∧
        let U := AC.receive sp em.readPoint t em.msg
        Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some l.target) :
      SlottedConfirmation r y j p l.slot l.target := by
    rw [h] at hw
    obtain ⟨em, hem, a, ha, hls, hs⟩ := hw
    exact opt hls (Or.inl ⟨em, hem, a, ha, rfl⟩) hs
  have inbound (U : State sp.n) (hu : OptimisticInput e ℓ t U) (huL : U.locks = A.locks)
      (h : AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self = (e.acPost, ℓ.emits)) :
      (∃ k ∈ e.acPre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
        ∃ x, SlottedConfirmation r y j p l.slot x ∧ Extends Φ l.target x := by
    rw [← congrArg (fun z => z.1.locks) h] at hl
    rcases tryHead_lock_writer _ Φ t self hF hl with ⟨k, hk, hks, hdown⟩ | hw
    · rcases AC.optimistic_locks hk with hk | hk | ⟨hkt, hs⟩
      · exact Or.inl ⟨k, huL ▸ hk, hks, hdown⟩
      · obtain ⟨old, ho, _, _, hos, _, _, _, hko⟩ := AC.mem_live hk
        exact Or.inl ⟨old, huL ▸ ho, hos.symm.trans hks, hdown.trans hko⟩
      · exact Or.inr ⟨k.target, opt (hks.symm.trans hkt) hu hs, hdown⟩
    · exact Or.inr ⟨l.target, inner h hw, .refl⟩
  cases hc : ℓ.call with
  | message m =>
    rw [hc] at hr
    exact inbound (AC.receive sp A t m) (Or.inr (Or.inl ⟨m, hc, rfl⟩))
      (by cases m <;> simp only [AC.receive] <;> (try split) <;> rfl) hr
  | block B =>
    rw [hc] at hr
    apply inbound _ (Or.inr (Or.inr ⟨B, hc, rfl⟩)) _ hr
    split <;> rfl
  | tick =>
    rw [hc] at hr
    have h : AC.tick sp A Φ t self = (e.acPost, ℓ.emits) := hr
    rw [← congrArg (fun z => z.1.locks) h] at hl
    rcases tick_lock_writer A Φ t self hF l hl with hw | hw | ⟨q, hq, hk, hlq, x, hx, hdown⟩
    · exact Or.inl hw
    · exact Or.inr ⟨l.target, inner h hw, .refl⟩
    · rw [h] at hq
      exact Or.inr ⟨x, SlottedConfirmation.of_regular he hℓ hq hk hlq.symm hx, hdown⟩
  | restart | toFG =>
    rw [hc] at hr
    have h : e.acPost.locks = e.acPre.locks := (congrArg (fun z => z.1.locks) hr).symm
    exact Or.inl ⟨l, h ▸ hl, rfl, .refl⟩
  | proposal =>
    rw [hc] at hr
    have hp : (AC.proposal sp A Φ t).1.locks = e.acPost.locks := congrArg (fun z => z.1.locks) hr
    have h : (AC.proposal sp A Φ t).1.locks = e.acPre.locks := by
      unfold AC.proposal
      dsimp only
      split <;> rfl
    rw [hp] at h
    exact Or.inl ⟨l, h ▸ hl, rfl, .refl⟩

/-- A logged lock either moves down from its entry pre-state or has an actual
confirmation at the same entry, below which its target lies. -/
theorem lock_writer_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {l : Lock} (hl : l ∈ e.acPost.locks) :
    let Φ := eraseFrame ℓ.frame
    (∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x) →
    (∃ k ∈ e.acPre.locks, Extends Φ l.target k.target) ∨
      ∃ x, ConfirmedEvent r y j p x ∧ Extends Φ l.target x := fun hF =>
  (lock_writer_at_call_slotted hv he hℓ hl hF).imp (fun ⟨k, hk, _, h⟩ => ⟨k, hk, h⟩)
    fun ⟨x, hx, h⟩ => ⟨x, confirmedEvent_iff_exists_slot.mpr ⟨_, hx⟩, h⟩

private theorem supporter_admitted_early (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {q₁ : Tally (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hq₁ : q₁ ∈ Reads.talliesAt r x i)
    (hi : i < r.2.events.length) (hk₁ : q₁.kind = .regular ∨ q₁.kind = .optimistic)
    {a : HeadVote (Fintype.card V)} (ha : a ∈ q₁.heads.support) :
    a.slot = q₁.slot ∧ ∃ k, SendOrAdmitAt r x k (.head a) ∧
      r.2.point.HonestAt x (evtTime r k) ∧ 0 ≤ evtTime r k ∧
      evtTime r k < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := by
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨u, hau, has, hEarly⟩ : ∃ u, (a, u) ∈ (Reads.atCut r x (i + 1)).node.ac.heads ∧
      a.slot = q₁.slot ∧ u < 4 * r.1.ΔAC * q₁.slot + 2 * r.1.ΔAC := by
    rcases hk₁ with hr | ho
    · obtain ⟨_, _, _, _, _, hreg, _, hpool, _⟩ := Family.regular_event hv x hq₁ hr
      obtain ⟨u, hu, hau, has⟩ := (AC.regTally_iff.mp hreg).2.2.2.1 a ha
      exact ⟨u, hpool _ hau, has, hu⟩
    · obtain ⟨_, hlt, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv x hq₁ ho)
      obtain ⟨u, hau, has⟩ := hpool a ha
      obtain ⟨k, hk, _, hku⟩ := pool_head_admitted hv hau
      have hkt : evtTime r k ≤ evtTime r i :=
        laws.cutTime_mono (k + 1) (i + 1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp hk)) hi
      have hqt := (tally_frame_retained r.2 hv x i hi q₁ hq₁).1
      change q₁.time = evtTime r i at hqt
      exact ⟨u, hau, has, (hku ▸ hkt).trans_lt (hqt ▸ hlt)⟩
  obtain ⟨k, hki, hak, hku⟩ := pool_head_admitted hv hau
  have hle := Nat.lt_succ_iff.mp hki
  have hkt := laws.cutTime_mono (k + 1) (i + 1) (Nat.succ_le_succ hle) hi
  have hk0 : 0 ≤ evtTime r k :=
    laws.cutTime_zero ▸ laws.cutTime_mono 0 (k + 1) (Nat.zero_le _) (hle.trans_lt hi)
  have hh : r.2.point.HonestAt x (evtTime r k) := fun hf => hx (r.2.faultyAt_mono hkt hf)
  exact ⟨has, k, hak, hh, hk0, by rwa [hku, has]⟩

/-- A read's positive name either has an exact frozen receipt in the actual voter
pool or is backed by a conflicting pair in its view. -/
theorem supporter_receipt_at_nextSlot (hv : (epbsSystem ep V).Valid r)
    {stop : Time} (svc : ACServiceBefore r stop) {x : V} {i j : Nat}
    {Q q : Tally (Fintype.card V)} {c a : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r x i) (hi : i < r.2.events.length)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hk : Q.kind = .regular ∨ Q.kind = .optimistic)
    (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j) (hqc : q.emittedHead = some c)
    (hc : r.2.point.HonestAt (r.2.key c.signer) q.time) (hs : c.slot = Q.slot + 1)
    (hjb : evtTime r j ≤ stop) (ha : a ∈ Q.heads.support) :
    let y := r.2.key c.signer
    let sp := Family.params (Reads.atCut r y j)
    ∃ W, q.heads = AC.views sp W q.frame q.time false ∧ a.slot = sp.slot q.time - 1 ∧
      ((a ∈ q.heads.held ∧ (∃ t < Goldilocks.AC.freeze sp (sp.slot q.time), (a, t) ∈ W.heads) ∧
        (Reads.atCut r y j).node.ac.blocks ⊆ W.blocks ∧
        ∃ (p : Nat) (e : LogEntry sp) (ℓ : Goldilocks.ACLabel (epbsAC sp)),
          (eventLog r y j)[p]? = some e ∧ e.cut = .ac ℓ ∧ q.frame = eraseFrame ℓ.frame ∧
          AC.joined sp e.acPre (evtTime r j) ∧ q ∈ tallyDelta e ∧ e.acPre.envelopes ⊆ W.envelopes) ∨
        ∃ b ∈ q.heads.held, ∃ d ∈ q.heads.held, b ≠ d ∧
          b.signer = a.signer ∧ d.signer = a.signer ∧ b.slot = a.slot ∧ d.slot = a.slot) := by
  obtain ⟨has, k, hkSend, hkHon, hk0, hkEarly⟩ := supporter_admitted_early hv hx hQ hi hk ha
  obtain ⟨W, hview, _, hret, hblocks, hentry⟩ := nextSlot_voter_pool hv svc hq hqc hc
  have hl : c.slot = a.slot + 1 := by omega
  obtain ⟨hqslot, hfreeze, _⟩ := cast_times hv hq hqc (by omega)
  let sp := Family.params (Reads.atCut r (r.2.key c.signer) j)
  change sp.slot q.time = c.slot at hqslot
  have hprev : sp.slot q.time - 1 = a.slot := by rw [hqslot, hl, Nat.add_sub_cancel]
  rw [hl, Nat.add_sub_cancel] at hfreeze
  have held {b : HeadVote (Fintype.card V)} (hb : b.slot = a.slot)
      (hm : b ∈ (W.heads.filter fun z => decide
        (z.2 < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)).map Prod.fst) : b ∈ q.heads.held := by
    obtain ⟨⟨v, t⟩, hpool, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hpool, ht⟩ := List.mem_filter.mp hpool
    have hne : sp.slot q.time ≠ 0 := by omega
    have hs' : v.slot = sp.slot q.time - 1 := hb.trans hprev.symm
    rw [hview]
    have hf : t < Goldilocks.AC.freeze sp (sp.slot q.time) :=
      hfreeze.symm ▸ of_decide_eq_true ht
    have hbase : v ∈ (W.headView q.frame (sp.slot q.time - 1)
        (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)))).held := by
      unfold State.headView Pool.read
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨(v, t), ⟨hpool, decide_eq_true ⟨hs',
        WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hf)⟩⟩, rfl⟩
    change v ∈ (AC.views sp W q.frame q.time false).held
    unfold AC.views
    simp only [hne, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    exact (AC.merge_base _ _ _ _ _).1 hbase
  have hcounts := hret hjb a x k hkSend hkHon hk0 hkEarly hl
  refine ⟨W, hview, hprev.symm, ?_⟩
  rcases hcounts with h | ⟨b, hb, d, hd, hbd, hbs, hds, hbk, hdk⟩
  · refine Or.inl ⟨held rfl h, ?_, hblocks, hentry⟩
    obtain ⟨⟨v, t⟩, hpool, rfl⟩ := List.mem_map.mp h
    obtain ⟨hpool, ht⟩ := List.mem_filter.mp hpool
    exact ⟨t, hfreeze.symm ▸ of_decide_eq_true ht, hpool⟩
  · exact Or.inr ⟨b, held hbs hb, d, held hds hd, hbd, hbk, hdk, hbs, hds⟩

/-- A regular or optimistic positive ballot is represented in the actual next-slot
voter view, even when the confirmation itself occurs after that view was read. -/
theorem supporter_relay_to_nextSlot (hv : (epbsSystem ep V).Valid r)
    {stop : Time} (svc : ACServiceBefore r stop) {x : V} {i j : Nat}
    {Q q : Tally (Fintype.card V)} {c a : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r x i) (hi : i < r.2.events.length)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hk : Q.kind = .regular ∨ Q.kind = .optimistic)
    (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j) (hqc : q.emittedHead = some c)
    (hc : r.2.point.HonestAt (r.2.key c.signer) q.time) (hs : c.slot = Q.slot + 1)
    (hjb : evtTime r j ≤ stop) (ha : a ∈ Q.heads.support) : HoldsOrEquivocates q.heads a := by
  obtain ⟨_, _, _, ⟨h, _⟩ | ⟨b, hb, d, hd, hbd, hbk, hdk, hbs, hds⟩⟩ :=
    supporter_receipt_at_nextSlot hv svc hQ hi hx hk hq hqc hc hs hjb ha
  · exact holdsOrEquivocates_iff.mpr (Or.inl h)
  apply holdsOrEquivocates_iff.mpr
  by_cases h : a ∈ q.heads.held
  · exact Or.inl h
  exact Or.inr ⟨b, hb, d, hd, hbd, fun e => h (e ▸ hb), fun e => h (e ▸ hd), hbk, hdk, hbs, hds⟩

/-- Every name held by the successor cast is represented in the regular view of
its predecessor slot, including names backed by two distinct pool entries. -/
theorem nextSlot_held_relay_to_regular (hv : (epbsSystem ep V).Valid r)
    {stop : Time} (svc : ACServiceBefore r stop) {x : V} {i j : Nat}
    {Q q : Tally (Fintype.card V)} {c a : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r x i) (hx : r.2.point.HonestAt x (evtTime r i))
    (hk : Q.kind = .regular) (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqc : q.emittedHead = some c) (hc : r.2.point.HonestAt (r.2.key c.signer) q.time)
    (hs : c.slot = Q.slot + 1) (hib : evtTime r i ≤ stop)
    (ha : a ∈ q.heads.held) : HoldsOrEquivocates Q.heads a := by
  obtain ⟨W, hview, hW, _⟩ := nextSlot_voter_pool hv svc hq hqc hc
  rw [hview] at ha
  obtain ⟨has, ha⟩ := AC.views_held_counts ha
  obtain ⟨hslots, _, _⟩ := cast_times hv hq hqc (by omega)
  rw [hslots, hs, Nat.add_sub_cancel] at has
  obtain ⟨p, e, he, hdelta⟩ := (mem_talliesAt_iff hv).mp hQ
  obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he hdelta
  have hQ' := tallyDelta_eq e ▸ hdelta
  obtain ⟨_, htime, hreg⟩ := regular_tally_at_call hv he hcut hQ' hk
  have hiTime := htime.symm.trans (AC.regTally_iff.mp hreg).1
  change evtTime r i = 4 * r.1.ΔAC * ((Q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at hiTime
  push_cast at hiTime
  have hr := regular_restart_bound_at_call hv he hcut hQ' hk
  obtain ⟨hSend, hjTime, _, hjBound⟩ := head_cast_sends hv hq hqc
  rw [hs] at hjBound
  push_cast at hjBound
  have hj := hSend.2.1
  have hi : i < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have relay {b : HeadVote (Fintype.card V)} (hbs : b.slot = a.slot)
      (hb : b ∈ W.heads.map Prod.fst) : HoldsOrEquivocates Q.heads b := by
    obtain ⟨⟨B, t⟩, hpool, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, hkPool, ha, _⟩ := pool_head_admitted hv (hW hpool)
    have hkj := Nat.lt_succ_iff.mp hkPool
    have ht := laws.cutTime_mono (k + 1) (j + 1) (Nat.succ_le_succ hkj) hj
    have ht0 := laws.cutTime_zero ▸ laws.cutTime_mono 0 (k + 1) (Nat.zero_le _) (hkj.trans_lt hj)
    have hh : r.2.point.HonestAt (r.2.key c.signer) (evtTime r k) :=
      fun h => (hjTime ▸ hc) (r.2.faultyAt_mono ht h)
    have hdeadline := Family.deadline_le (τ := evtTime r k) (δ := r.1.ΔAC) hr
    have hm : max (evtTime r k) (4 * r.1.ΔAC * Q.slot) ≤
        4 * r.1.ΔAC * Q.slot + 5 * r.1.ΔAC :=
      max_le (by change evtTime r k ≤ evtTime r j at ht; linarith)
        (by linarith [r.1.ΔAC_pos])
    have hd : deadline r x i (evtTime r k) r.1.ΔAC ≤ evtTime r i := by linarith
    exact holdsOrEquivocates_iff.mpr (regular_relay_at_call hv svc hh ha ht0 hx he hcut
      (hd.trans hib) hd hQ' hk (hbs.trans has))
  rcases ha with ha | ⟨b, hb, d, hd, hbd, hbs, hds, hbk, hdk⟩
  · exact relay rfl ha
  apply holdsOrEquivocates_iff.mpr
  by_cases h : a ∈ Q.heads.held
  · exact Or.inl h
  right
  rcases holdsOrEquivocates_iff.mp (relay hbs hb) with hb' |
    ⟨u, hu, v, hv', huv, _, _, huk, hvk, hus, hvs⟩
  · rcases holdsOrEquivocates_iff.mp (relay hds hd) with hd' |
      ⟨u, hu, v, hv', huv, _, _, huk, hvk, hus, hvs⟩
    · exact ⟨b, hb', d, hd', hbd, fun e => h (e ▸ hb'), fun e => h (e ▸ hd'), hbk, hdk, hbs, hds⟩
    · exact ⟨u, hu, v, hv', huv, fun e => h (e ▸ hu), fun e => h (e ▸ hv'),
        huk.trans hdk, hvk.trans hdk, hus.trans hds, hvs.trans hds⟩
  · exact ⟨u, hu, v, hv', huv, fun e => h (e ▸ hu), fun e => h (e ▸ hv'),
      huk.trans hbk, hvk.trans hbk, hus.trans hbs, hvs.trans hbs⟩

/-- Reuse an honest read's supporter admission time at a regular read of the same slot.
The destination need not have written a lock. -/
private theorem supporter_relay_at_regular_call (hv : (epbsSystem ep V).Valid r)
    {x y : V} {i j p : Nat} {q₁ q₂ : Tally (Fintype.card V)} {b : Time}
    (svc : ACServiceBefore r b) (hx : r.2.point.HonestAt x (evtTime r i))
    (hy : r.2.point.HonestAt y (evtTime r j)) (hq₁ : q₁ ∈ Reads.talliesAt r x i)
    (hi : i < r.2.events.length) (hk₁ : q₁.kind = .regular ∨ q₁.kind = .optimistic)
    (hk₂ : q₂.kind = .regular) (hs : q₁.slot = q₂.slot)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    (hq₂ : q₂ ∈ tallyDelta e) (hb : evtTime r j ≤ b)
    {a : HeadVote (Fintype.card V)} (ha : a ∈ q₁.heads.support) :
    HoldsOrEquivocates q₂.heads a := by
  obtain ⟨has, k, hak, hh, hk0, hEarly⟩ := supporter_admitted_early hv hx hq₁ hi hk₁ ha
  exact holdsOrEquivocates_iff.mpr (regular_early_relay_at_call hv svc hh hak hk0 hy he hℓ
    (tallyDelta_eq e ▸ hq₂) hk₂ (has.trans hs) hb ((has.trans hs) ▸ hEarly))

/-- Neither of two regular confirmations of the same slot needs to write a lock to agree. -/
private theorem sleepy_regular_reads_comparable (clean : CleanRun r) {b : Time}
    (svc : ACServiceBefore r b) {v₁ v₂ : V} {i₁ i₂ s : Nat}
    {q₁ q₂ : Tally (Fintype.card V)} {x₁ x₂ : Node}
    (h₁ : RegularRead r v₁ i₁ q₁ s x₁) (h₂ : RegularRead r v₂ i₂ q₂ s x₂)
    (ht₁ : evtTime r i₁ ≤ b) (ht₂ : evtTime r i₂ ≤ b) : NodesComparable r x₁ x₂ := by
  have relay {v w : V} {i j : Nat} {q p : Tally (Fintype.card V)} {x z : Node}
      (hr : RegularRead r v i q s x) (hd : RegularRead r w j p s z) (ht : evtTime r j ≤ b) :
      ∀ a ∈ q.heads.support, HoldsOrEquivocates p.heads a := by
    obtain ⟨hi, hv, hq, hk, hs, _⟩ := regularRead_iff.mp hr
    obtain ⟨_, hw, hp, hk', hs', _⟩ := regularRead_iff.mp hd
    obtain ⟨k, e, he, htally⟩ := (mem_talliesAt_iff clean.1).mp hp
    obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he htally
    intro a ha
    exact supporter_relay_at_regular_call clean.1 svc hv hw hq hi (Or.inl hk) hk'
      (hs.trans hs'.symm) he hcut htally ht ha
  exact regularReads_comparable clean.1 clean.2 h₁ h₂ (relay h₁ h₂ ht₂) (relay h₂ h₁ ht₁)

/-- Same-slot regular successes agree at their actual calls, even if vetoed. -/
private theorem sleepy_regular_calls_compatible (clean : CleanRun r) {b : Time}
    (svc : ACServiceBefore r b) {v₁ v₂ : V} {i₁ i₂ p₁ p₂ s : Nat}
    {e₁ : LogEntry (Family.params (Reads.atCut r v₁ i₁))}
    {e₂ : LogEntry (Family.params (Reads.atCut r v₂ i₂))}
    (he₁ : (eventLog r v₁ i₁)[p₁]? = some e₁) (he₂ : (eventLog r v₂ i₂)[p₂]? = some e₂)
    {q₁ q₂ : Tally (Fintype.card V)} {x₁ x₂ : Node}
    (hq₁ : q₁ ∈ tallyDelta e₁) (hq₂ : q₂ ∈ tallyDelta e₂)
    (hk₁ : q₁.kind = .regular) (hk₂ : q₂.kind = .regular)
    (hs₁ : q₁.slot = s) (hs₂ : q₂.slot = s)
    (hx₁ : Confirmation.getConfirmation q₁.frame s q₁.heads = some x₁)
    (hx₂ : Confirmation.getConfirmation q₂.frame s q₂.heads = some x₂)
    (hh₁ : r.2.point.HonestAt v₁ (evtTime r i₁)) (hh₂ : r.2.point.HonestAt v₂ (evtTime r i₂))
    (ht₁ : evtTime r i₁ ≤ b) (ht₂ : evtTime r i₂ ≤ b) : CompatibleNodes r x₁ x₂ := by
  have read {v : V} {i p : Nat} {e : LogEntry (Family.params (Reads.atCut r v i))}
      (he : (eventLog r v i)[p]? = some e) {q : Tally (Fintype.card V)} {x : Node}
      (hq : q ∈ tallyDelta e) (hk : q.kind = .regular) (hs : q.slot = s)
      (hh : r.2.point.HonestAt v (evtTime r i))
      (hx : Confirmation.getConfirmation q.frame s q.heads = some x) : RegularRead r v i q s x := by
    have hi : i < r.2.events.length := by
      by_contra! h
      simp [eventLog, List.getElem?_eq_none h] at he
    exact regularRead_iff.mpr ⟨hi, hh, (mem_talliesAt_iff clean.1).mpr ⟨p, e, he, hq⟩, hk, hs, hx⟩
  exact nodesComparable_iff.mp (sleepy_regular_reads_comparable clean svc
    (read he₁ hq₁ hk₁ hs₁ hh₁ hx₁) (read he₂ hq₂ hk₂ hs₂ hh₂ hx₂) ht₁ ht₂)

/-- Recover the emitting call, not just the event, from a recorded HEAD tally. -/
theorem honestHeadAt_of_recorded (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) : ∃ p, HonestHeadAt r y j p a := by
  obtain ⟨ev, hev, ht⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have htime : evtTime r j = q.time := by
    simpa only [evtTime, Model.Run.cutTime, hev] using ht
  obtain ⟨p, e, he, hdelta⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he hdelta
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hcut
  have hnr : ℓ.call ≠ .restart := by
    intro h
    rw [h] at hr
    have ht' : e.acPost.tallies = e.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
    rw [tallyDelta_eq, ht', Nat.sub_self, List.take_zero] at hdelta
    cases hdelta
  obtain ⟨_, qs, hqs, hcast⟩ := AC.tallies_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hqs
  rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hdelta
  have hem := (hcast q hdelta a ha).1
  rw [hr] at hem
  exact ⟨p, honestHeadAt_iff.mpr ⟨hj, htime ▸ hy, e, he, ℓ, hcut, hem⟩⟩

/-- The exact optimistic view is available for run-level counting. The quorum comes
from successful selection, not from recording that the call attempted optimism. -/
theorem optimistic_quorum_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} {x : Node} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ q ∈ Reads.talliesAt r y j, q ∈ tallyDelta e ∧ q.kind = .optimistic ∧
      q.frame = eraseFrame ℓ.frame ∧ q.time = evtTime r j ∧ q.slot = sp.slot (evtTime r j) ∧
      q.heads = U.headView q.frame q.slot ⊤ ∧
      Confirmation.Candidate q.frame q.slot x ∧
      3 * sp.committeeSize ≤ 4 * (Confirmation.actual q.frame {q.heads with held := q.heads.support}
        x).card := by
  classical
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let q : Tally sp.n :=
    ⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩
  have hq : q ∈ tallyDelta e := by
    rw [tallyDelta_eq]
    exact selection_tally_at_call hv he hℓ hu hs
  refine ⟨q, (mem_talliesAt_iff hv).mpr ⟨p, e, he, hq⟩, hq, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t) q.heads =
    some x at hs
  simp only [Confirmation.optimisticSelect] at hs
  split at hs
  · have h := (Confirmation.deepest_spec hs).1
    exact ⟨h.1, h.2.2⟩
  · contradiction

open Classical in
/-- A successful optimistic call supplies the indexed tally and the actual supporting
ballots at the call's own time, covered by the two-Δ fault budget. -/
private theorem sleepy_optimistic_support_input (hv : (epbsSystem ep V).Valid r)
    (budget : OptimisticCommitteeBudget r) {y : V} {j p s : Nat} {x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : s = (Family.params (Reads.atCut r y j)).slot (evtTime r j))
    (hx : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    ∃ (q : Tally (Fintype.card V)) (S : Finset (HeadVote (Fintype.card V))),
      j < r.2.events.length ∧ q ∈ Reads.talliesAt r y j ∧ q.kind = .optimistic ∧ q.slot = s ∧
      2 * ((r.2.sel (.c1 q.slot)).filter (fun k =>
        ¬ r.2.point.HonestAt (r.2.key k) (evtTime r j))).card < min (Fintype.card V) ep.headSeats ∧
      3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card ∧
      (∀ a ∈ S, a ∈ q.heads.support ∧ Extends q.frame x a.target) := by
  classical
  have hj : j < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he
  obtain ⟨q, hq, _, hk, _, _, hqs, _, _, hquorum⟩ := optimistic_quorum_at_call hv he hℓ hu hx
  have hslot := hqs.trans hs.symm
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hsel
  let S := q.heads.support.filter fun a => Extends q.frame x a.target ∧
    ∃ B ∈ q.frame.tree, B.root = a.target.root
  change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card at hquorum
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hsel]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have htime : evtTime r j < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    simp only [Confirmation.optimisticSelect] at hx
    split at hx
    · rename_i hgate
      rw [hs]
      exact hgate.2.2
    · contradiction
  have hh := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) hj
  have hF := budget s (evtTime r j) (optimisticSlotStart hv hj hs) hh htime.le hne
  exact ⟨q, S, hj, hq, hk, hslot, hslot ▸ hF, hquorum,
    fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩⟩

/-- The native regular view holds votes from the pre-event pool, all of its own slot. -/
private theorem regular_held_pooled (hv : (epbsSystem ep V).Valid r)
    {w : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r w j) (hk : q.kind = .regular) (ha : a ∈ q.heads.held) :
    ∃ u, (a, u) ∈ (Reads.atCut r w j).node.ac.heads ∧ a.slot = q.slot := by
  obtain ⟨t, s, _, _, _, _, rfl⟩ := regularTally_native (y := w) (i := j)
    ((mem_talliesAt_iff hv).trans (by simp only [tallyDelta_eq]))
    (fun {e} he {ℓ} hℓ => eventLog_ac_step r hv he hℓ) hq hk
  exact AC.mem_headView_held (Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r w j).node)) ha

private theorem regular_participants_seated (hv : (epbsSystem ep V).Valid r)
    {w : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r w j) (hk : q.kind = .regular) :
    q.heads.participants ⊆ r.2.sel (.c1 q.slot) := by
  classical
  intro k h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨u, hu, hs⟩ := regular_held_pooled hv hq hk ha
  have hseat := (Compat.seated_iff.mp (Compat.seated_atCut hv w j)).2 (a, u) hu
  exact hs ▸ hseat

open Classical in
/-- Every retained ready seat contributes to the actual regular view, even if the
receiver already holds an equivocation by that seat. -/
private theorem regular_margin_of_ready_casts (hv : (epbsSystem ep V).Valid r) {b : Time}
    (svc : ACServiceBefore r b) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta e) (hk : q.kind = .regular)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hb : evtTime r j ≤ b)
    (budget : let t := 4 * r.1.ΔAC * q.slot + r.1.ΔAC
      let K := (r.2.sel (.c1 q.slot)).map r.2.key.toEmbedding
      t ≤ r.2.horizon → evtTime r j ≤ r.2.horizon →
      evtTime r j = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC →
      (r.2.point.faultyAt (evtTime r j) ∩ K).card <
        ((r.2.point.retain (evtTime r j)).readyAt (19 * r.1.ΔAC) t ∩ K).card) :
    let F := Finset.univ.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) (evtTime r j)
    (r.2.sel (.c1 q.slot) ∩ F).card < (q.heads.participants \ F).card := by
  classical
  have hj : j < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hh := laws.cutTime_le_horizon (j + 1) hj
  have hΔ := r.1.ΔAC_pos
  have hq' := tallyDelta_eq e ▸ hq
  obtain ⟨_, htime, hreg⟩ := regular_tally_at_call hv he hℓ hq' hk
  have hjtime : evtTime r j = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC := by
    rw [← htime, (AC.regTally_iff.mp hreg).1]
    change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
    push_cast
    ring
  let t := 4 * r.1.ΔAC * q.slot + r.1.ΔAC
  have hth : t ≤ r.2.horizon := (show t ≤ evtTime r j by dsimp [t]; linarith).trans hh
  have hbudget := budget hth hh hjtime
  let F : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun k =>
    ¬ r.2.point.HonestAt (r.2.key k) (evtTime r j)
  let K := (r.2.sel (.c1 q.slot)).map r.2.key.toEmbedding
  change (r.2.point.faultyAt _ ∩ K).card <
    ((r.2.point.retain _).readyAt (19 * r.1.ΔAC) t ∩ K).card at hbudget
  change (r.2.sel (.c1 q.slot) ∩ F).card < (q.heads.participants \ F).card
  have hF : (r.2.sel (.c1 q.slot) ∩ F).map r.2.key.toEmbedding =
      r.2.point.faultyAt (evtTime r j) ∩ K := by
    ext v
    simp [F, K, EnvPoint.HonestAt, and_comm]
  rw [← hF, Finset.card_map] at hbudget
  refine hbudget.trans_le (Finset.card_le_card (s := _)
    (t := (q.heads.participants \ F).map r.2.key.toEmbedding) ?_ |>.trans_eq (Finset.card_map _))
  intro v hvJ
  obtain ⟨k, hkC, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hvJ).2
  have hr : (r.2.point.retain (evtTime r j)).Ready (19 * r.1.ΔAC) (r.2.key k) t := by
    simpa [EnvPoint.readyAt, t] using (Finset.mem_inter.mp hvJ).1
  have htn : t ≤ evtTime r j := by dsimp [t]; linarith
  have hr' : r.2.point.Ready (19 * r.1.ΔAC) (r.2.key k) t :=
    ⟨fun hf => hr.1 (r.2.point.faultyAt_mono htn hf), hr.2⟩
  obtain ⟨a, i, hem, has, hslot⟩ := ready_seat_casts r hv hkC hr' hth
  obtain ⟨Q, hQ, haQ, hw⟩ := emittedAt_iff.mp hem
  obtain ⟨ha, hit, hi0, hi1⟩ := head_cast_sends hv hQ haQ
  have hheld := regular_early_relay_at_call hv svc (hit.symm ▸ hw) ha
    (le_trans (mul_nonneg (by linarith) (Int.natCast_nonneg a.slot)) hi0)
    hy he hℓ hq' hk hslot hb (by rw [hslot] at hi1; linarith)
  have hpart : k ∈ q.heads.participants := by
    rcases hheld with ha | ⟨a', ha', _, _, _, _, _, hsign, _⟩
    · exact Finset.mem_image.mpr ⟨a, ha, has⟩
    · exact Finset.mem_image.mpr ⟨a', ha', hsign.trans has⟩
  have hon : r.2.point.HonestAt (r.2.key k) (evtTime r j) := hr.1
  exact Finset.mem_map.mpr ⟨k, Finset.mem_sdiff.mpr ⟨hpart, by
    simpa [F] using hon⟩, rfl⟩

open Classical in
/-- Extract the emitting call once the regular tally's honest participation margin is known. -/
private theorem regular_supporter_of_margin (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hj : j < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r j))
    (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .regular)
    (hx : Confirmation.getConfirmation q.frame q.slot q.heads = some x)
    (hResolved : ∀ a ∈ q.heads.support, ∃ B ∈ q.frame.tree, B.root = a.target.root)
    (margin : let F := Finset.univ.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) (evtTime r j)
      ((r.2.sel (.c1 q.slot)) ∩ F).card < (q.heads.participants \ F).card) :
    ∃ w i p a, HonestHeadAt r w i p a ∧ EmittedAt r a i ∧ i < j ∧
      a.slot = q.slot ∧ RunExtends r x a.target := by
  classical
  obtain ⟨a, ha, hF, hax, _⟩ :=
    regular_honest_supporter hx (regular_participants_seated hv hq hk) hResolved margin
  have hhonest : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := by
    by_contra hf
    exact hF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
  obtain ⟨u, hu, hslot⟩ := regular_held_pooled hv hq hk ha
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have htime := laws.cutTime_mono j (j + 1) (Nat.le_succ j) hj
  obtain ⟨i, hi, hem⟩ := pool_ballot_emitted hv hj.le hu
    (fun hf => hhonest (r.2.point.faultyAt_mono htime hf))
  obtain ⟨Q, hQ, ha', hw⟩ := emittedAt_iff.mp hem
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hQ ha' hw
  exact ⟨_, i, p, a, hp, hem, hi, hslot,
    runExtends_of_tally hv hj hy hq hax⟩

private theorem regular_support_rooted (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .regular) :
    ∀ a ∈ q.heads.support, ∃ B ∈ q.frame.tree, B.root = a.target.root := by
  obtain ⟨_, s, _, _, _, _, rfl⟩ := regularTally_native (y := y) (i := j)
    ((mem_talliesAt_iff hv).trans (by simp only [tallyDelta_eq]))
    (fun {e} he {ℓ} hℓ => eventLog_ac_step r hv he hℓ) hq hk
  intro a ha
  change a ∈ ((eraseState (Reads.atCut r y j).node.ac).headView _ s _).support at ha
  unfold State.headView Pool.read at ha
  change a ∈ List.filter _ _ at ha
  have hs := of_decide_eq_true (List.mem_filter.mp ha).2
  dsimp only [State.headStamp] at hs
  split at hs
  · rename_i hB
    obtain ⟨B, hB, hroot, _⟩ := hB
    exact ⟨B, hB, hroot⟩
  · exact (not_lt_of_ge le_top hs).elim

/-- Resolve a regular tally's support using the ready majority at the HEAD duty,
with faults charged at the regular tally. -/
theorem regular_selection_supporter_emitted (hv : (epbsSystem ep V).Valid r) {b : Time}
    (svc : ACServiceBefore r b)
    (budget : ∀ s : Nat, let t := 4 * r.1.ΔAC * s + r.1.ΔAC
      let d := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
      let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
      d ≤ r.2.horizon → (r.2.sel (.c1 s)).Nonempty → (r.2.point.faultyAt d ∩ K).card <
        ((r.2.point.retain d).readyAt (19 * r.1.ΔAC) t ∩ K).card)
    {y : V} {j p : Nat} {x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta e) (hk : q.kind = .regular)
    (hx : Confirmation.getConfirmation q.frame q.slot q.heads = some x)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hb : evtTime r j ≤ b) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ EmittedAt r a i ∧ i < j ∧
      a.slot = q.slot ∧ RunExtends r x a.target := by
  classical
  have hqr := (mem_talliesAt_iff hv).mpr ⟨p, e, he, hq⟩
  obtain ⟨hj, _⟩ := Family.regular_event hv y hqr hk
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 q.slot)
  change (r.2.sel (.c1 q.slot)).card = min ep.headSeats (Fintype.card V) at hsel
  have hne : (r.2.sel (.c1 q.slot)).Nonempty := Finset.card_pos.mp (by
    rw [hsel]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  exact regular_supporter_of_margin hv hj hy hqr hk hx (regular_support_rooted hv hqr hk)
    (regular_margin_of_ready_casts hv svc he hℓ hq hk hy hb
      (fun _ hh ht => ht.symm ▸ budget q.slot (ht ▸ hh) hne))

private theorem sleepy_regular_supporter (sleepy : SleepyRun r) {b : Time}
    (svc : ACServiceBefore r b) {y : V} {j p : Nat} {x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta e) (hk : q.kind = .regular)
    (hx : Confirmation.getConfirmation q.frame q.slot q.heads = some x)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hb : evtTime r j ≤ b) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ EmittedAt r a i ∧ i < j ∧
      a.slot = q.slot ∧ RunExtends r x a.target := by
  refine regular_selection_supporter_emitted sleepy.1.1 svc ?_ he hℓ hq hk hx hy hb
  intro s t d K hh hne
  dsimp only [d] at hh
  have hvote : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon := by
    linarith [r.1.ΔAC_pos]
  simpa only [min_eq_left hh] using (sleepy_committee_budget sleepy s hvote hne).1

/-- Compare an exact optimistic call and a regular success of the same slot, including vetoed
regular results. -/
private theorem sleepy_mixed_calls_compatible (clean : CleanRun r) {b : Time}
    (svc : ACServiceBefore r b) (budget : OptimisticCommitteeBudget r)
    {v w : V} {i j p k s : Nat} {x z : Node} {Q : Tally (Fintype.card V)}
    {e : LogEntry (Family.params (Reads.atCut r v i))} (he : (eventLog r v i)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v i)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} (hu : OptimisticInput e ℓ (evtTime r i) U)
    (hs : s = (Family.params (Reads.atCut r v i)).slot (evtTime r i))
    (hx : let sp := Family.params (Reads.atCut r v i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x)
    {f : LogEntry (Family.params (Reads.atCut r w j))} (hf : (eventLog r w j)[k]? = some f)
    (hQ : Q ∈ tallyDelta f) (hK : Q.kind = .regular) (hslot : Q.slot = s)
    (hz : Confirmation.getConfirmation Q.frame Q.slot Q.heads = some z)
    (hv : r.2.point.HonestAt v (evtTime r i)) (hw : r.2.point.HonestAt w (evtTime r j))
    (ht : evtTime r j ≤ b) : CompatibleNodes r x z := by
  have hj : j < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at hf
  obtain ⟨q, S, hi, hq, hk, hqs, _, hS, hmem⟩ :=
    sleepy_optimistic_support_input clean.1 budget he hℓ hu hs hx
  obtain ⟨m, hm⟩ := tallyDelta_ac hf hQ
  have hr a ha := supporter_relay_at_regular_call clean.1 svc hv hw hq hi (Or.inr hk) hK
    (hqs.trans hslot.symm) hf hm hQ ht (hmem a ha).1
  have hQR := (mem_talliesAt_iff clean.1).mpr ⟨k, f, hf, hQ⟩
  have hcard := (show r.2.ExecutionValid from clean.1).selValid (.c1 Q.slot)
  change (r.2.sel (.c1 Q.slot)).card = min ep.headSeats (Fintype.card V) at hcard
  rw [min_comm] at hcard
  obtain ⟨a, _, hxa, hza⟩ := quorum_meets_majority Q.heads S _ _ _
    (fun a ha => (hmem a ha).2) hr hS
    ((Finset.card_le_card (regular_participants_seated clean.1 hQR hK)).trans_eq hcard)
    (Confirmation.deepest_spec hz).1.2
  exact nodesComparable_iff.mp (nodesComparable_of_common clean.1 clean.2
    (runExtends_of_tally clean.1 hi hv hq hxa)
    (runExtends_of_tally clean.1 hj hw hQR hza))

open Classical in
/-- Two optimistic quorums agree when fewer than half the seats are faulty at the
later read. Both support sets then contain a ballot of the same honest signer. -/
private theorem sleepy_optimistic_reads_compatible (clean : CleanRun r)
    {v w : V} {i j : Nat} {s : Nat} {x z : Node} {q Q : Tally (Fintype.card V)}
    {S T : Finset (HeadVote (Fintype.card V))} (hi : i < r.2.events.length)
    (hj : j < r.2.events.length) (hv : r.2.point.HonestAt v (evtTime r i))
    (hw : r.2.point.HonestAt w (evtTime r j))
    (hq : q ∈ Reads.talliesAt r v i) (hQ : Q ∈ Reads.talliesAt r w j)
    (hk : q.kind = .optimistic) (hK : Q.kind = .optimistic) (hs : q.slot = s) (hS : Q.slot = s)
    (hX : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card)
    (hY : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * (T.image Ballot.signer).card)
    (hSm : ∀ a ∈ S, a ∈ q.heads.support ∧ Extends q.frame x a.target)
    (hTm : ∀ a ∈ T, a ∈ Q.heads.support ∧ Extends Q.frame z a.target)
    (hF : 2 * ((r.2.sel (.c1 s)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k)
      (max (evtTime r i) (evtTime r j)))).card < min (Fintype.card V) ep.headSeats) :
    CompatibleNodes r x z := by
  classical
  let C := r.2.sel (.c1 s)
  let d := max (evtTime r i) (evtTime r j)
  let F := C.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d
  have pool {u : V} {k : Nat} {p : Tally (Fintype.card V)}
      (hp : p ∈ Reads.talliesAt r u k) (hk : p.kind = .optimistic) (hs : p.slot = s)
      {a : HeadVote (Fintype.card V)} (ha : a ∈ p.heads.support) :
      ∃ τ, (a, τ) ∈ (Reads.atCut r u (k + 1)).node.ac.heads ∧ a.slot = s ∧ a.signer ∈ C := by
    obtain ⟨_, _, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event clean.1 u hp hk)
    obtain ⟨τ, hτ, has⟩ := hpool a ha
    have hseat := (Compat.seated_iff.mp (Compat.seated_atCut clean.1 u (k + 1))).2 (a, τ) hτ
    refine ⟨τ, hτ, has.trans hs, ?_⟩
    change a.signer ∈ r.2.sel (.c1 a.slot) at hseat
    rwa [has, hs] at hseat
  have hcard := (show r.2.ExecutionValid from clean.1).selValid (.c1 s)
  change C.card = min ep.headSeats (Fintype.card V) at hcard
  obtain ⟨a, hxa, hza⟩ := quorums_share_ballot S T (Extends q.frame x) (Extends Q.frame z) C F _
    (fun a ha => (hSm a ha).2) (fun a ha => (hTm a ha).2)
    (fun _ h => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact (pool hq hk hs (hSm a ha).1).choose_spec.2.2)
    (fun _ h => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact (pool hQ hK hS (hTm a ha).1).choose_spec.2.2)
    (by rw [hcard, min_comm]) (by
      rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      exact hF)
    hX hY (fun a ha b hb hab haF => by
      obtain ⟨_, hau, has, haC⟩ := pool hq hk hs (hSm a ha).1
      obtain ⟨_, hbu, hbs, _⟩ := pool hQ hK hS (hTm b hb).1
      have haH : r.2.point.HonestAt (r.2.key a.signer) d := by
        by_contra h
        exact haF (Finset.mem_filter.mpr ⟨haC, h⟩)
      have hbH : r.2.point.HonestAt (r.2.key b.signer) d := hab ▸ haH
      obtain ⟨ia, _, hea⟩ := pool_ballot_emitted clean.1 (Nat.succ_le_of_lt hi) hau
        (fun hf => haH (r.2.faultyAt_mono (le_max_left (evtTime r i) (evtTime r j)) hf))
      obtain ⟨ib, _, heb⟩ := pool_ballot_emitted clean.1 (Nat.succ_le_of_lt hj) hbu
        (fun hf => hbH (r.2.faultyAt_mono (le_max_right (evtTime r i) (evtTime r j)) hf))
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run clean.1) a b ia ib hea heb hab
        (has.trans hbs.symm))
  exact nodesComparable_iff.mp (nodesComparable_of_common clean.1 clean.2
    (runExtends_of_tally clean.1 hi hv hq hxa) (runExtends_of_tally clean.1 hj hw hQ hza))

/-- Same-slot selections agree at their actual calls under bounded service and the
optimistic committee budget. The run need not be Sleepy. -/
theorem origins_same_slot (clean : CleanRun r) {b : Time}
    (svc : ACServiceBefore r b) (budget : OptimisticCommitteeBudget r)
    {s : Nat} {x z : Node} (hx : OriginBy r b s x) (hz : OriginBy r b s z) :
    CompatibleNodes r x z := by
  obtain ⟨v, i, p, _, ti, hv, hx⟩ := hx
  obtain ⟨w, j, k, _, tj, hw, hz⟩ := hz
  obtain ⟨e, he, ℓ, hℓ, hx⟩ := slottedConfirmation_iff.mp hx
  obtain ⟨f, hf, m, hm, hz⟩ := slottedConfirmation_iff.mp hz
  rcases hx with ⟨q, hq, hk, hs, hx⟩ | ⟨hs, U, hu, hx⟩ <;>
    rcases hz with ⟨Q, hQ, hK, hS, hz⟩ | ⟨hS, W, hW, hz⟩
  · exact sleepy_regular_calls_compatible clean svc he hf ((tallyDelta_eq e).symm ▸ hq)
      ((tallyDelta_eq f).symm ▸ hQ) hk hK hs hS (hs ▸ hx) (hS ▸ hz) hv hw ti tj
  · exact Or.symm (sleepy_mixed_calls_compatible clean svc budget hf hm hW hS hz he
      ((tallyDelta_eq e).symm ▸ hq) hk hs hx hw hv ti)
  · exact sleepy_mixed_calls_compatible clean svc budget he hℓ hu hs hx hf
      ((tallyDelta_eq f).symm ▸ hQ) hK hS hz hv hw tj
  · obtain ⟨q, X, hi, hq, hk, hqs, hF, hX, hXm⟩ :=
      sleepy_optimistic_support_input clean.1 budget he hℓ hu hs hx
    obtain ⟨Q, Y, hj, hQ, hK, hQs, hG, hY, hYm⟩ :=
      sleepy_optimistic_support_input clean.1 budget hf hm hW hS hz
    refine sleepy_optimistic_reads_compatible clean hi hj hv hw hq hQ hk hK hqs hQs
      hX hY hXm hYm ?_
    rcases le_total (evtTime r i) (evtTime r j) with hij | hji
    · rw [max_eq_right hij, ← hQs]
      exact hG
    · rw [max_eq_left hji, ← hqs]
      exact hF

open Classical in
/-- The exact optimistic selection has an honest supporting HEAD from its own
slot. Its emitting event is no later than the selection event. -/
theorem optimistic_selection_supporter_emitted (hv : (epbsSystem ep V).Valid r)
    (budget : OptimisticCommitteeBudget r)
    {y : V} {j p s : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : s = (Family.params (Reads.atCut r y j)).slot (evtTime r j))
    (hx : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ EmittedAt r a i ∧ i ≤ j ∧
      a.slot = s ∧ RunExtends r x a.target := by
  obtain ⟨q, S, hj, hq, hk, hslot, hF, hS, hm⟩ :=
    sleepy_optimistic_support_input hv budget he hℓ hu hs hx
  obtain ⟨a, i, hij, hem, has, hax, _, _⟩ :=
    optimistic_supporter_emitted hv hj hy hq hk (d := evtTime r j) le_rfl hF (S := S) hS hm
  obtain ⟨q', hq', ha', hw⟩ := emittedAt_iff.mp hem
  obtain ⟨k, hk⟩ := honestHeadAt_of_recorded hv hq' ha' hw
  exact ⟨_, i, k, a, hk, hem, hij, has.trans hslot, hax⟩

/-- The optimistic supporter is an actual honest emitting call no later than its reader. -/
theorem sleepy_optimistic_supporter (sleepy : SleepyRun r)
    {y : V} {j p s : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : s = (Family.params (Reads.atCut r y j)).slot (evtTime r j))
    (hx : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ evtTime r i ≤ evtTime r j ∧
      a.slot = s ∧ RunExtends r x a.target := by
  obtain ⟨w, i, k, a, ha, _, hij, has, hext⟩ :=
    optimistic_selection_supporter_emitted sleepy.1.1 (sleepy_optimistic_committee_budget sleepy)
      hy he hℓ hu hs hx
  have hj : j < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he
  exact ⟨w, i, k, a, ha, Family.evtTime_le_evtTime sleepy.1.1 hij hj, has, hext⟩

open Classical in
/-- An optimistic supporter predates the cast's event if the writer predates it,
or if the writer's view does not yet include the cast's own ballot. The writer
and caster can differ, and the fault budget is charged at the writer's time. -/
theorem optimistic_supporter_before_cast (hv : (epbsSystem ep V).Valid r)
    (budget : OptimisticCommitteeBudget r)
    {y : V} {i j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .optimistic)
    (hy : r.2.point.HonestAt y (evtTime r i)) {x : Node}
    (hx : Compat.Confirms (Family.params (Reads.atCut r y i)) q x)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hij : i ≤ j)
    (hOwn : i = j → a ∉ q.heads.support) :
    ∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = q.slot ∧ RunExtends r x b.target := by
  classical
  obtain ⟨Q, hQ, hQa, _⟩ := emittedAt_iff.mp ha
  obtain ⟨ev, hev, _⟩ := cast_event r hv hQ hQa
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have hi := hij.trans_lt hj
  have hqt := (tally_frame_retained r.2 hv y i hi q hq).1
  obtain ⟨hs, ht, _⟩ := AC.optTally_iff.mp (Family.optimistic_event hv y hq hk)
  rw [hqt] at hs ht
  have hhor := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (i + 1) hi
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 q.slot)
  change (r.2.sel (.c1 q.slot)).card = min ep.headSeats (Fintype.card V) at hsel
  have hne : (r.2.sel (.c1 q.slot)).Nonempty := Finset.card_pos.mp (by
    rw [hsel]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have hF := budget q.slot (evtTime r i)
    (optimisticSlotStart hv hi hs) hhor ht.le hne
  obtain ⟨hS, hm⟩ := optimistic_quorum (r := r) hk hx
  obtain ⟨b, k, hki, hb, hbs, hbx, hsup, _⟩ :=
    optimistic_supporter_emitted hv hi hy hq hk (d := evtTime r i) le_rfl hF hS hm
  refine ⟨b, k, ?_, hb, hbs, hbx⟩
  by_contra! hkj
  have hk' : k = j := by omega
  have hi' : i = j := by omega
  subst k
  subst i
  obtain ⟨R, hR, hRb, _⟩ := emittedAt_iff.mp hb
  have hkey := (talliesAt_node hR ev hev).symm.trans (talliesAt_node hQ ev hev)
  obtain ⟨_, _, hRs, _, _⟩ := walkInput_of_head_cast r hv hR hRb
  obtain ⟨_, _, hQs, _, _⟩ := walkInput_of_head_cast r hv hQ hQa
  have hRtime := (head_cast_sends hv hR hRb).2.1
  have hQtime := (head_cast_sends hv hQ hQa).2.1
  rw [← hRtime, hkey, hQtime] at hRs
  have hba := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a j j hb ha
    (r.2.key.injective hkey) (hRs.trans hQs.symm)
  exact hOwn rfl (hba ▸ hsup)

theorem sleepy_optimistic_supporter_before_cast (sleepy : SleepyRun r)
    {y : V} {i j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .optimistic)
    (hy : r.2.point.HonestAt y (evtTime r i)) {x : Node}
    (hx : Compat.Confirms (Family.params (Reads.atCut r y i)) q x)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hij : i ≤ j)
    (hOwn : i = j → a ∉ q.heads.support) :
    ∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = q.slot ∧ RunExtends r x b.target :=
  optimistic_supporter_before_cast sleepy.1.1 (sleepy_optimistic_committee_budget sleepy)
    hq hk hy hx ha hij hOwn

/-- The current cast's honest ballot cannot enter its pre-emission support via any
of the three replay sources. The cut's voted bound uses retained tallies, so it
also rules out a prior emission when a restart intervenes. -/
theorem own_head_absent_before_cast (hv : (epbsSystem ep V).Valid r)
    {j : Nat} (hj : j < r.2.events.length) {a : HeadVote (Fintype.card V)}
    (hon : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)) {guard : Int}
    (hcut : (Reads.atCut r (r.2.key a.signer) j).node.ac.voted ≤ guard)
    (hguard : guard < (a.slot : Int))
    (hsource : (∃ t, (a, t) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads) ∨
      (∃ o x, r.2.events[j]? = some (.deliver (r.2.key a.signer) o (evtTime r j)) ∧ x ∈ o.parts ∧
        x.msg = .data (.ac (.head a)) ∧ Wire.authentic x (.head a)) ∨
      (a.slot : Int) ≤ guard) : False := by
  obtain ⟨i, hij, ha⟩ := pre_cast_supporter_emitted_earlier hv hj hon hguard hsource
  obtain ⟨q, hq, hqa, _⟩ := emittedAt_iff.mp ha
  have hmem : q ∈ (Reads.atCut r (r.2.key a.signer) (i + 1)).node.ac.tallies := by
    unfold Reads.talliesAt at hq
    exact List.mem_of_mem_take (List.mem_reverse.mp hq)
  have persist : ∀ k, i + 1 ≤ k → q ∈ (Reads.atCut r (r.2.key a.signer) k).node.ac.tallies := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hmem
    | succ k _ ih =>
      obtain ⟨qs, hqs, _⟩ := Compat.wMoved_iff.mp
        (wMoved_atCut_succ (r := r) (r.2.key a.signer) (j := k))
      rw [hqs]
      exact List.mem_append_right qs ih
  have hprior := (Compat.emitOnce_iff.mp (emitOnce_atCut hv _ j hj.le)).2.1 q (persist j hij) a hqa
  exact (not_le_of_gt hguard) (hprior.trans hcut)

/-- Every optimistic tally strictly before the emitting tally omits that cast's
ballot. The unique emission index identifies the same pre-cast replay for any lookup. -/
theorem own_head_absent_of_tally_lt (hv : (epbsSystem ep V).Valid r)
    {y : V} {j i i' : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    {Q q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hQ : (Reads.talliesAt r y j)[i]? = some Q) (hQa : Q.emittedHead = some a)
    (hq : (Reads.talliesAt r y j)[i']? = some q) (hlt : i' < i)
    (hk : q.kind = .optimistic) : a ∉ q.heads.support := by
  have hQm := List.mem_of_getElem? hQ
  obtain ⟨A, n, -, -, -, -, huniq, hpool, hL, hguard, hsource⟩ :=
    walkInput_of_head_cast_emit_order r hv hQm hQa
  have hin : i = n := huniq i Q hQ (by simp [hQa])
  have hkey := emitted_signer_key hv hQm hQa
  obtain ⟨_, _, hslot, _, _⟩ := walkInput_of_head_cast r hv hQm hQa
  obtain ⟨hSend, htime, _, _⟩ := head_cast_sends hv hQm hQa
  intro ha
  obtain ⟨u, hu⟩ := hpool i' q hq (hin ▸ hlt) hk a ha
  have hguard' : A.voted < (a.slot : Int) := by rwa [hslot]
  have hsrc := hsource (a, u) hu
  rw [← htime, ← hkey] at hsrc
  exact own_head_absent_before_cast hv hSend.2.1 (hkey.symm ▸ hy)
    (hkey.symm ▸ hL) hguard' (hsrc.imp (fun hu => ⟨u, hu⟩) id)

/-- A selection's honest supporting cast is in the event prefix of the selection. -/
theorem SlottedConfirmation.sleepy_supporter_index (sleepy : SleepyRun r) {b : Time}
    (service : ACServiceBefore r b) {y : V} {j p s : Nat} {x : Node}
    (hy : r.2.point.HonestAt y (evtTime r j)) (ht : evtTime r j ≤ b)
    (hx : SlottedConfirmation r y j p s x) :
    ∃ w i k v, HonestHeadAt r w i k v ∧ EmittedAt r v i ∧ i ≤ j ∧ v.slot = s ∧
      RunExtends r x v.target := by
  obtain ⟨e, he, ℓ, hℓ, hx⟩ := slottedConfirmation_iff.mp hx
  rcases hx with ⟨q, hq, hk, hs, hx⟩ | ⟨hs, U, hu, hx⟩
  · obtain ⟨w, i, k, a, ha, hem, hij, has, hext⟩ :=
      sleepy_regular_supporter sleepy service he hℓ ((tallyDelta_eq e).symm ▸ hq) hk hx hy ht
    exact ⟨w, i, k, a, ha, hem, hij.le, has.trans hs, hext⟩
  · exact optimistic_selection_supporter_emitted sleepy.1.1
      (sleepy_optimistic_committee_budget sleepy) hy he hℓ hu hs hx

/-- Both confirmation paths select below an actual honest HEAD of their own slot. -/
theorem SlottedConfirmation.sleepy_supporter (sleepy : SleepyRun r) {b : Time}
    (service : ACServiceBefore r b) {y : V} {j p s : Nat} {x : Node}
    (hy : r.2.point.HonestAt y (evtTime r j)) (ht : evtTime r j ≤ b)
    (hx : SlottedConfirmation r y j p s x) :
    ∃ w i k v, HonestHeadAt r w i k v ∧ EmittedAt r v i ∧ evtTime r i ≤ evtTime r j ∧ v.slot = s ∧
      RunExtends r x v.target := by
  obtain ⟨w, i, k, v, ha, hem, hij, hs, hext⟩ := sleepy_supporter_index sleepy service hy ht hx
  exact ⟨w, i, k, v, ha, hem, Family.evtTime_le_evtTime sleepy.1.1 hij hx.event_lt_length, hs, hext⟩

/-- Directed vote carry restricted to emissions in the strict engine prefix. Origins
remain horizon-bounded: a regular selection can occur after a successor has cast. -/
def VotesBefore (r : (epbsSystem ep V).Run) (j : Nat) : Prop :=
  ∀ s x, OriginBy r r.2.horizon s x → ∀ y i p a, i < j →
    HonestHeadAt r y i p a → s < a.slot → RunExtends r x a.target

theorem VotesBefore.extends {j s : Nat} (votes : VotesBefore r j) {x : Node}
    (hx : OriginBy r r.2.horizon s x) {y : V} {i p : Nat} {a : HeadVote (Fintype.card V)}
    (hi : i < j) (ha : HonestHeadAt r y i p a) (hs : s < a.slot) : RunExtends r x a.target :=
  votes s x hx y i p a hi ha hs

/-- Even a regular confirmation recorded after a successor cast has a supporting
HEAD in the older slot's voting window, strictly before that successor. -/
theorem OriginBy.supporter_before_later_cast (sleepy : SleepyRun r)
    (service : ACServiceBefore r r.2.horizon) {s j : Nat} {x : Node}
    (hx : OriginBy r r.2.horizon s x) {a : HeadVote (Fintype.card V)}
    (ha : EmittedAt r a j) (hs : s < a.slot) :
    ∃ u n m b, n < j ∧ HonestHeadAt r u n m b ∧ b.slot = s ∧ RunExtends r x b.target := by
  have hv := sleepy.1.1
  obtain ⟨y, i, p, _, ht, hy, hx⟩ := hx
  obtain ⟨u, n, m, b, hb, hem, _, hbs, hxb⟩ := hx.sleepy_supporter_index sleepy service hy ht
  obtain ⟨Q, hQ, hQb, _⟩ := emittedAt_iff.mp hem
  obtain ⟨R, hR, hRa, _⟩ := emittedAt_iff.mp ha
  obtain ⟨hSend, _, _, hhi⟩ := head_cast_sends hv hQ hQb
  obtain ⟨_, _, hlo, _⟩ := head_cast_sends hv hR hRa
  rw [hbs] at hhi
  have hgap : (s : Int) + 1 ≤ (a.slot : Int) := by omega
  have hΔ := r.1.ΔAC_pos
  have hmul := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 4 * r.1.ΔAC by positivity)
  have htime : evtTime r n < evtTime r j := by
    rw [Int.mul_add, Int.mul_one] at hmul
    linarith
  refine ⟨u, n, m, b, ?_, hb, hbs, hxb⟩
  by_contra! hnj
  exact (not_lt_of_ge (Family.evtTime_le_evtTime hv hnj hSend.2.1)) htime

/-- Use the retained root of an honest HEAD to ground the left endpoint of the refined run path. -/
theorem genesis_le_of_emitted_target (hv : (epbsSystem ep V).Valid r)
    {j : Nat} {a : HeadVote (Fintype.card V)} (he : EmittedAt r a j)
    {x : Node} (hxa : RunExtends r x a.target) :
    RunExtends r ⟨ep.genesisRoot, .pending⟩ x := by
  obtain ⟨q, hq, ha, hon⟩ := emittedAt_iff.mp he
  obtain ⟨B, hB, hBr⟩ := emitted_target_held hv hq ha
  have hj : HonestCut r (r.2.key a.signer) (j + 1) :=
    ⟨Nat.succ_le_of_lt (emittedAt_lt_length hv he), by
      change r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)
      rwa [(head_cast_sends hv hq ha).2.1]⟩
  obtain ⟨D, hD, hline⟩ := hxa
  obtain ⟨X, hX, hXr⟩ := root_of_extends_left ⟨B, honestBlocks_of_cut hv hj hB, hBr⟩ hline
  obtain ⟨v, k, t, hk, ht0, htk, hv', hXk⟩ := hX
  have hcut : HonestCut r v k := by
    refine ⟨hk, ?_⟩
    intro hf
    apply hv'
    apply r.2.faultyAt_mono _ hf
    cases k with
    | zero =>
      exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_zero.trans_le
        ht0
    | succ k => exact htk k (Nat.lt_succ_self k)
  obtain ⟨G, hG, hg⟩ := genesis_le_store hv hcut hXk
  refine ⟨G, hG, hg.trans ?_⟩
  have hXH := honestBlocks_of_cut hv hcut hXk
  have hsplit := split_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hXH .pending x.status (by simp)
  rw [hXr] at hsplit ⊢
  exact hsplit

/-- A selection is above genesis at its exact status. -/
theorem OriginBy.genesis_le (sleepy : SleepyRun r) (service : ACServiceBefore r r.2.horizon)
    {s : Nat} {x : Node} (hx : OriginBy r r.2.horizon s x) :
    RunExtends r ⟨ep.genesisRoot, .pending⟩ x := by
  obtain ⟨y, i, p, _, ht, hy, hx⟩ := hx
  obtain ⟨_, j, _, a, _, he, _, _, hxa⟩ := hx.sleepy_supporter_index sleepy service hy ht
  exact genesis_le_of_emitted_target sleepy.1.1 he hxa

/-- Compare a higher-label optimistic selection using only the vote line already
proved before the cast. Unlike pairwise event safety, this also covers a selection
in the cast's own event, if its support excludes the current emission. -/
theorem compatible_of_optimistic_before_cast (sleepy : SleepyRun r)
    {j s : Nat} (votes : VotesBefore r j) {x : Node} (hx : OriginBy r r.2.horizon s x)
    {y : V} {i : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i)
    (hk : q.kind = .optimistic) (hs : s < q.slot) (hy : r.2.point.HonestAt y (evtTime r i))
    {z : Node} (hz : Compat.Confirms (Family.params (Reads.atCut r y i)) q z)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hij : i ≤ j)
    (hOwn : i = j → a ∉ q.heads.support) : CompatibleNodes r x z := by
  obtain ⟨b, k, hkj, hb, hbslot, hzb⟩ :=
    sleepy_optimistic_supporter_before_cast sleepy hq hk hy hz ha hij hOwn
  obtain ⟨Q, hQ, hQb, hw⟩ := emittedAt_iff.mp hb
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded sleepy.1.1 hQ hQb hw
  exact run_extends_total sleepy.1 (votes s x hx _ k p b hkj hp (hbslot ▸ hs)) hzb

/-- A regular success in the cast's event is a logged selection even when vetoed.
Its supporting HEAD comes from before that event. -/
private theorem compatible_of_regular_at_cast (sleepy : SleepyRun r)
    (service : ACServiceBefore r r.2.horizon) {j s : Nat} (votes : VotesBefore r j)
    {x : Node} (hx : OriginBy r r.2.horizon s x)
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    (hk : q.kind = .regular) (hy : r.2.point.HonestAt y (evtTime r j))
    {z : Node} (hz : Confirmation.getConfirmation q.frame q.slot q.heads = some z)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hs : s < a.slot) :
    CompatibleNodes r x z := by
  have hv := sleepy.1.1
  obtain ⟨p, e, he, hqe⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hqe
  have hsel := SlottedConfirmation.of_regular he hℓ (tallyDelta_eq e ▸ hqe) hk rfl hz
  have hj := hsel.event_lt_length
  have ht := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) hj
  have oz : OriginBy r r.2.horizon q.slot z := ⟨y, j, p, hj, ht, hy, hsel⟩
  rcases lt_trichotomy s q.slot with hlt | heq | hgt
  · obtain ⟨u, n, k, b, hb, _, hn, hbs, hzb⟩ :=
      sleepy_regular_supporter sleepy service he hℓ hqe hk hz hy ht
    exact run_extends_total sleepy.1 (votes s x hx u n k b hn hb (hbs ▸ hlt)) hzb
  · exact origins_same_slot sleepy.1 service (sleepy_optimistic_committee_budget sleepy)
      hx (heq.symm ▸ oz)
  · obtain ⟨u, n, k, b, hn, hb, hbs, hxb⟩ := hx.supporter_before_later_cast sleepy service ha hs
    exact run_extends_total sleepy.1 hxb (votes q.slot z oz u n k b hn hb (hbs ▸ hgt))

/-- Compare every tally strictly before the emitting tally against the older origin,
using only votes from the strict event prefix. -/
theorem compatible_of_tally_at_cast (sleepy : SleepyRun r)
    (service : ACServiceBefore r r.2.horizon) {j s i i' : Nat} (votes : VotesBefore r j)
    {x : Node} (hx : OriginBy r r.2.horizon s x)
    {y : V} (hy : r.2.point.HonestAt y (evtTime r j))
    {Q : Tally (Fintype.card V)} (hQi : (Reads.talliesAt r y j)[i]? = some Q)
    {a : HeadVote (Fintype.card V)} (hQa : Q.emittedHead = some a) (hs : s < a.slot)
    {q : Tally (Fintype.card V)} (hqi : (Reads.talliesAt r y j)[i']? = some q)
    (hlt : i' < i) {z : Node}
    (hz : Compat.Confirms (Family.params (Reads.atCut r y j)) q z) : CompatibleNodes r x z := by
  have hv := sleepy.1.1
  have hQ := List.mem_of_getElem? hQi
  have hq := List.mem_of_getElem? hqi
  have htime : evtTime r j = Q.time := (head_cast_sends hv hQ hQa).2.1
  have hkey := emitted_signer_key hv hQ hQa
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨Q, hkey.symm ▸ hQ, hQa, hkey.symm ▸ (htime ▸ hy)⟩
  rcases Compat.confirms_iff.mp hz with ⟨hk, hreg⟩ | ⟨hk, -⟩
  · exact compatible_of_regular_at_cast sleepy service votes hx hq hk hy hreg ha hs
  · obtain ⟨ev, hev, _⟩ := cast_event r hv hQ hQa
    have hj := (List.getElem?_eq_some_iff.mp hev).1
    have hqt : q.time = evtTime r j := (tally_frame_retained r.2 hv y j hj q hq).1
    have hqs := (AC.optTally_iff.mp (Family.optimistic_event hv y hq hk)).1
    obtain ⟨_, _, hAs, _, _⟩ := walkInput_of_head_cast r hv hQ hQa
    have hlt' : s < q.slot := by rwa [hqs, hqt, htime, ← hAs]
    exact compatible_of_optimistic_before_cast sleepy votes hx hq hk hlt' hy hz ha le_rfl
      (fun _ => own_head_absent_of_tally_lt hv hy hQi hQa hqi hlt hk)

/-- Prefix-restricted carry suffices for agreement at that cut. The supporting HEAD
is bounded by the selection's event index, not just its wall-clock time. -/
theorem compatible_of_origin_votesBefore (sleepy : SleepyRun r)
    (service : ACServiceBefore r r.2.horizon) {j s : Nat} (votes : VotesBefore r j)
    {x z : Node} (ox : OriginBy r r.2.horizon s x)
    (supportBefore : ∃ u n m a, n < j ∧ HonestHeadAt r u n m a ∧ a.slot = s ∧
      RunExtends r x a.target)
    (hz : EventWithin r j z) : CompatibleNodes r x z := by
  have hv := sleepy.1.1
  obtain ⟨w, k, q, hkj, hw, hz⟩ := hz
  obtain ⟨t, hz⟩ := confirmedEvent_iff_exists_slot.mp hz
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hk := hz.event_lt_length
  have ht_z := laws.cutTime_le_horizon (k + 1) hk
  have oz : OriginBy r r.2.horizon t z := ⟨w, k, q, hk, ht_z, hw, hz⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · obtain ⟨u, n, m, a, ha, _, hn, hs, hza⟩ := hz.sleepy_supporter_index sleepy service hw ht_z
    exact run_extends_total sleepy.1 (votes s x ox u n m a (hn.trans_lt hkj) ha (hs ▸ hst)) hza
  · exact origins_same_slot sleepy.1 service (sleepy_optimistic_committee_budget sleepy) ox oz
  · obtain ⟨u, n, m, a, hn, ha, hs, hxa⟩ := supportBefore
    exact run_extends_total sleepy.1 hxa (votes t z oz u n m a hn ha (hs ▸ hts))

theorem eventSafety_of_votesBefore (sleepy : SleepyRun r) (service : ACServiceBefore r r.2.horizon)
    {j : Nat} (votes : VotesBefore r j) {x z : Node}
    (hx : EventWithin r j x) (hz : EventWithin r j z) : CompatibleNodes r x z := by
  obtain ⟨y, i, p, hij, hy, hx⟩ := hx
  obtain ⟨s, hx⟩ := confirmedEvent_iff_exists_slot.mp hx
  have hi := hx.event_lt_length
  have ht := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r sleepy.1.1).cutTime_le_horizon
    (i + 1) hi
  obtain ⟨u, n, m, a, ha, _, hn, hs, hxa⟩ := hx.sleepy_supporter_index sleepy service hy ht
  exact compatible_of_origin_votesBefore sleepy service votes ⟨y, i, p, hi, ht, hy, hx⟩
    ⟨u, n, m, a, hn.trans_lt hij, ha, hs, hxa⟩ hz

/-- Induct on the event index. The cast step receives agreement at its strict cut and
directed carry only for older emissions, so it cannot use the current cast as support. -/
theorem votesBefore_of_cast_step (sleepy : SleepyRun r) (service : ACServiceBefore r r.2.horizon)
    (step : ∀ j, VotesBefore r j →
      (∀ x z, EventWithin r j x → EventWithin r j z → CompatibleNodes r x z) →
      ∀ s x, OriginBy r r.2.horizon s x → ∀ y p a, HonestHeadAt r y j p a →
        s < a.slot → RunExtends r x a.target) :
    ∀ j, VotesBefore r j := by
  intro j
  induction j with
  | zero =>
    intro _ _ _ _ _ _ _ hi
    exact (Nat.not_lt_zero _ hi).elim
  | succ j ih =>
    intro s x hx y i p a hi ha hs
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h | heq
    · exact ih s x hx y i p a h ha hs
    · subst i
      exact step j ih (fun _ _ => eventSafety_of_votesBefore sleepy service ih) s x hx y p a ha hs

section FrameTrace

open Family CallLog

variable {pub : Model.Public}

/-- The retained store grows; each logged AC frame is rooted and draws from that store.
In contrast to the store, the active frame can lose blocks when finality advances. -/
private def FrameTrace (L U : Local ep pub) (es : List (LogEntry (params L))) : Prop :=
  L.node.fg.tree ⊆ U.node.fg.tree ∧
    ∀ e ∈ es, ∀ ℓ, e.cut = .ac ℓ → ℓ.frame.tree ⊆ U.node.fg.tree ∧
      ∀ C ∈ ℓ.frame.tree, ℓ.frame.Anc ℓ.frame.F C

private theorem FrameTrace.empty {L U : Local ep pub} (h : L.node.fg.tree ⊆ U.node.fg.tree) :
    FrameTrace L U [] := ⟨h, fun _ he => nomatch he⟩

private theorem FrameTrace.append {L U W : Local ep pub} {es fs : List (LogEntry (params L))}
    (h : FrameTrace L U es) (h' : FrameTrace U W fs) : FrameTrace L W (es ++ fs) := by
  refine ⟨h.1.trans h'.1, fun e he ℓ hℓ => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact ⟨(h.2 e he ℓ hℓ).1.trans h'.1, (h.2 e he ℓ hℓ).2⟩
  · exact h'.2 e he ℓ hℓ

private theorem FrameTrace.skip {L U W : Local ep pub} {es : List (LogEntry (params L))}
    (h : FrameTrace L U []) (h' : FrameTrace U W es) : FrameTrace L W es :=
  ⟨h.1.trans h'.1, h'.2⟩

private theorem FrameTrace.prepend_fg {L U : Local ep pub} {es : List (LogEntry (params L))}
    {e : LogEntry (params L)} {f} (h : FrameTrace L U es) (hf : e.cut = .fg f) :
    FrameTrace L U (e :: es) := by
  refine ⟨h.1, fun q hq ℓ hℓ => ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · rw [hf] at hℓ; cases hℓ
  · exact h.2 q hq ℓ hℓ

private theorem FrameTrace.singleton {L U : Local ep pub} {e : LogEntry (params L)} {ℓ}
    (hg : L.node.fg.tree ⊆ U.node.fg.tree) (he : e.cut = .ac ℓ)
    (hf : ℓ.frame = U.node.fg.toFrame) : FrameTrace L U [e] := by
  refine ⟨hg, fun q hq k hk => ?_⟩
  obtain rfl := List.mem_singleton.mp hq
  rw [he] at hk
  obtain rfl := Goldilocks.Cut.ac.inj hk
  rw [hf]
  exact ⟨fun _ h => h.1, fun _ h => Goldilocks.Anc.restrict .refl h.2⟩

private theorem FrameTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, FrameTrace (state b) (state (f b a).1) (f b a).2) :
    FrameTrace (state start) (state (foldLog f start xs).1) (foldLog f start xs).2 := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      FrameTrace (state start) (state u.1) u.2 →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      FrameTrace (state start) (state out.1) out.2
    from this _ (.empty (fun _ h => h))
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.append (hf u.1 a))

private theorem FrameTrace.release (L : Local ep pub) : FrameTrace L (Family.release L) [] := by
  unfold Family.release
  dsimp only
  split <;> exact .empty (fun _ h => h)

private theorem FrameTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    FrameTrace L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  let trace (u : Local ep pub × List (LogEntry (params L))) := FrameTrace L u.1 u.2
  change trace (ingestLog L o ds origin)
  unfold ingestLog
  dsimp only
  split
  · exact .empty (fun _ h => h)
  split
  · exact .empty (fun _ h => h)
  split
  · exact .empty (fun _ h => h)
  split
  · exact .empty (fun _ h => h)
  split
  · split
    · exact .singleton (fun _ h => h) rfl rfl
    · exact .empty (fun _ h => h)
  · split
    · rename_i a _ _
      apply FrameTrace.prepend_fg _ rfl
      apply FrameTrace.empty
      change L.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
      obtain ⟨atts, he⟩ := L.node.fg.onAttestation_eq a
      rw [he]
      exact fun _ h => h
    · exact .empty (fun _ h => h)
  · exact .empty (fun _ h => h)
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl : Declaration pub.n Node := ⟨held, i.header.heads.support ∩ held⟩
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations B.root decl}
        let S : Local ep pub := {L with seen := o :: L.seen, node := {L.node with ac := A}}
        let a := Goldilocks.Node.onBlock S.key S.node S.time B
        have h : FrameTrace L {S with node := a.1} (entries S origin a) := by
          dsimp only [a]
          unfold Goldilocks.Node.onBlock
          split
          · exact .empty (fun _ h => h)
          · split
            · exact (FrameTrace.empty (fun _ h => h)).prepend_fg rfl
            · rename_i st hs
              apply FrameTrace.prepend_fg _ rfl
              apply FrameTrace.singleton _ rfl rfl
              obtain ⟨hn, hu⟩ := store_onBlock_blocks hs
              intro C hC
              change L.node.fg.blocks C.root = some C at hC
              change st.blocks C.root = some C
              rw [hu, Function.update_of_ne]
              · exact hC
              · intro he
                rw [he] at hC
                rw [show L.node.fg.blocks B.root = none from hn] at hC
                cases hC
        split <;> exact h
      · exact .empty (fun _ h => h)
    · exact .empty (fun _ h => h)

private theorem FrameTrace.retry (n : Nat) (L : Local ep pub) :
    FrameTrace L (retryLog n L).1 (retryLog n L).2 := by
  classical
  induction n generalizing L with
  | zero => exact .empty (fun _ h => h)
  | succ n ih =>
    rw [retryLog]
    split
    · exact .empty (fun _ h => h)
    · rename_i x _
      let S := {L with pending := L.pending.erase x}
      let A := ingestLog S x.1 x.2 (.retry x.1)
      exact (FrameTrace.ingest S x.1 x.2 _).append
        ((FrameTrace.release A.1).skip (ih (Family.release A.1)))

private theorem FrameTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    FrameTrace L (processLog L o ds origin).1 (processLog L o ds origin).2 := by
  unfold processLog
  exact FrameTrace.fold id (noteProposals L o.parts ds) _ o.parts.reverse fun U x => by
    let A := ingestLog U x ds origin
    let R := Family.release A.1
    exact (FrameTrace.ingest U x ds origin).append
      ((FrameTrace.release A.1).skip (FrameTrace.retry R.pending.length R))

private theorem FrameTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    FrameTrace L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : FrameTrace L B.1 (A.2 ++ B.2) := by
    exact (FrameTrace.ingest (noteProposals L [o] ds) o ds (.own d o true)).append
      ((FrameTrace.release A.1).skip
        (FrameTrace.retry (if L.atTick then 0 else R.pending.length) R))
  let trace (u : Local ep pub × List (LogEntry (params L))) := FrameTrace L u.1 u.2
  change trace (recordOwnLog L o ds d)
  unfold recordOwnLog
  dsimp only
  split
  · rename_i P _
    by_cases hcond : P.signer = L.key ∧ Wire.authentic o (.envelope P) ∧
      (∃ Y u, (Y, u) ∈ B.1.node.ac.blocks ∧ P.Binds Y id)
    · let c : (epbsAC (params L)).Call :=
        .message (.observation ⟨P.slot, P.root, P.payload⟩)
      let a := Goldilocks.Node.acCall B.1.key B.1.node B.1.time c
      let U := publish B.1 none (a.1, [a.2])
      dsimp only [B, R, A] at hcond
      simp only [hcond]
      have hU : FrameTrace B.1 U (entries B.1 (.own d o false) (a.1, [a.2])) :=
        .singleton (fun _ h => h) rfl rfl
      exact (h.append hU).append (FrameTrace.retry (if L.atTick then 0 else U.pending.length) U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem FrameTrace.act (L : Local ep pub) (d : Duty) :
    FrameTrace L (actLog L d).1.1 (actLog L d).2 := by
  classical
  cases d with
  | retry => exact FrameTrace.retry _ L
  | receive t =>
    exact FrameTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => FrameTrace.process U x.1 x.2 (.duty (.receive t)))
  | tick => exact .singleton (fun _ h => h) rfl rfl
  | release => exact FrameTrace.release L
  | offer s =>
    let trace (u : Local ep pub × List (Family.Candidate pub.n)) := FrameTrace L u.1 []
    change trace (Family.act L (.offer s))
    unfold Family.act
    dsimp only
    split <;> exact .empty (fun _ h => h)
  | propose s =>
    simp only [actLog]
    split <;> exact .singleton (fun _ h => h) rfl rfl
  | attest =>
    let trace (u : (Local ep pub × List (Family.Candidate pub.n)) × List (LogEntry (params L))) :=
      FrameTrace L u.1.1 u.2
    change trace (actLog L .attest)
    unfold actLog
    dsimp only
    split
    · exact .empty (fun _ h => h)
    · split
      · exact .singleton (fun _ h => h) rfl rfl
      · split <;>
          exact (FrameTrace.singleton (fun _ h => h) rfl rfl).append
            ((FrameTrace.empty (fun _ h => h)).prepend_fg rfl)

set_option linter.unusedSectionVars false in
private theorem FrameTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Model.protoOf (epbsFamily ep) r.1).Object) :
    FrameTrace nd.st (releaseAllLog r.2 y d nd cs).1.1.st (releaseAllLog r.2 y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact .empty (fun _ h => h)
  | cons c cs ih =>
    let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (params nd.st))) := FrameTrace nd.st u.1.1.st u.2
    change trace (releaseAllLog r.2 y d nd (c :: cs))
    rw [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (FrameTrace.own nd.st c _ d).append
        (ih ⟨(recordOwnLog nd.st c (Model.digests r.2.hash c) d).1, nd.seen ++ [c]⟩)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih nd

private theorem FrameTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    FrameTrace nd.st (dutyStepLog r.2 y nd d).1.1.st (dutyStepLog r.2 y nd d).2 := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) := FrameTrace nd.st u.1.1.st u.2
  change trace (dutyStepLog r.2 y nd d)
  unfold dutyStepLog
  dsimp only
  split
  · exact (FrameTrace.act nd.st d).append (FrameTrace.releaseAll (r := r) y (some d)
      ⟨(actLog nd.st d).1.1, nd.seen⟩ _)
  · exact .empty (fun _ h => h)

private theorem FrameTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    FrameTrace nd.st (runDutiesLog r.2 y nd ds).1.1.st (runDutiesLog r.2 y nd ds).2 :=
  FrameTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => FrameTrace.duty y b.1 d)

private theorem FrameTrace.tick (y : V) (nd : EngineNode ep r.1) (t : Time) :
    FrameTrace nd.st (tickLog r.2 nd y t).1.1.st (tickLog r.2 nd y t).2 := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) := FrameTrace nd.st u.1.1.st u.2
  change trace (tickLog r.2 nd y t)
  unfold tickLog
  dsimp only
  split
  · let P := Model.protoOf (epbsFamily ep) r.1
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
    let out := (runDutiesLog r.2 y start (P.duties t)).1.1
    exact (FrameTrace.duties (r := r) y start (P.duties t)).append
      (FrameTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))
  · exact .empty (fun _ h => h)

private theorem FrameTrace.deliver (y : V) (nd : EngineNode ep r.1)
    (o : (Model.protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    FrameTrace nd.st (deliverLog r.2 nd y o t).1.1.st (deliverLog r.2 nd y o t).2 := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
  let out := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
  exact (FrameTrace.duties (r := r) y start (P.deliverDuties t)).append
    (FrameTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))

private theorem frameTrace_atCut (y : V) (j : Nat) :
    FrameTrace (Reads.atCut r y j) (Reads.atCut r y (j + 1)) (eventLog r y j) := by
  unfold Reads.atCut eventLog
  cases hev : r.2.events[j]? with
  | none =>
    have hlen := List.getElem?_eq_none_iff.mp hev
    have hst : r.2.stateBefore (j + 1) = r.2.stateBefore j := by
      unfold Model.Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    rw [hst]
    exact .empty (fun _ h => h)
  | some ev =>
    rw [r.2.stateBefore_succ hev]
    cases ev with
    | tick v t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← tickLog_state]
        exact FrameTrace.tick (r := r) y _ t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .empty (fun _ h => h)
    | deliver v o t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← deliverLog_state]
        exact FrameTrace.deliver (r := r) y _ o t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .empty (fun _ h => h)
    | restart v t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← restartLog_state]
        exact .singleton (fun _ h => h) rfl rfl
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .empty (fun _ h => h)

end FrameTrace

/-- A logged call's frame can be lifted from raw blocks in any honest store. The
finalized block used to witness reflexivity need not be the frame's own tip. -/
private theorem runExtends_of_erased_frame {Φ : Frame (Fintype.card V)}
    (hsub : Φ.tree ⊆ HonestBlocks r) (hne : (HonestBlocks r).Nonempty) {a b : Node}
    (h : Extends (eraseFrame Φ) a b) : RunExtends r a b := by
  obtain ⟨F, hF⟩ := hne
  refine ⟨F, hF, Relation.ReflTransGen.mono ?_ a b h⟩
  rintro u v ⟨_, ⟨B, hB, rfl⟩, hBu, he | ⟨hp, _, ⟨C, hC, rfl⟩, hCv, hb⟩⟩
  · exact ⟨B, hsub hB, hBu, Or.inl he⟩
  · exact ⟨B, hsub hB, hBu, Or.inr ⟨hp, C, hsub hC, hCv, hb.1, hb.2.1, hb.2.2⟩⟩

private def LockOrigins (r : (epbsSystem ep V).Run) (y : V) (j p : Nat) (ls : List Lock) : Prop :=
  ∀ l ∈ ls, (∃ k ∈ (Reads.atCut r y j).node.ac.locks, k.slot = l.slot ∧
      RunExtends r l.target k.target) ∨
    ∃ q < p, ∃ x, SlottedConfirmation r y j q l.slot x ∧ RunExtends r l.target x

private theorem lock_origins_steps (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hh : HonestCut r y (j + 1)) :
    LockOrigins r y j 0 (Reads.atCut r y j).node.ac.locks ∧
      ∀ p e, (eventLog r y j)[p]? = some e → LockOrigins r y j p e.acPre.locks →
        LockOrigins r y j (p + 1) e.acPost.locks := by
  let fg := (Reads.atCut r y (j + 1)).node.fg
  obtain ⟨hr, hb, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))
  have hsub : fg.tree ⊆ HonestBlocks r := fun _ h => honestBlocks_of_cut hv hh h
  have hF : fg.F ∈ HonestBlocks r := hsub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have refl (x : Node) : RunExtends r x x := ⟨fg.F, hF, .refl⟩
  have hstep (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
      (he : (eventLog r y j)[p]? = some e) (l : Lock) (hl : l ∈ e.acPost.locks) :
      (∃ k ∈ e.acPre.locks, k.slot = l.slot ∧ RunExtends r l.target k.target) ∨
        ∃ x, SlottedConfirmation r y j p l.slot x ∧ RunExtends r l.target x := by
    cases hc : e.cut with
    | fg f =>
      exact Or.inl ⟨l, eventLog_fg_locks (List.mem_of_getElem? he) hc ▸ hl, rfl, refl _⟩
    | ac ℓ =>
      obtain ⟨hs, hroot⟩ := (frameTrace_atCut (r := r) y j).2 e (List.mem_of_getElem? he) ℓ hc
      have hanch (x : Node) (hx : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = x.root) :
          Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩ x :=
        anchored_of_bound (by rintro _ ⟨C, hC, rfl⟩; exact anc_erase (hroot C hC))
          (boundTree_erase (boundTree_iff.mpr fun C hC P hP =>
            boundTree_iff.mp hb C (hs hC) P (hs hP))) hx
      have lift {a b : Node} (h : Extends (eraseFrame ℓ.frame) a b) : RunExtends r a b :=
        runExtends_of_erased_frame (hs.trans hsub) ⟨_, hF⟩ h
      rcases lock_writer_at_call_slotted hv he hc hl hanch with ⟨k, hk, hks, h⟩ | ⟨x, hx, h⟩
      · exact Or.inl ⟨k, hk, hks, lift h⟩
      · exact Or.inr ⟨x, hx, lift h⟩
  refine ⟨?_, ?_⟩
  · intro l hl
    exact Or.inl ⟨l, hl, rfl, refl _⟩
  · intro p e he hpre l hl
    rcases hstep p e he l hl with ⟨k, hk, hks, hlk⟩ | ⟨x, hx, hlx⟩
    · rcases hpre k hk with ⟨k', hk', hk's, hkk'⟩ | ⟨q, hq, x, hx, hkx⟩
      · exact Or.inl ⟨k', hk', hk's.trans hks, hlk.trans hkk'⟩
      · exact Or.inr ⟨q, Nat.lt_succ_of_lt hq, x, hks ▸ hx, hlk.trans hkx⟩
    · exact Or.inr ⟨p, Nat.lt_succ_self p, x, hx, hlx⟩

private theorem lock_origins_in_event (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hh : HonestCut r y (j + 1)) :
    LockOrigins r y j (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac.locks ∧
      ∀ p e, (eventLog r y j)[p]? = some e → LockOrigins r y j p e.acPre.locks :=
  let ⟨h0, step⟩ := lock_origins_steps hv hh
  eventLog_locks_forward h0 step

/-- A lock in the pre-state of entry `p` traces to the start of the event or to a confirmation
at a strictly earlier entry of that event. A write inside entry `p` does not count. -/
theorem entry_lock_origin (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    (hh : HonestCut r y (j + 1)) {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : (eventLog r y j)[p]? = some e) {l : Lock} (hl : l ∈ e.acPre.locks) :
    (∃ k ∈ (Reads.atCut r y j).node.ac.locks, RunExtends r l.target k.target) ∨
      ∃ q < p, ∃ x, ConfirmedEvent r y j q x ∧ RunExtends r l.target x :=
  ((lock_origins_in_event hv hh).2 p e he l hl).imp (fun ⟨k, hk, _, h⟩ => ⟨k, hk, h⟩)
    fun ⟨q, hq, x, hx, h⟩ => ⟨q, hq, x, confirmedEvent_iff_exists_slot.mpr ⟨_, hx⟩, h⟩

private theorem lock_origin_in_event (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hh : HonestCut r y (j + 1))
    {l : Lock} (hl : l ∈ (Reads.atCut r y (j + 1)).node.ac.locks) :
    (∃ k ∈ (Reads.atCut r y j).node.ac.locks, RunExtends r l.target k.target) ∨
      ∃ p x, ConfirmedEvent r y j p x ∧ RunExtends r l.target x := by
  rcases (lock_origins_in_event hv hh).1 l hl with ⟨k, hk, _, h⟩ | ⟨p, _, x, hx, h⟩
  · exact Or.inl ⟨k, hk, h⟩
  · exact Or.inr ⟨p, x, confirmedEvent_iff_exists_slot.mpr ⟨_, hx⟩, h⟩

/-- **Every lock held at an honest cut has a writing confirmation of its own slot, and a lock of
that slot held at the end of the writing event**: following the lock back through the events that
carried it (slot preserved), it is below a lock `L` of its slot held at the cut after the event
`i'` where it was written, and `L` is below the output of a confirmation, regular or optimistic,
by the same node at `i'`, whose slot is the lock's. -/
theorem lockOrigin_slotted_held_atCut (hv : (epbsSystem ep V).Valid r) {y : V} :
    ∀ i, HonestCut r y i → ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      ∃ i' < i, ∃ p w, SlottedConfirmation r y i' p l.slot w ∧
        ∃ L ∈ (Reads.atCut r y (i' + 1)).node.ac.locks, L.slot = l.slot ∧
          RunExtends r l.target L.target ∧ RunExtends r L.target w := by
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  intro i
  induction i with
  | zero =>
    intro _ l hl
    change l ∈ ([] : List Lock) at hl
    cases hl
  | succ j ih =>
    intro hh l hl
    rcases (lock_origins_in_event hv hh).1 l hl with ⟨k, hk, hks, hdown⟩ | ⟨p, _, x, hx, hdown⟩
    · have hlen : j ≤ r.2.events.length := (Nat.le_succ j).trans hh.1
      have ht := laws.cutTime_mono j (j + 1) (Nat.le_succ j) hh.1
      obtain ⟨i', hi', p, w, hw, L, hL, hLs, hkL, hLw⟩ :=
        ih ⟨hlen, fun hf => hh.2 (r.2.point.faultyAt_mono ht hf)⟩ k hk
      exact ⟨i', hi'.trans (Nat.lt_succ_self j), p, w, hks ▸ hw, L, hL, hLs.trans hks,
        hdown.trans hkL, hLw⟩
    · have ⟨F, hF, _⟩ := hdown
      exact ⟨j, Nat.lt_succ_self j, p, x, hx, l, hl, rfl, ⟨F, hF, .refl⟩, hdown⟩

/-- **Every lock held at an honest cut has a writing confirmation of its own slot**
(`lockOrigin_slotted_held_atCut` without the held lock). -/
theorem lockOrigin_slotted_atCut (hv : (epbsSystem ep V).Valid r) {y : V} :
    ∀ i, HonestCut r y i → ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      ∃ i' < i, ∃ p w, SlottedConfirmation r y i' p l.slot w ∧ RunExtends r l.target w :=
  fun i hi l hl =>
    let ⟨i', hi', p, w, hw, _, _, _, hlL, hLw⟩ := lockOrigin_slotted_held_atCut hv i hi l hl
    ⟨i', hi', p, w, hw, hlL.trans hLw⟩

/-- Every stored lock at an honest cut lies below an earlier confirmation, or is genesis.
The target retains its refined status. -/
theorem cut_locks_anchored (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    (hi : HonestCut r y i) {l : Lock} (hl : l ∈ (Reads.atCut r y i).node.ac.locks) :
    Anchored r i l.target :=
  Or.inr (lock_origin_of_event_writers hv (fun _ hh _ h => lock_origin_in_event hv hh h) i hi l hl)

theorem locksAnchored : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r → ∀ y i, HonestCut r y i →
    ∀ l ∈ (Reads.atCut r y i).node.ac.locks, Anchored r i l.target :=
  fun _ sleepy _ _ _ _ hi _ hl => cut_locks_anchored sleepy.1.1 hi hl

private theorem anchored_of_lock_origin (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hh : HonestCut r y (j + 1)) {x : Node}
    (h : (∃ k ∈ (Reads.atCut r y j).node.ac.locks, RunExtends r x k.target) ∨
      ∃ p a, ConfirmedEvent r y j p a ∧ RunExtends r x a) : Anchored r (j + 1) x := by
  right
  rcases h with ⟨k, hk, hxk⟩ | ⟨p, a, ha, hxa⟩
  · have hle := Nat.le_succ j
    have ht := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      j (j + 1) hle hh.1
    have hj : HonestCut r y j := ⟨hle.trans hh.1, fun hf => hh.2 (r.2.point.faultyAt_mono ht hf)⟩
    obtain ⟨a, ⟨w, i, q, hi, hw, ha⟩, hka⟩ := lock_origin_of_event_writers hv
      (fun _ h _ hl => lock_origin_in_event hv h hl) j hj k hk
    exact ⟨a, ⟨w, i, q, hi.trans (Nat.lt_succ_self j), hw, ha⟩, hxk.trans hka⟩
  · exact ⟨a, ⟨y, j, p, Nat.lt_succ_self j, hh.2, ha⟩, hxa⟩

/-- Every lock in a logged pre-state is anchored by the containing honest event cut. -/
theorem entry_locks_anchored (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    (hh : HonestCut r y (j + 1)) {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : (eventLog r y j)[p]? = some e) {l : Lock} (hl : l ∈ e.acPre.locks) :
    Anchored r (j + 1) l.target :=
  anchored_of_lock_origin hv hh ((entry_lock_origin hv hh he hl).imp id fun ⟨q, _, x, hx, hext⟩ =>
    ⟨q, x, hx, hext⟩)

/-- A tick duty prefix, including the state read by `.attest`, has anchored lock targets. -/
theorem tickPre_locks_anchored (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat} {t : Time}
    (hh : HonestCut r y (j + 1)) (he : r.2.events[j]? = some (.tick y t))
    (hw : r.1.awake y t = true)
    {pre post : List Duty} (hd : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    {l : Lock} (hl : l ∈ (Family.tickPre r y j t pre).1.st.node.ac.locks) :
    Anchored r (j + 1) l.target := by
  obtain ⟨h0, step⟩ := lock_origins_steps hv hh
  obtain ⟨_, hpre⟩ := tickPre_locks_forward he hw hd h0 step
  exact anchored_of_lock_origin hv hh ((hpre l hl).imp (fun ⟨k, hk, _, h⟩ => ⟨k, hk, h⟩)
    fun ⟨q, _, x, hx, hext⟩ => ⟨q, x, confirmedEvent_iff_exists_slot.mpr ⟨_, hx⟩, hext⟩)

/-- An honest row names an entry below genesis or below a confirmation in the prefix
ending with the release event. Keep the confirmation witness for relaying the line. -/
theorem attestation_source_at_honest_release (clean : CleanRun r) {j : Nat}
    {w : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j)
    {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a))
    (hh : r.2.point.HonestAt w (evtTime r j)) :
    RunExtends r ⟨a.T, .pending⟩ ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ c, EventWithin r (j + 1) c ∧ RunExtends r ⟨a.T, .pending⟩ c := by
  have hv := clean.1
  obtain ⟨pre, post, hds, he, hw, l, hl, -, -, E, hE, hEr, -, X, -, hXr, hEX⟩ :=
    attest_source_lock r hs ho hm
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hcut : HonestCut r w (j + 1) := ⟨hj, hh⟩
  have hsub : (Family.tickPre r w j t pre).1.st.node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut hv hcut (tickPre_store_sub hv he hw hds h)
  have hCB := honestChildBinds_iff.mpr (honestChildBinds_of_run hv clean.2)
  have hEl := runExtends_pending_of_anc hCB
    (hsub hE) (Goldilocks.Anc.mono hsub hEX) l.target.status
  have hrow : RunExtends r ⟨a.T, .pending⟩ l.target := by
    rw [hEr, hXr] at hEl
    exact hEl
  rcases tickPre_locks_anchored hv hcut he hw hds hl with hg | ⟨c, hc, hlc⟩
  · exact Or.inl (hg ▸ hrow)
  · exact Or.inr ⟨c, hc, runExtends_trans hrow hlc⟩

theorem attestation_source_at_release (clean : CleanRun r) {j : Nat}
    {w : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j)
    {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a))
    (hh : r.2.point.HonestAt w r.2.horizon) :
    RunExtends r ⟨a.T, .pending⟩ ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ c, EventWithin r (j + 1) c ∧ RunExtends r ⟨a.T, .pending⟩ c := by
  have hj : j < r.2.events.length := by
    rcases hs with he | ⟨_, he⟩ <;> exact (List.getElem?_eq_some_iff.mp he).1
  have hhor := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1).cutTime_le_horizon
    (j + 1) hj
  exact attestation_source_at_honest_release clean hs ho hm fun hf => hh (r.2.faultyAt_mono hhor hf)

/-- An attestation released before the cast names a PENDING node comparable with
the exact origin status. The release index, not its timestamp, puts every lock
writer of the attest-time state in the strict cast prefix. -/
theorem compatible_of_attestation_before_cast (clean : CleanRun r) {x : Node} {N j : Nat}
    (hP : ∀ c, EventWithin r N c → CompatibleNodes r x c)
    (hg : RunExtends r ⟨ep.genesisRoot, .pending⟩ x)
    {w : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j)
    {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a))
    (hjN : j < N) (hh : r.2.point.HonestAt w r.2.horizon) :
    CompatibleNodes r x ⟨a.T, .pending⟩ := by
  rcases attestation_source_at_release clean hs ho hm hh with hg' | ⟨c, hc, hrc⟩
  · exact Or.inr (runExtends_trans hg' hg)
  · obtain ⟨u, n, p, hn, hu, hc⟩ := hc
    rcases hP c ⟨u, n, p, by omega, hu, hc⟩ with hxc | hcx
    · exact run_extends_total clean hxc hrc
    · exact Or.inr (runExtends_trans hrc hcx)

private def frozenTree (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (s : Nat) : Set (Beacon sp.n) :=
  {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
    Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp s) ∨ ∃ C ∈ Φ.tree, C.slot = s ∧ Φ.Anc B C}

/-- Full-tree viability does not identify a viable descendant retained by the freeze filter. -/
private def FrozenViableWitnessObligation {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (s : Nat) (B : Beacon sp.n) : Prop :=
  B ∈ Φ.viableTree Φ.tree →
    B ∈ frozenTree sp A Φ s ∧ ∃ W ∈ frozenTree sp A Φ s, W ∈ Φ.viableHeads ∧ Φ.Anc B W

private theorem FrozenViableWitnessObligation.viable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {B : Beacon sp.n} (h : FrozenViableWitnessObligation A Φ s B)
    (hB : B ∈ Φ.viableTree Φ.tree) : B ∈ Φ.viableTree (frozenTree sp A Φ s) :=
  ⟨(h hB).1, hB.2.1, (h hB).2⟩

/-- A held current-slot descendant of an actual viable witness bypasses the stamp test
for both the witness and every required ancestor below it. -/
private theorem FrozenViableWitnessObligation.of_current_descendant
    {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {s : Nat}
    {B W C : Beacon sp.n} (hW : W ∈ Φ.tree) (hV : W ∈ Φ.viableHeads) (hBW : Φ.Anc B W)
    (hC : C ∈ Φ.tree) (hCs : C.slot = s) (hWC : Φ.Anc W C) :
    FrozenViableWitnessObligation A Φ s B := by
  intro hB
  exact ⟨⟨hB.1, Or.inr ⟨C, hC, hCs, hBW.trans hWC⟩⟩,
    W, ⟨hW, Or.inr ⟨C, hC, hCs, hWC⟩⟩, hV, hBW⟩

/-- Receipt premise for a fresh FULL edge without a current binding waiver.
All three stamps are checked in the walk input, not at a later end cut. -/
private def FreshFullReceiptObligation {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (B : Beacon sp.n) : Prop :=
  let d := Goldilocks.AC.freeze sp (B.slot + 1)
  (∃ u < d, (B, u) ∈ A.blocks) ∧
    (∃ P e, (P, e) ∈ A.envelopes ∧ P.Binds B id ∧ e < d) ∧
    (∃ o < d, (payloadId B, o) ∈ A.observations)

private theorem FreshFullReceiptObligation.ready {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) (h : FreshFullReceiptObligation A B) :
    AC.freshFullReady sp A Φ (B.slot + 1) ⟨B.root, .full⟩ := by
  intro C hC _ he
  have hcb : C = B := hRoot hC hB (congrArg Node.root he.symm)
  subst C
  obtain ⟨⟨u, hu, hb⟩, ⟨P, e, hp, hbind, hearly⟩, o, ho, hob⟩ := h
  exact Or.inr ⟨⟨(B, u), hb, rfl, hu⟩, (P, e), hp, hbind, hearly, (payloadId B, o), hob, rfl, ho⟩

/-- At the support switch, the ready reader must resolve honest ballots that qualified
for the current batch, not merely hold their signatures. The witness is at its actual
stored-clock cut, not a cut picked by the global clock alone. -/
def CurrentHeadResolution (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y j, ReadyCut r y j →
    let L := Reads.atCut r y j
    let sp := Family.params L
    let s := sp.slot L.time
    sp.ts s + 2 * sp.Δ ≤ L.time →
    ∀ x i p v, HonestHeadAt r x i p v → v.slot = s →
      v ∈ (L.node.ac.headView (Goldilocks.Node.frame L.node) s ⊤).held →
      L.node.ac.headStamp (Goldilocks.Node.frame L.node) v < ⊤

section TopEvent

open Goldilocks (Store NodeBlock)

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

private theorem hmax_le_of_floor (hr : st.Reachable acp₀) {T E : NodeBlock P ACP}
    (hE : (st.σ E.root).h + 1 = st.hmax) (hET : st.Anc E T) :
    st.hmax ≤ (st.σ T.root).h + 1 :=
  hE ▸ Nat.succ_le_succ (Goldilocks.Healing.h_le_of_store_anc hr hET)

private theorem viable_above_top (hr : st.Reachable acp₀) {T Z : NodeBlock P ACP}
    (hcap : st.hmax ≤ (st.σ T.root).h + 1) (hJ : st.Anc st.J T) (hTZ : st.Anc T Z) :
    st.IsViable Z := by
  have hz := Goldilocks.Healing.h_le_of_store_anc hr hTZ
  by_cases h : st.hmax ≤ (st.σ Z.root).h
  · exact Or.inl h
  · exact Or.inr ⟨by omega, Or.inr (hJ.trans hTZ)⟩

private theorem viable_descendant (hr : st.Reachable acp₀) {Y Z : NodeBlock P ACP}
    (hY : st.IsViable Y) (hYZ : st.Anc Y Z) : st.IsViable Z := by
  have hz := Goldilocks.Healing.h_le_of_store_anc hr hYZ
  by_cases h : st.hmax ≤ (st.σ Z.root).h
  · exact Or.inl h
  · obtain ⟨hheight, hgap | hJ⟩ := hY.resolve_left (fun hy => h (hy.trans hz))
    · exact Or.inr ⟨by omega, Or.inl hgap⟩
    · exact Or.inr ⟨by omega, Or.inr (hJ.trans hYZ)⟩

/-- Above the top event an accepted block in the call frame cannot be a nonviable
walk parent. The floor and justification ancestry still come from the run's rows. -/
private theorem viableHead_above_top (hr : st.Reachable acp₀) {T E Z : NodeBlock P ACP}
    (hE : (st.σ E.root).h + 1 = st.hmax) (hET : st.Anc E T) (hJ : st.Anc st.J T)
    (hTZ : st.Anc T Z) (hZ : Z ∈ st.toFrame.tree) : Z ∈ st.toFrame.viableHeads :=
  ⟨hZ.1, hZ.2, viable_above_top hr (hmax_le_of_floor hr hE hET) hJ hTZ⟩

end TopEvent

/-- A top confirmation at the cast includes all strictly earlier calls, including
optimistic results of the same slot. Maximality is under refined ancestry, not time. -/
private def CallTopEvent (r : (epbsSystem ep V).Run) (i p : Nat) (T : Node) : Prop :=
  (∃ x k q, Earlier k q i p ∧ r.2.point.HonestAt x (evtTime r k) ∧ ConfirmedEvent r x k q T) ∧
  ∀ x k q U, Earlier k q i p → r.2.point.HonestAt x (evtTime r k) →
    ConfirmedEvent r x k q U → RunExtends r U T

/-- Retain the sample supplied by the common max-deadline lemma to the destination cut. -/
private theorem sample_at_cut_of_service {avail : PayloadId → Time → Prop}
    (hR : SampleService r avail)
    (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat} (hj : j ≤ r.2.events.length)
    {B : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)} {e₀ t w : Time}
    (hbind : P.Binds B id) (ha : avail (payloadId B) t) (hw : 0 ≤ w)
    (he : (P, e₀) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes)
    (hmin : ∀ τ, (P, τ) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes → e₀ ≤ τ)
    (hd : max (max t w) e₀ + r.1.ΔAC ≤ r.2.cutTime j)
    (hh : ∀ d, w ≤ d → d ≤ r.2.cutTime j → r.2.point.HonestAt y d)
    (haw : ∀ d, w ≤ d → d ≤ r.2.cutTime j → r.2.point.AwakeOnClosed y w d) :
    ∃ receipt < max (max t w) e₀ + r.1.ΔAC,
      (payloadId B, receipt) ∈ Reads.samples (Reads.atCut r y j).node.ac := by
  let a := max (max t w) e₀
  have hwa : w ≤ a := (le_max_right t w).trans (le_max_left ..)
  have hwd : w ≤ a + r.1.ΔAC := hwa.trans (le_add_of_nonneg_right r.1.ΔAC_pos.le)
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hH := hd.trans (laws.cutTime_le_horizon j hj)
  obtain ⟨i, hi, _, hit, _, receipt, hri, hr⟩ :=
    sample_before_max hR hbind ha hw he hmin hH (hh _ hwd hd) (haw _ hwd hd)
  have hij : i ≤ j := by
    by_contra! hji
    exact (not_lt_of_ge (laws.cutTime_mono j i hji.le hi)) (hit.trans_le hd)
  exact ⟨receipt, hri.trans_lt hit, samples_mono r.2 y hij hr⟩

/-- Fresh-PTC and older-viable-parent receipt budgets, measured from the preceding
slot start. In either case the reader has the sample before the next slot starts.
The source and exact envelope admission bounds are inputs, not consequences of ServiceR. -/
private theorem sample_before_switch_of_service {avail : PayloadId → Time → Prop}
    (hR : SampleService r avail) (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j ≤ r.2.events.length) {B : Beacon (Fintype.card V)}
    {P : Envelope (Fintype.card V)} {e₀ t w τ : Time}
    (hbind : P.Binds B id) (ha : avail (payloadId B) t) (hw : 0 ≤ w)
    (he : (P, e₀) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes)
    (hmin : ∀ u, (P, u) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes → e₀ ≤ u)
    (hbudget : max (max t w) e₀ ≤ τ + 3 * r.1.ΔAC)
    (hd : τ + 4 * r.1.ΔAC ≤ r.2.cutTime j)
    (hh : ∀ d, w ≤ d → d ≤ r.2.cutTime j → r.2.point.HonestAt y d)
    (haw : ∀ d, w ≤ d → d ≤ r.2.cutTime j → r.2.point.AwakeOnClosed y w d) :
    ∃ receipt < τ + 4 * r.1.ΔAC,
      (payloadId B, receipt) ∈ Reads.samples (Reads.atCut r y j).node.ac ∧
      (max (max t w) e₀ ≤ τ + 2 * r.1.ΔAC - 1 → receipt ≤ τ + 3 * r.1.ΔAC - 2) := by
  have hb := add_le_add_right hbudget r.1.ΔAC
  have hb' : max (max t w) e₀ + r.1.ΔAC ≤ τ + 4 * r.1.ΔAC := by
    change (_ : Int) ≤ _ at hb ⊢
    omega
  obtain ⟨receipt, ht, hm⟩ := sample_at_cut_of_service hR hv hj hbind ha hw he hmin
    (hb'.trans hd) hh haw
  refine ⟨receipt, ht.trans_le hb', hm, fun h => ?_⟩
  have hh' := add_le_add_right h r.1.ΔAC
  change (_ : Int) ≤ _ at hh' ⊢
  change (_ : Int) < _ at ht
  omega

/-- A read covers a prefix if FG has already finalized past it, or if both local
inputs to the confirmed read cover it above the frame root. -/
def ReadCoversAt (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (x : Node) : Prop :=
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
    (Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (headReadAtCut r y i))

theorem readCoversAt_iff {y : V} {i : Nat} {x : Node} : ReadCoversAt r y i x ↔
    let L := Reads.atCut r y i
    let Φ := Goldilocks.Node.frame L.node
    RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
      (Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
        Extends Φ x (headReadAtCut r y i)) := by rfl

/-- This is the local half of directional extension: a covered prefix lies below the
actual refined read. Establishing cover at the later ready cut is a separate obligation. -/
theorem read_extends_of_cover (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {x : Node}
    (hy : HonestCut r y i) (hx : ReadCoversAt r y i x) :
    RunExtends r x (confirmedReadAtCut r y i) := by
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  let f : Node := ⟨Φ.F.root, .pending⟩
  let good := fun z => Extends Φ f z ∧ Extends Φ z L.node.ac.latestConfirmed ∧
    Extends Φ z (headReadAtCut r y i)
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have ht := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hTree : Φ.tree.Finite := ht.1.subset fun _ hb => hb.1
  have hRoot : Set.InjOn Goldilocks.Block.root Φ.tree :=
    fun _ hB _ hC hEq => ht.2.1.1 hB.1 hC.1 hEq
  have hF : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  have hsub : Φ.tree ⊆ HonestBlocks r :=
    fun _ hB => honestBlocks_of_cut hv hy hB.1
  change RunExtends r x ((Confirmation.deepest Φ good).getD f)
  rcases hx with hx | hx
  · apply hx.trans
    apply runExtends_of_frame hsub hF
    cases h : Confirmation.deepest Φ good with
    | none => exact .refl
    | some m => exact (Confirmation.deepest_spec h).1.1
  · have hx : good x := hx
    obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hx
      (fun _ hz => root_of_extends ⟨Φ.F, hF, rfl⟩ hz.1)
    rw [hm]
    apply runExtends_of_frame hsub hF
    exact Confirmation.extends_deepest hTree hRoot hm hx
      (extends_total hRoot hx.2.1 (Confirmation.deepest_spec hm).1.2.1)

/-- A record write preserves the old record when its candidate is below it; otherwise
the incoming candidate must already cover the old record in the honest run. -/
private theorem record_write_preserves_cover {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {x candidate : Node}
    (hx : RunExtends r x A.latestConfirmed)
    (hforward : ¬ Extends Φ candidate A.latestConfirmed →
      RunExtends r A.latestConfirmed candidate) :
    RunExtends r x (AC.record sp A Φ candidate).latestConfirmed := by
  classical
  unfold AC.record
  split
  · exact hx
  · rename_i h
    exact hx.trans (hforward h)

/-- The record/read disjunction follows from local head cover above the finalized
root, or run-level cover by the finalized root after pruning. -/
private theorem record_read_of_head_cover (hv : (epbsSystem ep V).Valid r)
    {y : V} {i : Nat} (hi : HonestCut r y i)
    (hcover : ReadCoversAt r y i (Reads.atCut r y i).node.ac.latestConfirmed) :
    RunExtends r (Reads.atCut r y i).node.ac.latestConfirmed (confirmedReadAtCut r y i) ∨
      RunExtends r (Reads.atCut r y i).node.ac.latestConfirmed
        ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ := by
  rcases hcover with hF | hloc
  · exact Or.inr hF
  · exact Or.inl (read_extends_of_cover hv hi (Or.inr hloc))

private def RecordOrF (r : (epbsSystem ep V).Run) (y : V) (x : Node) (i : Nat) : Prop :=
  RunExtends r x (Reads.atCut r y i).node.ac.latestConfirmed ∨
    RunExtends r x ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩

/-- Suffices to prove cover across one engine event; honesty at the destination
ensures each preceding cut in the interval is honest. -/
private theorem recordOrF_mono_of_step (hv : (epbsSystem ep V).Valid r)
    (step : ∀ y i x, HonestCut r y (i + 1) → RecordOrF r y x i → RecordOrF r y x (i + 1))
    {y : V} {i j : Nat} {x : Node} (hij : i ≤ j) (hj : HonestCut r y j)
    (hx : RecordOrF r y x i) : RecordOrF r y x j := by
  induction j with
  | zero => exact (Nat.eq_zero_of_le_zero hij) ▸ hx
  | succ j ih =>
    by_cases h : i ≤ j
    · have hlen : j ≤ r.2.events.length := (Nat.le_succ j).trans hj.1
      have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have htime := laws.cutTime_mono j (j + 1) (Nat.le_succ j) hj.1
      have hh : HonestCut r y j := ⟨hlen, fun hf => hj.2 (r.2.faultyAt_mono htime hf)⟩
      exact step y j x hj (ih h hh)
    · have heq : i = j + 1 := by omega
      exact heq ▸ hx

/-- The two consequences of the Sleepy invariant used by the row reductions. -/
structure SleepyInvariant (r : (epbsSystem ep V).Run) : Prop where
  eventSafety : ∀ i x y, i ≤ r.2.events.length →
    EventWithin r i x → EventWithin r i y → CompatibleNodes r x y
  extension : ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
    RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j)

end Consensus.EpbsGoldilocks

end
