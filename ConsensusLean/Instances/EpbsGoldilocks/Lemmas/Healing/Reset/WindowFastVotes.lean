module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusFirst
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCarry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Fast locks carried by later honest votes, without a drain

The joint induction (`ballotAbove_of_joint_sources`) over the joint fast locks of floor `σ`
held by `z`, after the GST `g ≤ ts σ`, in a healthy run with network service to `z`. The carry
step comes from a majority cover at each cast (`lockCarryCore_of_majorityCover`). At the first
successor the cover is the lock writer's quorum relayed to the cast
(`first_transfer_cover_of_service`); at later successors it is the previous slot's honest seats
(`laterSlot_voterCover_of_service`). The FG fact at the cast (`FGAtCast`), the walk domain on the
lock's line and the walk anchor (`ConfWalkDomainBefore`, `ConfAnchorBefore`) are named
inputs, stated under the induction's hypotheses so that their suppliers use only strictly
earlier events. The drained
analogue is `highCarry_at` (FastCarry.lean). The stock analogue is the Carry/Later induction
(Goldilocks/Lemmas/AC/Steps/Compatible/Later.lean; Milestones/Spec/AC/Premises.lean, Carry). -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The joint fast locks of floor `σ` held by `z`. -/
abbrev JointHeld (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) : Lock → Nat → Prop :=
  fun l n => JointLock r σ l n ∧ n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z

/-- A node of a frame block's root extends the block's PENDING node. -/
private theorem extends_rootPending' {n : Nat} {Φ : Frame n} {b : Beacon n} (hb : b ∈ Φ.tree)
    {y : Node} (hy : b.root = y.root) : Extends Φ ⟨b.root, .pending⟩ y := by
  by_cases hs : y.status = .pending
  · obtain ⟨yr, ys⟩ := y
    dsimp only at hs hy
    subst hs hy
    exact .refl
  · exact Relation.ReflTransGen.single ⟨b, hb, rfl, Or.inl ⟨rfl, hy.symm, hs⟩⟩

/-- **The majority cover for the joint fast locks**, without a drain: the lock writer's
relayed quorum at the first successor, the previous slot's honest seats at later ones. -/
theorem majorityCastCover_jointHeld (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ) :
    MajorityCastCover r z (JointHeld r σ z) := by
  refine majorityCastCover_iff.mpr ?_
  intro l n hl _ P hP hPr a j ha hjz hlt _ hprior hRH hRR q hq hqa hqh A hA b hb hbr
  have hσl := jointLock_slot_ge hl.1
  rcases Nat.lt_or_ge (l.slot + 1) a.slot with hnext | hfirst
  · obtain ⟨S, -, hS, hcount⟩ := laterSlot_voterCover_of_service hv hnc hH hzH hCH hgσ hσl hP ha
      hjz hnext (fun b' j' hj' hb' hs' => hPr ▸ hprior b' j' hj' hb' hs') hRH hRR hq hqa hqh hA
      hb hbr
    exact ⟨S, hS, hcount⟩
  · have hls : a.slot = l.slot + 1 := by omega
    obtain ⟨v₀, j', q', x, hW, -, hFW⟩ := jointLock_writer_fast hv hl.1
    have hlfast : l.fast = true := by
      rcases jointLock_iff.mp hl.1 with h | ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _⟩
      · obtain ⟨-, -, -, -, hf, -⟩ := honestFastLock_iff.mp h
        exact hf
      · exact hf
    have hgl : g ≤ 4 * r.1.ΔAC * l.slot :=
      hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσl)
        (by have := r.1.ΔAC_pos; positivity))
    obtain ⟨S, -, hS, hcount⟩ := first_transfer_cover_of_service hv hnc hnet hzH hCH hgσ hσl
      hl.2.1 hl.2.2 hW hFW hlfast (restarts_le_of_healthy hv hH hgl v₀ j') hP hPr ha hjz hls
      hq hqa hqh hA hb hbr
    refine ⟨S, fun k hk => ?_, hcount⟩
    obtain ⟨hkp, hk⟩ := hS k hk
    refine ⟨hkp, hk.imp id fun ⟨c, hc, hck, hcs, hlc⟩ => ⟨c, hc, hck, hcs, ?_⟩⟩
    exact (extends_rootPending' hb (hbr.trans hPr)).trans hlc

/-- **Joint fast locks are carried by every later honest vote**, without a drain. In a healthy
run with network service to `z ≤ horizon`, after the GST `g ≤ ts σ` with fewer than half of each
committee from `σ` faulty, every joint fast lock of floor `σ` held by `z` is below every honest
HEAD of a later slot emitted by `z`, given the FG fact at the cast and the walk domain and anchor
on the lock's line (named inputs). -/
theorem ballotAbove_jointHeld (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    (hFG : FGAtCast r z (JointHeld r σ z))
    (hDom : ConfWalkDomainBefore r z (JointHeld r σ z))
    (hAnc : ConfAnchorBefore r z (JointHeld r σ z)) :
    ∀ l n, JointHeld r σ z l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z →
      l.slot < b.slot → BallotAbove r l.target.root b := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hQg : ∀ l n, JointHeld r σ z l n → g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l n hl => hgσ.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast jointLock_slot_ge hl.1) (by linarith))
  exact ballotAbove_of_joint_sources hv hnc (headRelay_of_netService hv hnet)
    (countedBefore_iff.mpr fun l n hl =>
      countedBefore_iff.mp (countedBefore_joint hv hCH) l n hl.1)
    hQg
    (sameSlotComparable_mono (fun l n hl => hl.1)
      (sameSlotComparable_iff.mpr (jointLocks_sameSlot_of_netService hv hnc hnet hCH hgσ)))
    (resolvedRelay_of_netService hv hnc hnet) (lockLineSampled_of_netService hv hnet _)
    (lockCarryCore_of_majorityCover_before hv hnc hFG hDom hAnc
      (majorityCastCover_jointHeld hv hnc hnet hzH hH hCH hgσ))

/-- **The vote form for a proposer cover**: a joint fast lock of floor `σ` held by `z` with beacon
`P` has every honest HEAD of a later slot emitted by `z` run-above `⟨P, PENDING⟩`
(`ballotAbove_jointHeld` and the binding of honest children, `runExtends_pending_of_anc`). This
is `habove` of `proposerCover_liveLocks_of_votes` and `proposerCover_committee_of_votes`, for
all emitted ballots, not only the horizon-honest ones. -/
theorem runExtends_votes_jointHeld (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    (hFG : FGAtCast r z (JointHeld r σ z))
    (hDom : ConfWalkDomainBefore r z (JointHeld r σ z))
    (hAnc : ConfAnchorBefore r z (JointHeld r σ z)) {l : Lock} {n : Nat}
    (hl : JointHeld r σ z l n)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → l.slot < b.slot →
      RunExtends r ⟨P.root, .pending⟩ b.target := by
  intro b j hb hjz hlt
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp
    (ballotAbove_jointHeld hv hnc hnet hzH hH hCH hgσ hFG hDom hAnc l n hl b j hb hjz hlt)
  have hcoh := heldBlocks_coherent hv hnc
  obtain rfl : R = P := hcoh.1 (honestBlocks_subset_held hR) (honestBlocks_subset_held hP)
    (hRr.trans hPr.symm)
  have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT b.target.status
  rw [hTr] at h
  exact h

/-- **The written fast locks of floor `σ` held by `z`**: fast locks of slot at least `σ` with an
honest writer (`WrittenBy`, `FastWriter`) before the holding cut `n`, held by `z`. The induction
uses a lock only through its writer and the writer's counted ballot, so this family contains the
joint fast locks (`writtenLock_of_jointHeld`) and the fast locks in the pre-state of any honest
logged entry (`writtenLock_of_entry`). -/
abbrev WrittenLock (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) : Lock → Nat → Prop :=
  fun l n => (∃ v k q x, WrittenBy r l n v k q x ∧ FastWriter r l v k q) ∧ l.fast = true ∧
    σ ≤ l.slot ∧ n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z

theorem writtenLock_of_jointHeld (hv : (epbsSystem ep V).Valid r) {σ : Nat} {z : Time}
    {l : Lock} {n : Nat} (h : JointHeld r σ z l n) : WrittenLock r σ z l n := by
  obtain ⟨v, k, q, x, hW, -, hFW⟩ := jointLock_writer_fast hv h.1
  refine ⟨⟨v, k, q, x, hW, hFW⟩, ?_, jointLock_slot_ge h.1, h.2.1, h.2.2⟩
  rcases jointLock_iff.mp h.1 with h' | ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _⟩
  · obtain ⟨-, -, -, -, hf, -⟩ := honestFastLock_iff.mp h'
    exact hf
  · exact hf

/-- A fast lock in the pre-state of an honest logged entry at event `j` is a written lock held at
`j + 1` (`entry_fastLock_writer`). -/
theorem writtenLock_of_entry (hv : (epbsSystem ep V).Valid r) {σ : Nat} {z : Time} {y : V}
    {j p : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true) (hσ : σ ≤ l.slot)
    (hz : evtTime r j ≤ z) : WrittenLock r σ z l (j + 1) := by
  obtain ⟨v, k, q, x, hW, hFW⟩ := entry_fastLock_writer hv hy he hl hf
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  exact ⟨⟨v, k, q, x, hW, hFW⟩, hf, hσ, hj, hz⟩

/-- A written lock's slot starts no later than its writer's event. -/
theorem slotStart_le_of_writtenBy (hv : (epbsSystem ep V).Valid r) {l : Lock} {n k : Nat}
    {v : V} {q : Tally (Fintype.card V)} {x : Node} (hw : WrittenBy r l n v k q x) :
    slotStart r l.slot ≤ evtTime r k := by
  obtain ⟨-, hkl, -, hq, hqs, -, hc, -⟩ := writtenBy_iff.mp hw
  have hle : q.time ≤ evtTime r k := (tally_frame_retained r.2
    (show r.2.ExecutionValid from hv) v k hkl q hq).1.le
  rw [← hqs]
  rcases Compat.confirms_iff.mp hc with ⟨hr, _⟩ | ⟨ho, _⟩
  · obtain ⟨_, _, _, -, A, hA, _⟩ := Family.regular_event hv v hq hr
    have hclock : q.time = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC :=
      (AC.regTally_iff.mp hA).1
    unfold slotStart
    push_cast at hclock
    linarith only [hclock, hle, r.1.ΔAC_pos]
  · have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) v k hkl q hq).1
    have hqs' := (AC.optTally_iff.mp (Family.optimistic_event hv v hq ho)).1
    have h0 : 0 ≤ q.time := by
      rw [hqt]
      have hv' : r.2.ExecutionValid := hv
      simp only [Model.Run.cutTime, List.getElem?_eq_getElem hkl]
      exact (hv'.in_horizon _ (List.getElem_mem hkl)).1
    exact ((ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r v k)) h0 q.slot).mpr
      (by rw [hqs'])).trans hle

/-- An emitted ballot's target names an honest block. -/
private theorem emitted_target_honest' (hv : (epbsSystem ep V).Valid r)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j) :
    ∃ T ∈ HonestBlocks r, T.root = c.target.root := by
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp hc
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  exact ⟨T, store_subset_honestBlocks hv (emittedAt_lt_length hv hc) (hcut ▸ hqh) hT, hTr⟩

/-- A node below an emitted ballot's target, at the beacon level. -/
private theorem ballotAbove_of_runExtends' (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {c : HeadVote (Fintype.card V)} {j : Nat}
    (hc : EmittedAt r c j) {x : Node} (h : RunExtends r x c.target) :
    (∃ X ∈ HonestBlocks r, X.root = x.root) ∧ BallotAbove r x.root c := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  obtain ⟨X, hX, hXr⟩ := root_of_extends_left (Φ := ⟨HonestBlocks r, B0, ∅⟩)
    (emitted_target_honest' hv hc) hE
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hXr.symm
  rw [hxe] at hE
  obtain ⟨Y, hY, hYr, hXY⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE
  exact ⟨⟨X, hX, hXr⟩, ballotAbove_iff.mpr ⟨X, hX, hXr, Y, hY, hYr, hXY⟩⟩

/-- **A written lock's counted ballot**: a horizon-honest ballot of its slot, emitted before the
holding cut, run-above its target (`fastWriter_countedBallot`); its target names an honest
block. -/
theorem writtenLock_counted (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} {z : Time} (hzH : z ≤ r.2.horizon)
    (hCH : CommitteeHonestHalf r σ) {l : Lock} {n : Nat} (hl : WrittenLock r σ z l n) :
    (∃ R ∈ HonestBlocks r, R.root = l.target.root) ∧
      ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧ RunExtends r l.target a.target ∧
        BallotAbove r l.target.root a ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
  obtain ⟨⟨v, k, q, x, hW, hFW⟩, hf, hσ, hn, hnz⟩ := hl
  have hkn := (writtenBy_iff.mp hW).1
  have hkl := (writtenBy_iff.mp hW).2.1
  have hkH : evtTime r k ≤ r.2.horizon :=
    ((cutTime_le hv (by omega) hn).trans hnz).trans hzH
  have hhalf := committeeHonestHalf_iff.mp hCH l.slot hσ
    ((slotStart_le_of_writtenBy hv hW).trans hkH)
  obtain ⟨a, i, hik, ha, has, hla, hah⟩ := fastWriter_countedBallot hv hW hFW hf hhalf
  obtain ⟨hR, hab⟩ := ballotAbove_of_runExtends' hv hnc ha hla
  exact ⟨hR, a, i, by omega, ha, has, hla, hab, hah⟩

/-- **Written locks of one slot are comparable** (`sourceLocks_sameSlot` on the writers). -/
theorem writtenLocks_sameSlot (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) : SameSlotComparable r (WrittenLock r σ z) z := by
  refine sameSlotComparable_iff.mpr ?_
  intro l₁ n₁ l₂ n₂ h₁ h₂ hs hsz
  have hgl : g ≤ 4 * r.1.ΔAC * l₁.slot :=
    hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁.2.2.1)
      (by have := r.1.ΔAC_pos; positivity))
  obtain ⟨⟨v₁, j₁, q₁, x₁, hw₁, -⟩, -, hσ₁, -, -⟩ := id h₁
  obtain ⟨⟨v₂, j₂, q₂, x₂, hw₂, -⟩, -, -, -, -⟩ := id h₂
  have hR := regularRelayed_of_netService hv hnet
  have hO := optimisticRelayed_of_netService hv hnet
  have kind : ∀ {l n v j q x}, WrittenBy r l n v j q x →
      q.kind = .regular ∨ q.kind = .optimistic := by
    intro l n v j q x hw
    rcases Compat.confirms_iff.mp (writtenBy_iff.mp hw).2.2.2.2.2.2.1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hnode : NodesComparable r l₁.target l₂.target := by
    rcases kind hw₁ with hk₁ | hk₁ <;> rcases kind hw₂ with hk₂ | hk₂
    · exact regular_written_comparable hv hnc hR hw₁ hw₂ hk₁ hk₂ hs hgl hsz
    · exact nodesComparable_iff.mpr (nodesComparable_iff.mp
        (optimistic_regular_comparable hv hnc hO hw₂ hw₁ hk₂ hk₁ hs.symm (hs ▸ hgl)
          (hs ▸ hsz))).symm
    · exact optimistic_regular_comparable hv hnc hO hw₁ hw₂ hk₁ hk₂ hs hgl hsz
    · exact optimistic_optimistic_comparable hv hnc hCH (honestEmitsOnce_of_run hv) hw₁ hw₂
        hk₁ hk₂ hs hσ₁ (by linarith only [hsz, hzH, r.1.ΔAC_pos])
  exact rootsComparable_of_nodesComparable hv hnc (writtenLock_counted hv hnc hzH hCH h₁).1
    (writtenLock_counted hv hnc hzH hCH h₂).1 hnode

/-- **The majority cover for the written fast locks**, without a drain: the lock writer's
relayed quorum at the first successor, the previous slot's honest seats at later ones. -/
private theorem majorityCastCover_of_writtenLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    {Q : Lock → Nat → Prop} (hQ : ∀ l n, Q l n → WrittenLock r σ z l n) :
    MajorityCastCover r z Q := by
  refine majorityCastCover_iff.mpr ?_
  intro l n hl _ P hP hPr a j ha hjz hlt _ hprior hRH hRR q hq hqa hqh A hA b hb hbr
  obtain ⟨⟨v₀, j', q', x, hW, hFW⟩, hlfast, hσl, hn, hnz⟩ := hQ l n hl
  rcases Nat.lt_or_ge (l.slot + 1) a.slot with hnext | hfirst
  · obtain ⟨S, -, hS, hcount⟩ := laterSlot_voterCover_of_service hv hnc hH hzH hCH hgσ hσl hP ha
      hjz hnext (fun b' j' hj' hb' hs' => hPr ▸ hprior b' j' hj' hb' hs') hRH hRR hq hqa hqh hA
      hb hbr
    exact ⟨S, hS, hcount⟩
  · have hls : a.slot = l.slot + 1 := by omega
    have hgl : g ≤ 4 * r.1.ΔAC * l.slot :=
      hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσl)
        (by have := r.1.ΔAC_pos; positivity))
    obtain ⟨S, -, hS, hcount⟩ := first_transfer_cover_of_service hv hnc hnet hzH hCH hgσ hσl
      hn hnz hW hFW hlfast (restarts_le_of_healthy hv hH hgl v₀ j') hP hPr ha hjz hls
      hq hqa hqh hA hb hbr
    refine ⟨S, fun k hk => ?_, hcount⟩
    obtain ⟨hkp, hk⟩ := hS k hk
    refine ⟨hkp, hk.imp id fun ⟨c, hc, hck, hcs, hlc⟩ => ⟨c, hc, hck, hcs, ?_⟩⟩
    exact (extends_rootPending' hb (hbr.trans hPr)).trans hlc

theorem majorityCastCover_writtenLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ) :
    MajorityCastCover r z (WrittenLock r σ z) :=
  majorityCastCover_of_writtenLock hv hnc hnet hzH hH hCH hgσ (fun _ _ h => h)

/-- **Written fast locks are carried by every later honest vote**, without a drain. In a
healthy run with network service to `z ≤ horizon`, after the GST `g ≤ ts σ` with fewer than half
of each committee from `σ` faulty, every written fast lock of floor `σ` held by `z` is below
every honest HEAD of a later slot emitted by `z`, given the FG fact at the cast and the walk
domain and anchor on the lock's line from strictly earlier events (named inputs). -/
theorem ballotAbove_writtenLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    (hFG : FGAtCast r z (WrittenLock r σ z))
    (hDom : ConfWalkDomainBefore r z (WrittenLock r σ z))
    (hAnc : ConfAnchorBefore r z (WrittenLock r σ z)) :
    ∀ l n, WrittenLock r σ z l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z →
      l.slot < b.slot → BallotAbove r l.target.root b := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hQg : ∀ l n, WrittenLock r σ z l n → g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l n hl => hgσ.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hl.2.2.1) (by linarith))
  exact ballotAbove_of_joint_sources hv hnc (headRelay_of_netService hv hnet)
    (countedBefore_iff.mpr fun l n hl => by
      obtain ⟨-, a, j, hj, ha, has, -, hab, -⟩ := writtenLock_counted hv hnc hzH hCH hl
      exact ⟨a, j, hj, ha, has, hab⟩)
    hQg (writtenLocks_sameSlot hv hnc hnet hzH hCH hgσ)
    (resolvedRelay_of_netService hv hnc hnet) (lockLineSampled_of_netService hv hnet _)
    (lockCarryCore_of_majorityCover_before hv hnc hFG hDom hAnc
      (majorityCastCover_writtenLock hv hnc hnet hzH hH hCH hgσ))

/-- **The vote form for a proposer cover**: a written fast lock of floor `σ` held by `z` with
beacon `P` has every honest HEAD of a later slot emitted by `z` run-above `⟨P, PENDING⟩`
(`ballotAbove_writtenLock` and the binding of honest children, `runExtends_pending_of_anc`). This
is `habove` of `proposerCover_liveLocks_of_votes` and `proposerCover_committee_of_votes`, for
all emitted ballots, not only the horizon-honest ones. -/
theorem runExtends_votes_writtenLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    (hFG : FGAtCast r z (WrittenLock r σ z))
    (hDom : ConfWalkDomainBefore r z (WrittenLock r σ z))
    (hAnc : ConfAnchorBefore r z (WrittenLock r σ z)) {l : Lock} {n : Nat}
    (hl : WrittenLock r σ z l n)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → l.slot < b.slot →
      RunExtends r ⟨P.root, .pending⟩ b.target := by
  intro b j hb hjz hlt
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp
    (ballotAbove_writtenLock hv hnc hnet hzH hH hCH hgσ hFG hDom hAnc l n hl b j hb hjz hlt)
  have hcoh := heldBlocks_coherent hv hnc
  obtain rfl : R = P := hcoh.1 (honestBlocks_subset_held hR) (honestBlocks_subset_held hP)
    (hRr.trans hPr.symm)
  have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT b.target.status
  rw [hTr] at h
  exact h

/-- **The vote form at an honest entry's warm fast lock** (`runExtends_votes_writtenLock` with
`writtenLock_of_entry`): for a fast lock in the pre-state of an honest logged entry at event `j`
by `z`, of slot at least `σ`, every honest HEAD of a later slot emitted by `z` is run-above the
PENDING node of the lock's beacon. -/
theorem runExtends_votes_entryLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    (hFG : FGAtCast r z (WrittenLock r σ z))
    (hDom : ConfWalkDomainBefore r z (WrittenLock r σ z))
    (hAnc : ConfAnchorBefore r z (WrittenLock r σ z)) {y : V} {j p : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true) (hσ : σ ≤ l.slot)
    (hz : evtTime r j ≤ z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hPr : P.root = l.target.root) :
    ∀ b i, EmittedAt r b i → r.2.cutTime (i + 1) ≤ z → l.slot < b.slot →
      RunExtends r ⟨P.root, .pending⟩ b.target :=
  runExtends_votes_writtenLock hv hnc hnet hzH hH hCH hgσ hFG hDom hAnc
    (writtenLock_of_entry hv hy he hl hf hσ hz) hP hPr
open Goldilocks in
/-- **The FG fact at the cast for the written locks, in a frame window.** In a clean run with a
frame window `[lo, hi]` from `ts σ` and the FG margin, every later honest cast by `z ≤ hi` of a
written lock's successor has its frame's finalized block comparable with the lock's beacon `P`.
The lock's counted ballot, cast inside the window, has a viable descendant `W` of `P` in its cast
store (`emitted_target_viable_descendant`); the window puts every honest call's finalized block
below `W` without the caster holding `W` (`floor_anc_of_frameWindow`); so the finalized block and
`P` are two ancestors of `W`. Uses no induction fact. -/
theorem fgAtCast_writtenLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hclean : CleanRun r)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {σ : Nat} {z : Time} (hzH : z ≤ r.2.horizon) (hCH : CommitteeHonestHalf r σ)
    (hlo : lo ≤ 4 * r.1.ΔAC * σ) (hzhi : z ≤ hi) : FGAtCast r z (WrittenLock r σ z) := by
  refine fgAtCast_iff.mpr ?_
  intro l n hl P hP hPr a j ha hjz hlt _ _ q hq hqa hqh
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hσl := hl.2.2.1
  have hn := hl.2.2.2.1
  have hnz := hl.2.2.2.2
  -- the counted ballot and its viable descendant
  obtain ⟨-, c, i, hin, hc, hcs, -, hcab, hcH⟩ := writtenLock_counted hv hnc hzH hCH hl
  have hil := emittedAt_lt_length hv hc
  have hci : evtTime r i ≤ z := (cutTime_le hv (by omega) hn).trans hnz
  have hcih : r.2.point.HonestAt (r.2.key c.signer) (evtTime r i) :=
    fun hf => hcH (r.2.point.faultyAt_mono (hci.trans hzH) hf)
  have hσts (m : Nat) (hm : σ ≤ m) : lo ≤ 4 * r.1.ΔAC * m :=
    hlo.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by linarith))
  have hcl : lo ≤ evtTime r i := (hσts c.slot (hcs ▸ hσl)).trans (emittedAt_time hv hc).1
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hcab
  obtain rfl : R = P := hinj hR hP (hRr.trans hPr.symm)
  obtain ⟨p, hp, Wb, hWb, hWV, hTW⟩ := emitted_target_viable_descendant hW hclean hc hcih hcl
    (hci.trans hzhi) hmargin hT hTr
  -- the cast's store and its finalized block
  have hjz' : evtTime r j ≤ z := hjz
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hvj : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := by
    change r.2.point.HonestAt _ (r.2.cutTime (j + 1)); rw [hcut]; exact hqh
  have hjl : lo ≤ evtTime r j :=
    (hσts a.slot (by omega)).trans (emittedAt_time hv ha).1
  obtain ⟨p', hp', hframe, -⟩ := fgAtCast_of_frameWindow hv hW hclean
    (lineHeight_of_viable hW hclean hp hcih hcl (hci.trans hzhi) hWb hWV) hmargin hq hqa hvj
    hjl (hjz'.trans hzhi)
  have hFW := floor_anc_of_frameWindow hW hclean hp hp' hcih hvj hcl (hci.trans hzhi) hjl
    (hjz'.trans hzhi) hWb hWV hmargin
  have hjlen := emittedAt_lt_length hv ha
  have hr := reachable_fgBeforeCall (r := r) (r.2.key a.signer) j p'
  have hXH : (fgBeforeCall r (r.2.key a.signer) j p').F ∈ HonestBlocks r :=
    fgBeforeCall_honestBlocks hv hjlen hvj (Store.cache_invariants _ _ _ _ hr).1
  refine ⟨_, hXH, by rw [hframe]; rfl, ?_⟩
  exact anc_comparable_of_common hinj (hRT.trans hTW) hFW

/-! ### Slow locks: the written locks of any kind -/

/-- **The written locks of floor `σ` held by `z`, fast or slow**: `WrittenLock` without
`l.fast`, with the writer's optimistic reads writing fast locks only. A held slow lock has a
regular writer (`slowLock_regular_writer`). -/
abbrev WrittenAny (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) : Lock → Nat → Prop :=
  fun l n => (∃ v k q x, WrittenBy r l n v k q x ∧ (q.kind = .optimistic → l.fast = true) ∧
    FastWriter r l v k q) ∧ σ ≤ l.slot ∧ n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z

theorem writtenAny_of_writtenLock {σ : Nat} {z : Time} {l : Lock} {n : Nat}
    (h : WrittenLock r σ z l n) : WrittenAny r σ z l n := by
  obtain ⟨⟨v, k, q, x, hW, hFW⟩, hf, hσ, hn, hz⟩ := h
  exact ⟨⟨v, k, q, x, hW, fun _ => hf, hFW⟩, hσ, hn, hz⟩

/-- An honest block of the genesis root is the parentless genesis block. -/
private theorem honest_genesis_parentless {C : Beacon (Fintype.card V)}
    (hC : C ∈ HonestBlocks r) (hCr : C.root = ep.genesisRoot) : C.parent = none := by
  obtain ⟨y, i, -, -, -, -, -, hCi⟩ := hC
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hCg := hacc.2.1.1 hCi hacc.2.2.1 (show C.root = _ from hCr)
  rw [hCg]; rfl

/-- A node run-above a non-genesis node is off genesis. -/
private theorem root_ne_genesis_of_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y x : Node} (h : RunExtends r y x)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = y.root)
    (hg : y.root ≠ ep.genesisRoot) : x.root ≠ ep.genesisRoot := by
  intro hx
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  have hE' : Extends ⟨HonestBlocks r, B0, ∅⟩ ⟨P.root, y.status⟩ x := by rw [hPr]; exact hE
  obtain ⟨C, hC, hCr, hPC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hP hE'
  have hpar := honest_genesis_parentless hC (hCr.trans hx)
  obtain rfl : P = C := by
    rcases Relation.ReflTransGen.cases_tail hPC with h | ⟨D, -, hDC⟩
    · exact h.symm ▸ rfl
    · obtain ⟨-, -, hp⟩ := hDC
      rw [hpar] at hp
      cases hp
  exact hg (hPr.symm.trans (hCr.trans hx))

/-- **A written lock's counted ballot, fast or slow**: a horizon-honest ballot of its slot,
emitted before the holding cut, run-above its target. Fast locks: `fastWriter_countedBallot`;
slow locks have a regular writer, and its majority meets an honest relayed supporter
(`slowCarry_regularSupporter_of_service`). -/
theorem writtenAny_counted (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat)) {l : Lock} {n : Nat}
    (hl : WrittenAny r σ z l n) :
    (∃ R ∈ HonestBlocks r, R.root = l.target.root) ∧
      ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧ RunExtends r l.target a.target ∧
        BallotAbove r l.target.root a ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
  obtain ⟨⟨v, k, q, x, hW, hko, hFW⟩, hσ, hn, hnz⟩ := hl
  by_cases hf : l.fast = true
  · exact writtenLock_counted hv hnc hzH hCH ⟨⟨v, k, q, x, hW, hFW⟩, hf, hσ, hn, hnz⟩
  obtain ⟨hkn, hkl, hvh, hq, hqs, -, hc, hlx⟩ := writtenBy_iff.mp hW
  have hk : q.kind = .regular := by
    rcases Compat.confirms_iff.mp hc with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (hko h) hf
  have hkz : r.2.cutTime (k + 1) ≤ z := (cutTime_le hv (by omega) hn).trans hnz
  have hR := regularRead_of_confirms hkl hvh hq hk hqs hc
  have hg' : g ≤ 4 * r.1.ΔAC * (l.slot - 1 : Nat) :=
    hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ - 1 ≤ l.slot - 1 by omega))
      (by have := r.1.ΔAC_pos; positivity))
  obtain ⟨a, -, j, hjk, ha, has, hah, hax⟩ :=
    slowCarry_regularSupporter_of_service hv hnet hzH hH hR hkz (by omega) hg'
  have hla := runExtends_trans hlx (runExtends_of_tally hv hkl hvh hq hax)
  obtain ⟨hRb, hab⟩ := ballotAbove_of_runExtends' hv hnc ha hla
  exact ⟨hRb, a, j, by omega, ha, has, hla, hab, hah⟩

/-- **Written locks of any kind of one slot are node-comparable** (the writer-level comparability
behind `sourceLocks_sameSlot`, for every pair of writer kinds). -/
theorem writtenAny_sameSlot_nodes (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, WrittenAny r σ z l₁ n₁ → WrittenAny r σ z l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z → NodesComparable r l₁.target l₂.target := by
  intro l₁ n₁ l₂ n₂ h₁ h₂ hs hsz
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨v₁, j₁, q₁, x₁, hw₁, -, -⟩, hσ₁, -, -⟩ := h₁
  obtain ⟨⟨v₂, j₂, q₂, x₂, hw₂, -, -⟩, -, -, -⟩ := h₂
  have hgl : g ≤ 4 * r.1.ΔAC * l₁.slot :=
    hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσ₁) (by linarith))
  have hR := regularRelayed_of_netService hv hnet
  have hO := optimisticRelayed_of_netService hv hnet
  have kind : ∀ {l n v j q x}, WrittenBy r l n v j q x →
      q.kind = .regular ∨ q.kind = .optimistic := by
    intro l n v j q x hw
    rcases Compat.confirms_iff.mp (writtenBy_iff.mp hw).2.2.2.2.2.2.1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  rcases kind hw₁ with hk₁ | hk₁ <;> rcases kind hw₂ with hk₂ | hk₂
  · exact regular_written_comparable hv hnc hR hw₁ hw₂ hk₁ hk₂ hs hgl hsz
  · exact nodesComparable_iff.mpr (nodesComparable_iff.mp
      (optimistic_regular_comparable hv hnc hO hw₂ hw₁ hk₂ hk₁ hs.symm (hs ▸ hgl)
        (hs ▸ hsz))).symm
  · exact optimistic_regular_comparable hv hnc hO hw₁ hw₂ hk₁ hk₂ hs hgl hsz
  · exact optimistic_optimistic_comparable hv hnc hCH (honestEmitsOnce_of_run hv) hw₁ hw₂
      hk₁ hk₂ hs hσ₁ (by linarith only [hsz, hzH, r.1.ΔAC_pos])

/-- **Written locks of any kind of one slot are comparable** (`writtenAny_sameSlot_nodes` with
`writtenAny_counted` for the roots). -/
theorem writtenAny_sameSlot (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat)) : SameSlotComparable r (WrittenAny r σ z) z := by
  refine sameSlotComparable_iff.mpr ?_
  intro l₁ n₁ l₂ n₂ h₁ h₂ hs hsz
  have hgσ' : g ≤ 4 * r.1.ΔAC * σ :=
    hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ - 1 ≤ σ by omega))
      (by have := r.1.ΔAC_pos; positivity))
  exact rootsComparable_of_nodesComparable hv hnc
    (writtenAny_counted hv hnc hnet hzH hH hCH hσ1 hgσ h₁).1
    (writtenAny_counted hv hnc hnet hzH hH hCH hσ1 hgσ h₂).1
    (writtenAny_sameSlot_nodes hv hnc hnet hzH hCH hgσ' l₁ n₁ l₂ n₂ h₁ h₂ hs hsz)

/-- **The majority cover for the written locks of any kind**, without a drain. Fast locks and
later successors as `majorityCastCover_writtenLock`; at a slow lock's first successor, the
regular writer's score set relayed into the cast's views (`regular_score_cover_at`, as in
`majorityCastCover_confLock`), carried down to the lock's target below the confirmation. -/
theorem majorityCastCover_of_writtenAny (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    {Q : Lock → Nat → Prop} (hQ : ∀ l n, Q l n → WrittenAny r σ z l n) :
    MajorityCastCover r z Q := by
  refine majorityCastCover_iff.mpr ?_
  intro l n hl hg0 P hP hPr a j ha hjz hlt hlinesQ hprior hRH hRR q hq hqa hqh A hA b hb hbr sp M
  obtain ⟨⟨v₀, j', q', x, hW, hko, hFW⟩, hσl, hn, hnz⟩ := hQ l n hl
  by_cases hf : l.fast = true
  · have hFast : MajorityCastCover r z (fun l' n' => Q l' n' ∧ l'.fast = true) :=
      majorityCastCover_of_writtenLock hv hnc hnet hzH hH hCH hgσ fun l' n' ⟨h, hf'⟩ => by
        obtain ⟨⟨v, i, p, y, hw, _, hfw⟩, hs, hi, hz⟩ := hQ l' n' h
        exact ⟨⟨v, i, p, y, hw, hfw⟩, hf', hs, hi, hz⟩
    exact majorityCastCover_iff.mp hFast l n ⟨hl, hf⟩ hg0 P hP hPr a j ha hjz hlt
      (fun l' n' hn' h => hlinesQ l' n' hn' h.1) hprior hRH hRR q hq hqa hqh A hA b hb hbr
  have hgl : g ≤ 4 * r.1.ΔAC * l.slot :=
    hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσl)
      (by have := r.1.ΔAC_pos; positivity))
  rcases Nat.lt_or_ge (l.slot + 1) a.slot with hnext | hfirst
  · obtain ⟨S, -, hS, hcount⟩ := laterSlot_voterCover_of_service hv hnc hH hzH hCH hgσ hσl hP ha
      hjz hnext (fun b' j' hj' hb' hs' => hPr ▸ hprior b' j' hj' hb' hs') hRH hRR hq hqa hqh hA
      hb hbr
    exact ⟨S, hS, hcount⟩
  have hbs : a.slot = l.slot + 1 := by omega
  obtain ⟨hkn, hkl, hvh, hq', hqs, -, hc, hlx⟩ := writtenBy_iff.mp hW
  have hgc : Confirmation.getConfirmation q'.frame q'.slot q'.heads = some x := by
    rcases Compat.confirms_iff.mp hc with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (hko h) hf
  have hk : q'.kind = .regular := by
    rcases Compat.confirms_iff.mp hc with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (hko h) hf
  have hR := regularRead_of_confirms hkl hvh hq' hk hqs hc
  have hFB : ∃ B ∈ q'.frame.tree, B.root = x.root := by
    obtain ⟨B, hB, -, hBr, -⟩ := (Confirmation.deepest_spec hgc).1.1
    exact ⟨B, hB, hBr⟩
  have hkz : evtTime r j' ≤ z := (cutTime_le hv (by omega) hn).trans hnz
  obtain ⟨S, hPart, hSm⟩ : ∃ S : Finset (Fin sp.n), M.participants.card < 2 * S.card ∧
      ∀ k ∈ S, ∃ c ∈ M.held, c.signer = k ∧ c ∈ M.support ∧ Extends q.frame l.target c.target ∧
        ∀ d ∈ M.held, d.signer = k → d = c := by
    obtain ⟨S, h1, -, h3⟩ := regular_score_cover_at hv hnc hnet hR hkz hgl
      (restarts_le_of_healthy hv hH hgl v₀ j') .refl hFB
      (root_ne_genesis_of_runExtends hv hnc hlx hP hPr hg0) hlx hP hPr ha hjz hbs hq hqa hqh hA
      hb hbr
    exact ⟨S, h1, h3⟩
  have hbx : Extends q.frame ⟨b.root, .pending⟩ l.target :=
    extends_rootPending' hb (hbr.trans hPr)
  have hSsub : S ⊆ M.participants := fun k hk =>
    let ⟨c, hc, hck, _⟩ := hSm k hk
    Finset.mem_image.mpr ⟨c, hc, hck⟩
  refine ⟨S, fun k hk => ?_, ?_⟩
  · obtain ⟨c, hc, hck, hsu, hext, -⟩ := hSm k hk
    exact ⟨hSsub hk, Or.inr ⟨c, hc, hck, hsu, hbx.trans hext⟩⟩
  · refine (Finset.card_le_card (t := M.participants \ S) fun k hk => ?_).trans_lt ?_
    · obtain ⟨hkp, hko'⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_sdiff.mpr ⟨hkp, fun hkS => ?_⟩
      rcases hko' with h | h
      · exact h hkS
      · obtain ⟨c, -, -, -, -, huniq⟩ := hSm k hkS
        exact absurd h (not_lt.mpr (signer_filter_card_le_one _ k c huniq))
    · have := Finset.card_sdiff_of_subset hSsub
      omega

theorem majorityCastCover_writtenAny (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ) :
    MajorityCastCover r z (WrittenAny r σ z) :=
  majorityCastCover_of_writtenAny hv hnc hnet hzH hH hCH hgσ (fun _ _ h => h)

/-- **Written locks of any kind are carried by every later honest vote**, without a drain
(`ballotAbove_of_joint_sources` over `WrittenAny`). Named inputs as `ballotAbove_writtenLock`,
over `WrittenAny`. -/
theorem ballotAbove_writtenAny (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat))
    (hFG : FGAtCast r z (WrittenAny r σ z))
    (hDom : ConfWalkDomainBefore r z (WrittenAny r σ z))
    (hAnc : ConfAnchorBefore r z (WrittenAny r σ z)) :
    ∀ l n, WrittenAny r σ z l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z →
      l.slot < b.slot → BallotAbove r l.target.root b := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hgσ' : g ≤ 4 * r.1.ΔAC * σ :=
    hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ - 1 ≤ σ by omega))
      (by linarith))
  have hQg : ∀ l n, WrittenAny r σ z l n → g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l n hl => hgσ'.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hl.2.1) (by linarith))
  exact ballotAbove_of_joint_sources hv hnc (headRelay_of_netService hv hnet)
    (countedBefore_iff.mpr fun l n hl => by
      obtain ⟨-, a, j, hj, ha, has, -, hab, -⟩ :=
        writtenAny_counted hv hnc hnet hzH hH hCH hσ1 hgσ hl
      exact ⟨a, j, hj, ha, has, hab⟩)
    hQg (writtenAny_sameSlot hv hnc hnet hzH hH hCH hσ1 hgσ)
    (resolvedRelay_of_netService hv hnc hnet) (lockLineSampled_of_netService hv hnet _)
    (lockCarryCore_of_majorityCover_before hv hnc hFG hDom hAnc
      (majorityCastCover_writtenAny hv hnc hnet hzH hH hCH hgσ'))

/-! ### The combined beacon and status induction -/

/-- The node-level carry of a lock from its beacon carry: a PENDING target by the binding of honest
children (`runExtends_pending_of_anc`), a FULL or EMPTY target by the status carry
(`statusCarry_all`). -/
private theorem runExtends_of_ballotAbove (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {Q : Lock → Nat → Prop}
    (hSt : StatusCarryStep r Q z) {l : Lock} {n : Nat} (hl : Q l n)
    {b : HeadVote (Fintype.card V)} {j : Nat} (hb : EmittedAt r b j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : l.slot < b.slot) (hab : BallotAbove r l.target.root b) :
    RunExtends r l.target b.target := by
  by_cases hst : l.target.status = .pending
  · obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hab
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT b.target.status
    have hl' : l.target = ⟨R.root, .pending⟩ := by rw [hRr, ← hst]
    have hb' : (⟨T.root, b.target.status⟩ : Node) = b.target := by rw [hTr]
    rw [hl', ← hb']
    exact h
  · exact statusCarry_all hSt l n hl hst b j hb hjz hlt hab

/-- **Named input: the status carry step under the joint induction's earlier-event facts**
(`StatusCarryStep` with, after the current ballot's beacon carry, the lock's beacon block `P`, the
lines of `Q` by the cut, the earlier ballots above the lock, and the node-level carry of `Q` at
earlier events). The combined induction supplies all of them from strictly earlier events. -/
def StatusCarryStepIH (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot → BallotAbove r L.target.root c →
    ∀ P ∈ HonestBlocks r, P.root = L.target.root →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → L.slot < b.slot → BallotAbove r L.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
    StatusPrior r Q z j → RunExtends r L.target c.target

theorem statusCarryStepIH_iff {Q : Lock → Nat → Prop} {z : Time} :
    StatusCarryStepIH r Q z ↔ ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j,
      EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      BallotAbove r L.target.root c →
      ∀ P ∈ HonestBlocks r, P.root = L.target.root →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → L.slot < b.slot → BallotAbove r L.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      StatusPrior r Q z j → RunExtends r L.target c.target := Iff.rfl

theorem StatusCarryStep.ih {Q : Lock → Nat → Prop} {z : Time} (h : StatusCarryStep r Q z) :
    StatusCarryStepIH r Q z :=
  fun L n hL hst c j hc hjz hlt hab _ _ _ _ _ _ hprior =>
    statusCarryStep_iff.mp h L n hL hst c j hc hjz hlt hab hprior

/-- **The combined beacon and status induction, with the status step under the earlier-event
facts** (`StatusCarryStepIH`). -/
theorem runExtends_of_joint_sourcesIH (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hR : HeadRelay r g z) {Q : Lock → Nat → Prop} (hC : CountedBefore r Q)
    (hQg : ∀ l n, Q l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hS : SameSlotComparable r Q z)
    (hRR : ResolvedRelay r g z) (hLS : LockLineSampled r g z Q) (hK : LockCarryCoreNode r z Q)
    (hSt : StatusCarryStepIH r Q z) :
    ∀ l n, Q l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → l.slot < b.slot →
      BallotAbove r l.target.root b ∧ RunExtends r l.target b.target := by
  have hcoh := heldBlocks_coherent hv hnc
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  suffices h : ∀ j, ∀ L i, Q L i → ∀ b, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z →
      L.slot < b.slot → BallotAbove r L.target.root b ∧ RunExtends r L.target b.target from
    fun l n hl b j hb hjz hlt => h j l n hl b hb hjz hlt
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro L i hL b hb hbz hsb
  have hjl := emittedAt_lt_length hv hb
  have hbefore {j' : Nat} (hj' : j' < j) : r.2.cutTime (j' + 1) ≤ z :=
    (cutTime_le hv (by omega) hjl).trans hbz
  have hbg : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat) := (hQg L i hL).trans (by
    have h : ((L.slot : Nat) : Int) ≤ ((b.slot - 1 : Nat) : Int) := by exact_mod_cast (by omega)
    exact mul_le_mul_of_nonneg_left h (by linarith))
  obtain ⟨c, jc, -, hc, hcs, hcL⟩ := countedBefore_iff.mp hC L i hL
  obtain ⟨P, hP, hPr⟩ := exists_of_ballotAbove hcL
  have hjcj : jc < j := by
    have h := emittedAt_time_lt hv hc hb (by omega)
    by_contra hge
    exact absurd (cutTime_le hv (by omega) (emittedAt_lt_length hv hc)) (not_le.mpr h)
  have hPheld : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧
      r.2.cutTime i ≤ 4 * r.1.ΔAC * L.slot + r.1.ΔAC := by
    obtain ⟨q, hq, hqe, hqh⟩ := emittedAt_iff.mp hc
    obtain ⟨T', hT', hT'r⟩ := emitted_target_held hv hq hqe
    obtain ⟨e, hev, het⟩ := cast_event r hv hq hqe
    have hcut : r.2.cutTime (jc + 1) = q.time := by
      simp only [Model.Run.cutTime, hev]; exact het
    obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hcL
    have hsubH := honestBlocks_subset_held (r := r)
    have hheld' : (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.tree ⊆
        FGProjection.RunCuts.HeldBlocks r :=
      fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, h⟩
    obtain rfl : T = T' := hcoh.1 (hsubH hT) (hheld' hT') (hTr.trans hT'r.symm)
    obtain rfl : R = P := hcoh.1 (hsubH hR) (hsubH hP) (hRr.trans hPr.symm)
    have hanc := store_anc_of_held_anc hcoh (hRT.mono hsubH) hT'
    refine ⟨r.2.key c.signer, jc + 1, emittedAt_lt_length hv hc, hcut ▸ hqh, ?_, ?_⟩
    · by_cases hRT' : R = T
      · exact hRT' ▸ hT'
      · exact (Goldilocks.Anc.mem hanc hRT').1
    · have := (emittedAt_time hv hc).2
      rw [hcs] at this
      exact this
  have hlines : ∀ l' j', j' ≤ j → Q l' j' → RootsComparable r l'.target.root P.root := by
    intro l' j' hj' hl'
    rw [hPr]
    rcases lt_trichotomy l'.slot L.slot with hlt | heq | hgt
    · exact rootsComparable_of_common_ballot hcoh
        (ihj jc hjcj l' j' hl' c hc (hbefore hjcj) (by omega)).1 hcL
    · refine sameSlotComparable_iff.mp hS l' j' L i hl' hL heq ?_
      have h1 := (emittedAt_time hv hb).1
      have h2 : ((l'.slot : Nat) : Int) + 1 ≤ (b.slot : Int) := by exact_mod_cast (by omega)
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 4 * r.1.ΔAC by linarith)
      linarith
    · obtain ⟨c', jc', hjc', hc', hcs', hc'l⟩ := countedBefore_iff.mp hC l' j' hl'
      exact rootsComparable_of_common_ballot hcoh hc'l
        (ihj jc' (lt_of_lt_of_le hjc' hj') L i hL c' hc' (hbefore (lt_of_lt_of_le hjc' hj'))
          (by omega)).1
  have hprior : ∀ b' j', j' < j → EmittedAt r b' j' → L.slot < b'.slot →
      BallotAbove r L.target.root b' :=
    fun b' j' hj' hb' hs' => (ihj j' hj' L i hL b' hb' (hbefore hj') hs').1
  have hnode : ∀ l' n', n' ≤ j → Q l' n' → ∀ b' j', j' < j → EmittedAt r b' j' →
      l'.slot < b'.slot → RunExtends r l'.target b'.target :=
    fun l' n' _ hl' b' j' hj' hb' hs' => (ihj j' hj' l' n' hl' b' hb' (hbefore hj') hs').2
  have hab := lockCarryCoreNode_iff.mp hK L i hL P hP hPr b j hb hbz hsb hlines hprior hnode
    (headRelay_iff.mp hR b j hb (by omega) hbg hbz)
    (resolvedRelay_iff.mp hRR b j hb (by omega) hbg hbz)
    (lockLineSampled_iff.mp hLS L i hL P hP hPr b j hb hsb hbg hbz hPheld)
  refine ⟨hab, ?_⟩
  by_cases hst : L.target.status = .pending
  · obtain ⟨R, hR', hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hab
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR' hRT b.target.status
    have hl' : L.target = ⟨R.root, .pending⟩ := by rw [hRr, ← hst]
    have hb' : (⟨T.root, b.target.status⟩ : Node) = b.target := by rw [hTr]
    rw [hl', ← hb']
    exact h
  · exact statusCarryStepIH_iff.mp hSt L i hL hst b j hb hbz hsb hab P hP hPr hlines hprior hnode
      (statusPrior_iff.mpr fun L' n' hL' _ b' j' hj' hb' hbz' hs' _ =>
        (ihj j' hj' L' n' hL' b' hb' hbz' hs').2)

/-- **The combined beacon and status induction**: every lock of `Q` is run-below every later
honest ballot emitted by `z`. By strong induction on the ballot's emission index, beacon first
(`LockCarryCoreNode`, whose node-level hypothesis comes from strictly earlier events), then
status (`StatusCarryStep`, consuming the beacon carry). The same inputs as
`ballotAbove_of_joint_sources` otherwise. -/
theorem runExtends_of_joint_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hR : HeadRelay r g z) {Q : Lock → Nat → Prop} (hC : CountedBefore r Q)
    (hQg : ∀ l n, Q l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hS : SameSlotComparable r Q z)
    (hRR : ResolvedRelay r g z) (hLS : LockLineSampled r g z Q) (hK : LockCarryCoreNode r z Q)
    (hSt : StatusCarryStep r Q z) :
    ∀ l n, Q l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → l.slot < b.slot →
      BallotAbove r l.target.root b ∧ RunExtends r l.target b.target :=
  runExtends_of_joint_sourcesIH hv hnc hR hC hQg hS hRR hLS hK hSt.ih

open Goldilocks in
/-- **The FG fact at the cast for the written locks of any kind, in a frame window**
(`fgAtCast_writtenLock` with `writtenAny_counted`). In a clean run with a
frame window `[lo, hi]` from `ts σ` and the FG margin, every later honest cast by `z ≤ hi` of a
written lock's successor has its frame's finalized block comparable with the lock's beacon `P`.
The lock's counted ballot, cast inside the window, has a viable descendant `W` of `P` in its cast
store (`emitted_target_viable_descendant`); the window puts every honest call's finalized block
below `W` without the caster holding `W` (`floor_anc_of_frameWindow`); so the finalized block and
`P` are two ancestors of `W`. Uses no induction fact. -/
theorem fgAtCast_of_writtenAny (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hclean : CleanRun r)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {σ : Nat} {g z : Time} (hnet : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ) (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat))
    (hlo : lo ≤ 4 * r.1.ΔAC * σ) (hzhi : z ≤ hi)
    {Q : Lock → Nat → Prop} (hQ : ∀ l n, Q l n → WrittenAny r σ z l n) : FGAtCast r z Q := by
  refine fgAtCast_iff.mpr ?_
  intro l n hlQ P hP hPr a j ha hjz hlt _ _ q hq hqa hqh
  have hl := hQ l n hlQ
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hσl := hl.2.1
  have hn := hl.2.2.1
  have hnz := hl.2.2.2
  -- the counted ballot and its viable descendant
  obtain ⟨-, c, i, hin, hc, hcs, -, hcab, hcH⟩ :=
    writtenAny_counted hv hnc hnet hzH hH hCH hσ1 hgσ hl
  have hil := emittedAt_lt_length hv hc
  have hci : evtTime r i ≤ z := (cutTime_le hv (by omega) hn).trans hnz
  have hcih : r.2.point.HonestAt (r.2.key c.signer) (evtTime r i) :=
    fun hf => hcH (r.2.point.faultyAt_mono (hci.trans hzH) hf)
  have hσts (m : Nat) (hm : σ ≤ m) : lo ≤ 4 * r.1.ΔAC * m :=
    hlo.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by linarith))
  have hcl : lo ≤ evtTime r i := (hσts c.slot (hcs ▸ hσl)).trans (emittedAt_time hv hc).1
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hcab
  obtain rfl : R = P := hinj hR hP (hRr.trans hPr.symm)
  obtain ⟨p, hp, Wb, hWb, hWV, hTW⟩ := emitted_target_viable_descendant hW hclean hc hcih hcl
    (hci.trans hzhi) hmargin hT hTr
  -- the cast's store and its finalized block
  have hjz' : evtTime r j ≤ z := hjz
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hvj : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := by
    change r.2.point.HonestAt _ (r.2.cutTime (j + 1)); rw [hcut]; exact hqh
  have hjl : lo ≤ evtTime r j :=
    (hσts a.slot (by omega)).trans (emittedAt_time hv ha).1
  obtain ⟨p', hp', hframe, -⟩ := fgAtCast_of_frameWindow hv hW hclean
    (lineHeight_of_viable hW hclean hp hcih hcl (hci.trans hzhi) hWb hWV) hmargin hq hqa hvj
    hjl (hjz'.trans hzhi)
  have hFW := floor_anc_of_frameWindow hW hclean hp hp' hcih hvj hcl (hci.trans hzhi) hjl
    (hjz'.trans hzhi) hWb hWV hmargin
  have hjlen := emittedAt_lt_length hv ha
  have hr := reachable_fgBeforeCall (r := r) (r.2.key a.signer) j p'
  have hXH : (fgBeforeCall r (r.2.key a.signer) j p').F ∈ HonestBlocks r :=
    fgBeforeCall_honestBlocks hv hjlen hvj (Store.cache_invariants _ _ _ _ hr).1
  refine ⟨_, hXH, by rw [hframe]; rfl, ?_⟩
  exact anc_comparable_of_common hinj (hRT.trans hTW) hFW

theorem fgAtCast_writtenAny (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hclean : CleanRun r)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {σ : Nat} {g z : Time} (hnet : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ) (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat))
    (hlo : lo ≤ 4 * r.1.ΔAC * σ) (hzhi : z ≤ hi) : FGAtCast r z (WrittenAny r σ z) :=
  fgAtCast_of_writtenAny hv hnc hW hclean hmargin hnet hzH hH hCH hσ1 hgσ hlo hzhi (fun _ _ h => h)

/-- **Combined carry for a subfamily of the written locks**, with FG and status inputs
only for that subfamily. The earlier-event induction also ranges only over that subfamily. -/
theorem runExtends_of_writtenAnyIH (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat))
    {Q : Lock → Nat → Prop} (hQ : ∀ l n, Q l n → WrittenAny r σ z l n)
    (hFG : FGAtCast r z Q) (hDom : ConfWalkDomainPending r z Q)
    (hAnc : ConfAnchorPendingNode r z Q) (hSt : StatusCarryStepIH r Q z) :
    ∀ l n, Q l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z →
      l.slot < b.slot → BallotAbove r l.target.root b ∧ RunExtends r l.target b.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hgσ' : g ≤ 4 * r.1.ΔAC * σ :=
    hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ - 1 ≤ σ by omega))
      (by linarith))
  have hQg : ∀ l n, Q l n → g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l n hl => hgσ'.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (hQ l n hl).2.1) (by linarith))
  exact runExtends_of_joint_sourcesIH hv hnc (headRelay_of_netService hv hnet)
    (countedBefore_iff.mpr fun l n hl => by
      obtain ⟨-, a, j, hj, ha, has, -, hab, -⟩ :=
        writtenAny_counted hv hnc hnet hzH hH hCH hσ1 hgσ (hQ l n hl)
      exact ⟨a, j, hj, ha, has, hab⟩)
    hQg (sameSlotComparable_iff.mpr fun l n l' n' hl hl' hs hz =>
      sameSlotComparable_iff.mp (writtenAny_sameSlot hv hnc hnet hzH hH hCH hσ1 hgσ)
        l n l' n' (hQ l n hl) (hQ l' n' hl') hs hz)
    (resolvedRelay_of_netService hv hnc hnet) (lockLineSampled_of_netService hv hnet _)
    (lockCarryCoreNode_of_majorityCover_pending hv hnc hFG hDom hAnc
      (majorityCastCover_of_writtenAny hv hnc hnet hzH hH hCH hgσ' hQ))
    hSt

/-- **`runExtends_writtenAny` with the status step under the earlier-event facts**
(`StatusCarryStepIH`). -/
theorem runExtends_writtenAnyIH (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat))
    (hFG : FGAtCast r z (WrittenAny r σ z))
    (hDom : ConfWalkDomainPending r z (WrittenAny r σ z))
    (hAnc : ConfAnchorPendingNode r z (WrittenAny r σ z))
    (hSt : StatusCarryStepIH r (WrittenAny r σ z) z) :
    ∀ l n, WrittenAny r σ z l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z →
      l.slot < b.slot → BallotAbove r l.target.root b ∧ RunExtends r l.target b.target :=
  runExtends_of_writtenAnyIH hv hnc hnet hzH hH hCH hσ1 hgσ (fun _ _ h => h) hFG hDom hAnc hSt

/-- **Written locks of any kind are run-below every later honest vote**, without a drain: the
combined induction (`runExtends_of_joint_sources`) over `WrittenAny`, with the carry step from
the PENDING-line inputs (`lockCarryCoreNode_of_majorityCover_pending`). Named inputs: the FG fact
at the cast (`fgAtCast_writtenAny` in a frame window), the walk domain up to the lock's PENDING
node, the anchor under the node-level hypothesis, and the status step. -/
theorem runExtends_writtenAny (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat))
    (hFG : FGAtCast r z (WrittenAny r σ z))
    (hDom : ConfWalkDomainPending r z (WrittenAny r σ z))
    (hAnc : ConfAnchorPendingNode r z (WrittenAny r σ z))
    (hSt : StatusCarryStep r (WrittenAny r σ z) z) :
    ∀ l n, WrittenAny r σ z l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z →
      l.slot < b.slot → BallotAbove r l.target.root b ∧ RunExtends r l.target b.target :=
  runExtends_writtenAnyIH hv hnc hnet hzH hH hCH hσ1 hgσ hFG hDom hAnc hSt.ih
end Consensus.EpbsGoldilocks

end
