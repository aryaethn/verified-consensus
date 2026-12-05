module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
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

end Consensus.EpbsGoldilocks

end
