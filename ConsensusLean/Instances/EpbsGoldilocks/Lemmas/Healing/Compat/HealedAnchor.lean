module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedStatusFinal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastLockOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The recorded walk anchor of healed confirmations -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A writing read after the committee floor has an honest supporter of its label. Unlike the
post-base confirmation supplier, this takes a slot bound so that a live pre-base lock can use it. -/
private theorem anchor_writer_supporter (hv : (epbsSystem ep V).Valid r)
    {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r (u - ep.k)) {l : Lock} {n i : Nat} {v : V}
    {q : Tally (Fintype.card V)} {x : Node} (hw : WrittenBy r l n v i q x)
    (hiZ : evtTime r i ≤ z) (hσ : u - ep.k ≤ l.slot) (hm : 1 ≤ l.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (l.slot - 1 : Nat)) :
    ∃ a k, k ≤ i ∧ EmittedAt r a k ∧ a.slot = l.slot ∧ RunExtends r l.target a.target := by
  obtain ⟨-, hi, hon, hq, hqs, -, hconf, hpath⟩ := writtenBy_iff.mp hw
  rcases Compat.confirms_iff.mp hconf with ⟨hk, -⟩ | ⟨hk, -⟩
  · obtain ⟨a, -, k, hki, ha, has, -, hxa⟩ := slowCarry_regularSupporter hv hD
      (regularRead_of_confirms hi hon hq hk hqs hconf) hiZ hm hg
    exact ⟨a, k, hki, ha, has, runExtends_trans hpath (runExtends_of_tally hv hi hon hq hxa)⟩
  · have hz := hiZ.trans hD.2.2.2.2.2
    have ht := ((tallyRead_timing hv hi hq).2 hk).1
    have hhalf := committeeHonestHalf_iff.mp hF q.slot (hqs.symm ▸ hσ) (ht.trans hz)
    obtain ⟨hQ, hSup⟩ := optimistic_quorum hk hconf
    obtain ⟨a, k, hki, ha, has, hxa, -, -⟩ :=
      optimistic_supporter_emitted hv hi hon hq hk hz hhalf hQ hSup
    exact ⟨a, k, hki, ha, has.trans hqs, runExtends_trans hpath hxa⟩

/-- Every unexpired lock at the walk input is below a reset source whose slot
is at most the confirmation's, or below an earlier counted ballot of a later slot. -/
private theorem anchor_lock_source (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    {a : HeadVote (Fintype.card V)} {j m : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hu : u ≤ m + 1) (hma : m < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) :
    ∃ A, WalkInput (Family.params (Reads.atCut r (r.2.key a.signer) j)) q false A ∧
      ∀ l ∈ A.locks, a.slot ≤ l.expiry →
        (∃ K n, ResetSources r g z K n ∧ K.slot ≤ m ∧ RunExtends r l.target K.target) ∨
        (∃ c i, i < j ∧ EmittedAt r c i ∧ m < c.slot ∧ RunExtends r l.target c.target) := by
  classical
  let v := r.2.key a.signer
  have hj := emittedAt_lt_length hv ha
  obtain ⟨qq, hqq, hqqa, hhon⟩ := emittedAt_iff.mp ha
  have hon : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hqq hqqa
    simp only [Model.Run.cutTime, hev]
    exact het ▸ hhon
  have hF := committeeHonestHalf_of_drained hv hD
  have hhalf := committeeHonestHalf_iff.mp hF a.slot (by omega)
    ((emittedAt_time hv ha).1.trans (hjz.trans hD.2.2.2.2.2))
  obtain ⟨A, hA, hOrigin⟩ := walkInput_of_head_cast_lock_origins hv hq hqa hon hhalf
  refine ⟨A, hA, fun l hl hLive => ?_⟩
  rcases hOrigin l hl with ⟨c, i, hij, hc, hcs, hlc⟩ | ⟨hlt, i, p, x, hw, -, -, hpre⟩
  · exact Or.inr ⟨c, i, hij, hc, hcs ▸ hma, hlc⟩
  obtain ⟨k, hkj, -, K, hK, hKs, -, hPath, l₀, hl₀, hs₀, he₀⟩ :=
    older_cast_lock_at_early_cut hv hq hqa hlt (by
      rcases hpre with h | h
      · exact Or.inl h
      · obtain ⟨-, -, -, hp, hps, -, hc, -⟩ := writtenBy_iff.mp hw
        exact Or.inr ⟨p, h ▸ hp, hps, x, h ▸ hc⟩)
  have hkz := (cutTime_le hv (hkj.trans (Nat.le_succ j)) hj).trans hjz
  have honk : r.2.point.HonestAt v (r.2.cutTime k) :=
    fun hf => hon (r.2.point.faultyAt_mono (cutTime_le hv (hkj.trans (Nat.le_succ j)) hj) hf)
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hon
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).1
  have hlK := runExtends_of_local hsub (hsub hFm) hPath
  have hE := Family.lockExpiry_atCut r v j l₀ hl₀
  change l₀.expiry ≤ l₀.slot + ep.k at hE
  rw [hs₀, he₀] at hE
  have h4 : 0 < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hfloor := gstSlot_add_le_of_drained hD
  rw [toNat_max_ediv g _ h4] at hfloor
  have hσ : (g / (4 * r.1.ΔAC)).toNat + 2 ≤ K.slot := by omega
  obtain ⟨R, hR, hRr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).2.2.1 K hK
  by_cases hHigh : HighAt r (resetHeight r g) K.target.root
  · have hSrc : ResetSources r g z K k := resetSources_iff.mpr ⟨
      highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hkj.trans hj.le, v, honk, hK, hσ⟩),
        hHigh⟩, hkj.trans hj.le, hkz⟩
    by_cases hKm : K.slot ≤ m
    · exact Or.inl ⟨K, k, hSrc, hKm, hlK⟩
    · have hS := resetSources_iff.mp hSrc
      have hF2 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
        ((g_lt_slot_start g _ h4).le.trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) h4.le))
      obtain ⟨-, c, i, hik, hc, hcs, hKc, -⟩ :=
        boundedHighSource_counted hv hnc hD hF2 hS.1 hS.2.1 hS.2.2
      exact Or.inr ⟨c, i, hik.trans_le hkj, hc, hcs ▸ (by omega), runExtends_trans hlK hKc⟩
  · have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g _ h4)
    obtain ⟨S, n, hS, hnb, hnz, hsR, -⟩ := highSeed_of_drained_held hv hnc hD hF3
    have hd : drainTime ep r aR ≤ u := hD.2.2.2.2.1
    unfold drainTime at hd
    have hSK : S.slot < K.slot := by omega
    obtain ⟨w, i, p, x, hw, -⟩ := lock_writer_atCut hv (hkj.trans hj.le) honk hK
    have hiZ := (cutTime_le hv (Nat.succ_le_of_lt (writtenBy_iff.mp hw).1)
      (hkj.trans hj.le)).trans hkz
    have hg : g ≤ 4 * r.1.ΔAC * (K.slot - 1 : Nat) := (g_lt_slot_start g _ h4).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show
        (g / (4 * r.1.ΔAC)).toNat + 1 ≤ K.slot - 1 by omega)) h4.le)
    obtain ⟨c, e, hei, hc, hcs, hKc⟩ := anchor_writer_supporter hv hD hF hw hiZ (by omega)
      (by omega) hg
    have hS' := hS.resetSource hnb hnz
    have heZ := (cutTime_le hv (Nat.succ_le_succ hei) (writtenBy_iff.mp hw).2.1).trans hiZ
    have hSc := resetSource_below_ballot hv hnc hD hAdm hS' hc heZ (hcs ▸ hSK)
    have hKS : RunExtends r K.target S.target := by
      rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hKc hSc) with h | h
      · exact h
      · exfalso
        apply hHigh
        have h' : RunExtends r ⟨S.target.root, S.target.status⟩ K.target := by
          cases hs : S.target; simpa only [hs] using h
        exact highAt_of_runExtends hv hnc (highLock_iff.mp hS).2 h'
          (hkj.trans hj.le) honk ⟨R, hR, hRr⟩
    exact Or.inl ⟨S, n, hS', by omega, runExtends_trans hlK hKS⟩

private theorem healed_anchor_comparable (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1)
    {L : Lock} {n : Nat} (hL : ConfLock r b z (fun _ _ => True) L n)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : L.slot < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {aq : Node} {dq : Node → Prop}
    (hqd : q.walkDomain = some (aq, dq))
    {x : Node} (hx : ∃ B ∈ q.frame.tree, B.root = x.root)
    (hxL : Extends q.frame x L.target)
    (hprior : ∀ c i, i < j → EmittedAt r c i → L.slot < c.slot → RunExtends r x c.target) :
    Extends q.frame aq x ∨ Extends q.frame x aq := by
  have hj := emittedAt_lt_length hv ha
  obtain ⟨qq, hqq, heq, hh⟩ := emittedAt_iff.mp ha
  have hon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hqq heq
    simp only [Model.Run.cutTime, hev]
    exact het ▸ hh
  have hLr := root_of_extends hx hxL
  obtain ⟨-, -, -, -, -, hRoot, -, hFloor⟩ := castFrame_facts hv hq hqa
  obtain ⟨-, -, hs, -, -⟩ := walkInput_of_head_cast r hv hq hqa
  obtain ⟨A, hA, hSource⟩ :=
    anchor_lock_source hv hnc hD hAdm ha hjz (confLock_drain_slot_le hv hbu hL) hlt hq hqa
  refine walk_anchor_comparable hA hqd hRoot (hFloor x hx) ?_
  intro l hl hLive hlr
  have toFrame {y y' : Node} (hy : ∃ B ∈ q.frame.tree, B.root = y.root)
      (hy' : ∃ B ∈ q.frame.tree, B.root = y'.root) (h : NodesComparable r y y') :
      Extends q.frame y y' ∨ Extends q.frame y' y :=
    (nodesComparable_iff.mp h).imp
      (fun h => runExtends_in_cast hv hnc hq hqa (Nat.succ_le_of_lt hj) hon h hy hy')
      (fun h => runExtends_in_cast hv hnc hq hqa (Nat.succ_le_of_lt hj) hon h hy' hy)
  rcases hSource l hl (hs ▸ hLive) with ⟨K, k, hK, hKL, hlK⟩ | ⟨c, i, hij, hc, hLc, hlc⟩
  · obtain ⟨v, e, p, -, hRead, hbe, hez, hhon, -⟩ := confLock_iff.mp hL
    have hcmp := nodesComparable_iff.mp
      (confirmation_resetSource_comparable hv hnc hD hAdm hb hRead hbe hez hhon hK hKL)
    have hcmp' : NodesComparable r L.target l.target := by
      rcases hcmp with h | h
      · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hlK h))
      · exact nodesComparable_of_common hv hnc h hlK
    exact (comparable_of_extends hRoot (toFrame hLr hlr hcmp').symm hxL).symm
  · exact toFrame hx hlr (nodesComparable_of_common hv hnc (hprior c i hij hc hLc) hlc)

/-- Beacon-level anchor comparison for the joint lock step, when the confirmation beacon
is in the cast frame. Only earlier ballots enter the induction hypothesis. -/
theorem confAnchorPending_confLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1)
    {L : Lock} {n : Nat} (hL : ConfLock r b z (fun _ _ => True) L n)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : L.slot < a.slot)
    (hprior : ∀ c i, i < j → EmittedAt r c i → L.slot < c.slot → BallotAbove r L.target.root c)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {aq : Node} {dq : Node → Prop}
    (hqd : q.walkDomain = some (aq, dq))
    (hx : ∃ B ∈ q.frame.tree, B.root = L.target.root) :
    Extends q.frame aq ⟨L.target.root, .pending⟩ ∨
      Extends q.frame ⟨L.target.root, .pending⟩ aq := by
  refine healed_anchor_comparable hv hnc hD hAdm hb hbu hL ha hjz hlt hq hqa hqd hx ?_ ?_
  · obtain ⟨B, hB, hBr⟩ := hx
    generalize L.target = T at hBr ⊢
    rcases T with ⟨ρ, s⟩
    by_cases h : s = .pending
    · subst s; exact .refl
    · exact Relation.ReflTransGen.single ⟨B, hB, hBr, Or.inl ⟨rfl, hBr.symm, h⟩⟩
  · intro c i hij hc hLc
    obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp (hprior c i hij hc hLc)
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT c.target.status
    have heta : (⟨c.target.root, c.target.status⟩ : Node) = c.target := by cases c.target; rfl
    rwa [hRr, hTr, heta] at h

/-- No sibling status can be chosen by the anchor of a later cast. The beacon carry
provides the line of the earlier supporting ballot, and `StatusPrior` supplies its status. -/
theorem statusAnchorGood_confLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1)
    (hBA : ∀ L n, ConfLock r b z (fun _ _ => True) L n → ∀ c i, EmittedAt r c i →
      r.2.cutTime (i + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c) :
    StatusAnchorGood r (ConfLock r b z fun _ _ => True) z := by
  refine statusAnchorGood_iff.mpr fun L n hL hst c j hc hjz hlt _ hprior q hq hqe hx a d had => ?_
  have hcmp := healed_anchor_comparable hv hnc hD hAdm hb hbu hL hc hjz hlt hq hqe had hx
    .refl (fun w i hij hw hLw => by
      have hiz := (cutTime_le hv (Nat.succ_le_succ hij.le) (emittedAt_lt_length hv hc)).trans hjz
      exact statusPrior_iff.mp hprior L n hL hst w i hij hw hiz hLw (hBA L n hL w i hw hiz hLw))
  rcases hcmp with h | h
  swap
  · exact Or.inr (Or.inr h)
  obtain ⟨B, hB, hBr⟩ := hx
  obtain ⟨-, -, -, -, -, hRoot, -, -⟩ := castFrame_facts hv hq hqe
  generalize L.target = T at hBr h ⊢
  obtain ⟨ρ, st⟩ := T
  simp only at hBr
  subst hBr
  exact anchor_good_of_noSplit hRoot hB h
    (fun st' hs' h' => status_eq_of_extends_same hRoot hB hs' h')

end Consensus.EpbsGoldilocks

end
