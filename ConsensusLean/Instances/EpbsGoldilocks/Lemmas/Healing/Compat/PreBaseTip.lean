module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RegularSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore

/-! # Confirmed tips whose record predates the opening's regular read

`PreBaseTipCovered` (`HealedSources`) at the base `d = ts(B.slot) + 6Δ`, the time of the regular
read of the opening's slot. A ready reader's record evolves after `d` only by confirmation writes
at events after `d`, which are post-base confirmation outputs (`ConfRecord`); so its record is
either such an output or its record at the last cut before those events. That record extends the
opening `⟨B, PENDING⟩` (the opening protection at `d`, for a reader ready then) and is in the
healed family (`PreRecordCovered`).
`preBaseTipCovered_of_parts` composes these; it covers every non-floor tip, whatever its record's
writer. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input (G1): a ready reader after the opening's regular read was ready at it.** -/
def ReadyAtOpening (r : (epbsSystem ep V).Run) (d z : Time) : Prop :=
  ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z → ReadyRead ep r v d

theorem readyAtOpening_iff {d z : Time} : ReadyAtOpening r d z ↔
    ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z → ReadyRead ep r v d :=
  Iff.rfl

/-- **`ReadyAtOpening` in a run drained at the opening's slot**: after GST every honest node is
awake, so a reader ready later was ready at the regular read (`readyRead_batch_of_drained`). -/
theorem readyAtOpening_of_drained {g a z : Time} {s : Nat} (drained : DrainedAt ep r g a s z) :
    ReadyAtOpening r (slotStart r s + 6 * r.1.ΔAC) z := by
  intro v i hvi hd hiz
  have hslot : 0 ≤ slotStart r s :=
    mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg s)
  have h0 : (0 : Time) ≤ r.2.cutTime i := (add_nonneg hslot
    (mul_nonneg (by decide) r.1.ΔAC_pos.le : (0 : Time) ≤ 6 * r.1.ΔAC)).trans hd.le
  exact readyRead_batch_of_drained drained hd.le
    (show ReadyRead ep r v (r.2.cutTime i) from ⟨h0, hiz.trans drained.2.2.2.2.2, hvi.2⟩)

/-- **Named input: a record extending the opening at the base is in the healed family.** At an
honest cut by `z` whose events are all at or before `d`, a record extending `⟨B, PENDING⟩` is
below an effective reset-family source or is a confirmation output after the base `b`
(`HealedQ`). -/
def PreRecordCovered (r : (epbsSystem ep V).Run) (g : Time) (B : Beacon (Fintype.card V))
    (b d z : Time) : Prop :=
  ∀ v N, HonestCut r v N → r.2.cutTime N ≤ z → (∀ k < N, evtTime r k ≤ d) →
    RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed →
    HealedQ r g b z (fun _ _ => True) (Reads.atCut r v N).node.ac.latestConfirmed

theorem preRecordCovered_iff {g : Time} {B : Beacon (Fintype.card V)} {b d z : Time} :
    PreRecordCovered r g B b d z ↔
    ∀ v N, HonestCut r v N → r.2.cutTime N ≤ z → (∀ k < N, evtTime r k ≤ d) →
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed →
      HealedQ r g b z (fun _ _ => True) (Reads.atCut r v N).node.ac.latestConfirmed :=
  Iff.rfl

/-- A record write is a confirmation event of its writer. -/
private theorem confirmedEventAt_of_write {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))} {ℓ} (he : (eventLog r v a)[p]? = some en)
    (hc : en.cut = .ac ℓ) {x : Node} (hw : Compat.RecordWrite en ℓ (evtTime r a) x) :
    ∃ m, ConfirmedEventAt r v a p x m := by
  rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q, hq, hk, -, hsel, -, -⟩
  · exact ⟨_, confirmedEventAt_iff.mpr ⟨en, he, ℓ, hc, Or.inr ⟨rfl, U, hU, hsel⟩⟩⟩
  · exact ⟨q.slot, confirmedEventAt_iff.mpr ⟨en, he, ℓ, hc, Or.inl ⟨q, hq, hk, rfl, hsel⟩⟩⟩

/-- **After `N`, the record is unchanged or a post-base confirmation output.** -/
private theorem record_after (hv : (epbsSystem ep V).Valid r) {d z : Time} {v : V} {N : Nat} :
    ∀ k, N ≤ k → k ≤ r.2.events.length → r.2.cutTime k ≤ z →
      r.2.point.HonestAt v (r.2.cutTime k) → (∀ m, N ≤ m → m < k → d < evtTime r m) →
      (Reads.atCut r v k).node.ac.latestConfirmed = (Reads.atCut r v N).node.ac.latestConfirmed ∨
        ConfRecord r d z (fun _ _ => True) (Reads.atCut r v k).node.ac.latestConfirmed := by
  intro k hNk
  induction k, hNk using Nat.le_induction with
  | base => exact fun _ _ _ _ => Or.inl rfl
  | succ k hNk ih =>
    intro hk hkz hvk hd
    have hle : r.2.cutTime k ≤ r.2.cutTime (k + 1) := cutTime_le hv (Nat.le_succ k) hk
    rcases Compat.lastWrite_atCut r hv v k with h | ⟨p, en, he, ℓ, hc, hw⟩
    · rw [h]
      exact ih (by omega) (hle.trans hkz) (fun hf => hvk (r.2.point.faultyAt_mono hle hf))
        (fun m h1 h2 => hd m h1 (by omega))
    · right
      obtain ⟨m, hm⟩ := confirmedEventAt_of_write he hc hw
      exact confRecord_iff.mpr ⟨v, k, p, m, hm, hd k hNk (by omega), hkz, hvk, trivial⟩

/-- A node below a reader's finalized floor stays below its later floors (as
`floor_coverage_mono`). -/
private theorem floor_mono (hclean : CleanRun r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k) {x : Node}
    (hx : RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := by
  have hsub := store_subset_honestBlocks hclean.1 hk.1 hk.2
  have hF : (Reads.atCut r y j).node.fg.F ∈ (Reads.atCut r y k).node.fg.tree :=
    Family.fg_blocks_mono hclean.1 y hjk
      (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y j)).2.2.2
  exact runExtends_trans hx (runExtends_pending_of_anc (honestChildBinds hclean.1 hclean.2)
    (hsub hF) ((Family.F_anc_le hclean.1 y hjk).mono hsub) .pending)

/-- Events before the cut ending time `u` are at most `u`. -/
private theorem evtTime_le_of_lt_endCut (hv : (epbsSystem ep V).Valid r) {u : Time} {j : Nat}
    (h : j < ((epbsSystem ep V).trace r).endCut u) : evtTime r j ≤ u := by
  have hk : ((epbsSystem ep V).trace r).endCut u ≤ r.2.events.length := Nat.findGreatest_le _
  have hle : r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ u :=
    Nat.findGreatest_of_ne_zero rfl (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le j) h))
  obtain ⟨k, hk'⟩ : ∃ k, ((epbsSystem ep V).trace r).endCut u = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk'] at h hk hle
  exact (Family.evtTime_le_evtTime hv (Nat.le_of_lt_succ h) (by omega)).trans hle

set_option backward.isDefEq.respectTransparency false in
/-- **`PreBaseTipCovered` at the opening's regular read** from the opening protection at the end
cut of `d` (`ProtectedPrefixAt`, D3's opening-protection input), `ReadyAtOpening` and
`PreRecordCovered`. After the end cut `N` of `d` the record is unchanged or a post-base
confirmation output (`lastWrite_atCut`). An unchanged record is above the tip, which is above the
reader's floor (`confirmedReadAtCut_record_or_floor`); protection puts `⟨B, PENDING⟩` below the
floor at `N` (hence below the floor now) or below the record at `N`. -/
theorem preBaseTipCovered_of_parts (hclean : CleanRun r) {g d z : Time}
    {B : Beacon (Fintype.card V)}
    (hkeep : ∀ y, ReadyRead ep r y d →
      ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut d) ⟨B.root, .pending⟩)
    (hready : ReadyAtOpening r d z) {b : Time} (hbd : b ≤ d) (hS : PreRecordCovered r g B b d z) :
    PreBaseTipCovered r g b z d (fun _ _ => True) := by
  have hv := hclean.1
  refine preBaseTipCovered_iff.mpr ?_
  intro v i hvi hd hiz hne _
  have hcut : HonestCut r v i := ⟨hvi.1, hvi.2.1⟩
  obtain ⟨hfl, hrec⟩ := confirmedReadAtCut_record_or_floor r v i
  have hrec := hrec.resolve_left hne
  have hx := runExtends_of_honestCut hv hcut hrec
  set N := ((epbsSystem ep V).trace r).endCut d with hNdef
  have hNi : N ≤ i := batch_endCut_le_of_later hv hd
  have hbefore : ∀ k < N, evtTime r k ≤ d := fun k hk => evtTime_le_of_lt_endCut hv hk
  have hafter : ∀ k, N ≤ k → k < i → d < evtTime r k := fun k hNk hki => by
    by_contra hn
    exact absurd (event_lt_endCut (by have := hvi.1; omega) (not_lt.mp hn)) (not_lt.mpr hNk)
  rcases record_after hv (d := d) (z := z) (N := N) i hNi hvi.1 hiz hvi.2.1 hafter with
    heq | hconf
  · have hNle : r.2.cutTime N ≤ r.2.cutTime i := cutTime_le hv hNi hvi.1
    have hNcut : HonestCut r v N :=
      ⟨hNi.trans hvi.1, fun hf => hvi.2.1 (r.2.point.faultyAt_mono hNle hf)⟩
    have hBN : RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed := by
      rcases protectedPrefixAt_iff.mp (hkeep v (hready v i hvi hd hiz)) with hfloor | ⟨-, hBr, -⟩
      · rw [← heq]
        exact runExtends_trans (runExtends_trans (floor_mono hclean hNi hcut hfloor)
          (runExtends_of_honestCut hv hcut hfl)) hx
      · exact runExtends_of_honestCut hv hNcut hBr
    exact ⟨_, hS v N hNcut (hNle.trans hiz) hbefore hBN, heq ▸ hx⟩
  · obtain ⟨w, e, p, m, hm, hde, hez, hon, -⟩ := confRecord_iff.mp hconf
    exact ⟨_, healedQ_iff.mpr (Or.inr (confRecord_iff.mpr
      ⟨w, e, p, m, hm, lt_of_le_of_lt hbd hde, hez, hon, trivial⟩)), hx⟩

/-- An event with a logged entry is in the run. -/
private theorem lt_length_of_log {v : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r v i))} (he : (eventLog r v i)[p]? = some e) :
    i < r.2.events.length := by
  by_contra h
  have hn : r.2.events[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
  simp [eventLog, hn] at he

/-- **A confirmation of a node above the opening is at or after the opening's slot start**: its
candidate block is in the call's store, hence of a slot at most the event's, and it descends from
the opening. -/
private theorem write_after_opening (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {B T : Beacon (Fintype.card V)}
    (hT : T ∈ HonestBlocks r) (hBT : Goldilocks.Anc (HonestBlocks r) B T) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {s : Nat} {x : Node}
    (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a)) (hTr : T.root = x.root)
    (hcand : Confirmation.Candidate (eraseFrame ℓ.frame) s x) :
    slotStart r B.slot ≤ evtTime r a := by
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hgeo {P Q : Beacon (Fintype.card V)} (h : Goldilocks.ParentIn (HonestBlocks r) P Q) :
      P.slot < Q.slot := by
    rcases honestChildBinds_iff.mp (honestChildBinds hv hnc) P h.1 Q h.2.1 h.2.2 with h | h <;>
      exact h.2.1
  have hal := lt_length_of_log he
  obtain ⟨C, hC, -, hCr, -⟩ := hcand
  obtain ⟨C0, hC0, rfl⟩ := hC
  rw [acCall_frame_eq_replay he hc] at hC0
  have hC0s := (fgBeforeCall_tree_bounds (r := r) v a p).2 hC0.1
  have hC0H := store_subset_honestBlocks hv (k := a + 1) hal hva hC0s
  have hCT : C0 = T := hinj hC0H hT (hCr.trans hTr.symm)
  have hslot := store_slot_le hv v (m := a) hal le_rfl (hCT ▸ hC0s)
  have hBTs := slot_le_of_frame_anc (Φ := ⟨HonestBlocks r, B, ∅⟩) hgeo hBT
  have h0 : 0 ≤ evtTime r a := (hv.in_horizon _ (List.getElem_mem hal)).1.trans_eq
    (Family.evtTime_of (List.getElem?_eq_getElem hal)).symm
  exact (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r v (a + 1))) h0 _).mpr
    (by exact_mod_cast (show B.slot ≤ _ by omega))

set_option backward.isDefEq.respectTransparency false in
/-- **`PreRecordCovered` in a drained run, from the base `ts(B.slot) - 1`**: the genesis record is
below the reader's floor, hence below a reset source (`floor_refinedSource`); a written record
extending `⟨B, PENDING⟩` is a confirmation output of its writer at or after the opening's slot
start (`write_after_opening`), by the cut. -/
theorem preRecordCovered_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {B : Beacon (Fintype.card V)}
    (hBH : B ∈ HonestBlocks r) : PreRecordCovered r g B (slotStart r B.slot - 1) d z := by
  intro v N hN hNz hbefore hBx
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  refine healedQ_iff.mpr ?_
  rcases Compat.latestConfirmed_writer r hv v N with hg | ⟨a, haN, p, en, he, ℓ, hc, hw⟩
  · left
    have hF := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v N)).2.2.2
    obtain ⟨l, n, hl, hFl⟩ := effSourceOf_iff.mp (floor_refinedSource hv hnc hD hN.1 hN.2 hNz)
    have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v N)).1
    have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
    have hsub := store_subset_honestBlocks hv hN.1 hN.2
    have hgF := runExtends_pending_of_anc (honestChildBinds hv hnc) (hsub hacc.2.2.1)
      ((hacc.2.2.2 _ hF).mono hsub) .pending
    rw [hg]
    exact effSourceOf_iff.mpr ⟨l, n, hl, runExtends_trans hgF hFl⟩
  · right
    obtain ⟨G0, -, hext⟩ := id hBx
    obtain ⟨T, hT, hTr, hBT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G0, ∅⟩) hinj hBH hext
    have hat : evtTime r a ≤ r.2.cutTime N := cutTime_le hv (by omega) hN.1
    have hva : r.2.point.HonestAt v (evtTime r a) :=
      fun hf => hN.2 (r.2.point.faultyAt_mono hat hf)
    obtain ⟨m, hm⟩ := confirmedEventAt_of_write he hc hw
    have hcand : ∃ s, Confirmation.Candidate (eraseFrame ℓ.frame) s
        (Reads.atCut r v N).node.ac.latestConfirmed := by
      obtain ⟨-, hopt | hreg⟩ := Compat.recordWrite_iff.mp hw
      · obtain ⟨U, hUi, hsel, -⟩ := hopt
        refine ⟨(Family.params (Reads.atCut r v a)).slot (evtTime r a), ?_⟩
        have h := hsel
        unfold Confirmation.optimisticSelect at h
        dsimp only at h
        split at h
        · exact (Confirmation.deepest_spec h).1.1
        · cases h
      · obtain ⟨q, hq, hk', hqf, hconf, hveto, -⟩ := hreg
        refine ⟨q.slot, ?_⟩
        have h := (Confirmation.deepest_spec hconf).1.1
        rwa [hqf] at h
    obtain ⟨s, hcand⟩ := hcand
    have hge := write_after_opening hv hnc hT hBT he hc hva hTr hcand
    exact confRecord_iff.mpr ⟨v, a, p, m, hm, by linarith, hat.trans hNz, hva, trivial⟩

/-- **`PreBaseTipCovered` in a drained run at the base `ts(B.slot) - 1`**
(`preBaseTipCovered_of_parts`, `preRecordCovered_of_drained`). -/
theorem preBaseTipCovered_of_drained [Nonempty V] (hclean : CleanRun r) {g aR z : Time}
    {u : Nat} (hD : DrainedAt ep r g aR u z) {B : Beacon (Fintype.card V)}
    (hBH : B ∈ HonestBlocks r)
    (hkeep : ∀ y, ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC) →
      ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut
        (slotStart r B.slot + 6 * r.1.ΔAC)) ⟨B.root, .pending⟩)
    (hready : ReadyAtOpening r (slotStart r B.slot + 6 * r.1.ΔAC) z) :
    PreBaseTipCovered r g (slotStart r B.slot - 1) z (slotStart r B.slot + 6 * r.1.ΔAC)
      (fun _ _ => True) :=
  preBaseTipCovered_of_parts hclean hkeep hready (by linarith only [r.1.ΔAC_pos])
    (preRecordCovered_of_drained hclean.1 hclean.2 hD hBH)

end Consensus.EpbsGoldilocks

end
