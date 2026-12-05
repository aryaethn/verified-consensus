module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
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

/-! # Confirmed tips whose record predates the opening's regular read

`PreBaseTipCovered` (`HealedSources`) at the base `d = ts(B.slot) + 6Δ`, the time of the regular
read of the opening's slot. A ready reader's record evolves after `d` only by confirmation writes
at events after `d`, which are post-base confirmation outputs (`ConfRecord`); so its record is
either such an output or its record at the last cut before those events. That record extends the
opening `⟨B, PENDING⟩` (D3's opening protection at `d`, for a reader ready then) and is below a
reset source (`BelowResetSource`).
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

/-- **Named input: a record extending the opening is below a reset source.** At an honest cut
whose events are all at or before `d`, a record extending `⟨B, PENDING⟩` is below the target of a
reset-family source (`ResetSources`). -/
def BelowResetSource (r : (epbsSystem ep V).Run) (g : Time) (B : Beacon (Fintype.card V))
    (d z : Time) : Prop :=
  ∀ v N, HonestCut r v N → (∀ k < N, evtTime r k ≤ d) →
    RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed →
    RefinedSourceOf r (ResetSources r g z) (Reads.atCut r v N).node.ac.latestConfirmed

theorem belowResetSource_iff {g : Time} {B : Beacon (Fintype.card V)} {d z : Time} :
    BelowResetSource r g B d z ↔ ∀ v N, HonestCut r v N → (∀ k < N, evtTime r k ≤ d) →
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed →
      RefinedSourceOf r (ResetSources r g z) (Reads.atCut r v N).node.ac.latestConfirmed :=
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
`BelowResetSource`. After the end cut `N` of `d` the record is unchanged or a post-base
confirmation output (`lastWrite_atCut`). An unchanged record is above the tip, which is above the
reader's floor (`confirmedReadAtCut_record_or_floor`); protection puts `⟨B, PENDING⟩` below the
floor at `N` (hence below the floor now) or below the record at `N`. -/
theorem preBaseTipCovered_of_parts (hclean : CleanRun r) {g d z : Time}
    {B : Beacon (Fintype.card V)}
    (hkeep : ∀ y, ReadyRead ep r y d →
      ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut d) ⟨B.root, .pending⟩)
    (hready : ReadyAtOpening r d z) (hS : BelowResetSource r g B d z) :
    PreBaseTipCovered r g d z d (fun _ _ => True) := by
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
    refine ⟨_, healedQ_iff.mpr (Or.inl (hS v N hNcut hbefore hBN)), ?_⟩
    rw [← heq]
    exact hx
  · exact ⟨_, healedQ_iff.mpr (Or.inr hconf), hx⟩

/-- **Named input (G4): the last record write at or before `d` above the opening leaves a source
lock on it.** A confirmation write of a record `x` extending `⟨B, PENDING⟩`, by a node honest
then, at an event at or before `d`, whose value is the node's record at the end of the event, has
a source lock of slot at least `slot(g) + 2` held at a cut by `z` whose target extends `x`: the
fast lock the optimistic write pushes on `x` (re-pushed by every later selection in the event),
or the regular write's fast lock. -/
def WrittenLockHeld (r : (epbsSystem ep V).Run) (g : Time) (B : Beacon (Fintype.card V))
    (d z : Time) : Prop :=
  ∀ v a (p : Nat) (en : LogEntry (Family.params (Reads.atCut r v a))) ℓ x,
    (eventLog r v a)[p]? = some en → en.cut = .ac ℓ → r.2.point.HonestAt v (evtTime r a) →
    evtTime r a ≤ d → Compat.RecordWrite en ℓ (evtTime r a) x →
    (Reads.atCut r v (a + 1)).node.ac.latestConfirmed = x → RunExtends r ⟨B.root, .pending⟩ x →
    ∃ l n, SourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) l n ∧ n ≤ r.2.events.length ∧
      r.2.cutTime n ≤ z ∧ RunExtends r x l.target

theorem writtenLockHeld_iff {g : Time} {B : Beacon (Fintype.card V)} {d z : Time} :
    WrittenLockHeld r g B d z ↔
      ∀ v a (p : Nat) (en : LogEntry (Family.params (Reads.atCut r v a))) ℓ x,
      (eventLog r v a)[p]? = some en → en.cut = .ac ℓ → r.2.point.HonestAt v (evtTime r a) →
      evtTime r a ≤ d → Compat.RecordWrite en ℓ (evtTime r a) x →
      (Reads.atCut r v (a + 1)).node.ac.latestConfirmed = x →
      RunExtends r ⟨B.root, .pending⟩ x →
      ∃ l n, SourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) l n ∧ n ≤ r.2.events.length ∧
        r.2.cutTime n ≤ z ∧ RunExtends r x l.target := Iff.rfl

/-- The writer of the record at a cut, with the record unchanged from the end of its event. -/
private theorem latestConfirmed_lastWriter (hv : (epbsSystem ep V).Valid r) (y : V) :
    ∀ i, (Reads.atCut r y i).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ j < i, (Reads.atCut r y (j + 1)).node.ac.latestConfirmed =
          (Reads.atCut r y i).node.ac.latestConfirmed ∧
        ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
          (eventLog r y j)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
            Compat.RecordWrite e ℓ (evtTime r j) (Reads.atCut r y i).node.ac.latestConfirmed := by
  intro i
  induction i with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rcases Compat.lastWrite_atCut r hv y j with h | ⟨p, e, he, ℓ, hℓ, hw⟩
    · rw [h]
      rcases ih with h' | ⟨j', hj', hl, p, e, he, ℓ, hℓ, hw⟩
      · exact Or.inl h'
      · exact Or.inr ⟨j', by omega, hl, p, e, he, ℓ, hℓ, hw⟩
    · exact Or.inr ⟨j, Nat.lt_succ_self j, rfl, p, e, he, ℓ, hℓ, hw⟩

/-- An honest block is at an honest cut. -/
private theorem honestBlock_highCut {T : Beacon (Fintype.card V)} (hT : T ∈ HonestBlocks r) :
    ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      T ∈ (Reads.atCut r x i).node.fg.tree := by
  obtain ⟨x, i, t, hi, ht0, hle, hx, hT⟩ := hT
  refine ⟨x, i, hi, fun hf => hx (r.2.point.faultyAt_mono ?_ hf), hT⟩
  rcases i with _ | i
  · exact ht0
  · exact hle i (Nat.lt_succ_self i)

set_option backward.isDefEq.respectTransparency false in
/-- **`BelowResetSource` in a drained run** from `WrittenLockHeld`: the record extending the
opening is not the genesis record (the reset seed is strictly below the opening,
`seed_below_proposal_of_drained`), so it was written at an event at or before `d`
(`latestConfirmed_writer`), and its source lock is high: the record's block is above the seed
(`height_lt_of_highAnchor`). -/
theorem belowResetSource_of_writtenLock [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hu : u ≤ B.slot) (hBz : slotStart r B.slot ≤ z)
    (hBH : B ∈ HonestBlocks r) (hW : WrittenLockHeld r g B d z) :
    BelowResetSource r g B d z := by
  intro v N hN hle hBx
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨X, hXH, hXh, hXB, hXne⟩ := seed_below_proposal_of_drained hv hnc hD hAdm hB hu hBz
  -- the record's block, above the opening
  obtain ⟨G0, -, hext⟩ := id hBx
  obtain ⟨T, hT, hTr, hBT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G0, ∅⟩) hinj hBH hext
  rcases latestConfirmed_lastWriter hv v N with hg | ⟨a, haN, hlast, p, en, he, ℓ, hc, hw⟩
  · -- the genesis record: its block is the genesis block, with no parent
    exfalso
    obtain ⟨w, k, hk, hwk, hTk⟩ := honestBlock_highCut hT
    have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w k)).1
    have hstore := Goldilocks.Store.accepted_tree _ _ _ _ hreach
    have hTg : T = (Family.params (Reads.atCut r w k)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r w k))).genesisPayload :=
      hstore.2.1.1 hTk hstore.2.2.1 (hTr.trans (by rw [hg]; rfl))
    have hpar : T.parent = none := by rw [hTg]; rfl
    have hroot : ∀ {Y : Beacon (Fintype.card V)},
        Goldilocks.Anc (HonestBlocks r) Y T → Y = T := by
      intro Y hY
      rcases hY.cases_tail with h | ⟨P, -, hPT⟩
      · exact h.symm
      · exact absurd (hpar.symm.trans hPT.2.2) (by simp)
    exact hXne ((hroot (hXB.trans hBT)).trans (hroot hBT).symm)
  have hNle : r.2.cutTime (a + 1) ≤ r.2.cutTime N := cutTime_le hv (by omega) hN.1
  have hva : r.2.point.HonestAt v (evtTime r a) :=
    fun hf => hN.2 (r.2.point.faultyAt_mono hNle hf)
  obtain ⟨l, n, hl, hn, hnz, hlx⟩ :=
    writtenLockHeld_iff.mp hW v a p en ℓ _ he hc hva (hle a haN) hw hlast hBx
  obtain ⟨G1, -, hext'⟩ := id hlx
  have hext'' : Extends ⟨HonestBlocks r, G1, ∅⟩
      ⟨T.root, (Reads.atCut r v N).node.ac.latestConfirmed.status⟩ l.target := by
    rw [hTr]; exact hext'
  obtain ⟨T', hT', hT'r, hTT'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G1, ∅⟩) hinj hT hext''
  obtain ⟨w, k, hk, hwk, hTk⟩ := honestBlock_highCut hT'
  have hhigh : HighAt r (resetHeight r g) l.target.root :=
    highAt_iff.mpr ⟨w, k, hk, hwk, T', hTk, hT'r,
      height_lt_of_highAnchor hv hnc hXH hXh ((hXB.trans hBT).trans hTT') hTk⟩
  exact refinedSourceOf_iff.mpr
    ⟨l, n, resetSources_iff.mpr ⟨highSourceLock_iff.mpr ⟨hl, hhigh⟩, hn, hnz⟩, hlx⟩

end Consensus.EpbsGoldilocks

end
