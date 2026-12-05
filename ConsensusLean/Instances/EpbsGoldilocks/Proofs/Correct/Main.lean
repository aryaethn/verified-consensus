module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Adequate
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Final
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealedSafe
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Laws
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Nested
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.NonFraming
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Realizable
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepySafe
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RegularBeacon
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Assemble the restricted-system theorem once its remaining behaviour rows hold. -/
theorem correct_of_rows (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (healthyLive : HealthyLive ep V)
    (sleepySafe : SleepySafe ep V) (sleepyLive : SleepyLive ep V) (healedSafe : HealedSafe ep V)
    (persists : Persists ep V) : EpbsGoldilocksCorrect (V := V) ep := by
  intro hfg htimeout
  exact ⟨⟨laws, contractAdmissible hfg htimeout, serves, nonFraming, nested, finalMonotone,
    finalAccountable, healthyLive, sleepySafe, sleepyLive, healedSafe, persists⟩,
    adequate, realizable hfg htimeout⟩

/-- Assemble the five AC rows, building the finalized liveness read from the
four fixed anchors and their proof-side suppliers. -/
theorem correct_of_readPoints (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (service : RegimeService ep V)
    (localRead : LocalReadPoint ep V) (sleepy : SleepyLayer1 ep V)
    (sleepyRead : SleepyReadInputs ep V)
    (healthy : HealthyReadPoint ep V) (outage : OutageReadPoint ep V)
    (proposalHeight : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ lo hi M top J,
      FrameWindow r lo hi M top J → ∀ i B, Proposed ep r i B →
      lo ≤ evtTime r i → evtTime r i ≤ hi →
      let y := r.2.key B.proposer
      r.2.point.HonestAt y (evtTime r i) →
      (r.2.point.faultyAt (evtTime r i)).card <
        2 * (Family.params (Reads.atCut r y i)).toParams.fg.q - Fintype.card V →
      ∃ p e o, (eventLog r y i)[p]? = some e ∧
        e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
        let pre := fgBeforeCall r y i p
        let post := fgBeforeCall r y i (p + 1)
        pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h)
    (reportFollow : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D)
    (healAfterReset : ∀ (r : (epbsSystem ep V).Run) g a u z,
      CleanRun r → (∃ avail, Admissible ep r avail) → DrainedAt ep r g a u z → HealedFrom r u z)
    (healthyService : ∀ (r : (epbsSystem ep V).Run) g z, HealthyRun r g → z ≤ r.2.horizon →
      NetService r g z ∧ CatchRun r g (2 * r.1.ΔAC) ∧
        ∀ y i, r.2.point.HonestAt y (evtTime r i) → RestartAt r y i → evtTime r i ≤ z →
          evtTime r i ≤ max g 0)
    (cover : ∀ (r : (epbsSystem ep V).Run) g a z, FinalAnchorReportCover r g a z)
    (cross : ∀ (r : (epbsSystem ep V).Run) g a z, FinalCrossedParent r g a z)
    (unan : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningHeads r g a z)
    (origin : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningOrigin r g a z)
    (line : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningLine r g a z)
    (gapTwo : ∀ (r : (epbsSystem ep V).Run) g a z, FinalGapTwoInputs r g a z)
    (parentLine : ∀ (r : (epbsSystem ep V).Run) g a z, FinalParentLine r g a z) :
    EpbsGoldilocksCorrect (V := V) ep := by
  intro hfg htimeout
  have reset := resetHealBudgetSupply_of_rise proposalHeight reportFollow healthyService
  have seed (r : (epbsSystem ep V).Run) g a z : FinalAnchorSeed r g a z := by
    rw [finalAnchorSeed_iff]
    intro j Q i B run
    have hs := finalAnchorSeed_of_suppliers (cover r g a z) (cross r g a z)
      (unan r g a z).supply (origin r g a z).supply
      (fun u dr => healAfterReset r g a u z run.1 run.2.1 dr) (line r g a z).supply
    exact (finalAnchorSeed_iff r g a z).mp hs j Q i B run
  exact correct_of_rows nonFraming finalMonotone finalAccountable
    (healthyLive_of_anchor_steps htimeout reset healAfterReset healthy localRead seed
      (fun r g a z => finalParentTransfer_of_line r (gapTwo r g a z) (parentLine r g a z))
      finalProposalRows (fun r g a z =>
        finalCloseRows_of_report_cover r (cover r g a z) (cross r g a z)
          (unan r g a z) (line r g a z)))
    (sleepySafe_of (SleepyRowInputs.of_layer1 sleepy service))
    (sleepyLive_of (SleepyRowInputs.of_layer1 sleepy service) sleepyRead)
    (healedSafe_of_readPoint htimeout reset healAfterReset healthy localRead)
    (persists_of_outageReadPoint service outage)
    hfg htimeout

open Classical in
private theorem healthyCommittee {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    [Nonempty V] {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hg : g ≤ 4 * r.1.ΔAC * σ) : CommitteeHonestHalf r σ := by
  rw [committeeHonestHalf_iff]
  intro s hs ht
  have hΔ := r.1.ΔAC_pos
  have hσs : 4 * r.1.ΔAC * (σ : Int) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by linarith)
  have h0 : (0 : Int) ≤ 4 * r.1.ΔAC * s := by positivity
  have hK := hH.2.2.2 (4 * r.1.ΔAC * s) (max_le (hg.trans hσs) h0) ht
  have hsel : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env ((epbsProgress ep V).ext r)
      (4 * r.1.ΔAC * s) = (r.2.sel (.c1 s)).map r.2.key.toEmbedding := by
    change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) _ = _
    simp only [Model.sysExternal]
    have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole (4 * r.1.ΔAC * s) =
        some (Role.c1 s) := by
      change some (Role.c1 ((4 * r.1.ΔAC * s) / (4 * r.1.ΔAC)).toNat) = _
      rw [Int.mul_ediv_cancel_left _ (by linarith : 4 * r.1.ΔAC ≠ 0), Int.toNat_natCast]
    rw [hp]
  have hβ : (epbsContract ep).params.βK = 1 / 2 := rfl
  rw [hsel, hβ] at hK
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min Fintype.card_pos ep.headSeats_pos)
  change (_ → ((r.2.point.faultyAt r.2.horizon ∩ _).card : ℚ) < _) at hK
  have hK := hK hne.map
  have hf : (r.2.point.faultyAt r.2.horizon ∩ (r.2.sel (.c1 s)).map r.2.key.toEmbedding).card =
      ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_map, Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro k _
    simp [EnvPoint.HonestAt]
  rw [hf, Finset.card_map, hcard] at hK
  have hK' : (2 : ℚ) * ((r.2.sel (.c1 s)).filter
      fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
      (min (Fintype.card V) ep.headSeats : Nat) := by linarith only [hK]
  exact_mod_cast hK'

private theorem gst_le_prev_of_drained {r : (epbsSystem ep V).Run} {g a z : Time} {s : Nat}
    (hD : DrainedAt ep r g a s z) : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) := by
  obtain ⟨y, i, row, hy, hs, hh, he⟩ := hD.2.2.2.1.2.1.1
  have hca : resetCut r g < a := by
    by_contra! hle
    rw [he, max_eq_left hle] at hy
    have h := signed_height_le_at_resetCut hy hs (he.symm ▸ hle)
    omega
  have hΔ := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  have hgn := g_lt_slot_start g _ h4
  rw [resetCut_eq] at hca
  have hc : ((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) ≤ (a / (4 * r.1.ΔAC)).toNat := by
    have h := Int.ediv_le_ediv h4 hca.le
    rw [Int.mul_ediv_cancel_left _ h4.ne'] at h
    simpa only [Int.toNat_natCast] using Int.toNat_le_toNat h
  have hd : drainTime ep r a ≤ s := hD.2.2.2.2.1
  unfold drainTime at hd
  refine hgn.le.trans (mul_le_mul_of_nonneg_left ?_ h4.le)
  exact_mod_cast (show (g / (4 * r.1.ΔAC)).toNat + 1 ≤ s - 1 by omega)

private theorem healthyCastFrame {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {b : Beacon (Fintype.card V)}
    (hP : Proposed ep r i b) (hbH : b ∈ HonestBlocks r)
    {w : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r w j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hext : Extends q.frame ⟨b.root, .pending⟩ a.target) :
    (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
      Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree := by
  obtain ⟨A, -, hslot, -, -, hinj, -, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast r hv hq ha
  obtain ⟨ev, hev, ht⟩ := cast_event r hv hq ha
  have ht0 : 0 ≤ q.time := ht ▸ (hv.in_horizon _ (List.mem_of_getElem? hev)).1
  refine ⟨?_, hinj, ?_⟩
  · intro B hB
    have hBs := cast_frame_slot_le hv hq ha B hB
    exact (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w j)) ht0 B.slot).2
      (hslot ▸ (by exact_mod_cast hBs))
  · have hF := cast_frame_F_mem r hv hq ha
    obtain ⟨D, hD, hDr⟩ := tryHead_target_root A q.frame q.time self hF e he a hem
    obtain ⟨C, hC, hCr⟩ := root_of_extends_left ⟨D, hD, hDr⟩ hext
    obtain ⟨st, -, -, hf, -, hhi, -⟩ := Family.castStore_in_cut hq ha
    rw [hf] at hC
    obtain ⟨X, hX, rfl⟩ := hC
    have hXb : X = b := (heldBlocks_coherent hv hnc).1
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hhi hX.1⟩) (honestBlocks_subset_held hbH) hCr
    subst X
    have hbe : eraseBlock b = b := by
      obtain ⟨-, -, -, it, -, -, hbit⟩ := hP
      rw [hbit]; rfl
    rw [hf]
    exact ⟨b, hX, hbe⟩

private theorem healthyPromptBallots {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {b : Beacon (Fintype.card V)}
    (hP : Proposed ep r i b) (hb : b ∈ HonestBlocks r) {den : Nat} (hden : 1 ≤ den)
    (hB : HealthyBatch ep r b.slot den ⟨b.root, .pending⟩)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon) :
    (∀ a j, EmittedAt r a j → a.slot = b.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target.root = b.root) ∧
    ∃ a j, EmittedAt r a j ∧ a.slot = b.slot ∧ a.target.root = b.root ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC := by
  classical
  have hΔ := r.1.ΔAC_pos
  have hFrame : ∀ (w : V) j, ∀ q ∈ Reads.talliesAt r w j, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) → r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree := by
    intro w j q hq _ hcast _
    obtain ⟨a, ha, -, hext⟩ := hcast
    exact healthyCastFrame hv hnc hP hb (w := w) (j := j) hq ha hext
  have hRoot : ∀ a j, EmittedAt r a j → a.slot = b.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target.root = b.root :=
    fun _ _ ha hs hh => healthyBallot_root hv hB hH hFrame ha hh (hs ▸ emittedAt_seated hv ha) hs
  refine ⟨hRoot, ?_⟩
  let seats := (r.2.sel (.c1 b.slot)).map r.2.key.toEmbedding
  have hfb : den * (seats ∩ r.2.point.faultyAt r.2.horizon).card < seats.card := hB.2.1
  have hne : (seats \ r.2.point.faultyAt r.2.horizon).Nonempty := by
    by_contra! h
    rw [Finset.inter_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp h)] at hfb
    exact (not_lt_of_ge (Nat.le_mul_of_pos_left _ hden)) hfb
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hk, hhon⟩ := Finset.mem_sdiff.mp hw
  change w ∈ (r.2.sel (.c1 b.slot)).map r.2.key.toEmbedding at hk
  obtain ⟨k, hks, rfl⟩ := Finset.mem_map.mp hk
  obtain ⟨j, _, _, a, -, hu, -, -, -, -, hka, has, q, hq, -, he, hqu, -, -, -⟩ :=
    hB.2.2 k hks (fun hf => hhon (r.2.point.faultyAt_mono hH hf))
  have hhonq : r.2.point.HonestAt (r.2.key k) q.time := by
    rw [hqu]
    exact fun hf => hhon (r.2.point.faultyAt_mono (by linarith) hf)
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨q, hka ▸ hq, he, hka ▸ hhonq⟩
  have hr := hRoot a j ha has (hka ▸ hhon)
  have haj : r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC :=
    has ▸ (emittedAt_time hv ha).2
  exact ⟨a, j, ha, has, hr, haj⟩

/-- The Healthy six-delay beacon read. -/
theorem healthyBeacon : Batch.HealthyBeacon (V := V) ep := by
  dsimp only [Batch.HealthyBeacon, Batch.ForProposal, Batch.BeaconAtSix]
  intro r avail hv hnc hadm i b hP hready hB hDr hprop v hread
  classical
  obtain ⟨g, aR, hD⟩ := hDr
  have : Nonempty V := ⟨v⟩
  have hΔ := r.1.ΔAC_pos
  have hg := gst_le_prev_of_drained hD
  have hgb : g ≤ 4 * r.1.ΔAC * b.slot := hg.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le b.slot 1) (by linarith))
  have hs : 1 ≤ b.slot := proposed_slot_pos hP
  have hz : 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC ≤ r.2.horizon := hread.2.1
  have hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon := by linarith
  have hb := honestBlocks_of_proposal_held hv ⟨hP, hprop⟩
    (proposal_held_after hv hnc ⟨hP, hprop⟩ hs)
  obtain ⟨-, a, j, ha, has, hr, haj⟩ := healthyPromptBallots hv hnc hP hb (by decide) hB hH
  have hab : BallotAbove r b.root a := ballotAbove_iff.mpr ⟨b, hb, rfl, b, hb, hr.symm, .refl⟩
  have hVoted : LineVotedBy r b (4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC) :=
    lineVotedBy_iff.mpr ⟨a, j, ha, haj.trans (by linarith), has.ge, hab⟩
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  exact onChain_regular_beacon hv hnc hD le_rfl
    (healthyCommittee hv hD.2.2.1 (g_le_floor g _ (by linarith)))
    hK hB (by
      intro w j q hq _ hcast _
      obtain ⟨a, ha, -, hext⟩ := hcast
      exact healthyCastFrame hv hnc hP hb hq ha hext) hb hs hg ha haj has hr hVoted
    (healthyCommittee hv hD.2.2.1 hgb) hread

/-- The reset signature supplies the seed. A prompt ballot for the proposal carries it,
so the seed's PENDING node is already on the proposal's line without a proposer walk premise. -/
private theorem seedCarry_of_openingBallot {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR z : Time} {b : Beacon (Fintype.card V)}
    (hD : DrainedAt ep r g aR b.slot z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {c : HeadVote (Fintype.card V)} {k : Nat} (hc : EmittedAt r c k) (hcs : c.slot = b.slot)
    (hcr : c.target.root = b.root) (hcz : r.2.cutTime (k + 1) ≤ z) :
    SeedCarry r (resetHeight r g) (b.slot - ep.k) b := by
  obtain ⟨y, i, att, hy, hs, hah, hia⟩ := hD.2.2.2.1.2.1.1
  obtain ⟨l, hL, hls, -⟩ := highLock_of_signAt hv hnc hD hF hs hy (by omega)
  have hi : i < r.2.events.length := by obtain ⟨_, hi, _⟩ := hs; exact hi
  have hiz : evtTime r i ≤ z := hia ▸ hD.2.2.2.1.2.2.1
  have hbz : slotStart r b.slot ≤ z := hcs ▸ (emittedAt_time hv hc).1.trans hcz
  have hd := hD.2.2.2.2.1
  unfold drainTime at hd
  rw [hia] at hls
  have hcarry := highCarry_of_drained hv hnc hD hF hK l (i + 1) hL hi hiz
  have hbind := honestChildBinds hv hnc
  obtain ⟨R, hR, hRr, T, _, hTr, hRT⟩ := ballotAbove_iff.mp (hcarry c k hc hcz (by omega))
  refine seedCarry_iff.mpr ⟨⟨l.target.root, .pending⟩, (highLock_iff.mp hL).2, ?_, ?_⟩
  · rw [← hRr, ← hcr, ← hTr]
    exact runExtends_pending_of_anc hbind hR hRT .pending
  · intro d j hj _ _ hds hjt
    obtain ⟨P, hP, hPr, U, _, hUr, hPU⟩ :=
      ballotAbove_iff.mp (hcarry d j hj (hjt.le.trans hbz) (by omega))
    have h := runExtends_pending_of_anc hbind hP hPU d.target.status
    rw [hPr, hUr] at h
    exact h

/-- The early optimistic beacon read is independent of the five correctness rows. -/
theorem optimisticBeacon
    (hFLC : ∀ (r : (epbsSystem ep V).Run) avail i b, OptCtx ep r avail i b →
      ∀ g aR, DrainedAt ep r g aR b.slot (slotStart r b.slot + 2 * r.1.ΔAC) →
        SeedCarry r (resetHeight r g) (b.slot - ep.k) b → FastLocksComparable r b)
    (hslow : ∀ (r : (epbsSystem ep V).Run) avail i b, OptCtx ep r avail i b → ∀ v,
      ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      Batch.AwakeJoined ep r v (4 * r.1.ΔAC * b.slot) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      ∀ l ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * b.slot - 1))).node.ac.locks, l.fast = false → b.slot ≤ l.expiry →
        NodesComparable r ⟨b.root, .pending⟩ l.target) :
    Batch.OptimisticBeacon (V := V) ep := by
  refine optimisticBeacon_of_inputs ep
    (fun _ _ _ _ ctx => proposed_slot_pos ((optCtx_iff ep).mp ctx).2.2.2.1) ?_ hslow ?_
  · intro r avail i b ctx
    obtain ⟨hv, hnc, -, hP, hB, ⟨g, aR, hD, -⟩, hprop⟩ := (optCtx_iff ep).mp ctx
    have : Nonempty V := ⟨r.2.key b.proposer⟩
    have hb := honestBlocks_of_proposal_held hv ⟨hP, hprop⟩
      (proposal_held_after hv hnc ⟨hP, hprop⟩ (proposed_slot_pos hP))
    obtain ⟨-, c, k, hc, hcs, hcr, hck⟩ :=
      healthyPromptBallots hv hnc hP hb (by decide) hB hD.2.2.2.2.2
    have hF := healthyCommittee hv hD.2.2.1 (g_le_floor g _ (by linarith [r.1.ΔAC_pos]))
    have hK := jointCarryStep_of_rowSources hv hnc (g := g)
      (fun _ _ _ hd _ => castRowSources_of_drained hv hnc hd)
    exact hFLC r avail i b ctx g aR hD
      (seedCarry_of_openingBallot hv hnc hD hF hK hc hcs hcr (by linarith [r.1.ΔAC_pos]))
  intro r avail i b ctx v hRR hAJ g aR hD u hu₀ hu₁
  obtain ⟨hv, hnc, -, hP, hB, -, hprop⟩ := (optCtx_iff ep).mp ctx
  have : Nonempty V := ⟨v⟩
  have hΔ := r.1.ΔAC_pos
  have hb := honestBlocks_of_proposal_held hv ⟨hP, hprop⟩
    (proposal_held_after hv hnc ⟨hP, hprop⟩ (proposed_slot_pos hP))
  obtain ⟨hRoot, c, k, hc, hcs, hcr, hck⟩ :=
    healthyPromptBallots hv hnc hP hb (by decide) hB hRR.2.1
  have hF := healthyCommittee hv hD.2.2.1 (g_le_floor g _ (by linarith))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  have hcz : r.2.cutTime (k + 1) ≤ 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC := by linarith
  have hvoted := lineVotedBy_iff.mpr ⟨c, k, hc, hcz, hcs.ge,
    ballotAbove_iff.mpr ⟨b, hb, rfl, b, hb, hcr.symm, .refl⟩⟩
  let j := ((epbsSystem ep V).trace r).endCut u
  have hj : j ≤ r.2.events.length := Nat.findGreatest_le _
  have hjt : r.2.cutTime j ≤ u := by
    by_cases hz : j = 0
    · rw [hz]; exact (by positivity : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot).trans hu₀
    · exact Nat.findGreatest_of_ne_zero rfl hz
  have hlines l n (hn : n ≤ j)
      (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n) :
      RootsComparable r l.target.root b.root := by
    refine rootsComparable_high hv hnc hD hb hF hK hvoted hl (hn.trans hj)
      ((cutTime_le hv hn hj).trans (hjt.trans hu₁.le)) ?_
    intro d m hd hdh hm hds B hB hBr
    have hmt := (cutTime_le hv (by omega : m + 1 ≤ j) hj).trans hjt
    have hs : d.slot = b.slot := by
      by_contra h
      have hnext : (4 * r.1.ΔAC * (b.slot + 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * d.slot :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (show b.slot + 1 ≤ d.slot by omega))
          (by linarith)
      push_cast at hnext
      linarith [(emittedAt_time hv hd).1]
    have hBb := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hB)
      (honestBlocks_subset_held hb) (hBr.trans (hRoot d m hd hs hdh))
    subst B
    exact Or.inl .refl
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF)
  have hh : b ∈ (Reads.atCut r v j).node.fg.tree → _ :=
    hHigh_of_drained hv hnc hD hF hK hc hcz hcs.ge hb hcr
  refine ⟨honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc) hA hlines, hh, ?_⟩
  intro hheld
  have hvj := readAt_honest hRR hu₁.le
  exact finalized_anc_candidate hv hnc hD hA hj hvj hheld (by have := hh hheld; omega)
    hj hvj hlines hheld (fun B hB => (readAt_store_slot hv hu₁ B hB).trans (Nat.le_succ _))

end Consensus.EpbsGoldilocks.Correct

end
