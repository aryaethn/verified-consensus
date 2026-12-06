module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderAnchor
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderLaterCasts
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageFirstRestoredCast
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHeadLocal
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderFloors
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Read protection for the slotted source branch, using the reader's selected awake gate.
The source split and the joint producer run before this assembly. `nonGenesis` is the
temporary exclusion used by the local first-restored-cast proof. -/
theorem outage_read_point_of_selected_gate {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ t : Time} {x y : V} {σ : Nat} {P : Node}
    (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (pre : ACServiceBefore r b₀) (post : PostStopService r b₁) (kernel : PrefixKernel r b₀)
    (hx : ReadyRead ep r x T) (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t)
    (origin : OriginBy r b₀ σ P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (below : RunExtends r (confirmedRead r x T) P)
    (nonGenesis : confirmedRead r x T ≠ ⟨ep.genesisRoot, .pending⟩ →
      ∀ σ P, OriginBy r b₀ σ P → 4 * r.1.ΔAC * σ ≤ T →
        RunExtends r (confirmedRead r x T) P → P.root ≠ ep.genesisRoot)
    (joint :
      let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
      let sp := clock ep (Model.pubOf r.1) hn
      let j₁ := outageRestoredLabel sp b₁
      let a := confirmedRead r x T
      (∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
        (j₁ < v.slot ∨ v.slot = j₁ ∧ r.2.point.AwakeOnClosed (r.2.key v.signer)
          (outageWinStart sp b₀ r.2.horizon) (evtTime r i)) → RunExtends r a v.target) ∧
      (∀ n ≤ r.2.events.length,
        OutageHolderLine (r := r) hn T b₀ b₁ a n ∧ OutageLiveFastCompatible r a n ∧
        (∀ y, HonestCut r y n →
          let L := Reads.atCut r y n
          let Φ := Goldilocks.Node.frame L.node
          ∀ l ∈ L.node.ac.locks, (Family.params L).slot L.time ≤ l.expiry →
            (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target))) :
    RunExtends r (confirmedRead r x T) (confirmedRead r y t) := by
  have hv := clean.1
  have hnc := clean.2
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
  have hk : HonestCut r y (((epbsSystem ep V).trace r).endCut t) :=
    ⟨Nat.findGreatest_le _, fun hf => hy.2.2.1 (r.2.faultyAt_mono (cutTime_endCut_le hv hy.1) hf)⟩
  obtain ⟨s, hs₁, hs₂, -, -, haw⟩ := outage_reader_window hout hn ht hy
  have hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
    have h := (outage_restored_window hout hn).2.2.2
    have hle := (ts_le_iff (clock ep (Model.pubOf r.1) hn)).2
      (show (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ : Int) ≤ s by
        exact_mod_cast hs₁)
    exact h.trans (add_le_add_left hle _)
  obtain ⟨j, e, ℓ, hjk, hjt, hev, he0, hc, -, -, -, -, -, -, -, hpost, hpreL, hpreR,
    hframe⟩ := regular_gate_logged hv s hs₂ hy.2.1 hy.2.2.1 haw
  have first := outage_first_restored_cast r hn clean adm hout pre post kernel hx
    (outageOriginNonGenesis_iff.mpr nonGenesis)
  obtain ⟨cover, anchor⟩ := outage_reader_gate_of_lines clean adm hout pre post kernel origin below
    sourceStart hx hy ht hrestore hs₂ hjk hev he0 hc hframe
    (fun u hu h => haw u hu (h.trans hs₂)) (outageFirstCastAt_iff.mpr first) joint
  have later := outage_reader_later_of_dispatch clean hout post hy hrestore hev hn
    (fun v i d hem hslot hid hdh hw hs hready =>
      let cut := joint.2 i (emittedAt_lt_length hv hem).le
      first v i d hem hslot hid hdh hw hs hready cut.1 cut.2.1) joint.1
  have fin := nodesComparable_iff.mpr
    (outage_reader_floors r clean adm hout pre post hx ht hy (joint.2 _ hk.1).2.1 _ le_rfl)
  have head := outageReaderHead_of_lines clean adm hout pre post hx ht hy joint
  let k := ((epbsSystem ep V).trace r).endCut t
  let a := confirmedRead r x T
  change RunExtends r a (confirmedReadAtCut r y k)
  rcases cover with hF | ⟨x', hx', hax'⟩
  · exact read_extends_of_cover hv hk (readCoversAt_iff.mpr (Or.inl
      (hF.trans (finalized_pending_runExtends hv hnc hjk.le hk))))
  obtain ⟨_, _, -, anchored, -⟩ := Family.frame_wellFormed_atCut r y j
  have hroot : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root := by
    rw [hframe]
    rcases (hframe ▸ hax').cases_head with h | ⟨w, ⟨C, hC, hCr, -⟩, -⟩
    · obtain ⟨⟨B, hB, -, hBr, -⟩, -⟩ := (Confirmation.deepest_spec (hframe ▸ hx')).1
      exact ⟨B, hB, hBr.trans (congrArg Node.root h).symm⟩
    · exact ⟨C, hC, hCr⟩
  have hFa : Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩ a := by
    rw [hframe] at hroot ⊢
    exact anchored a hroot
  have hseed : Extends (eraseFrame ℓ.frame) a e.acPost.latestConfirmed := by
    rw [hpost]
    rw [hjt] at anchor
    apply AC.regular_record_extends_of_cover hx' hax' hFa (anchor hFa)
    change ∀ l ∈ e.acPre.locks, (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = l.target.root) →
      Extends (eraseFrame ℓ.frame) a l.target →
        Extends (eraseFrame ℓ.frame) a e.acPre.latestConfirmed
    rw [hpreL, hpreR, hframe]
    exact recordCovers_atCut (r := r) (v := y) (k := j) (x := a)
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hawj : r.1.awake y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) = true :=
    haw _ (by
      change 4 * r.1.ΔAC * (s : Int) ≤ 4 * r.1.ΔAC * (s : Int) + 6 * r.1.ΔAC
      linarith only [r.1.ΔAC_pos]) hs₂
  rcases recordTransport_compat hv hnc hev hawj hsel he0 hc hframe hroot hseed hjk hk
    (fun p _ w hw => later j p w le_rfl hjk hw)
    (fun k' hg hk' p w hw => later k' p w hg.le hk' hw)
    fin with h | ⟨hFa', hrec⟩
  · exact read_extends_of_cover hv hk (readCoversAt_iff.mpr (Or.inl h))
  · exact read_extends_of_cover hv hk (readCoversAt_iff.mpr (Or.inr ⟨hFa', hrec, head hFa'⟩))

/-- Discharge the source split before assembling the selected reader gate. The joint producer
is only invoked on the slotted branch; the two genesis-pending cases do not need it. -/
theorem outageReadPoint_of_joint
    (nonGenesis : ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x},
      CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
      ACServiceBefore r b₀ → ReadyRead ep r x T →
      OutageOriginNonGenesis r T b₀ (confirmedRead r x T))
    (produce : ∀ {r : (epbsSystem ep V).Run} {avail T b₀ b₁ x},
      CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
      ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
      PrefixKernel r b₀ → ∀ {σ : Nat} {P : Node},
      OriginBy r b₀ σ P → 4 * r.1.ΔAC * σ ≤ T →
      RunExtends r (confirmedRead r x T) P → P.root ≠ ep.genesisRoot →
      let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
      let sp := clock ep (Model.pubOf r.1) hn
      let j₁ := outageRestoredLabel sp b₁
      let a := confirmedRead r x T
      (∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
        (j₁ < v.slot ∨ v.slot = j₁ ∧ r.2.point.AwakeOnClosed (r.2.key v.signer)
          (outageWinStart sp b₀ r.2.horizon) (evtTime r i)) → RunExtends r a v.target) ∧
      (∀ n ≤ r.2.events.length,
        OutageHolderLine (r := r) hn T b₀ b₁ a n ∧ OutageLiveFastCompatible r a n ∧
        (∀ y, HonestCut r y n →
          let L := Reads.atCut r y n
          let Φ := Goldilocks.Node.frame L.node
          ∀ l ∈ L.node.ac.locks, (Family.params L).slot L.time ≤ l.expiry →
            (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target))) :
    OutageReadPoint ep V := by
  refine ⟨fun r avail T b₀ b₁ hv hnc adm hout pre post x hx t ht y hy => ?_⟩
  have clean : CleanRun r := ⟨hv, hnc⟩
  have hk : HonestCut r y (((epbsSystem ep V).trace r).endCut t) :=
    ⟨Nat.findGreatest_le _, fun hf => hy.2.2.1 (r.2.faultyAt_mono (cutTime_endCut_le hv hy.1) hf)⟩
  have hb : b₀ ≤ r.2.horizon := by
    have := hy.2.1
    have := hout.1.2.2.1
    have := r.1.ΔAC_pos
    linarith
  obtain ⟨kernel, eq | below | ⟨σ, P, origin, sourceStart, below⟩⟩ :=
    outage_reader_source clean adm hout hb pre hx
  · rw [eq]
    exact genesis_le_confirmed hv hk
  · exact below.trans (genesis_le_confirmed hv hk)
  · have hng := outageOriginNonGenesis_iff.mp (nonGenesis r clean adm hout pre hx)
    by_cases eq : confirmedRead r x T = ⟨ep.genesisRoot, .pending⟩
    · rw [eq]
      exact genesis_le_confirmed hv hk
    have hP := hng eq σ P origin sourceStart below
    have joint := produce clean adm hout pre post hx kernel origin sourceStart below hP
    exact outage_read_point_of_selected_gate clean adm hout pre post kernel hx ht hy
      origin sourceStart below hng joint

end Consensus.EpbsGoldilocks.Correct

end
