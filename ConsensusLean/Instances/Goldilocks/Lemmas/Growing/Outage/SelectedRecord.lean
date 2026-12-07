module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedReader
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.Effective
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageRead
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Record
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload Vote)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

private theorem source_calls : Generic.SelectedSourceCalls tr H horizon := by
  refine ⟨fun y i ell hy _ hc => (D.hrun.cutLaw y i _ hc hy).1, ?_⟩
  intro y k C att hy _ hc
  have hd := D.hrun.time_nonneg k
  have hs := (Trace.upTo_callAt tr).mpr ⟨le_rfl, hc⟩
  obtain ⟨i, hik, ell, hi, hcall, htime, hC, hfg⟩ :=
    attest_sourceWith (D.signingSources (tr.time k) hd) hy hs
  obtain ⟨hit, hi⟩ := (Trace.upTo_callAt tr).mp hi
  have before : ∀ q < i, tr.time q ≤ tr.time k :=
    fun q hq => (D.hrun.time_mono hq.le).trans hit
  have beforek : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => D.hrun.time_mono hq.le
  rw [Trace.upTo_state tr y before] at hC
  rw [Trace.upTo_state tr y beforek, Trace.upTo_state tr y before] at hfg
  exact ⟨i, hik, ⟨ell, hi, hcall, hC⟩, htime, hfg⟩

/-- After the restored gate, all selected record writes and floors are compatible
with the protected prefix, including results vetoed by the lock rule. -/
theorem record_interval_at_with (hinv : ∀ i, OutageLockInvWith D i)
    {y : Fin sp.n} {i j : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (hjt : ∀ k < j, tr.time k ≤ t) (hy : y ∈ H t)
    (hi : sp.ts D.r + 6 * sp.Δ ≤ tr.time i) :
    Obligations.Growing.EffectiveRecordIntervalAt tr H y i j D.P := by
  apply Generic.selected_effective_record_interval_of_candidates_at (source_calls D)
    D.hrun.toLocalRun D.acRun.localRun ht0 hth hjt hy
  · intro q hiq hqj C s CV hC
    have hyq := D.hrun.antitone (hjt q hqj) hy
    rcases hC with hR | hO
    · obtain ⟨ell, hu, _, _⟩ := id hR
      have htime : tr.time q = sp.ts s + 6 * sp.Δ := hu.2.2.1
      have hrs : D.r ≤ s := by
        by_contra h
        have hle := ts_le_ts (sp := sp) (show s + 1 ≤ D.r by omega)
        have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
          simp only [ACParams.ts]; push_cast; ring
        linarith [D.hrun.time_mono hiq, sp.toParams.hΔ]
      exact ((hinv (q + 1)).results y q (by omega) hyq s C CV hR (Or.inr hrs)).symm
    · have hfl : AC.FastLockAt tr.projAC y q s C CV := Or.inr hO
      apply (fastLock_compatible_at_with D (hinv (q + 1)).toOutageVoteInvWith hyq hfl ?_ ?_).symm
      · intro v hv hvH
        obtain ⟨k, hk, e, he, hev⟩ := fastLock_honest_vote_at_with D hyq hfl hv hvH
        exact ⟨k, by omega, e, he, hev⟩
      · intro hs
        have ht := fastLockAt_time_le_with D hfl
        have hle := ts_le_ts (sp := sp) hs
        exact D.hzc _ (by linarith) ⟨y, q, hyq, fastLockAt_isCall_with hfl, le_rfl⟩
  · intro q _ hqj
    exact ((hinv (q + 1)).caches y (q + 1) t le_rfl ht0 hth
      (fun k hk => hjt k (by omega)) hy).1

/-- A restored result establishes a retained effective record, even when vetoed
by a compatible live lock. -/
theorem record_above_from_at_with (hinv : ∀ i, OutageLockInvWith D i)
    {w : Fin sp.n} {c m : Nat}
    {ell : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC w c m ell) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hR : AC.ResultAt tr.projAC w c m C CV) (hrm : D.r ≤ m)
    (hPC : Anc (tr.HonestBlocksAt H) D.P C)
    {i : Nat} {t : Time} (hci : c < i) (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    (hit : ∀ k < i, tr.time k ≤ t) (hw : w ∈ H t) :
    Anc (tr.HonestBlocksAt H) D.P ((AC.lookup (Node.frame (tr.state w i))
      (tr.state w i).ac.latestConfirmed).getD (tr.state w i).fg.F) := by
  have hct := hit c hci
  have hwc := D.hrun.antitone hct hw
  have hc0 := D.hrun.time_nonneg c
  have hch := hct.trans hth
  have before : ∀ k < c, tr.time k ≤ tr.time c := fun k hk => D.hrun.time_mono hk.le
  have hr := D.acRun.upTo hc0
  have hu' := (AC.upTo_updateAt D.hrun.time_mono).mpr ⟨le_rfl, hu⟩
  have hst : (tr.projAC.upTo (tr.time c)).state w c = (tr.state w c).ac := by
    rw [Trace.upTo_state tr.projAC w before]
    exact Generic.selected_ac_state_at D.hrun.toLocalRun hc0 before hwc
  have hframe := (D.hrun.cutLaw w c _ (projAC_callAt.mp hu.1) hwc).1
  obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hr.localRun hwc hu'.1
  obtain ⟨ellR, huR, hCR, _⟩ := id hR
  have heq : ellR = ell := Option.some.inj (huR.1.2.symm.trans hu.1.2)
  subst ellR
  have hCR' : AC.getConfirmation sp ((tr.projAC.upTo (tr.time c)).state w c)
      ell.frame m = some C := by
    rw [Trace.upTo_state tr.projAC w before]
    exact hCR
  have hCt : C ∈ ell.frame.tree := (AC.deepest_mem hCR).1.1
  have hpost : Anc (tr.HonestBlocksAt H) D.P
      ((AC.lookup ell.frame ((tr.projAC.upTo (tr.time c)).post c).latestConfirmed).getD
        ell.frame.F) := by
    by_cases hnv : AC.conflictsWithLock sp ((tr.projAC.upTo (tr.time c)).state w c).locks
        ell.frame (tr.time c) C
    · obtain ⟨L, hL, hCL⟩ := AC.exists_of_conflictsWithLock hnv
      have hconflict : ¬ Compatible (tr.HonestBlocksAt H) C L := by
        rintro (h | h)
        · exact hCL (Or.inl (ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hCt h hL.1))
        · exact hCL (Or.inr (ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hL.1 h hCt))
      have hcompat := (hinv c).liveLockBlocks_compatible_with le_rfl hc0 hch before hwc
        (tr.time c) (B := D.P) .refl L (by simpa only [hst, hframe] using hL)
      have hPL := Obligations.cover_of_veto D.coherent hPC hcompat hconflict
      have hInv := lockInv_state_by_with D hc0 hch before hwc
      rw [← hframe, ← hst] at hInv
      obtain ⟨E, hE, hEr, hLE⟩ := hInv.liveBlock_anc D.coherent hΦ hΦU hL
      have hlookup : AC.lookup ell.frame
          ((tr.projAC.upTo (tr.time c)).state w c).latestConfirmed = some E := by
        cases he : AC.lookup ell.frame
            ((tr.projAC.upTo (tr.time c)).state w c).latestConfirmed with
        | none => exact False.elim (AC.lookup_eq_none he ⟨E, hE, hEr⟩)
        | some E' => exact congrArg some (hΦ.coherent.1 (AC.lookup_eq_some he).1 hE
            ((AC.lookup_eq_some he).2.trans hEr.symm))
      rw [Obligations.post_of_update hr.localRun hwc hu']
      change Anc (tr.HonestBlocksAt H) D.P
        ((AC.lookup ell.frame (AC.updateConfirmation sp
          ((tr.projAC.upTo (tr.time c)).state w c) ell.frame (tr.time c) m).latestConfirmed).getD
            ell.frame.F)
      rw [AC.updateConfirmation_latestConfirmed_of_veto hCR' hnv]
      rw [hlookup]
      exact hPL.trans (hLE.mono hΦU)
    · exact hPC.trans ((Obligations.effective_record_after_update hr.localRun hwc hu'
        ((AC.upTo_resultAt D.hrun.time_mono).mpr ⟨le_rfl, hR⟩) hnv).mono hΦU)
  have hpostEq : (tr.projAC.upTo (tr.time c)).post c = tr.projAC.post c := by
    rw [← (tr.projAC.upTo (tr.time c)).state_succ_of_call hu'.1,
      Trace.upTo_state tr.projAC w (fun k hk => D.hrun.time_mono (by omega)),
      tr.projAC.state_succ_of_call hu.1]
  rw [hpostEq] at hpost
  have hstart := Generic.selected_effective_record_after_ac_call_at D.hrun.toLocalRun hwc hu.1 hpost
  apply Generic.selected_effective_record_of_interval_at D.geometry D.coherent ht0 hth hit hw
    (Nat.succ_le_of_lt hci) ?_ hstart
  apply record_interval_at_with D hinv ht0 hth hit hw
  have ht : tr.time c = sp.ts m + 6 * sp.Δ := hu.2.2.1
  have hrs := ts_le_ts (sp := sp) hrm
  linarith [D.hrun.time_mono (Nat.le_succ c)]

end Consensus.Goldilocks.Compose.Growing

end
