module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCount
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Saved
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Honest extending supporters of selected-law outage locks

These are AC committee counts at the lock's writing cut, not FG quorum
intersections. Historical FG certificates are handled by selected source leaves.
-/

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

/-- Honest vote timing follows from the actual retained AC execution. -/
theorem cast_head_fcRoot_at_with {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e) :
    (∃ Hd ∈ ℓ.frame.tree, Hd.root = e.msg.head ∧ ℓ.frame.Anc ℓ.frame.F Hd) ∧
      tr.time i ≤ sp.ts e.msg.slot + sp.Δ :=
  cast_head_fcRoot (D.acRun.upTo (D.hrun.time_nonneg i)).localRun D.hrun.vstart hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)

/-- An ancestor in the retained AC universe was accepted by the honest caller. -/
theorem frame_anc_accepted_at_with {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ℓ)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ ℓ.frame.tree)
    {X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hXB : Anc (tr.HonestBlocksAt H) X B) :
    X.root = sp.genesisRoot ∨ ∃ k ≤ i, tr.projAC.AcceptAt y k X := by
  rcases frame_anc_acceptedU (D.acRun.upTo (D.hrun.time_nonneg i)).localRun.toU hy i ℓ
      ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc) B hB X hXB with h | ⟨k, hk, hA⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, hk, (ACTrace.upTo_acceptAt.mp hA).2⟩

/-- Joining before an honest vote bounds every preceding restart. -/
theorem honest_vote_restarts_at_with {s : Nat} {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e)
    (hs : e.msg.slot = s + 1) :
    (∀ c ≤ i, tr.projAC.RestartAt y c → tr.time c ≤ sp.ts s) ∧
      sp.ts s + 4 * sp.Δ ≤ tr.time i := by
  have hr := (D.acRun.upTo (D.hrun.time_nonneg i)).localRun
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  obtain ⟨_, hslot, hjoin, _⟩ := AC.castAt_specU hr.toU hy hc'
  have hti : sp.slot (tr.projAC.time i) = s + 1 := hslot ▸ hs
  change sp.slot (tr.time i) = s + 1 at hti
  have hjp : AC.joined sp ((tr.projAC.upTo (tr.time i)).post i) (tr.time i) := by
    unfold AC.joined
    rw [AC.restartTime_of_castAtU hr.toU hy hc']
    exact hjoin
  refine ⟨fun c hci hrc => ?_, ?_⟩
  · have h := (AC.joined_awakeU sp _ _ _ _ hr.toU y hy i ℓ hc'.1 hjp).2 c hci
      ((ACTrace.upTo_restartAt (tr := _)).mpr ⟨D.hrun.time_mono hci, hrc⟩)
    change tr.time c ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) at h
    rw [hti, show (((s + 1 : Nat) : Int) - 1) = (s : Int) by push_cast; ring] at h
    exact h
  · have h := (AC.ts_le_iff_le_slot sp (hr.time_nonneg i) ((s : Int) + 1)).2
      (by change (s : Int) + 1 ≤ (sp.slot (tr.time i) : Int); rw [hti]; push_cast; rfl)
    change sp.ts ((s : Int) + 1) ≤ tr.time i at h
    have e4 : sp.ts ((s : Int) + 1) = sp.ts s + 4 * sp.Δ := by simp only [ACParams.ts]; ring
    rwa [e4] at h

/-- Cast-handler classification follows the AC contract, independently of the
engine-event labels and the selected FG law. -/
theorem honest_vote_call_with {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e) :
    (ℓ.call = .tick → tr.time i = sp.ts (sp.slot (tr.time i)) + sp.Δ) ∧
      ℓ.call ≠ .proposal ∧ ℓ.call ≠ .toFG ∧ ℓ.call ≠ .restart := by
  have hr := (D.acRun.upTo (D.hrun.time_nonneg i)).localRun
  have hc' : AC.CastAt (tr.projAC.upTo (tr.time i)) y i ℓ e :=
    AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hΦ := (AC.frameIn_of_callAt hr hy hc'.1).1
  have hx := hr.exec i ℓ hc'.1.2 (hc'.1.1 ▸ hy)
  rw [hc'.1.1] at hx
  have he : e ∈ ((goldilocksNode sp).step y
      ((tr.projAC.upTo (tr.time i)).state y i) ℓ.frame
      ((tr.projAC.upTo (tr.time i)).time i) ℓ.call).2 := by
    rw [hx]
    exact hc'.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at he
  · exact (AC.acOnTick_vote_phase (List.ne_nil_of_mem he)).2
  · simp [ACInterface.step] at he
  · simp [ACInterface.step] at he
  · change e ∈ (AC.acRestart sp y _ ℓ.frame _).2 at he
    rw [((AC.restart_state sp) _ y _ ℓ.frame _ hΦ (hr.time_nonneg i)).1] at he
    simp at he

/-- A fast lock has an honest extending supporter at its writing cut. -/
theorem fastLock_extending_vote_at_with {c s : Nat} {y : Fin sp.n}
    (hy : y ∈ H (tr.time c)) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hfl : AC.FastLockAt tr.projAC y c s B CV) :
    ∃ x j e, HVoteAt tr H x j e ∧ e.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  obtain ⟨hcount, hCVK, hCV⟩ := fastLock_counted_at_with D hy hfl
  have hts := fastLockAt_ts_le_with D hfl
  have htime := fastLockAt_time_le_with D hfl
  have hB := D.hBK (tr.time c)
    ⟨y, c, hy, fastLockAt_isCall_with hfl, le_rfl⟩
  have hf : 2 * (D.K.committee s ∩ (H (tr.time c))ᶜ).ncard < sp.committeeSize := by
    rw [← D.facts.hsize s]
    by_cases hearly : tr.time c ≤ sp.ts s + 2 * sp.Δ
    · exact hB.twoK s (tr.time c) (Nat.zero_le _) hts le_rfl hearly
    · exact hB.two_of_slotK (Nat.zero_le _) (by linarith [sp.toParams.hΔ]) le_rfl htime
  obtain ⟨v, hv, hvH⟩ : ∃ v ∈ CV, v.val ∈ H (tr.time c) := by
    by_contra hno
    push Not at hno
    have hsub : {u | ∃ v ∈ CV, v.val = u} ⊆ D.K.committee s ∩ (H (tr.time c))ᶜ := by
      rintro u ⟨v, hv, rfl⟩
      exact ⟨hCVK ⟨v, hv, rfl⟩, hno v hv⟩
    have := Set.ncard_le_ncard hsub
    omega
  obtain ⟨j, _, e, hve, rfl⟩ := fastLock_honest_vote_at_with D hy hfl hv hvH
  obtain ⟨hvs, R, hR, hRr, _, hBR⟩ := hCV _ hv
  exact ⟨e.msg.val, j, e, hve, hvs, R, hR, hRr, hBR⟩

/-- A stored slow lock has an extending supporter of an unpolluted result label. -/
theorem slowLock_extending_vote_at_with {x : Fin sp.n} {i : Nat}
    (hx : x ∈ H (tr.time i)) {l : AC.Lock}
    (hl : l ∈ (tr.state x i).ac.locks) (hlf : l.fast = false) :
    ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧
      ∃ c < i, tr.time c = sp.ts l.slot + 6 * sp.Δ ∧
        ∃ w jw ew, HVoteAt tr H w jw ew ∧ ew.msg.slot ≤ l.slot ∧
          AC.VoteExtends (tr.HonestBlocksAt H) ew.msg L := by
  have hd := D.hrun.time_nonneg i
  have ht : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => D.hrun.time_mono hk.le
  have hr := D.acRun.upTo hd
  have hproj := projAC_stateWith (D.hrun.upTo hd).toLocalRun hx i
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC x ht,
    Trace.upTo_state tr x ht] at hproj
  have hl' : l ∈ ((tr.projAC.upTo (tr.time i)).state x i).locks := by
    rw [Trace.upTo_state tr.projAC x ht, hproj]
    exact hl
  obtain ⟨c, hci, ℓ, C, CV, huU, hCU, Lb, hLb, hLbC,
      ⟨L, hL, hLr, hLLb⟩, hsave⟩ :=
    AC.slow_lock_saved hr.localRun D.hrun.vstart hx i l hl' hlf
  obtain ⟨_, hΦU⟩ := AC.frameIn_of_callAt hr.localRun hx huU.1
  obtain ⟨_, hu⟩ := (AC.upTo_updateAt D.hrun.time_mono).mp huU
  obtain ⟨_, hC⟩ := (AC.upTo_resultAt D.hrun.time_mono).mp hCU
  have htc : tr.time c = sp.ts l.slot + 6 * sp.Δ := hu.2.2.1
  have hxc := D.hrun.antitone (D.hrun.time_mono hci.le) hx
  have extend : ∀ S : AC.Blk sp.n (List (FG.Att sp.n)),
      Anc (tr.HonestBlocksAt H) Lb S → ∀ ew : AC.Em sp (List (FG.Att sp.n)),
      AC.VoteExtends (tr.HonestBlocksAt H) ew.msg S →
      AC.VoteExtends (tr.HonestBlocksAt H) ew.msg L := by
    rintro S hLbS ew ⟨Hd, hHd, hHdr, hSHd⟩
    exact ⟨Hd, hHd, hHdr, hLLb.trans (hLbS.trans hSHd)⟩
  refine ⟨L, hL, hLr, c, hci, htc, ?_⟩
  by_cases hun : l.slot ≤ D.j₀ ∨ D.r ≤ l.slot
  · obtain ⟨w, jw, ew, _, hvw, hws, hext⟩ := result_extending_vote_at_with D hxc hC hun
    exact ⟨w, jw, ew, hvw, hws.le, extend C (hLbC.mono hΦU) ew hext⟩
  · push Not at hun
    have hrk := D.hrk
    obtain ⟨S, hS, hsaved, hLbS⟩ := hsave (D.j₀ : Int) (by omega) (by omega)
    obtain ⟨k', hk'c, C', CV', hC', hroot⟩ :=
      AC.saved_resultU hr.localRun.toU D.hrun.vstart hx c D.j₀ hsaved
    obtain ⟨ℓ', hu', hconf, _⟩ := id hC'
    have hC'mem := (AC.frameIn_of_callAt hr.localRun hx hu'.1).2 (AC.deepest_mem hconf).1.1
    obtain rfl : C' = S := hr.localRun.coherent.1 hC'mem (hΦU hS) hroot
    obtain ⟨_, hC''⟩ := (AC.upTo_resultAt D.hrun.time_mono).mp hC'
    have hxk := D.hrun.antitone (D.hrun.time_mono (hk'c.trans hci).le) hx
    obtain ⟨w, jw, ew, _, hvw, hws, hext⟩ :=
      result_extending_vote_at_with D hxk hC'' (Or.inl le_rfl)
    exact ⟨w, jw, ew, hvw, by omega, extend C' (hLbS.mono hΦU) ew hext⟩

end Consensus.Goldilocks.Compose.Growing

end
