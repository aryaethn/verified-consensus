module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedProtection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Saved
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Unlocked
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.OutagePostStop
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected outage fast-lock provenance and compatibility

The AC prefix retains the same honest-block universe. Stored-state reads are
bounded explicitly; no stock FG replay is used.
-/

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

omit D in
/-- Every actual fast-lock write is a call of its writer. -/
theorem fastLockAt_isCall_with {y : Fin sp.n} {c s : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV) : tr.IsCall y c := by
  rcases hfl with ⟨ℓ, C, hu, _⟩ | ⟨ℓ, A, hpt, _⟩
  · exact ⟨_, projAC_callAt.mp hu.1⟩
  · exact ⟨_, projAC_callAt.mp hpt.1⟩

/-- A fast lock is written no later than its label's update deadline. -/
theorem fastLockAt_time_le_with {y : Fin sp.n} {c s : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV) : tr.time c ≤ sp.ts s + 6 * sp.Δ := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  rcases hfl with ⟨ℓ, C, hu, _⟩ | ⟨ℓ, A, _, hslot, _⟩
  · exact hu.2.2.1.le
  · have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    have : tr.time c < sp.ts (s + 1 : Nat) := by
      by_contra h
      have := (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg c) ((s + 1 : Nat) : Int)).mp
        (not_lt.mp h)
      rw [show sp.slot (tr.time c) = s from hslot] at this
      omega
    linarith

/-- A fast lock is written after its label's slot starts. -/
theorem fastLockAt_ts_le_with {y : Fin sp.n} {c s : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV) : sp.ts s ≤ tr.time c := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  rcases hfl with ⟨ℓ, C, hu, _⟩ | ⟨ℓ, A, _, hslot, _⟩
  · have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
    linarith
  · exact (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg c) (s : Int)).mpr
      (by rw [show sp.slot (tr.time c) = s from hslot])

/-- At a cut whose earlier events are by `t`, the truncated AC projection is the node's AC
state. -/
theorem selected_ac_state_by {y : Fin sp.n} {n : Nat} {t : Time}
    (ht0 : 0 ≤ t) (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) :
    (tr.projAC.upTo t).state y n = (tr.state y n).ac := by
  have hp := projAC_stateWith (D.hrun.upTo ht0).toLocalRun hy n
  rwa [RunTrace.upTo_projAC, Trace.upTo_state tr y ht] at hp

/-- A stored fast lock originates at an earlier honest writer cut in the same universe. -/
theorem fastLock_provenance_at_with {y : Fin sp.n} {n : Nat} {t : Time}
    (ht0 : 0 ≤ t) (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) {l : AC.Lock}
    (hl : l ∈ (tr.state y n).ac.locks) (hf : l.fast = true) :
    ∃ c < n, ∃ B CV, AC.FastLockAt tr.projAC y c l.slot B CV ∧ y ∈ H (tr.time c) ∧
      ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧ Anc (tr.HonestBlocksAt H) L B := by
  have hr := D.acRun.upTo ht0
  have hl' : l ∈ ((tr.projAC.upTo t).state y n).locks := by
    rw [selected_ac_state_by D ht0 ht hy]; exact hl
  obtain ⟨c, hc, B, CV, hfl, L, hL, hLr, hLB⟩ :=
    AC.fast_lock_provenance hr.localRun hr.vstart hy n l hl' hf
  obtain ⟨hct, hfl⟩ := (AC.upTo_fastLockAt D.hrun.time_mono).mp hfl
  exact ⟨c, hc, B, CV, hfl, D.hrun.antitone hct hy, L, hL, hLr, hLB⟩

private theorem selected_lock_held_by {y : Fin sp.n} {n : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t)
    {l : AC.Lock} (hl : l ∈ (tr.state y n).ac.locks) :
    ∃ L ∈ (tr.state y n).fg.tree, L.root = l.block := by
  have hr := D.acRun.upTo ht0
  have hl' : l ∈ ((tr.projAC.upTo t).state y n).locks := by
    rw [selected_ac_state_by D ht0 ht hy]; exact hl
  obtain ⟨j, hj, ℓ, B, hc, hB, _, L, _, hLr, hLB⟩ :=
    AC.lock_candidate_provenance hr.localRun hr.vstart hy n l hl'
  obtain ⟨hjt, hc⟩ := (Trace.upTo_callAt tr.projAC).mp hc
  have hc' := projAC_callAt.mp hc
  have hframe := (D.hrun.cutLaw y j (.ac ℓ) hc' (D.hrun.antitone hjt hy)).1
  have hΦ := D.geometry.frameOK y j t ht0 hth
    (fun k hk => ht k (hk.trans hj)) hy
  have hheld : ℓ.frame.viableAncestor B ∈ (tr.state y j).fg.tree := by
    rw [hframe] at hB ⊢
    exact (AC.viableAncestor_anc hΦ hB).1.1
  have hheld := D.geometry.tree_mono y n t ht0 hth ht hy j hj.le hheld
  refine ⟨L, ?_, hLr⟩
  by_cases he : L = ℓ.frame.viableAncestor B
  · exact he ▸ hheld
  · exact (Anc.mem (D.geometry.lift_anc y n t ht0 hth ht hy L _ hLB hheld) he).1

/-- Counted fast-lock votes are committee votes with held heads above the lock block. -/
theorem fastLock_counted_at_with {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV) :
    sp.committeeSize ≤ 2 * {u | ∃ v ∈ CV, v.val = u}.ncard ∧
      {u | ∃ v ∈ CV, v.val = u} ⊆ D.K.committee s ∧
      ∀ v ∈ CV, v.slot = s ∧ ∃ R ∈ tr.HonestBlocksAt H, R.root = v.head ∧ R.slot ≤ s ∧
        Anc (tr.HonestBlocksAt H) B R := by
  have hK : {u | ∃ v ∈ CV, v.val = u} ⊆ D.K.committee s := by
    rintro u ⟨v, hv, rfl⟩
    rcases hfl with ⟨ℓ, C, _, _, _, rfl⟩ | ⟨ℓ, A, hpt, _, _, rfl⟩
    · exact D.facts.hP.1 (tr.time c) y hy c (fun _ hk => D.hrun.time_mono hk.le) s v hv.1
    · exact D.facts.hP.2 y c ℓ A hy hpt s v hv.1
  obtain ⟨hc, hCV⟩ := AC.fastLock_counted (D.acRun.upTo (D.hrun.time_nonneg c)) hy
    ((AC.upTo_fastLockAt D.hrun.time_mono).mpr ⟨le_rfl, hfl⟩)
  exact ⟨hc, hK, hCV⟩

/-- A counted honest fast-lock vote was cast no later than the write. -/
theorem fastLock_honest_vote_at_with {y : Fin sp.n} {c s : Nat}
    (hy : y ∈ H (tr.time c)) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hfl : AC.FastLockAt tr.projAC y c s B CV)
    {v : Vote sp.n} (hv : v ∈ CV) (hvH : v.val ∈ H (tr.time c)) :
    ∃ j ≤ c, ∃ e, HVoteAt tr H v.val j e ∧ e.msg = v := by
  have hd := D.hrun.time_nonneg c
  have hr := D.acRun.upTo hd
  rcases hfl with ⟨ℓ, C, _, _, _, rfl⟩ | ⟨ℓ, A, hpt, _, _, rfl⟩
  · obtain ⟨j, hj, e, he, hev⟩ := D.acRun.honest.pool_vote y c s hy v hv.1 hvH
    exact ⟨j, hj.le, e, hVoteAt_iff.mpr ⟨D.hrun.antitone (D.hrun.time_mono hj.le) hvH, he⟩, hev⟩
  · obtain ⟨_, j, hj, e, he, hev⟩ := AC.optimisticPoint_pool_voteU hr.toU hy
      ((AC.upTo_optimisticPoint D.hrun.time_mono).mpr ⟨le_rfl, hpt⟩) hv.1 hvH
    obtain ⟨hjt, he⟩ := AC.upTo_voteAt.mp he
    exact ⟨j, hj, e, hVoteAt_iff.mpr ⟨D.hrun.antitone hjt hvH, he⟩, hev⟩

private theorem selected_origin_compatible {y : Fin sp.n} {c s : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hy : y ∈ H (tr.time c)) (hc : tr.projAC.CallAt y c ℓ)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hC : C ∈ ℓ.frame.tree)
    (ho : OriginWithin tr H C s D.b₀) : Compatible (tr.HonestBlocksAt H) C D.P := by
  rcases D.hP.2 with hg | hP
  · have hc' := projAC_callAt.mp hc
    have ht := D.hrun.time_nonneg c
    have hh := D.call_le_horizon y c ⟨_, hc'⟩
    have hb : ∀ k < c, tr.time k ≤ tr.time c := fun _ hk => D.hrun.time_mono hk.le
    have hframe := (D.hrun.cutLaw y c (.ac ℓ) hc' hy).1
    rw [hframe] at hC
    obtain ⟨hG, _, _, _, hGC⟩ := D.geometry.genesis y c (tr.time c) ht hh hb hy
    have hGU : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈
        tr.HonestBlocksAt H := ⟨y, c, tr.time c, ht, hb, hy, hG⟩
    have heq : D.P = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
      D.coherent.1 D.hP.1 hGU hg
    rw [heq]
    exact Or.inr ((hGC C hC.1).mono fun X hX => ⟨y, c, tr.time c, ht, hb, hy, hX⟩)
  · exact D.hpre.origins_compatible C s D.P D.σ ho hP

private theorem selected_two_faults_lt_K {s : Nat} {d : Time}
    (h₁ : sp.ts s ≤ d) (h₂ : d ≤ sp.ts s + 6 * sp.Δ)
    (hr : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ d ≤ tr.time i) :
    2 * (D.K.committee s ∩ (H d)ᶜ).ncard < sp.committeeSize := by
  rw [← D.facts.hsize s]
  have hB := D.hBK d hr
  by_cases hd : d ≤ sp.ts s + 2 * sp.Δ
  · exact hB.twoK s d (Nat.zero_le _) h₁ le_rfl hd
  exact hB.two_of_slotK (Nat.zero_le _) (by linarith [sp.toParams.hΔ]) le_rfl h₂

/-- A fast-lock write is compatible with the protected block, counting at its writer's cut. -/
theorem fastLock_compatible_at_with {n : Nat} (hvi : OutageVoteInvWith D n)
    {y : Fin sp.n} {c s : Nat} (hyc : y ∈ H (tr.time c))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV)
    (hcut : ∀ v ∈ CV, v.val ∈ H (tr.time c) → ∃ j < n, ∃ e, HVoteAt tr H v.val j e ∧ e.msg = v)
    (hcz : s ≤ D.j₀ + sp.k → tr.time c ≤ D.z) :
    Compatible (tr.HonestBlocksAt H) B D.P := by
  have hU := D.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hcount, hCVK, hCV⟩ := fastLock_counted_at_with D hyc hfl
  have hcall := fastLockAt_isCall_with hfl
  have hr := D.acRun.upTo (D.hrun.time_nonneg c)
  have frameIn : ∀ ℓ, tr.projAC.CallAt y c ℓ → ℓ.frame.tree ⊆ tr.HonestBlocksAt H :=
    fun ℓ hc => (AC.frameIn_of_callAt hr.localRun hyc
      ((Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩)).2
  by_cases hs : s < D.j₀
  · have hj₀ := D.hj₀.1
    have hsj := ts_le_ts (sp := sp) (show s + 1 ≤ D.j₀ by omega)
    have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    rcases hfl with ⟨ℓ, C, hu, hC, hD, _⟩ | hO
    · have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
      have hBC : ℓ.frame.Anc B C := (AC.deepest_mem hD).1.1.2.2
      have hBCU := hBC.mono (frameIn ℓ hu.1)
      rcases selected_origin_compatible D hyc hu.1 (AC.deepest_mem hC).1.1
          (OriginWithin.of_result hyc (by linarith) ⟨ℓ, hu, hC, rfl⟩) with h | h
      · exact Or.inl (hBCU.trans h)
      · exact Anc.total hU hBCU h
    · obtain ⟨ℓ, A, hpt, hslot, hsel, _⟩ := id hO
      have hlt : tr.time c < sp.ts (s + 1 : Nat) := by
        by_contra h
        have := (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg c) ((s + 1 : Nat) : Int)).mp
          (not_lt.mp h)
        rw [show sp.slot (tr.time c) = s from hslot] at this
        omega
      exact selected_origin_compatible D hyc hpt.1 (AC.optimisticSelect_mem_tree hsel)
        (OriginWithin.of_optimistic hyc (by linarith) hO)
  refine by_contra fun hB => ?_
  have hgood : ∀ v ∈ CV, v.val ∈ H (tr.time c) →
      (∀ j < n, ∀ e, HVoteAt tr H v.val j e → e.msg = v → e.msg.slot = s →
        VoteCompat (tr.HonestBlocksAt H) e.msg D.P) → False := by
    intro v hv hvH hcomp
    obtain ⟨hvs, R, hRU, hRr, _, hBR⟩ := hCV v hv
    obtain ⟨j, hj, e, hve, rfl⟩ := hcut v hv hvH
    obtain ⟨Hd, hHd, hHdr, hHP⟩ := voteCompat_iff.mp (hcomp j hj e hve rfl hvs)
    obtain rfl : Hd = R := hU.1 hHd hRU (hHdr.trans hRr.symm)
    apply hB
    rcases hHP with h | h
    · exact Or.inl (hBR.trans h)
    · exact Anc.total hU hBR h
  by_cases hsK : s ≤ D.j₀ + sp.k
  · have hcz := hcz hsK
    have hsub : {u | ∃ v ∈ CV, v.val = u} ⊆ D.K.committee s ∩ ((H D.z)ᶜ ∪ D.W) := by
      intro u hu
      refine ⟨hCVK hu, ?_⟩
      obtain ⟨v, hv, rfl⟩ := hu
      by_contra hu
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hu
      exact hgood v hv (D.hrun.antitone hcz hu.1) fun j hj e hve _ _ =>
        voteCompat_of_not_opponent_with D hvi hj hve (by omega) fun _ => hu
    have := Set.ncard_le_ncard hsub
    have := two_mul_lt_K_with D (not_lt.mp hs) hsK
      ⟨y, c, hyc, hcall, fastLockAt_ts_le_with D hfl⟩
    omega
  · have hsub : {u | ∃ v ∈ CV, v.val = u} ⊆ D.K.committee s ∩ (H (tr.time c))ᶜ := by
      intro u hu
      refine ⟨hCVK hu, ?_⟩
      obtain ⟨v, hv, rfl⟩ := hu
      exact fun hu => hgood v hv hu fun j hj e hve _ _ => hvi.late v.val j hj e hve (by omega)
    have := Set.ncard_le_ncard hsub
    have := selected_two_faults_lt_K D (fastLockAt_ts_le_with D hfl)
      (fastLockAt_time_le_with D hfl) ⟨y, c, hyc, hcall, le_rfl⟩
    omega

/-- Every bounded stored fast lock names a held block compatible with the protected block. -/
theorem OutageVoteInvWith.stored_fastLock_compatible_at_with {n : Nat}
    (hvi : OutageVoteInvWith D n) {y : Fin sp.n} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t)
    {l : AC.Lock} (hl : l ∈ (tr.state y n).ac.locks) (hf : l.fast = true) :
    ∃ L ∈ (tr.state y n).fg.tree, L.root = l.block ∧ Compatible (tr.HonestBlocksAt H) L D.P := by
  obtain ⟨L, hL, hLr⟩ := selected_lock_held_by D ht0 hth ht hy hl
  obtain ⟨c, hc, B, CV, hfl, hyc, L', hL'U, hL'r, hL'B⟩ :=
    fastLock_provenance_at_with D ht0 ht hy hl hf
  have hLU : L ∈ tr.HonestBlocksAt H := ⟨y, n, t, ht0, ht, hy, hL⟩
  obtain rfl : L' = L := D.coherent.1 hL'U hLU (hL'r.trans hLr.symm)
  refine ⟨L', hL, hLr, ?_⟩
  have hcomp := fastLock_compatible_at_with D hvi hyc hfl (fun v hv hvH => ?_) (fun hsK => ?_)
  · rcases hcomp with h | h
    · exact Or.inl (hL'B.trans h)
    · exact Anc.total D.coherent hL'B h
  · obtain ⟨j, hj, e, hve, he⟩ := fastLock_honest_vote_at_with D hyc hfl hv hvH
    exact ⟨j, by omega, e, hve, he⟩
  · have := fastLockAt_time_le_with D hfl
    have := ts_le_ts (sp := sp) hsK
    exact D.hzc _ (by linarith) ⟨y, c, hyc, fastLockAt_isCall_with hfl, le_rfl⟩

/-- A stored slow lock is compatible whenever a result of one label in its window is. -/
theorem slow_lock_compatible_at_with
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {x : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (ht : ∀ k < i, tr.time k ≤ t) (hx : x ∈ H t)
    {l : AC.Lock} (hl : l ∈ (tr.state x i).ac.locks) (hlf : l.fast = false)
    (hgood : ∃ m : Int, (l.slot : Int) - sp.k < m ∧ m ≤ l.slot ∧ 0 ≤ m ∧
      ∀ c C CV, c < i → AC.ResultAt tr.projAC x c m.toNat C CV →
        Compatible (tr.HonestBlocksAt H) C B) :
    ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧ Compatible (tr.HonestBlocksAt H) L B := by
  have hr := (D.acRun.upTo ht0).localRun
  have hl' : l ∈ ((tr.projAC.upTo t).state x i).locks := by
    rw [selected_ac_state_by D ht0 ht hx]; exact hl
  obtain ⟨c, hci, ℓ, C, CV, hu, hC, Lb, hLb, hLbC, ⟨L, hL, hLr, hLLb⟩, hsave⟩ :=
    AC.slow_lock_saved hr (D.acRun.upTo ht0).vstart hx i l hl' hlf
  obtain ⟨_, hC⟩ := (AC.upTo_resultAt D.hrun.time_mono).mp hC
  obtain ⟨m, hm, hms, hm0, hgood⟩ := hgood
  have hΦU := (AC.frameIn_of_callAt hr hx hu.1).2
  have hcomp : Compatible (tr.HonestBlocksAt H) Lb B := by
    rcases hms.lt_or_eq with hms | hms
    · obtain ⟨S, hS, hsaved, hLbS⟩ := hsave m hm hms
      have hmn : (m.toNat : Int) = m := Int.toNat_of_nonneg hm0
      obtain ⟨k, hkc, C', CV', hC', hroot⟩ := AC.saved_resultU hr.toU
        (D.acRun.upTo ht0).vstart hx c m.toNat (by simpa only [hmn] using hsaved)
      obtain ⟨ℓ', hu', hconf, _⟩ := id hC'
      have hC'mem := (AC.frameIn_of_callAt hr hx hu'.1).2 (AC.deepest_mem hconf).1.1
      have heq : C' = S := hr.coherent.1 hC'mem (hΦU hS) hroot
      obtain ⟨_, hC'⟩ := (AC.upTo_resultAt D.hrun.time_mono).mp hC'
      have hSB := heq ▸ hgood k C' CV' (hkc.trans hci) hC'
      rcases hSB with h | h
      · exact Or.inl ((hLbS.mono hΦU).trans h)
      · exact Anc.total D.coherent (hLbS.mono hΦU) h
    · have hmn : m.toNat = l.slot := by omega
      rcases hgood c C CV hci (hmn ▸ hC) with h | h
      · exact Or.inl ((hLbC.mono hΦU).trans h)
      · exact Anc.total D.coherent (hLbC.mono hΦU) h
  refine ⟨L, hL, hLr, ?_⟩
  rcases hcomp with h | h
  · exact Or.inl (hLLb.trans h)
  · exact Anc.total D.coherent hLLb h

/-- With earlier unpolluted results compatible, every bounded stored lock is compatible. -/
theorem OutageVoteInvWith.locks_compatible_at_with {n : Nat} (hvi : OutageVoteInvWith D n)
    (hres : ∀ y k, k < n → y ∈ H (tr.time k) → ∀ m C CV, AC.ResultAt tr.projAC y k m C CV →
      (m ≤ D.j₀ ∨ D.r ≤ m) → Compatible (tr.HonestBlocksAt H) C D.P)
    {y : Fin sp.n} {t : Time} (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t)
    {l : AC.Lock} (hl : l ∈ (tr.state y n).ac.locks) :
    ∃ L ∈ (tr.state y n).fg.tree, L.root = l.block ∧ Compatible (tr.HonestBlocksAt H) L D.P := by
  cases hf : l.fast
  swap
  · exact hvi.stored_fastLock_compatible_at_with D ht0 hth ht hy hl hf
  obtain ⟨L, hL, hLr⟩ := selected_lock_held_by D ht0 hth ht hy hl
  have hgood : ∃ m : Int, (l.slot : Int) - sp.k < m ∧ m ≤ l.slot ∧ 0 ≤ m ∧
      ∀ c C CV, c < n → AC.ResultAt tr.projAC y c m.toNat C CV →
        Compatible (tr.HonestBlocksAt H) C D.P := by
    obtain ⟨m, h1, h2, h3⟩ := exists_unpolluted_label sp D.hgap l.slot
    have hres' : ∀ c C CV, c < n → ∀ m', AC.ResultAt tr.projAC y c m' C CV →
        (m' ≤ D.j₀ ∨ D.r ≤ m') → Compatible (tr.HonestBlocksAt H) C D.P :=
      fun c C CV hc m' hR hm' => hres y c hc (D.hrun.antitone (ht c hc) hy) m' C CV hR hm'
    by_cases hm0 : 0 ≤ m
    · refine ⟨m, h1, h2, hm0, fun c C CV hc hR => hres' c C CV hc m.toNat hR ?_⟩
      have hmn : ((m.toNat : Nat) : Int) = m := Int.toNat_of_nonneg hm0
      rcases h3 with h | h
      · left
        by_contra hgt
        have := ts_le_ts (sp := sp) (show D.j₀ + 1 ≤ m.toNat by omega)
        rw [hmn] at this
        linarith [D.hj₀.2]
      · right
        exact D.hr.2 m.toNat (by rw [hmn]; exact h)
    · exact ⟨0, by omega, by omega, le_rfl, fun c C CV hc hR => hres' c C CV hc 0 hR
        (Or.inl (Nat.zero_le _))⟩
  obtain ⟨L', hL'U, hL'r, hcomp⟩ := slow_lock_compatible_at_with D ht0 ht hy hl hf hgood
  have hLU : L ∈ tr.HonestBlocksAt H := ⟨y, n, t, ht0, ht, hy, hL⟩
  obtain rfl : L' = L := D.coherent.1 hL'U hLU (hL'r.trans hLr.symm)
  exact ⟨L', hL, hLr, hcomp⟩

end Consensus.Goldilocks.Compose.Growing
end
