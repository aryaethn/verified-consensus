module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock

public section

/-! # The actual candidate behind a historical report

The stored candidate and the selected raw block come from one provenance traversal.
The writer's honesty is needed only at that earlier write.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

/-- A historical fast selection cannot select a block newer than its label.
The counted honest head is taken at the writer's own cut. -/
theorem fast_selection_slot_le_atWith
    {sp : ACParams} {proposer : Nat → Fin sp.n}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {acini : Fin sp.n → AC.ACState sp.n} {K : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt K tr.projAC H)
    {x : Fin sp.n} {a j : Nat} (hx : x ∈ H (tr.time a))
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (ho : AC.FastLockAt tr.projAC x a j D CV)
    (hf : 2 * (K.committee j ∩ (H (tr.time a))ᶜ).ncard < sp.committeeSize) :
    D.slot ≤ j := by
  have hr := hac.upTo (hac.localRun.time_nonneg a)
  have ho' := (AC.upTo_fastLockAt hac.localRun.time_mono).mpr ⟨le_rfl, ho⟩
  obtain ⟨y, hy, i, e, hv, hs, W, hW, hWr, hDW⟩ :=
    AC.fastLock_honest_vote hr K
      (AC.CommitteePAt.upTo hac.localRun.time_mono hac.localRun.antitone hPK _) hx ho' hf
  obtain ⟨W', hW', hW'r, hWs⟩ := AC.honest_headU hr.toU hy hv
  obtain rfl : W' = W := hac.localRun.coherent.1 hW' hW (hW'r.trans hWr.symm)
  exact (Anc.slot_le hac.localRun.coherent hDW).1.trans (hWs.trans_eq hs)

/-- A report preserves the viable-ancestor candidate of its own earlier fast write, or, with deep
sources on and no fast-lock candidate at the call, is a deep candidate under a deep anchor whose
live locks are all slow (a deep anchor carried by a live fast lock gives the fast write). -/
theorem toFG_fast_candidate_origin_atWith
    {sp : ACParams}
    {proposer : Nat → Fin sp.n}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    {R : AC.Blk sp.n (List (FG.Att sp.n))} (hto : AC.ToFGAt tr.projAC y i ell R) :
    (∃ a < i, ∃ j ellw D CV, y ∈ H (tr.time a) ∧
      tr.projAC.CallAt y a ellw ∧ D ∈ ellw.frame.tree ∧
      AC.FastLockAt tr.projAC y a j D CV ∧
      Anc (tr.HonestBlocksAt H) R (ellw.frame.viableAncestor D)) ∨
    (AC.FallbackSourceAt sp (tr.projAC.state y i) ell.frame (tr.time i) R ∧
      ∀ a, AC.highestLiveLock sp (tr.projAC.state y i).locks ell.frame (tr.time i) = some a →
        ∀ l ∈ AC.liveLocks sp (tr.projAC.state y i).locks ell.frame (tr.time i),
          l.block = a.root → l.fast = false) := by
  have hrun := hac.localRun
  have hr := (hac.upTo (hrun.time_nonneg i)).localRun
  have hc := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hto.1⟩
  have hs := Trace.upTo_state tr.projAC y (d := tr.time i) (i := i)
    (fun k hk => hrun.time_mono hk.le)
  have hΦ := AC.frameIn_of_callAt hr hy hc
  -- a live fast lock whose block `Y` is at or above `R` gives the fast write
  have fast : ∀ l ∈ AC.liveLocks sp (tr.projAC.state y i).locks ell.frame (tr.time i),
      l.fast = true → ∀ Y ∈ ell.frame.tree, Y.root = l.block → ell.frame.Anc R Y →
      ∃ a < i, ∃ j ellw D CV, y ∈ H (tr.time a) ∧
        tr.projAC.CallAt y a ellw ∧ D ∈ ellw.frame.tree ∧
        AC.FastLockAt tr.projAC y a j D CV ∧
        Anc (tr.HonestBlocksAt H) R (ellw.frame.viableAncestor D) := by
    intro l hl hlf Y hY hYl hRY
    obtain ⟨l₀, hl₀, B, hB, hBr, _, heq⟩ := hl
    have hf₀ : l₀.fast = true := by rw [heq] at hlf; exact hlf
    have hl₀' : l₀ ∈ ((tr.projAC.upTo (tr.time i)).state y i).locks := by
      rwa [hs]
    obtain ⟨a, hai, ellw, D, ha, hD, ho, L, hL, hLr, hLA⟩ :=
      AC.lock_selection_candidate_provenance hr hac.vstart hy i l₀ hl₀'
    have hRB : Anc (tr.HonestBlocksAt H) R B := by
      have he : Y = ell.frame.viableAncestor B := hΦ.1.coherent.1 hY
        (AC.viableAncestor_anc hΦ.1 hB).1 (hYl.trans (congrArg AC.Lock.block heq))
      rw [he] at hRY
      have hRB' : ell.frame.Anc R B := hRY.trans (AC.viableAncestor_anc hΦ.1 hB).2
      exact hRB'.mono hΦ.2
    obtain rfl : L = B := hac.localRun.coherent.1 hL (hΦ.2 hB) (hLr.trans hBr.symm)
    have hfast : ∃ CV, AC.FastLockAt (tr.projAC.upTo (tr.time i)) y a l₀.slot D CV := by
      rcases ho with ⟨_, CV, ho⟩ | ⟨hn, _⟩
      · exact ⟨CV, ho⟩
      · simp [hf₀] at hn
    obtain ⟨CV, ho⟩ := hfast
    exact ⟨a, hai, l₀.slot, ellw, D, CV, hrun.antitone (hrun.time_mono hai.le) hy,
      ((Trace.upTo_callAt tr.projAC).mp ha).2, hD,
      ((AC.upTo_fastLockAt hrun.time_mono).mp ho).2, hRB.trans hLA⟩
  obtain ⟨-, hRc | ⟨D, hD, hn, hR⟩⟩ := AC.toFG_source (A := tr.projAC.state y i) hΦ.1 hto.2.2
  · obtain ⟨hv, l, hl, hlr, hlf, _⟩ := hRc
    exact Or.inl (fast l hl hlf R hv.1 hlr.symm Relation.ReflTransGen.refl)
  · change R ∈ AC.toFGDeepCandidates sp D
      (AC.getAnchor sp (tr.projAC.state y i) ell.frame (tr.time i))
      (tr.projAC.state y i) ell.frame (tr.time i) at hR
    cases ha : AC.highestLiveLock sp (tr.projAC.state y i).locks ell.frame (tr.time i) with
    | none =>
      exact Or.inr ⟨⟨D, hD, hn, hR⟩, fun a ha' => by cases ha'⟩
    | some a =>
      have hRa : ell.frame.Anc R a := by
        simpa only [AC.getAnchor, ha, Option.getD_some] using hR.2.1
      by_cases hslow : ∀ l ∈ AC.liveLocks sp (tr.projAC.state y i).locks ell.frame (tr.time i),
        l.block = a.root → l.fast = false
      · refine Or.inr ⟨⟨D, hD, hn, hR⟩, fun a' ha' => ?_⟩
        obtain rfl := Option.some.inj ha'
        exact hslow
      · push Not at hslow
        obtain ⟨l, hl, hla, hlf⟩ := hslow
        have hat : a ∈ ell.frame.tree := (AC.deepest_mem ha).1.1
        exact Or.inl (fast l hl (by simpa using hlf) a hat hla.symm hRa)

/-- The stock run supplies the AC contract for historical report provenance. -/
theorem toFG_fast_candidate_origin_at
    {sp : ACParams}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    {R : AC.Blk sp.n (List (FG.Att sp.n))} (hto : AC.ToFGAt tr.projAC y i ell R) :
    (∃ a < i, ∃ j ellw D CV, y ∈ H (tr.time a) ∧
      tr.projAC.CallAt y a ellw ∧ D ∈ ellw.frame.tree ∧
      AC.FastLockAt tr.projAC y a j D CV ∧
      Anc (tr.HonestBlocksAt H) R (ellw.frame.viableAncestor D)) ∨
    (AC.FallbackSourceAt sp (tr.projAC.state y i) ell.frame (tr.time i) R ∧
      ∀ a, AC.highestLiveLock sp (tr.projAC.state y i).locks ell.frame (tr.time i) = some a →
        ∀ l ∈ AC.liveLocks sp (tr.projAC.state y i).locks ell.frame (tr.time i),
          l.block = a.root → l.fast = false) :=
  toFG_fast_candidate_origin_atWith
    (Compose.Growing.goldilocks_ac_projection_from hrun hnc) hy hto

/-- An actual report is below finality or has an honest historical fast or slow
write. The slow origin keeps its raw block and slot, without a later-head premise. -/
theorem toFG_write_or_finalized_origin_atWith
    {sp : ACParams} {proposer : Nat → Fin sp.n}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hto : AC.ToFGAt tr.projAC y i ell R) :
    (∃ a < i, ∃ j ellw D CV, y ∈ H (tr.time a) ∧
      tr.projAC.CallAt y a ellw ∧ D ∈ ellw.frame.tree ∧
      AC.FastLockAt tr.projAC y a j D CV ∧
      Anc (tr.HonestBlocksAt H) R (ellw.frame.viableAncestor D)) ∨
    Anc (tr.HonestBlocksAt H) R ell.frame.F ∨
    (∃ a < i, ∃ j D, y ∈ H (tr.time a) ∧
      AC.SlowLockAt tr.projAC y a j D ∧
      sp.slot (tr.time i) ≤ j + sp.k ∧ Anc (tr.HonestBlocksAt H) R D) := by
  rcases toFG_fast_candidate_origin_atWith hac hy hto with hfast | ⟨hfb, hslow⟩
  · exact Or.inl hfast
  right
  obtain ⟨Dd, _, _, hRdeep⟩ := hfb
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hc := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hto.1⟩
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hr.localRun hy hc
  cases hanc : AC.highestLiveLock sp (tr.projAC.state y i).locks ell.frame (tr.time i) with
  | none =>
    left
    have h := hRdeep.2.1
    simp only [AC.getAnchor, hanc, Option.getD_none] at h
    exact h.mono hPhiU
  | some A =>
    right
    simp only [AC.getAnchor, hanc, Option.getD_some] at hRdeep
    obtain ⟨_, hRA, _, _⟩ := hRdeep
    obtain ⟨hAt, l, hl, hlA⟩ := (AC.deepest_mem hanc).1
    have hlf := hslow A hanc l hl hlA
    have hs := Trace.upTo_state tr.projAC y (d := tr.projAC.time i) (i := i)
      (fun k hk => hac.localRun.time_mono hk.le)
    have hwf : AC.LocksWF sp (tr.projAC.state y i).locks := by
      have h := AC.locksWF_state hr.localRun hac.vstart hy i
      rwa [hs] at h
    have hslot := hwf.slot_le_of_live hl
    obtain ⟨l₀, hl₀, B₀, hB₀, hB₀r, _, rfl⟩ := hl
    change sp.slot (tr.time i) ≤ l₀.slot + sp.k at hslot
    change l₀.fast = false at hlf
    obtain ⟨a, hai, D, ⟨ellu, C, hu, hC, hD⟩, L, hL, hLr, hLD⟩ :=
      AC.slow_lock_provenance hr.localRun hac.vstart hy i l₀ (hs.symm ▸ hl₀) hlf
    obtain ⟨hat, hu⟩ := (AC.upTo_updateAt hac.localRun.time_mono).mp hu
    have hsa := Trace.upTo_state tr.projAC y (d := tr.projAC.time i) (i := a)
      (fun k hk => (hac.localRun.time_mono hk.le).trans hat)
    rw [hsa] at hC hD
    rw [Trace.upTo_time] at hD
    obtain rfl : A = ell.frame.viableAncestor B₀ :=
      hPhi.coherent.1 hAt (AC.viableAncestor_anc hPhi hB₀).1 hlA.symm
    obtain rfl : B₀ = L := hac.localRun.coherent.1 (hPhiU hB₀) hL
      (hB₀r.trans hLr.symm)
    exact ⟨a, hai, l₀.slot, D, hac.localRun.antitone hat hy,
      ⟨ellu, C, hu, hC, hD⟩, hslot,
      (Anc.mono hPhiU (hRA.trans (AC.viableAncestor_anc hPhi hB₀).2)).trans hLD⟩

end Consensus.Goldilocks.Healing.Growing

end
