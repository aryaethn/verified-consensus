module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Local report facts before compromise

Candidate compatibility is retained only through the reporter's own call. Warm joinedness
uses honesty at the vote deadline and antitonicity at each earlier restart.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- A warm node is joined at the vote deadline, even if it is compromised afterwards. -/
theorem joined_voteTime_of_warm_frame_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g : Time} {s₀ u : Nat} (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hs : s₀ + 1 ≤ u)
    {y : Fin sp.n} (hy : y ∈ H (sp.ts u + sp.Δ)) :
    AC.JoinedAt tr.projAC y (sp.ts u + sp.Δ) := by
  have hΔ := sp.toParams.hΔ
  have hslot : sp.slot (sp.ts u + sp.Δ) = u := by
    apply AC.slot_of_mem sp u
    all_goals simp only [ACParams.ts]; push_cast; linarith
  intro i hi hit
  change tr.time i ≤ sp.ts ((sp.slot (sp.ts u + sp.Δ) : Int) - 1)
  rw [hslot]
  have hiy : y ∈ H (tr.time i) := hrun.toLocalRun.antitone hit hy
  have hrestart := hnr y i hiy (Compose.projAC_restartAt.mp hi)
  have ht := (AC.ts_le_iff sp).2 (show (s₀ : Int) ≤ (u : Int) - 1 by omega)
  exact hrestart.trans (by linarith)

/-- No restart in `(t, b]` of a node honest at its restart: `NoRestartAfter` for the restarts up
to `b`. -/
def NoRestartUpTo (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (t b : Time) : Prop :=
  ∀ y k, y ∈ H (tr.time k) → tr.RestartAt y k → tr.time k ≤ b → tr.time k ≤ t

/-- The bounded no-restart premise, without exposing the definition's body. -/
theorem noRestartUpTo_iff {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {t b : Time} :
    NoRestartUpTo tr H t b ↔
      ∀ y k, y ∈ H (tr.time k) → tr.RestartAt y k → tr.time k ≤ b → tr.time k ≤ t :=
  Iff.rfl

/-- `joined_voteTime_of_warm_frame_at` with restarts bounded only up to `b`, for a vote deadline
`t_u + Δ ≤ b`. -/
theorem joined_voteTime_of_warm_frame_upTo_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g b : Time} {s₀ u : Nat} (hnr : NoRestartUpTo tr H (gbar g) b)
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hs : s₀ + 1 ≤ u) (hb : sp.ts u + sp.Δ ≤ b)
    {y : Fin sp.n} (hy : y ∈ H (sp.ts u + sp.Δ)) :
    AC.JoinedAt tr.projAC y (sp.ts u + sp.Δ) := by
  have hΔ := sp.toParams.hΔ
  have hslot : sp.slot (sp.ts u + sp.Δ) = u := by
    apply AC.slot_of_mem sp u
    all_goals simp only [ACParams.ts]; push_cast; linarith
  intro i hi hit
  change tr.time i ≤ sp.ts ((sp.slot (sp.ts u + sp.Δ) : Int) - 1)
  rw [hslot]
  have hiy : y ∈ H (tr.time i) := hrun.toLocalRun.antitone hit hy
  have hrestart := noRestartUpTo_iff.mp hnr y i hiy (Compose.projAC_restartAt.mp hi)
    (hit.trans hb)
  have ht := (AC.ts_le_iff sp).2 (show (s₀ : Int) ≤ (u : Int) - 1 by omega)
  exact hrestart.trans (by linarith)

/-- Candidates at one honest call are compatible in the historical block universe. -/
theorem toFG_candidates_compatible_at_call_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y i ell) {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i)) :
    ∀ C ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) C P := by
  have hr := hrun.toLocalRun
  have hd := hr.time_nonneg i
  have hs := Trace.upTo_state tr.projAC y (d := tr.time i) (i := i)
    (fun k hk => hr.time_mono hk.le)
  have hc' : (tr.upTo (tr.time i)).projAC.CallAt y i ell := by
    rw [RunTrace.upTo_projAC]
    exact (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hp' : P ∈ AC.toFGCandidates sp ((tr.upTo (tr.time i)).projAC.state y i)
      ell.frame ((tr.upTo (tr.time i)).time i) := by
    simpa only [RunTrace.upTo_projAC, hs, Trace.upTo_time] using hP
  intro C hC
  have hcand : C ∈ AC.toFGCandidates sp ((tr.upTo (tr.time i)).projAC.state y i)
      ell.frame ((tr.upTo (tr.time i)).time i) := by
    simpa only [RunTrace.upTo_projAC, hs, Trace.upTo_time] using hC
  rcases Healing.toFG_candidates_compatible_at_call (hrun.upTo hd)
    (hnc.upTo (tr.time i)) hy hc' hp' C hcand with h | h
  · exact Or.inl (h.mono (RunTrace.honestBlocks_upTo_subset hr.time_mono hd))
  · exact Or.inr (h.mono (RunTrace.honestBlocks_upTo_subset hr.time_mono hd))

/-- An actual report above a slot-`u` block cannot precede slot `u`: the report is a block of
the reporter's frame, whose blocks are of slots at most the call's. Only the reporter's honesty
at the report cut is used. -/
theorem toFG_time_ge_of_ancestor_slot_atWith
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i u : Nat}
    (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {P R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.ToFGAt tr.projAC y i ell R) (hPs : P.slot = u)
    (hPR : Anc (tr.HonestBlocksAt H) P R) :
    sp.ts u ≤ tr.time i := by
  have hr := hac.localRun
  have hd := hr.time_nonneg i
  have hs := Trace.upTo_state tr.projAC y (d := tr.time i) (i := i)
    (fun k hk => hr.time_mono hk.le)
  have hR' : AC.ToFGAt (tr.projAC.upTo (tr.time i)) y i ell R := by
    refine ⟨?_, hR.2.1, ?_⟩
    · exact (Trace.upTo_callAt _).mpr ⟨le_rfl, hR.1⟩
    · simpa only [hs, Trace.upTo_time] using hR.2.2
  have hp := hac.upTo hd
  have hRc := (AC.toFG_source (AC.frameIn_of_callAt hp.localRun hy hR'.1).1 hR'.2.2).1.1
  have hRs : R.slot ≤ sp.slot (tr.time i) := AC.frame_slot_leU sp hp.localRun.toU hy hR'.1 R hRc
  have hPRs := (Anc.slot_le hr.coherent hPR).1
  have hi0 : 0 ≤ tr.time i := hd
  exact (AC.ts_le_iff_le_slot sp hi0 _).2 (by omega)

/-- The stock run supplies the AC contract for the report's slot lower bound. -/
theorem toFG_time_ge_of_ancestor_slot_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i u : Nat}
    (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {P R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.ToFGAt tr.projAC y i ell R) (hPs : P.slot = u)
    (hPR : Anc (tr.HonestBlocksAt H) P R) :
    sp.ts u ≤ tr.time i :=
  toFG_time_ge_of_ancestor_slot_atWith
    (Compose.Growing.goldilocks_ac_projection_from hrun hnc) hy hR hPs hPR

end Consensus.Goldilocks.Healing.Growing

end
