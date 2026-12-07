module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixRelay
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.ParentStop
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # No old child at the proposal's stopped head

The argument uses only AC execution, bounded service and catch windows, and
the supplied frame geometry. It applies before and after a drain alike.
-/

namespace Consensus.Goldilocks.Compose.ServiceKernel

open AC (ACParams Payload)

/-- At the vote deadline, an old child of the proposal's head cannot be eligible.
Freeze relay reflects such a child into the proposal frame; the stopped walk
and agreement of the merged views exclude its majority. -/
theorem old_child_ineligible_before {sp : ACParams}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {tr : AC.GTrace sp (List (FG.Att sp.n))}
    {proposer : Nat → Fin sp.n} {ini} (run : AC.ACRun proposer tr H U ini)
    {a κ b : Time} {s : Nat} (hs0 : 0 < s)
    (window : AC.ServiceWindowBefore H U a b tr)
    (caught : CatchACWindowBefore tr H U a κ b)
    (hk : 0 ≤ κ) (start : a + κ ≤ sp.ts ((s : Int) - 1))
    {p y : Fin sp.n} (hp : p ∈ H) (hy : y ∈ H) (hpp : p = proposer s)
    {i j : Nat} {ℓp ℓy : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hc : tr.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s)
    {e : AC.Em sp (List (FG.Att sp.n))} (hcy : AC.CastAt tr y j ℓy e) (hes : e.msg.slot = s)
    (hdeadline : tr.time j = sp.ts s + sp.Δ) (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPt : P ∈ ℓy.frame.tree) (hPs : P.slot = s)
    (hpay : P.acPayload = pay) (hPQ : P.parent = some d.head.root)
    (unique : ∀ P' ∈ ℓy.frame.tree, P'.slot = s → P' = P)
    (hQp : d.head ∈ ℓp.frame.viableHeads) (hQy : d.head ∈ ℓy.frame.viableHeads)
    (hdesc : ∀ X B, X ∈ ℓp.frame.viableHeads → B ∈ ℓp.frame.tree → Anc U X B →
      B ∈ ℓp.frame.viableHeads) :
    ∀ B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s),
      B.parent = some d.head.root → B.slot < s →
      ¬ AC.headEligible sp ℓy.frame (tr.time j)
        (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B := by
  have hr := run.localRun
  have hU := hr.coherent
  have hΔ := sp.toParams.hΔ
  obtain ⟨hΦp, hΦpU⟩ := AC.frameIn_of_callAt hr hp hc
  obtain ⟨_, hΦyU⟩ := AC.frameIn_of_callAt hr hy hcy.1
  have hQt := hΦp.viableHeads_subset hQp
  have hprop : AC.ProposalAt tr p i ℓp pay := ⟨hc, hcall, d, hd⟩
  obtain ⟨heq, hvot, hsup⟩ := views_agree_before run hs0 window caught hk start hp hy hpp
    hprop hti hcy hes hdeadline hib hjb ⟨P, hPt, hPs, hpay⟩
  intro B hB hBQ hBs
  have hBU := hΦyU hB.1.1
  have hQB : Anc U d.head B := .single ⟨hΦpU hQt, hBU, hBQ⟩
  have hFB : Anc U ℓp.frame.F B := ((hΦp.rooted.2 _ hQt).mono hΦpU).trans hQB
  have hBP : B ≠ P := by rintro rfl; omega
  have hnBP : ¬ Anc U B P := by
    intro h
    have hBQ' : Anc U B d.head := by
      rcases Relation.ReflTransGen.cases_tail h with heq | ⟨Y, hBY, hY⟩
      · exact (hBP heq.symm).elim
      obtain rfl : Y = d.head := hU.1 hY.1 (hΦpU hQt)
        (Option.some_injective _ (hY.2.2.symm.trans hPQ))
      exact hBY
    have hh := (Anc.slot_le hU hBQ').1
    have hQB' := hU.2 d.head (hΦpU hQt) B hBU hBQ
    omega
  have hBt : B ∈ ℓp.frame.tree := by
    rcases hB.1.2 with hfz | ⟨P', hP't, hP's, hBP'⟩
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hts : sp.ts ((s' + 1 : Nat) : Int) = sp.ts (s' : Int) + 4 * sp.Δ := by
        simp only [ACParams.ts]; push_cast; ring
      have hcast : (((s' + 1 : Nat) : Int) - 1) = (s' : Int) := by push_cast; ring
      have hsi : sp.slot (tr.time i) = s' + 1 := by
        rw [hti]; exact AC.slot_of_mem sp _ le_rfl ((AC.ts_lt_iff sp).2 (by push_cast; omega))
      have hrsp := proposal_call_restarts hr hp hc hcall hd
      rw [hsi, hcast] at hrsp
      have hcatchi : a + κ ≤ tr.time i := by
        rw [hcast] at start
        rw [hti, hts]
        linarith only [start, hΔ]
      refine relay_mem_window_before hr window caught hy hp hBU hc hib hcatchi hrsp ?_ hFB
      rcases frame_anc_acceptedU hr.toU hy j ℓy hcy.1 B hB.1.1 B .refl with hg | ⟨kx, _, hA⟩
      · exact Or.inl hg
      by_cases hg : B.root = sp.genesisRoot
      · exact Or.inl hg
      refine Or.inr ⟨kx, hA, ?_⟩
      have hge := blockStamp_ge_of_accept hr hy hA hg (j + 1) (by omega)
      rw [Trace.state_succ_of_call _ hcy.1, ← AC.readPoint_blockStamp_eqU hr.toU hy hcy] at hge
      have hlt := AC.etime_of_lt_of.1 (lt_of_le_of_lt hge hfz)
      have hfr : AC.freeze sp (s' + 1) = sp.ts (s' : Int) + 3 * sp.Δ := by
        simp only [AC.freeze, hcast]
      rw [hfr] at hlt
      rw [hti, hts]
      have ht := max_le hlt.le (show sp.ts (s' : Int) ≤ sp.ts (s' : Int) + 3 * sp.Δ from
        le_add_of_nonneg_right (mul_nonneg zero_le_three hΔ.le))
      linarith only [ht]
    · obtain rfl := unique P' hP't hP's
      exact (hnBP (hBP'.mono hΦyU)).elim
  have hfB : ℓp.frame.Anc ℓp.frame.F B :=
    ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦp hΦpU hΦp.rooted.1 hFB hBt
  have hBv : B ∈ ℓp.frame.viableTree ℓp.frame.tree :=
    Frame.mem_viableTree_iff.mpr ⟨hBt, hfB, B, hBt, hdesc _ _ hQp hBt hQB, .refl⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hcast : (((s' + 1 : Nat) : Int) - 1) = (s' : Int) := by omega
  rw [hcast] at hsup ⊢
  exact Healing.old_child_ineligible_of_views (ti := tr.time i) (s := s') hΦp hd
    (by rw [hti]; exact AC.slot_of_mem sp _ le_rfl ((AC.ts_lt_iff sp).2 (by push_cast; omega)))
    heq hvot hsup ((AC.castAt_specU hr.toU hy hcy).2.1.symm.trans hes)
    hQy hBv hB.1.1 hBQ hBs

end Consensus.Goldilocks.Compose.ServiceKernel

end
