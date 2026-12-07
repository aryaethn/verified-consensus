module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewAgree
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixPath
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameFrozen
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Acceptance relay and proposer restart bounds from AC execution

These arguments retain the supplied block universe and do not inspect the node's
block handler or event labels.
-/

namespace Consensus.Goldilocks.Compose.ServiceKernel

open AC (ACParams Payload)

variable {sp : ACParams} {FGP : Type} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP}

/-- A successful proposal call has no restart after the previous slot boundary. -/
theorem proposal_call_restarts {ini}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {p : Fin sp.n} (hp : p ∈ H) {i : Nat} {ℓp : ACLabel (AC.goldilocksAC sp FGP)}
    {d : DutyHead sp.n FGP (Payload sp.n)} {pay : Payload sp.n}
    (hc : tr.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.state p i) ℓp.frame (tr.time i)).2 = some (d, pay)) :
    ∀ c ≤ i, tr.RestartAt p c → tr.time c ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
  have hx := hr.exec i ℓp hc.2 (hc.1 ▸ hp)
  rw [hc.1, hcall] at hx
  have hpost : tr.post i = (AC.acProposal sp (tr.state p i) ℓp.frame (tr.time i)).1 :=
    (congrArg Prod.fst hx).symm
  have hj : AC.joined sp (tr.post i) (tr.time i) := by
    rw [hpost]
    exact (AC.acProposal_joined_post sp _ _ _).2 (AC.acProposal_joined hd)
  exact ((AC.joined_awakeU sp) _ H _ tr hr.toU p hp i ℓp hc hj).2

/-- Window service and catch-up deliver an accepted ancestor into a call's frame. -/
theorem relay_mem_window_before {ini}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {a₀ κ b : Time} (hsync : AC.ServiceWindowBefore H U a₀ b tr)
    (hcat : CatchACWindowBefore tr H U a₀ κ b)
    {x z : Fin sp.n} (hx : x ∈ H) (hz : z ∈ H)
    {B : AC.Blk sp.n FGP} (hBU : B ∈ U) {jz : Nat}
    {ℓz : ACLabel (AC.goldilocksAC sp FGP)} (hcz : tr.CallAt z jz ℓz)
    (hb : tr.time jz ≤ b) (hκz : a₀ + κ ≤ tr.time jz) {a : Time}
    (hrs : ∀ c ≤ jz, tr.RestartAt z c → tr.time c ≤ a)
    (hacc : B.root = sp.genesisRoot ∨ ∃ kx, tr.AcceptAt x kx B ∧
      max (tr.time kx) a + sp.Δ ≤ tr.time jz)
    (hF : Anc U ℓz.frame.F B) : B ∈ ℓz.frame.tree := by
  have hU := hr.coherent
  obtain ⟨hΦ, -⟩ := AC.frameIn_of_callAt hr hz hcz
  rcases hacc with hg | ⟨kx, hkx, hdl⟩
  · obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_callU sp hr.toU hz _ _ hcz
    obtain rfl : B = G := hU.1 hBU hGU (hg.trans hGr.symm)
    obtain h | ⟨c, -, hcp⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hF
    · exact h ▸ hΦ.rooted.1
    · exact absurd (hcp.2.2.symm.trans hGp) (Option.some_ne_none _)
  have hd := (ac_deadline_le_of_restarts hrs _).trans hdl
  by_cases hka : a₀ ≤ tr.time kx
  · obtain ⟨k', hk', hAz, -⟩ := hsync.relay x hx kx B hkx hka z hz jz ℓz hcz (hd.trans hb) hd hF
    exact AC.mem_tree_of_acceptAtU sp hr.toU hz hAz hk' hcz hF
  · obtain ⟨k', hk', hAz, -⟩ :=
      hcat.relay x hx kx B hkx (lt_of_not_ge hka) z hz jz ℓz hcz hκz hb hF
    exact AC.mem_tree_of_acceptAtU sp hr.toU hz hAz hk' hcz hF

/-- At the vote deadline the proposer and voter have the same merged vote view. -/
theorem views_agree_before {proposer : Nat → Fin sp.n} {ini}
    (run : AC.ACRun proposer tr H U ini)
    {a κ b : Time} {s : Nat} (hs0 : 0 < s)
    (window : AC.ServiceWindowBefore H U a b tr)
    (caught : CatchACWindowBefore tr H U a κ b)
    (hk : 0 ≤ κ) (start : a + κ ≤ sp.ts ((s : Int) - 1))
    {p y : Fin sp.n} (hp : p ∈ H) (hy : y ∈ H) (hpp : p = proposer s)
    {i j : Nat} {ℓp ℓy : ACLabel (AC.goldilocksAC sp FGP)} {pay : Payload sp.n}
    (hprop : AC.ProposalAt tr p i ℓp pay) (hti : tr.time i = sp.ts s)
    {e : AC.Em sp FGP} (hcy : AC.CastAt tr y j ℓy e) (hes : e.msg.slot = s)
    (hdeadline : tr.time j = sp.ts s + sp.Δ)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    (hP : ∃ P ∈ ℓy.frame.tree, P.slot = s ∧ P.acPayload = pay) :
    AC.equivocators (AC.View.ofLists pay).votes =
        AC.equivocators (AC.mergedVoteView sp e.readPoint ℓy.frame s).votes ∧
      AC.voters (AC.View.ofLists pay).votes =
        AC.voters (AC.mergedVoteView sp e.readPoint ℓy.frame s).votes ∧
      ∀ X ∈ ℓp.frame.tree, X ∈ ℓy.frame.tree →
        AC.supporters ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1) X =
          AC.supporters ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s)
            ((s : Int) - 1) X := by
  have hr := run.localRun
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hcast : (((s' + 1 : Nat) : Int) - 1) = (s' : Int) := by push_cast; ring
  have hts : sp.ts ((s' + 1 : Nat) : Int) = sp.ts (s' : Int) + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hsi : sp.slot (tr.time i) = s' + 1 := by
    rw [hti]; exact AC.slot_of_mem sp _ le_rfl ((AC.ts_lt_iff sp).2 (by push_cast; omega))
  obtain ⟨hc, hcall, d, hd⟩ := hprop
  have hrsp := proposal_call_restarts hr hp hc hcall hd
  rw [hsi, hcast] at hrsp
  obtain ⟨hΦp, hΦpU⟩ := AC.frameIn_of_callAt hr hp hc
  obtain ⟨hΦy, hΦyU⟩ := AC.frameIn_of_callAt hr hy hcy.1
  have hrsy := (Growing.SleepyKernel.honest_vote_restarts hr hy hcy hes).1
  have hj1 : sp.ts (s' + 1 : Nat) ≤ tr.time j := by rw [hdeadline]; linarith
  have hcatchi : a + κ ≤ tr.time i := by
    rw [hti, hts]; rw [hcast] at start; linarith only [start, hΔ]
  have hcatchj : a + κ ≤ tr.time j := hcatchi.trans (hti ▸ hj1)
  refine hcast ▸ AC.view_agree_window_before run run.vstart hp hy hpp
    ⟨hc, hcall, d, hd⟩ hti hcy hes hP window hdeadline (by
      rw [hcast] at start; linarith only [start, hk]) hib hjb ?_ ?_
  · intro Hd hHd _ hst hFHd
    refine relay_mem_window_before hr window caught hy hp (hΦyU hHd) hc hib hcatchi hrsp ?_ hFHd
    rcases frame_anc_acceptedU hr.toU hy j ℓy hcy.1 Hd hHd Hd .refl with hg | ⟨kx, _, hA⟩
    · exact Or.inl hg
    by_cases hg : Hd.root = sp.genesisRoot
    · exact Or.inl hg
    refine Or.inr ⟨kx, hA, ?_⟩
    have hge := blockStamp_ge_of_accept hr hy hA hg (j + 1) (by omega)
    rw [Trace.state_succ_of_call _ hcy.1, ← AC.readPoint_blockStamp_eqU hr.toU hy hcy] at hge
    have hlt := AC.etime_of_lt_of.1 (lt_of_le_of_lt hge hst)
    have hfz : AC.freeze sp (s' + 1) = sp.ts (s' : Int) + 3 * sp.Δ := by
      simp only [AC.freeze, hcast]
    rw [hfz] at hlt
    rw [hti, hts]
    have := max_le hlt.le (show sp.ts (s' : Int) ≤ sp.ts (s' : Int) + 3 * sp.Δ from
      le_add_of_nonneg_right (mul_nonneg zero_le_three hΔ.le))
    linarith only [this]
  · intro _ _ Hd hHd _ hFHd
    refine relay_mem_window_before hr window caught hp hy (hΦpU hHd) hcy.1 hjb hcatchj hrsy ?_ hFHd
    rcases frame_anc_acceptedU hr.toU hp i ℓp hc Hd hHd Hd .refl with hg | ⟨kx, hkx, hA⟩
    · exact Or.inl hg
    refine Or.inr ⟨kx, hA, ?_⟩
    have h1 : tr.time kx ≤ sp.ts (s' + 1 : Nat) := hti ▸ hr.time_mono hkx
    have h2 := max_le h1
      (show sp.ts (s' : Int) ≤ sp.ts (s' + 1 : Nat) by rw [hts]; linarith only [hΔ])
    rw [hdeadline]
    linarith only [h2]

/-- A voter competitor below the proposal parent was already held by the proposer. -/
theorem competitor_mem_before {proposer : Nat → Fin sp.n} {ini}
    (run : AC.ACRun proposer tr H U ini)
    {a κ b : Time} {s : Nat} (hs0 : 0 < s)
    (window : AC.ServiceWindowBefore H U a b tr)
    (caught : CatchACWindowBefore tr H U a κ b)
    (start : a + κ ≤ sp.ts ((s : Int) - 1))
    {p y : Fin sp.n} (hp : p ∈ H) (hy : y ∈ H)
    {i j : Nat} {ℓp ℓy : ACLabel (AC.goldilocksAC sp FGP)} {pay : Payload sp.n}
    (hprop : AC.ProposalAt tr p i ℓp pay) (hti : tr.time i = sp.ts s)
    {e : AC.Em sp FGP} (hcy : AC.CastAt tr y j ℓy e) (hib : tr.time i ≤ b)
    {P Q X B : AC.Blk sp.n FGP} (hPU : P ∈ U) (hPQ : P.parent = some Q.root)
    (hQt : Q ∈ ℓp.frame.tree) (hXt : X ∈ ℓp.frame.tree) (hne : X ≠ Q)
    (hBX : B.parent = some X.root)
    (unique : ∀ P' ∈ ℓy.frame.tree, P'.slot = s → P' = P)
    (hB : B ∈ AC.voterBlockTree sp e.readPoint ℓy.frame s) : B ∈ ℓp.frame.tree := by
  have hr := run.localRun
  have hU := hr.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hc, hcall, d, hd⟩ := hprop
  obtain ⟨hΦp, hΦpU⟩ := AC.frameIn_of_callAt hr hp hc
  obtain ⟨_, hΦyU⟩ := AC.frameIn_of_callAt hr hy hcy.1
  have hXB : Anc U X B := .single ⟨hΦpU hXt, hΦyU hB.1, hBX⟩
  have hFB : Anc U ℓp.frame.F B := ((hΦp.rooted.2 X hXt).mono hΦpU).trans hXB
  rcases hB.2 with hfz | ⟨P', hP't, hP's, hBP'⟩
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hts : sp.ts ((s' + 1 : Nat) : Int) = sp.ts (s' : Int) + 4 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    have hcast : (((s' + 1 : Nat) : Int) - 1) = (s' : Int) := by push_cast; ring
    have hsi : sp.slot (tr.time i) = s' + 1 := by
      rw [hti]; exact AC.slot_of_mem sp _ le_rfl ((AC.ts_lt_iff sp).2 (by push_cast; omega))
    have hrsp := proposal_call_restarts hr hp hc hcall hd
    rw [hsi, hcast] at hrsp
    have hcatchi : a + κ ≤ tr.time i := by
      rw [hcast] at start; rw [hti, hts]; linarith only [start, hΔ]
    refine relay_mem_window_before hr window caught hy hp (hΦyU hB.1) hc hib hcatchi hrsp ?_ hFB
    rcases frame_anc_acceptedU hr.toU hy j ℓy hcy.1 B hB.1 B .refl with hg | ⟨kx, _, hA⟩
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
    have := max_le hlt.le (show sp.ts (s' : Int) ≤ sp.ts (s' : Int) + 3 * sp.Δ from
      le_add_of_nonneg_right (mul_nonneg zero_le_three hΔ.le))
    linarith only [this]
  · have heq := unique P' hP't hP's
    subst P'
    have hBP : B ≠ P := by
      rintro rfl
      exact hne (hU.1 (hΦpU hXt) (hΦpU hQt) (Option.some_injective _ (hBX.symm.trans hPQ)))
    have hBQ : Anc U B Q := by
      rcases Relation.ReflTransGen.cases_tail (hBP'.mono hΦyU) with heq | ⟨Y, hBY, hY⟩
      · exact absurd heq.symm hBP
      obtain rfl : Y = Q := hU.1 hY.1 (hΦpU hQt)
        (Option.some_injective _ (hY.2.2.symm.trans hPQ))
      exact hBY
    exact AC.frame_mem_of_between sp hU hΦp hΦpU hQt hBQ hFB

/-- Deadline suffix agreement from AC service and held-frame viability geometry. -/
theorem suffix_agree_before {proposer : Nat → Fin sp.n} {ini}
    (run : AC.ACRun proposer tr H U ini)
    {a κ b : Time} {s : Nat} (hs0 : 0 < s)
    (window : AC.ServiceWindowBefore H U a b tr)
    (caught : CatchACWindowBefore tr H U a κ b)
    (hk : 0 ≤ κ) (start : a + κ ≤ sp.ts ((s : Int) - 1))
    {p y : Fin sp.n} (hp : p ∈ H) (hy : y ∈ H) (hpp : p = proposer s)
    {i j : Nat} {ℓp ℓy : ACLabel (AC.goldilocksAC sp FGP)} {pay : Payload sp.n}
    {d : DutyHead sp.n FGP (Payload sp.n)} (hc : tr.CallAt p i ℓp)
    (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s)
    {e : AC.Em sp FGP} (hcy : AC.CastAt tr y j ℓy e) (hes : e.msg.slot = s)
    (hdeadline : tr.time j = sp.ts s + sp.Δ) (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    {P D : AC.Blk sp.n FGP} (hPt : P ∈ ℓy.frame.tree) (hPs : P.slot = s)
    (hpay : P.acPayload = pay) (hPQ : P.parent = some d.head.root)
    (hPv : P ∈ ℓy.frame.viableHeads)
    (unique : ∀ P' ∈ ℓy.frame.tree, P'.slot = s → P' = P)
    (hsD : ℓp.frame.Anc d.start D)
    (hviab : ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    (hdesc : ∀ X B, X ∈ ℓp.frame.viableHeads → B ∈ ℓp.frame.tree → Anc U X B →
      B ∈ ℓp.frame.viableHeads) :
    ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head →
      Anc U (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) X → X ≠ d.head →
      ∀ C, AC.IsBest sp (AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1))
          {B | B ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ B.parent = some X.root ∧
            AC.headEligible sp ℓp.frame (tr.time i) (AC.View.ofLists pay) ((s : Int) - 1) B} C →
        AC.IsBest sp
          (AC.headScore sp ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1))
          {B | B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) ∧
            B.parent = some X.root ∧ AC.headEligible sp ℓy.frame (tr.time j)
              (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B} C := by
  have hr := run.localRun
  have hU := hr.coherent
  obtain ⟨hΦp, hΦpU⟩ := AC.frameIn_of_callAt hr hp hc
  obtain ⟨hΦy, hΦyU⟩ := AC.frameIn_of_callAt hr hy hcy.1
  have hQt := AC.acProposal_head_mem hΦp hd
  have hPU := hΦyU hPt
  have hQP : Anc U d.head P := .single ⟨hΦpU hQt, hPU, hPQ⟩
  have hslt := hU.2 d.head (hΦpU hQt) P hPU hPQ
  obtain ⟨heq, hvot, hsup⟩ := views_agree_before run hs0 window caught hk start hp hy hpp
    ⟨hc, hcall, d, hd⟩ hti hcy hes hdeadline hib hjb ⟨P, hPt, hPs, hpay⟩
  intro X hDX hXQ hanc hne C hC
  have hCQ := winner_on_path hΦp hd hti (hsD.trans hDX) hXQ hne hC
  obtain ⟨⟨hCp, -⟩, hCX, -⟩ := hC.1
  have hXt := AC.mem_of_anc hXQ hQt
  have hCy := winner_voter_tree hU hΦy hΦyU hPt hPs hPv hanc (hΦpU hXt)
    (hΦpU hCp) hCX ((hCQ.mono hΦpU).trans hQP)
  have hsc : ∀ B ∈ ℓp.frame.tree, B ∈ ℓy.frame.tree →
      AC.headScore sp ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s)
          ((s : Int) - 1) B =
        AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1) B := by
    intro B hBp hBy
    exact (AC.headScore_congr sp heq (hsup B hBp hBy)).symm
  have hCs := (Anc.slot_le hΦp.coherent hCQ).1
  have hslot : sp.slot (tr.time i) = s := by
    rw [hti]; exact AC.slot_of_mem sp s le_rfl ((AC.ts_lt_iff sp).2 (by push_cast; omega))
  refine AC.isBest_transfer (hviab X hDX hXQ) (by omega) hvot hsc
    (fun B hB => hB.1) (fun B hB => hB.1.1) hCy ?_ hC
  intro B hB hBX
  have hBt := competitor_mem_before run hs0 window caught start hp hy
    ⟨hc, hcall, d, hd⟩ hti hcy hib hPU hPQ hQt hXt hne hBX unique hB.1
  have hXB : Anc U X B := .single ⟨hΦpU hXt, hΦyU hB.1.1, hBX⟩
  have hBv := hdesc X B (hviab X hDX hXQ) hBt hXB
  exact Frame.mem_viableTree_iff.mpr ⟨hBt, hΦp.rooted.2 B hBt, B, hBt, hBv, .refl⟩

end Consensus.Goldilocks.Compose.ServiceKernel

end
