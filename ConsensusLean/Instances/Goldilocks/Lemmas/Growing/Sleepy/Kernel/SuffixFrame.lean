module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixViability
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixHold
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Descendant viability in selected proposal frames

The ancestry and height facts are charged at the proposal's bounded observation,
not at a future endpoint where the proposer might already be faulty.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- Historical store geometry makes held descendants of viable proposal heads viable. -/
theorem frame_viable_descendant_at {sp : ACParams}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {b : Time} (store : Generic.HeldStoreGeometry b tr H)
    {p : Fin sp.n} {i : Nat} (hp : p ∈ H (tr.time i)) (hib : tr.time i ≤ b)
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt p i ℓ)
    {X B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : X ∈ ℓ.frame.viableHeads) (hB : B ∈ ℓ.frame.tree)
    (hXB : Anc (tr.HonestBlocksAt H) X B) : B ∈ ℓ.frame.viableHeads := by
  rw [frame_of_projAC_at run hp hc] at hX hB ⊢
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => run.time_mono hk.le
  have hanc := store.lift_anc p i (tr.time i) (run.time_nonneg i) hib hi hp X B hXB hB.1
  have hh := (store.height p i (tr.time i) (run.time_nonneg i) hib hi hp X B hanc).1
  exact ⟨hB.1, hB.2, ServiceKernel.viable_descendant hanc hh hX.2.2⟩

/-- An actual proposal acceptance reaches a deadline voter above its finalized tip. -/
theorem proposal_mem_at_deadline_with {sp : ACParams}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {ΔF b : Time} (sync : SleepyServiceBefore tr H ΔF b)
    {s : Nat} (hs0 : 0 < s) {p y : Fin sp.n} (hp : p ∈ H (sp.ts s + sp.Δ))
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {k : Nat}
    (hacc : tr.projAC.AcceptAt p k P) (htk : tr.time k = sp.ts s)
    {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y j ℓ e) (hes : e.msg.slot = s)
    (htj : tr.time j = sp.ts s + sp.Δ) (hjb : tr.time j ≤ b)
    (hFP : Anc (tr.HonestBlocksAt H) ℓ.frame.F P) : P ∈ ℓ.frame.tree := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hr := acRun.upTo (run.time_nonneg j)
  have hpk : p ∈ H (tr.time k) := run.antitone (by rw [htk]; linarith [sp.toParams.hΔ]) hp
  have hrs := (honest_vote_restarts hr.localRun hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hes).1
  have hdl : tr.projAC.deadline y j (tr.time k) ≤ tr.time j := by
    have h := ac_deadline_le_of_restarts hrs (tr.time k)
    rw [ACTrace.upTo_deadline (tr := tr.projAC) run.time_mono (d := tr.time j) le_rfl] at h
    have htprev : sp.ts (s' : Int) ≤ sp.ts (s' + 1 : Nat) := (AC.ts_le_iff sp).2 (by omega)
    rw [htk, max_eq_left htprev] at h
    rw [htk]
    exact h.trans htj.ge
  obtain ⟨k', hkj, hk', _⟩ := sync.acRelay p k P hpk hacc (run.time_nonneg k)
    y j ℓ hy hc.1 (hdl.trans hjb) hdl hFP
  exact AC.mem_tree_of_acceptAtU sp hr.localRun.toU hy
    (ACTrace.upTo_acceptAt.mpr ⟨(run.time_mono hkj).trans le_rfl, hk'⟩) hkj
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc.1) hFP

/-- Slot uniqueness is needed only in the deadline voter's actual frame. -/
theorem proposal_unique_frame_at {sp : ACParams}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hgen : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H)
    {s : Nat} (hs0 : 0 < s) {p : Fin sp.n} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hpp : p = proposer s) {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hPp : P.proposer = p) (hPs : P.slot = s)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ℓ)
    (htj : tr.time j = sp.ts s + sp.Δ) (hPt : P ∈ ℓ.frame.tree) :
    ∀ P' ∈ ℓ.frame.tree, P'.slot = s → P' = P := by
  intro P' hP't hP's
  have hΦU := (frameIn_at run acRun hy hc).2
  have hng : P'.root ≠ sp.genesisRoot := by
    intro hg
    have heq := acRun.localRun.coherent.1 (hΦU hP't) hgen hg
    have hz : P'.slot = 0 := by rw [heq]; rfl
    omega
  have hprop := acRun.honest.proposer P' ⟨y, j, ℓ, hy, hc, hP't⟩ hng
  exact acRun.honest.one_block_before run.antitone hy hc hP't le_rfl hy hc hPt le_rfl
    (by rw [hprop, hP's, ← hpp]; change p ∈ H (tr.time j); rw [htj]; exact hp)
    (by rw [hprop, hP's, hPp, hpp]) (hP's.trans hPs.symm)

private theorem service_original_universe {sp : ACParams}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {ΔF b d : Time} (sync : SleepyServiceBefore tr H ΔF b) :
    AC.ServiceWindowBefore (H d) (tr.HonestBlocksAt H) 0 (min b d)
      (tr.projAC.upTo d) := by
  constructor
  · intro x hx i v hv h0 y hy j ℓ hc hdb hdj
    obtain ⟨hid, hv⟩ := (ACTrace.upTo_sendOrAdmit run.time_mono).mp hv
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [ACTrace.upTo_deadline run.time_mono hjd] at hdb hdj
    exact (AC.upTo_messageServedBefore run.time_mono hjd).mpr
      (sync.message x i v (run.antitone hid hx) hv h0 y j ℓ (run.antitone hjd hy) hc
        (hdb.trans (min_le_left _ _)) hdj)
  · intro x hx i B hB h0 y hy j ℓ hc hdb hdj hF
    obtain ⟨hid, hB⟩ := (ACTrace.upTo_acceptAt (tr := _)).mp hB
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [ACTrace.upTo_deadline run.time_mono hjd] at hdb hdj
    obtain ⟨k, hkj, hk, hkt⟩ := sync.acRelay x i B (run.antitone hid hx) hB h0 y j ℓ
      (run.antitone hjd hy) hc (hdb.trans (min_le_left _ _)) hdj hF
    have hkd := (run.time_mono hkj).trans hjd
    exact ⟨k, hkj, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hkd, hk⟩,
      by rw [ACTrace.upTo_deadline run.time_mono hkd]; exact hkt⟩

/-- Selected deadline suffix transfer retains the original historical universe. -/
theorem suffix_agree_at_with {sp : ACParams}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hgen : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H)
    {ΔF b : Time} (sync : SleepyServiceBefore tr H ΔF b)
    (store : Generic.HeldStoreGeometry b tr H)
    {s : Nat} (hs0 : 0 < s) {p : Fin sp.n} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hpp : p = proposer s) {i : Nat} {ℓp : ACLabel (goldilocksNode sp)}
    {pay : Payload sp.n} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hib : tr.time i ≤ b)
    {P D : AC.Blk sp.n (List (FG.Att sp.n))} (hPp : P.proposer = p) (hPs : P.slot = s)
    (hpay : P.acPayload = pay) (hPQ : P.parent = some d.head.root)
    (hsD : ℓp.frame.Anc d.start D)
    (hviab : ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (htj : tr.time j = sp.ts s + sp.Δ) (hjb : tr.time j ≤ b)
    (hPt : P ∈ ℓy.frame.tree) (hPv : P ∈ ℓy.frame.viableHeads) :
    ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head →
      Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) X →
      X ≠ d.head →
      ∀ C, AC.IsBest sp (AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1))
          {B | B ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ B.parent = some X.root ∧
            AC.headEligible sp ℓp.frame (tr.time i) (AC.View.ofLists pay) ((s : Int) - 1) B} C →
        AC.IsBest sp
          (AC.headScore sp ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1))
          {B | B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) ∧
            B.parent = some X.root ∧ AC.headEligible sp ℓy.frame (tr.time j)
              (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B} C := by
  have hij : tr.time i ≤ tr.time j := by rw [hti, htj]; linarith [sp.toParams.hΔ]
  have hpj : p ∈ H (tr.time j) := htj ▸ hp
  have hpi := run.antitone hij hpj
  have caught : CatchACWindowBefore (tr.projAC.upTo (tr.time j)) (H (tr.time j))
      (tr.HonestBlocksAt H) 0 0 (min b (tr.time j)) := by
    constructor
    intro x hx k B hk hneg
    exact False.elim (not_lt_of_ge (run.time_nonneg k) hneg)
  have start : (0 : Time) + 0 ≤ sp.ts ((s : Int) - 1) := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [add_zero, show ((s' + 1 : Nat) : Int) - 1 = (s' : Int) by push_cast; ring]
    simp only [ACParams.ts]
    have := sp.toParams.hΔ
    positivity
  have hd' : (AC.acProposal sp ((tr.projAC.upTo (tr.time j)).state p i) ℓp.frame
      ((tr.projAC.upTo (tr.time j)).time i)).2 = some (d, pay) := by
    rw [Trace.upTo_state tr.projAC p (fun k hk => (run.time_mono hk.le).trans hij)]
    exact hd
  exact ServiceKernel.suffix_agree_before (acRun.upTo (run.time_nonneg j)) hs0
    (service_original_universe run sync) caught le_rfl start hpj hy hpp
    ((Trace.upTo_callAt_of_le tr.projAC hij).mpr hc) hcall hd' hti
    (AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩) hes htj (le_min hib hij) (le_min hjb le_rfl)
    hPt hPs hpay hPQ hPv (proposal_unique_frame_at run acRun hgen hs0 hp hpp hPp hPs
      hy hcy.1 htj hPt) hsD hviab
    (fun _ _ => frame_viable_descendant_at run store hpi hib hc)

/-- Selected deadline old-child exclusion retains the original historical universe
and observes proposer viability only at the actual proposal cut. -/
theorem old_child_ineligible_at_with {sp : ACParams}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hgen : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H)
    {ΔF b : Time} (sync : SleepyServiceBefore tr H ΔF b)
    (store : Generic.HeldStoreGeometry b tr H)
    {s : Nat} (hs0 : 0 < s) {p : Fin sp.n} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hpp : p = proposer s) {i : Nat} {ℓp : ACLabel (goldilocksNode sp)}
    {pay : Payload sp.n} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hib : tr.time i ≤ b)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPp : P.proposer = p) (hPs : P.slot = s)
    (hpay : P.acPayload = pay) (hPQ : P.parent = some d.head.root)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (htj : tr.time j = sp.ts s + sp.Δ) (hjb : tr.time j ≤ b)
    (hPt : P ∈ ℓy.frame.tree) (hQp : d.head ∈ ℓp.frame.viableHeads)
    (hQy : d.head ∈ ℓy.frame.viableHeads) :
    ∀ B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s),
      B.parent = some d.head.root → B.slot < s →
      ¬ AC.headEligible sp ℓy.frame (tr.time j)
        (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B := by
  have hij : tr.time i ≤ tr.time j := by rw [hti, htj]; linarith [sp.toParams.hΔ]
  have hpj : p ∈ H (tr.time j) := htj ▸ hp
  have hpi := run.antitone hij hpj
  have caught : CatchACWindowBefore (tr.projAC.upTo (tr.time j)) (H (tr.time j))
      (tr.HonestBlocksAt H) 0 0 (min b (tr.time j)) := by
    constructor
    intro x hx k B hk hneg
    exact False.elim (not_lt_of_ge (run.time_nonneg k) hneg)
  have start : (0 : Time) + 0 ≤ sp.ts ((s : Int) - 1) := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [add_zero, show ((s' + 1 : Nat) : Int) - 1 = (s' : Int) by push_cast; ring]
    simp only [ACParams.ts]
    have := sp.toParams.hΔ
    positivity
  have hd' : (AC.acProposal sp ((tr.projAC.upTo (tr.time j)).state p i) ℓp.frame
      ((tr.projAC.upTo (tr.time j)).time i)).2 = some (d, pay) := by
    rw [Trace.upTo_state tr.projAC p (fun k hk => (run.time_mono hk.le).trans hij)]
    exact hd
  exact ServiceKernel.old_child_ineligible_before (acRun.upTo (run.time_nonneg j)) hs0
    (service_original_universe run sync) caught le_rfl start hpj hy hpp
    ((Trace.upTo_callAt_of_le tr.projAC hij).mpr hc) hcall hd' hti
    (AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩) hes htj (le_min hib hij) (le_min hjb le_rfl)
    hPt hPs hpay hPQ (proposal_unique_frame_at run acRun hgen hs0 hp hpp hPp hPs
      hy hcy.1 htj hPt) hQp hQy
    (fun _ _ => frame_viable_descendant_at run store hpi hib hc)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
