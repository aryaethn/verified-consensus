module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client

public section

/-! # Recursive selected-certificate source support

The finalized fallback follows a retained honest cache row to an earlier report.
The reader's honesty horizon stays fixed throughout the recursion. Lock support
is a separate intermediate obligation, not a primitive run assumption.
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

/-- A signed row retains its preceding report and held semantic source at the
observation horizon, even when that report is far earlier than the read. -/
theorem signed_row_source_with {t : Time} (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    {a : FG.Att sp.n} (hav : a.val ∈ H t) {k : Nat}
    (hkt : tr.time k ≤ t) (hsg : tr.SignAt a.val k a) :
    ∃ j < k, ∃ ℓ S, AC.ToFGAt tr.projAC a.val j ℓ S ∧
      IsHonestSourceAt tr H S a.T t := by
  obtain ⟨S, hsign⟩ := hsg
  have hr := D.hrun.upTo ht0
  obtain ⟨j, rfl, ℓ, hj, hcl, _, hC, hfg⟩ :=
    attest_sourceWith (D.signingSources t ht0) hav
      ((Trace.upTo_callAt tr).mpr ⟨hkt, hsign⟩)
  obtain ⟨hjt, hj⟩ := (Trace.upTo_callAt tr).mp hj
  have beforej : ∀ q < j, tr.time q ≤ t :=
    fun q hq => (D.hrun.time_mono (show q ≤ j + 1 by omega)).trans hkt
  have beforej1 : ∀ q < j + 1, tr.time q ≤ t :=
    fun q hq => (D.hrun.time_mono hq.le).trans hkt
  rw [Trace.upTo_state tr a.val beforej] at hC
  rw [Trace.upTo_state tr a.val beforej1, Trace.upTo_state tr a.val beforej] at hfg
  have hvj := D.hrun.antitone hjt hav
  have hproj := projAC_stateWith hr.toLocalRun hav j
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC a.val beforej,
    Trace.upTo_state tr a.val beforej] at hproj
  have hto : AC.ToFGAt tr.projAC a.val j ℓ S := by
    refine ⟨projAC_callAt.mpr hj, hcl, ?_⟩
    rw [hproj]
    exact hC
  have hframe := (D.hrun.cutLaw a.val j _ hj hvj).1
  have hΦ := D.geometry.frameOK a.val j t ht0 hth beforej hav
  have hSt : S ∈ (tr.state a.val (j + 1)).fg.tree := by
    have h := (AC.toFG_source (hframe ▸ hΦ) hC).1.1
    rw [hframe] at h
    rw [hfg]
    exact h.1
  have hT := createAtt_T
    (D.hrun.cutLaw a.val (j + 1) _ hsign (D.hrun.antitone hkt hav)).1
  obtain ⟨⟨E, _, hEr, _, _, hET⟩, _⟩ :=
    D.geometry.entry a.val (j + 1) t ht0 hth beforej1 hav S hSt
  rw [← hEr, hET] at hT
  exact ⟨j, by omega, ℓ, S, hto,
    isHonestSourceAt_iff.2 ⟨a.val, j + 1, hav, beforej1, hSt, hT.symm⟩⟩

/-- Earlier reports have extending supporters once their live locks do. The
finalized branch needs only `cache_honest`, not a quorum intersection. -/
theorem reports_supported_with {t : Time} (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    {bound q : Nat} (hbound : tr.time bound ≤ t)
    (hlocks : ∀ c ≤ bound, ∀ z, z ∈ H t →
      (∃ d ≤ bound, c < d ∧ ∃ a, tr.SignAt z d a) →
      ∀ l ∈ (tr.state z c).ac.locks,
      ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧
        ∃ x k e, HVoteAt tr H x k e ∧ e.msg.slot ≤ q ∧
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg L) :
    ∀ c ≤ bound, ∀ z ℓ S, z ∈ H t → AC.ToFGAt tr.projAC z c ℓ S →
      (∃ d ≤ bound, c < d ∧ ∃ a, tr.SignAt z d a) →
      ∃ x k e, HVoteAt tr H x k e ∧ e.msg.slot ≤ q ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg S := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro hcb z ℓ S hz hrep hsigning
    have hct := (D.hrun.time_mono hcb).trans hbound
    have hzc := D.hrun.antitone hct hz
    have beforec : ∀ k < c, tr.time k ≤ t :=
      fun k hk => (D.hrun.time_mono hk.le).trans hct
    have hfr := (D.hrun.cutLaw z c _ (projAC_callAt.mp hrep.1) hzc).1
    have hΦ : FrameOK ℓ.frame := hfr ▸ D.geometry.frameOK z c t ht0 hth beforec hz
    have hΦU : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
      rw [hfr]
      exact fun X hX => ⟨z, c, t, ht0, beforec, hz, hX.1⟩
    have hp := projAC_stateWith (D.hrun.upTo ht0).toLocalRun hz c
    rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC z beforec,
      Trace.upTo_state tr z beforec] at hp
    have hsource := hrep.2.2
    rw [hp] at hsource
    obtain ⟨_, hlock | ⟨_, dep, _, hdeep⟩⟩ :=
      AC.toFG_source_below_lock_or_finalized hΦ hsource
    · obtain ⟨a, ⟨haT, l, ⟨l₀, hl₀, B, hB, hBr, _, rfl⟩, hla⟩, hsa⟩ := hlock
      obtain ⟨hVt, hva⟩ := AC.viableAncestor_anc hΦ hB
      have heq : a = ℓ.frame.viableAncestor B := hΦ.coherent.1 haT hVt hla.symm
      rw [heq] at hsa
      obtain ⟨L, hLU, hLr, x, k, e, hv, hs, V, hVU, hVr, hLV⟩ :=
        hlocks c hcb z hz hsigning l₀ hl₀
      have heq : L = B := D.coherent.1 hLU (hΦU hB) (hLr.trans hBr.symm)
      rw [heq] at hLV
      exact ⟨x, k, e, hv, hs, V, hVU, hVr, (Anc.mono hΦU (hsa.trans hva)).trans hLV⟩
    · have hSF : Anc (tr.HonestBlocksAt H) S (tr.state z c).fg.F := by
        have h := hdeep.2.1.mono hΦU
        rwa [hfr] at h
      rcases D.factsFG.cache_quorum z c t ht0 beforec hz _ (Or.inr rfl) with
        hg | ⟨cfg, Q, j, hcount, hrows⟩
      · have hroot := congrArg (·.root)
          (Anc.antisymm hΦ.coherent hdeep.2.1 (hΦ.rooted.2 S hdeep.1.1))
        exact (hdeep.2.2.1 (hroot.trans (by rw [hfr]; exact hg))).elim
      obtain ⟨w, hwQ, hwH⟩ := D.factsFG.cache_honest z c cfg Q _ j t hcount
        (D.cacheBudget z c t t cfg Q _ j ht0 beforec hz le_rfl hth hcount)
      obtain ⟨Z, hZ, row, hrow, hval, hrowF⟩ := hrows w hwQ
      have hv : row.val ∈ H t := hval ▸ hwH
      obtain ⟨k', hk'c, hsign⟩ := held_row_signed_with D ht0 beforec hz hZ hrow hv
      obtain ⟨c', hc'k, ℓ', S', hrep', hsrc⟩ :=
        signed_row_source_with D ht0 hth hv (beforec _ hk'c) hsign
      obtain ⟨x, k, e, hvote, hs, V, hVU, hVr, hSV⟩ :=
        ih c' (hc'k.trans hk'c) (by omega) row.val ℓ' S' hv hrep'
          ⟨k', by omega, hc'k, row, hsign⟩
      obtain ⟨v, d, hvd, hdt, hS', hT⟩ := isHonestSourceAt_iff.1 hsrc
      obtain ⟨⟨E, hE, hEr, hES, _, _⟩, _⟩ :=
        D.geometry.entry v d t ht0 hth hdt hvd S' hS'
      have hsub : (tr.state v d).fg.tree ⊆ tr.HonestBlocksAt H :=
        fun X hX => ⟨v, d, t, ht0, hdt, hvd, hX⟩
      have hF := (D.geometry.cache z c t ht0 hth beforec hz).1
      have heq : (tr.state z c).fg.F = E :=
        D.coherent.1 ⟨z, c, t, ht0, beforec, hz, hF⟩ (hsub hE)
          (hrowF.symm.trans (hEr.trans hT).symm)
      exact ⟨x, k, e, hvote, hs, V, hVU, hVr,
        (hSF.trans (heq ▸ (hES.mono hsub))).trans hSV⟩

end Consensus.Goldilocks.Compose.Growing

end
