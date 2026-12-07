module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Later
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LockVeto
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

/-- Later-slot adoption uses the historical invariant at the actual update cut. -/
theorem update_adopts_origin_at
    {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {σ₀ : Nat} {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b)
    {P : (goldilocksNode sp).Blk} {s : Nat} (hPo : OriginWithin tr H P s b)
    (hPU : P ∈ tr.HonestBlocksAt H)
    {y : Fin sp.n} {i s' : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time i)) (hu : AC.UpdateAt tr.projAC y i s' ℓ)
    (hb : tr.time i ≤ b) (hss : s < s') (hσ₀ : σ₀ ≤ s')
    (ha : a ≤ sp.ts s') (hκ : a + κ ≤ sp.ts s' + 2 * sp.Δ) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
      (Anc (tr.HonestBlocksAt H) P E ∨
        Anc (tr.HonestBlocksAt H) P (tr.state y (i + 1)).fg.F) := by
  have ht := run.time_nonneg i
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => run.time_mono hk.le
  have hcut : ∀ k < i + 1, tr.time k ≤ tr.time i := fun _ hk => run.time_mono (by omega)
  have hΦ := store.frameOK y i _ ht hb hi hy
  have hFU : (tr.state y i).fg.F ∈ tr.HonestBlocksAt H :=
    ⟨y, i, tr.time i, ht, hi, hy, hΦ.rooted.1.1⟩
  have genP : Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) P := by
    obtain ⟨x, k, CV, hx, hk, ho⟩ := originWithin_iff.mp hPo
    have hframe : ∃ ℓ, tr.projAC.CallAt x k ℓ ∧ P ∈ ℓ.frame.tree := by
      rcases ho with ⟨ℓ, hu, hc, -⟩ | ⟨ℓ, A, hc, -, he, -⟩
      · exact ⟨ℓ, hu.1, (AC.deepest_mem hc).1.1⟩
      · exact ⟨ℓ, hc.1, AC.optimisticSelect_mem_tree he⟩
    obtain ⟨ℓ, hc, hPt⟩ := hframe
    exact (genesis_anc_at store (run.time_nonneg k) hk
      (fun _ hm => run.time_mono hm.le) hx ((frame_of_projAC_at run hx hc ▸ hPt).1)).2
  have hcomp := chain_compatible hU hinv.origins_compatible hPU hFU
    (genesis_anc_at store ht hb hi hy hΦ.rooted.1.1).1 genP
    (genesis_anc_at store ht hb hi hy hΦ.rooted.1.1).2
    (Or.inr ⟨P, s, hPo, .refl⟩) (onOriginChainWithin_iff.mp (hinv.caches y i _ ht hi hb hy).1)
  have hext : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s' →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
    intro x j e hv hes
    obtain ⟨hx, ℓx, hc, he⟩ := hVoteAt_iff.mp hv
    have hj : tr.time j ≤ b := by
      have hvtime := (cast_head_fcRoot_at run acRun hx ⟨hc, he⟩).2
      have hut : tr.time i = sp.ts s' + 6 * sp.Δ := hu.2.2.1
      rw [hes] at hvtime
      linarith [sp.toParams.hΔ]
    exact hinv.vote_extends P s hPo x j e hv hj (by omega)
  rcases update_adopts_extended_from run calendar acRun hU store hsync hKB hBK hy hu hb hσ₀
      ha hκ hcomp hext
      (fun C hC => result_not_vetoed_at run hU store hinv hy hu hb hC) with hPF | ⟨E, hE, hEr, hPE⟩
  · obtain ⟨E, hE, hEr, -⟩ := hinv.record y (i + 1) _ ht hcut hb hy
    exact ⟨E, ⟨y, i + 1, tr.time i, ht, hcut, hy, hE⟩, hEr, Or.inr hPF⟩
  · exact ⟨E, (frameIn_at run acRun hy hu.1).2 hE, hEr, Or.inl hPE⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
