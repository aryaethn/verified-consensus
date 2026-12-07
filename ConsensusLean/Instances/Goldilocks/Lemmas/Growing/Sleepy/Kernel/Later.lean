module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Adopt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Batch
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

/-- Selected execution supplies the cut-local confirmation certificate from finite
service and committee bounds: above `Σ.F`, a block extended by every honest vote
of the update's slot is extended by the update's confirmation. -/
theorem update_confirms_extended_from
    {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {i s : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hu : AC.UpdateAt tr.projAC y i s ℓ) (hb : tr.time i ≤ b) (hσ₀ : σ₀ ≤ s)
    (ha : a ≤ sp.ts s) (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F P)
    (hext : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) :
    ∃ D, AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some D ∧
      Anc (tr.HonestBlocksAt H) P D := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time i = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hcount := faults_lt_voters run calendar acRun hKB hBK hσ₀
    (show sp.ts s + sp.Δ ≤ tr.time i by rw [ht]; linarith) hb (by rw [ht])
  have hvot : AC.voters {v | v ∈ (tr.state y i).ac.pool s} ⊆
      VotersAt tr H s (tr.time i) ∪ (K.committee s ∩ (H (tr.time i))ᶜ) := by
    rw [← projAC_state_at run hy]
    rintro w ⟨v, hv, rfl⟩
    by_cases hw : v.val ∈ H (tr.time i)
    · obtain ⟨j, -, e, he, rfl⟩ := pool_vote_at run acRun hy hv hw
      exact Or.inl (votersAt_iff.mpr ⟨hw, j, e, he, state_pool_slot_at run acRun hy s _ hv⟩)
    · exact Or.inr ⟨hKB.hP.1 _ y hy i (fun k hk => run.time_mono hk.le) s v hv, hw⟩
  have hone : ∀ x ∈ VotersAt tr H s (tr.time i),
      ∀ v ∈ (tr.state y i).ac.pool s, ∀ w ∈ (tr.state y i).ac.pool s,
        v.val = x → w.val = x → v = w := by
    rw [← projAC_state_at run hy]
    intro x hx v hv w hw hvx hwx
    have hxd := (votersAt_iff.mp hx).1
    obtain ⟨j, -, e, he, rfl⟩ := pool_vote_at run acRun hy hv (hvx ▸ hxd)
    obtain ⟨j', -, e', he', rfl⟩ := pool_vote_at run acRun hy hw (hwx ▸ hxd)
    have hs := state_pool_slot_at run acRun hy s _ hv
    have hs' := state_pool_slot_at run acRun hy s _ hw
    rw [hvx] at he
    rw [hwx] at he'
    exact congrArg (fun e : AC.Em sp (List (FG.Att sp.n)) => e.msg)
      (one_vote_per_slot_at run acRun he he' (hs.trans hs'.symm)).2
  have hFeq : ℓ.frame.F = (tr.state y i).fg.F := by
    rw [frame_of_projAC_at run hy hu.1]; rfl
  apply update_confirms_extended_at run hU store hy hu hb hFP hcount hvot ?_ hone
  rw [← projAC_state_at run hy]
  intro x hx
  obtain ⟨hxd, j, e, he, hs⟩ := votersAt_iff.mp hx
  obtain ⟨Hd, hHdU, hHdr, hPHd⟩ := hext x j e he hs
  obtain ⟨hHdt, hpool, hres⟩ := honest_vote_at_update_from run acRun hsync hy hu hb ha hκ
    hHdU (hFeq ▸ hFP.trans hPHd) he hxd hs hHdr.symm
  obtain ⟨hx', ℓx, hc, hex⟩ := hVoteAt_iff.mp he
  exact ⟨e.msg, hpool, (castAt_spec_at run acRun hx' ⟨hc, hex⟩).1, hs, hres,
    Hd, hHdt, hHdr, hPHd⟩

/-- Selected execution supplies the cut-local adoption certificate from finite
service and committee bounds. The majority and record proof remains in `Adopt`. -/
theorem update_adopts_extended_from
    {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {i s : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hu : AC.UpdateAt tr.projAC y i s ℓ) (hb : tr.time i ≤ b) (hσ₀ : σ₀ ≤ s)
    (ha : a ≤ sp.ts s) (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ)
    (hFc : Compatible (tr.HonestBlocksAt H) P (tr.state y i).fg.F)
    (hext : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hnv : ∀ C, AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some C →
      ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ℓ.frame (tr.time i) C) :
    Anc (tr.HonestBlocksAt H) P (tr.state y (i + 1)).fg.F ∨
      ∃ E ∈ ℓ.frame.tree, E.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
        Anc (tr.HonestBlocksAt H) P E := by
  rcases hFc with hPF | hFP
  · exact Or.inl (hPF.trans (store.F_mono y (i + 1) _ (run.time_nonneg i) hb
      (fun k hk => run.time_mono (by omega)) hy i (Nat.le_succ i)))
  obtain ⟨D, hC, hPD⟩ := update_confirms_extended_from run calendar acRun hU store hsync hKB
    hBK hy hu hb hσ₀ ha hκ hFP hext
  exact Or.inr (update_adopts_confirmation_at run hy hu hC (hnv D hC) hPD)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
