module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Record

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}

/-- Either adoption arm extends the effective record, even when pruning removed
the block named by the stored record root from the viable frame. -/
theorem effective_record_extends_of_record_or_F
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    {P E : (goldilocksNode sp).Blk} (hE : E ∈ tr.HonestBlocksAt H)
    (hEr : E.root = (tr.state y i).ac.latestConfirmed)
    (hPE : Anc (tr.HonestBlocksAt H) P E ∨
      Anc (tr.HonestBlocksAt H) P (tr.state y i).fg.F) :
    Anc (tr.HonestBlocksAt H) P
      ((AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (tr.state y i).fg.F) := by
  have hΦ := store.frameOK y i t ht htb hi hy
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, t, ht, hi, hy, h⟩
  cases hl : AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed with
  | some R =>
    obtain ⟨hR, hRr⟩ := AC.lookup_eq_some hl
    have hRE : R = E := hU.1 (sub hR.1) hE (hRr.trans hEr.symm)
    simp only [Option.getD_some]
    rcases hPE with h | h
    · exact hRE ▸ h
    · exact h.trans ((hΦ.rooted.2 R hR).mono (fun _ h => sub h.1))
  | none =>
    simp only [Option.getD_none]
    rcases hPE with hPE | hPF
    · obtain ⟨C, hC, hCr, hCo⟩ := hinv.record y i t ht hi htb hy
      have hCE : C = E := hU.1 (sub hC) hE (hCr.trans hEr.symm)
      have hgC := genesis_anc_at store ht htb hi hy hC
      have hgF := genesis_anc_at store ht htb hi hy hΦ.rooted.1.1
      have hc := chain_compatible hU hinv.origins_compatible (sub hC) (sub hΦ.rooted.1.1)
        hgC.1 hgC.2 hgF.2
        (hCo.imp_right fun ⟨s, hs⟩ => ⟨C, s, hs, .refl⟩)
        (onOriginChainWithin_iff.mp (hinv.caches y i t ht hi htb hy).1)
      rcases hc with hCF | hFC
      · exact hPE.trans (hCE ▸ hCF)
      · have hCt : C ∈ (Node.frame (tr.state y i)).tree :=
          ⟨hC, store.lift_anc y i t ht htb hi hy _ _ hFC hC⟩
        exact (AC.lookup_eq_none hl ⟨C, hCt, hCr⟩).elim
    · exact hPF

/-- Adoption persists to every later bounded observation via the shared record
monotonicity theorem, without another cut induction. -/
theorem record_or_F_extends_later
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i j : Nat} {t : Time} (hij : i ≤ j) (ht : 0 ≤ t)
    (hj : ∀ k < j, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    {P E : (goldilocksNode sp).Blk} (hE : E ∈ tr.HonestBlocksAt H)
    (hEr : E.root = (tr.state y i).ac.latestConfirmed)
    (hPE : Anc (tr.HonestBlocksAt H) P E ∨
      Anc (tr.HonestBlocksAt H) P (tr.state y i).fg.F) :
    Anc (tr.HonestBlocksAt H) P
      ((AC.lookup (Node.frame (tr.state y j)) (tr.state y j).ac.latestConfirmed).getD
        (tr.state y j).fg.F) :=
  (effective_record_extends_of_record_or_F hU store hinv ht
    (fun k hk => hj k (hk.trans_le hij)) htb hy hE hEr hPE).trans
    (effective_record_mono_at run acRun hU store hinv hij ht hj htb hy)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
