module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LiftFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordWrites
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyEffective

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}

private theorem effective_record_on_chain
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {O : (goldilocksNode sp).Blk → Nat → Prop}
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (hrecord : ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, O C s))
    (hF : (tr.state y i).fg.F.root = sp.genesisRoot ∨
      ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F C) :
    let R := (AC.lookup (Node.frame (tr.state y i))
      (tr.state y i).ac.latestConfirmed).getD (tr.state y i).fg.F
    R ∈ (Node.frame (tr.state y i)).tree ∧
      (R.root = sp.genesisRoot ∨ ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) R C) := by
  dsimp only
  cases hl : AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed with
  | none => exact ⟨(store.frameOK y i t ht htb hi hy).rooted.1, hF⟩
  | some R =>
    obtain ⟨hR, hRr⟩ := AC.lookup_eq_some hl
    obtain ⟨C, hC, hCr, hgo⟩ := hrecord
    obtain rfl : R = C := hU.1 ⟨y, i, t, ht, hi, hy, hR.1⟩
      ⟨y, i, t, ht, hi, hy, hC⟩ (hRr.trans hCr.symm)
    exact ⟨hR, hgo.imp_right fun ⟨s, hs⟩ => ⟨R, s, hs, .refl⟩⟩

/-- Guarded AC writes and bounded held-store geometry make the effective record
monotone over any family of mutually compatible origins covering the reader's writes,
records and finalized blocks on the interval, for either stock or selected execution.
Honesty is charged only at the terminal observation. -/
theorem effective_record_mono_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {O : (goldilocksNode sp).Blk → Nat → Prop}
    (hcomp : ∀ C s C' s', O C s → O C' s' → Compatible (tr.HonestBlocksAt H) C C')
    {y : Fin sp.n} {i j : Nat} {t : Time} (hij : i ≤ j)
    (ht : 0 ≤ t) (hj : ∀ k < j, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    (hrecord : ∀ m, i ≤ m → m ≤ j →
      ∃ C ∈ (tr.state y m).fg.tree, C.root = (tr.state y m).ac.latestConfirmed ∧
        (C.root = sp.genesisRoot ∨ ∃ s, O C s))
    (hfin : ∀ m, i ≤ m → m ≤ j → (tr.state y m).fg.F.root = sp.genesisRoot ∨
      ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) (tr.state y m).fg.F C)
    (hwrite : ∀ m, i ≤ m → m < j → ∀ C s CV,
      AC.ResultAt tr.projAC y m s C CV ∨ AC.OptimisticLockAt tr.projAC y m s C CV → O C s) :
    Anc (tr.HonestBlocksAt H)
      ((AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (Node.frame (tr.state y i)).F)
      ((AC.lookup (Node.frame (tr.state y j)) (tr.state y j).ac.latestConfirmed).getD
        (Node.frame (tr.state y j)).F) := by
  have state {m : Nat} (hm : ∀ k < m, tr.time k ≤ t) :
      (tr.projAC.upTo t).state y m = (tr.state y m).ac := by
    rw [← RunTrace.upTo_projAC, projAC_stateWith (run.upTo ht).toLocalRun hy m,
      Trace.upTo_state tr y hm]
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ m him ih =>
    have pre : ∀ k < m, tr.time k ≤ t := fun k hk => hj k (by omega)
    have hmt := hj m (by omega)
    have hym := run.antitone hmt hy
    have sub : (Node.frame (tr.state y m)).tree ⊆ tr.HonestBlocksAt H :=
      fun X hX => ⟨y, m, t, ht, pre, hy, hX.1⟩
    have sub' : (Node.frame (tr.state y (m + 1))).tree ⊆ tr.HonestBlocksAt H :=
      fun X hX => ⟨y, m + 1, t, ht, hj, hy, hX.1⟩
    let R := (AC.lookup (Node.frame (tr.state y m))
      (tr.state y m).ac.latestConfirmed).getD (tr.state y m).fg.F
    obtain ⟨hR, hcR⟩ := effective_record_on_chain hU store ht htb pre hy
      (hrecord m him (by omega)) (hfin m him (by omega))
    have hgR := genesis_anc_at store ht htb pre hy hR.1
    have compare {C : (goldilocksNode sp).Blk} (hC : C ∈ tr.HonestBlocksAt H)
        (hgC : Anc (tr.HonestBlocksAt H)
          (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) C)
        (hcC : C.root = sp.genesisRoot ∨ ∃ D s, O D s ∧ Anc (tr.HonestBlocksAt H) C D) :
        Compatible (tr.HonestBlocksAt H) R C :=
      chain_compatible hU hcomp (sub hR) hC hgR.1 hgR.2 hgC hcR hcC
    have hw : Writes (Node.frame (tr.state y m))
        (fun C => ∃ s CV, AC.ResultAt tr.projAC y m s C CV ∨
          AC.OptimisticLockAt tr.projAC y m s C CV)
        (tr.state y m).ac.latestConfirmed (tr.state y (m + 1)).ac.latestConfirmed := by
      by_cases hc : ∃ ℓ, (tr.projAC.upTo t).CallAt y m ℓ
      · obtain ⟨ℓ, hc⟩ := hc
        have hw := call_writes (acRun.upTo ht).localRun hy hc
        rw [← (tr.projAC.upTo t).state_succ_of_call hc, state pre, state hj,
          frame_of_projAC_at run hym ((Trace.upTo_callAt _).mp hc).2] at hw
        refine hw.mono ?_
        rintro C ⟨s, CV, h | h⟩
        · exact ⟨s, CV, Or.inl ((AC.upTo_resultAt run.time_mono).mp h).2⟩
        · exact ⟨s, CV, Or.inr ((AC.upTo_optimisticLockAt run.time_mono).mp h).2⟩
      · apply Writes.of_eq
        rw [← state hj, (tr.projAC.upTo t).state_succ_of_not (fun ℓ h => hc ⟨ℓ, h⟩),
          state pre]
    have hnew : ∀ C, (∃ s CV, AC.ResultAt tr.projAC y m s C CV ∨
        AC.OptimisticLockAt tr.projAC y m s C CV) → Compatible (tr.HonestBlocksAt H) R C := by
      rintro C ⟨s, CV, hO⟩
      have hCt : C ∈ (Node.frame (tr.state y m)).tree := by
        obtain ⟨ℓ, hc, hC⟩ : ∃ ℓ, tr.projAC.CallAt y m ℓ ∧ C ∈ ℓ.frame.tree := by
          rcases hO with h | h
          · exact resultAt_mem_frame h
          · obtain ⟨ℓ, A, hp, -, hs, -⟩ := h
            exact ⟨ℓ, hp.1, AC.optimisticSelect_mem_tree hs⟩
        rwa [frame_of_projAC_at run hym hc] at hC
      apply compare (sub hCt) (genesis_anc_at store ht htb pre hy hCt.1).2
      exact Or.inr ⟨C, s, hwrite m him (by omega) C s CV hO, .refl⟩
    have written := Obligations.effective_record_writes_of_compatible hU
      (store.frameOK y m t ht htb pre hy) sub hw hnew
      (show Anc (tr.HonestBlocksAt H) R R from .refl)
    have hF := store.frameOK y (m + 1) t ht htb hj hy
    have hFR : Compatible (tr.HonestBlocksAt H) (tr.state y (m + 1)).fg.F R := by
      exact (compare (sub' hF.rooted.1)
        (genesis_anc_at store ht htb hj hy hF.rooted.1.1).2
        (hfin (m + 1) (by omega) le_rfl)).symm
    refine (ih pre (fun m' h₁ h₂ => hrecord m' h₁ (by omega))
      (fun m' h₁ h₂ => hfin m' h₁ (by omega))
      (fun m' h₁ h₂ => hwrite m' h₁ (by omega))).trans ?_
    apply Obligations.effective_record_frame_of_compatible hU hF sub sub'
      (store.F_mono y (m + 1) t ht htb hj hy m (Nat.le_succ m)) hFR ?_ written
    intro C hC hFC
    have hC' := store.tree_mono y (m + 1) t ht htb hj hy m (Nat.le_succ m) hC.1
    exact ⟨hC', store.lift_anc y (m + 1) t ht htb hj hy _ _ hFC hC'⟩

/-- Guarded AC writes and bounded held-store geometry make the effective record
monotone for either stock or selected execution. Honesty is charged only at
the terminal observation, and every comparison uses the original historical universe. -/
theorem effective_record_mono_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i j : Nat} {t : Time} (hij : i ≤ j)
    (ht : 0 ≤ t) (hj : ∀ k < j, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t) :
    Anc (tr.HonestBlocksAt H)
      ((AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (Node.frame (tr.state y i)).F)
      ((AC.lookup (Node.frame (tr.state y j)) (tr.state y j).ac.latestConfirmed).getD
        (Node.frame (tr.state y j)).F) :=
  effective_record_mono_with run acRun hU store hinv.origins_compatible hij ht hj htb hy
    (fun m _ hm => hinv.record y m t ht (fun k hk => hj k (by omega)) htb hy)
    (fun m _ hm => onOriginChainWithin_iff.1
      (hinv.caches y m t ht (fun k hk => hj k (by omega)) htb hy).1)
    (fun m _ hm C s CV hO => originWithin_iff.2
      ⟨y, m, CV, run.antitone (hj m hm) hy, (hj m hm).trans htb, hO⟩)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
