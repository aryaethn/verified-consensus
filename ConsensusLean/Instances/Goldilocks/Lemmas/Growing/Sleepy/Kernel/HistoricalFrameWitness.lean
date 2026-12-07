module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameWitness
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Frozen witnesses at a bounded held observation

The source supplier refers to actual held rows and their named entries in the
historical block universe. The native execution derives it from signed rows.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel.Historical

open AC (ACParams Payload)

theorem held_frozen_witnesses_of_rows
    {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (GoodRow : FG.Att sp.n → Prop)
    (cacheRows : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set _),
      X.root = sp.genesisRoot ∨ ∃ Z ∈ (tr.state y i).fg.tree,
        ∃ a ∈ Z.fgPayload, GoodRow a ∧ a.T = X.root)
    {G : (goldilocksNode sp).Blk → Prop}
    (rows : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        GoodRow a ∧ a.T = ((tr.state y i).fg.σ E.root).Th)
    (sources : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload,
      GoodRow a →
      ∀ E ∈ (tr.state y i).fg.tree, E.root = a.T →
      ∃ D, G D ∧ Anc (tr.HonestBlocksAt H) E D)
    {B : (goldilocksNode sp).Blk}
    (gen : Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B)
    (hGB : ∀ D, G D → Compatible (tr.HonestBlocksAt H) D B)
    {T : Set (goldilocksNode sp).Blk} (hT : T ⊆ (Node.frame (tr.state y i)).tree)
    (hTa : ∀ W ∈ T, ∀ X, (Node.frame (tr.state y i)).Anc X W → X ∈ T)
    (hGW : ∀ D, G D → Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F D →
      ∃ W ∈ T, Anc (tr.HonestBlocksAt H) D W)
    (hw : Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F B →
      ∃ W ∈ T, Anc (tr.HonestBlocksAt H) B W) :
    B ∈ (Node.frame (tr.state y i)).viableTree T ∨
      Anc (tr.HonestBlocksAt H) B (Node.frame (tr.state y i)).F := by
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, t, ht, hi, hy, h⟩
  have cache := facts.store.cache y i t ht htb hi hy
  have chain := facts.store.chain y i t ht htb hi hy
  have height := facts.store.height y i t ht htb hi hy
  have lift := facts.store.lift_anc y i t ht htb hi hy
  have jsource : (tr.state y i).fg.J.root ≠ sp.genesisRoot →
      ∃ D, G D ∧ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.J D := by
    intro hn
    rcases cacheRows (tr.state y i).fg.J (by simp) with hg |
        ⟨Z, hZ, a, ha, hs, haT⟩
    · exact (hn hg).elim
    · exact sources Z hZ a ha hs _ cache.2.1 haT.symm
  have hJ : Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.J B := by
    by_cases hg : (tr.state y i).fg.J.root = sp.genesisRoot
    · have heq := facts.coherent.1 (sub cache.2.1)
        (sub (facts.store.genesis y i t ht htb hi hy).1) hg
      exact Or.inl (heq ▸ gen)
    · obtain ⟨D, hD, hJD⟩ := jsource hg
      rcases hGB D hD with h | h
      · exact Or.inl (hJD.trans h)
      · exact Anc.total facts.coherent hJD h
  refine viable_of_frozen_witnesses facts.coherent _
    (facts.store.frameOK y i t ht htb hi hy) sub (fun _ _ h => (height _ _ h).1)
    lift cache.2.1 cache.2.2.1 (facts.store.hj_lt_hmax y i t ht htb hi hy) hJ ?_ ?_ ?_
    hT hTa hGW hw
  · intro _ hn
    apply jsource
    intro hg
    have heq := facts.coherent.1 (sub cache.2.1)
      (sub (facts.store.genesis y i t ht htb hi hy).1) hg
    exact hn (heq ▸ gen)
  · intro htop
    rcases facts.store.J_self_entry y i t ht htb hi hy with ⟨_, hz⟩ | ⟨hh, _⟩
    · exact Or.inl (by have := (chain _ cache.2.1).1; omega)
    · exact Or.inr ⟨by omega, Or.inr .refl⟩
  · intro hBt
    by_cases hle : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ B.root).h
    · exact Or.inl hle
    right
    obtain ⟨W, hW, hWh⟩ := cache.2.2.2.2.2.1
    obtain ⟨E, hE, hEW, hEh, hET⟩ := facts.store.entry_at_height y i t ht htb hi hy W hW
      ((tr.state y i).fg.hmax - 1) (by have := (chain B hBt).1; omega) (by omega)
    obtain ⟨Z, hZ, a, ha, hav, haT⟩ := rows E hE W hW hEW (by omega)
    obtain ⟨D, hD, hED⟩ := sources Z hZ a ha hav E hE (haT.trans hET).symm
    have hBE : (tr.state y i).fg.Anc B E := by
      have no : ¬ Anc (tr.HonestBlocksAt H) E B := fun h => by
        have := (height E B (lift E B h hBt)).1
        omega
      rcases hGB D hD with h | h
      · exact (no (hED.trans h)).elim
      · rcases Anc.total facts.coherent h hED with h | h
        · exact lift _ _ h hE
        · exact (no h).elim
    exact ⟨D, E, hD, hE, hBE, hEh, hED⟩

theorem vote_frame_of_rows
    {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b ΔF : Time}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hsync : SleepyServiceBefore tr H ΔF b) (hBK : CommitteeBoundsFrom tr H K 0 b)
    {s : Nat} {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    (GoodRow : FG.Att sp.n → Prop)
    (cacheRows : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set _),
      X.root = sp.genesisRoot ∨ ∃ Z ∈ (tr.state y i).fg.tree,
        ∃ a ∈ Z.fgPayload, GoodRow a ∧ a.T = X.root)
    (rows : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        GoodRow a ∧ a.T = ((tr.state y i).fg.σ E.root).Th)
    (sources : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload,
      GoodRow a →
      ∀ E ∈ (tr.state y i).fg.tree, E.root = a.T →
      ∃ D ∈ tr.HonestBlocksAt H, Anc (tr.HonestBlocksAt H) E D ∧
        (D.root = sp.genesisRoot ∨
          ∃ C j, OriginBefore tr H C j i ∧ j ≤ s ∧ Anc (tr.HonestBlocksAt H) D C))
    {B : (goldilocksNode sp).Blk}
    (hBc : ∀ C j, OriginWithin tr H C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C)
    (hw : ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  have ht := facts.run.time_nonneg i
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ h => facts.run.time_mono h.le
  have hfr := frame_of_projAC_at facts.run hy hc.1
  obtain ⟨x, k, e', hv, hes, hext⟩ := hw
  obtain ⟨hx, ℓ', hc'⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Hd, hHd, hHdr, _⟩, hkt⟩ := cast_head_fcRoot_at facts.run facts.acRun hx hc'
  obtain ⟨Hd', hHd', hHdr', hBHd'⟩ := hext
  have hHdU := (frameIn_at facts.run facts.acRun hx hc'.1).2 hHd
  have heq : Hd' = Hd := facts.coherent.1 hHd' hHdU (hHdr'.trans hHdr.symm)
  rw [heq] at hBHd'
  have hkb : tr.time k ≤ b := by
    rw [hes] at hkt
    have hti := (honest_vote_restarts_at facts.acRun hy hc hs).2
    have hΔ := sp.toParams.hΔ
    linarith
  have hHdstore : Hd ∈ (tr.state x k).fg.tree := by
    rw [frame_of_projAC_at facts.run hx hc'.1] at hHd
    exact hHd.1
  have hBstore : B ∈ (tr.state x k).fg.tree := by
    have hanc := facts.store.lift_anc x k (tr.time k) (facts.run.time_nonneg k) hkb
      (fun q hq => facts.run.time_mono hq.le) hx B Hd hBHd' hHdstore
    by_cases he : B = Hd
    · exact he ▸ hHdstore
    · exact (Anc.mem hanc he).1
  have gen := (genesis_anc_at facts.store (facts.run.time_nonneg k) hkb
    (fun q hq => facts.run.time_mono hq.le) hx hBstore).2
  let G : (goldilocksNode sp).Blk → Prop := fun D =>
    D = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∨
      ∃ C j, OriginWithin tr H C j b ∧ j ≤ s ∧ Anc (tr.HonestBlocksAt H) D C
  have gw : Anc (tr.HonestBlocksAt H) ℓ.frame.F B →
      ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1),
        Anc (tr.HonestBlocksAt H) B W :=
    honest_head_frozen_at facts.run facts.pairing facts.acRun facts.coherent
      hsync hy hc hs hib hv hes.le ⟨Hd, hHdU, hHdr, hBHd'⟩
  rw [hfr] at gw ⊢
  refine held_frozen_witnesses_of_rows facts ht hib hi hy GoodRow cacheRows rows (G := G) ?_ gen ?_
    (fun _ h => h.1) ?_ ?_ gw
  · intro Z hZ a ha hav E hE hr
    obtain ⟨D, hDU, hED, hg | ⟨C, j, hC, hj, hDC⟩⟩ := sources Z hZ a ha hav E hE hr
    · have heq := facts.coherent.1 hDU
        (genesis_anc_at facts.store ht hib hi hy
          (facts.store.cache y i (tr.time i) ht hib hi hy).1).1 hg
      exact ⟨D, Or.inl heq, hED⟩
    · exact ⟨D, Or.inr ⟨C, j, hC.within (fun q hq => (hi q hq).trans hib), hj, hDC⟩, hED⟩
  · intro D hD
    rcases hD with rfl | ⟨C, j, hC, hj, hDC⟩
    · exact Or.inl gen
    · rcases hBc C j hC hj with h | h
      · exact Anc.total facts.coherent hDC h
      · exact Or.inl (hDC.trans h)
  · have hTa := AC.voterBlockTree_ancU (facts.acRun.upTo ht).localRun.toU
      facts.acRun.vstart hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)
    rw [hs, hfr] at hTa
    exact hTa
  · intro D hD hFD
    rcases hD with rfl | ⟨C, j, hC, hj, hDC⟩
    · obtain ⟨W, hW, hBW⟩ := gw (hFD.trans gen)
      exact ⟨W, hW, gen.trans hBW⟩
    · have svc : SleepyServiceFrom tr H ΔF 0 0 b :=
        ⟨hsync.deltaF, le_rfl,
          fun x i v hx hv _ => hsync.message x i v hx hv (facts.run.time_nonneg i),
          fun x i B hx hB _ => hsync.acRelay x i B hx hB (facts.run.time_nonneg i),
          fun x i B hx hB _ => hsync.relay x i B hx hB (facts.run.time_nonneg i),
          fun _ i _ _ _ hi => absurd hi (not_lt.2 (facts.run.time_nonneg i)),
          fun _ i _ _ _ hi => absurd hi (not_lt.2 (facts.run.time_nonneg i))⟩
      obtain ⟨z, q, ev, hv', _, hs', hext'⟩ := honest_supporter_at facts.run facts.calendar
        facts.acRun hKB svc hBK (Nat.zero_le _)
        (by have := sp.toParams.hΔ; simp only [ACParams.ts]; positivity) hC
      have h := honest_head_frozen_at facts.run facts.pairing facts.acRun facts.coherent
        hsync hy hc hs hib hv' (hs'.trans_le hj)
        (by obtain ⟨W, hW, hr, hCW⟩ := hext'; exact ⟨W, hW, hr, hDC.trans hCW⟩)
        (by rw [hfr]; exact hFD)
      rwa [hfr] at h

end Consensus.Goldilocks.Compose.Growing.SleepyKernel.Historical
end
