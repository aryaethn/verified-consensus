module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry

public section

/-! # Held-origin viability from bounded store and row geometry

The geometry uses the actual honest-block universe and an explicit held
observation. Crossing rows are supplied by the selected replay, not by a
stock FG local run.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {b : Time}

/-- Compatibility with every entry below a higher held block is sufficient
for full-frame viability. All store facts are charged at the held observation. -/
theorem held_viable_of_left_entries
    (coherent : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {B : (goldilocksNode sp).Blk}
    (hleft : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W → ((tr.state y i).fg.σ E.root).Th = E.root →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      Compatible (tr.HonestBlocksAt H) E B)
    (hBt : B ∈ (Node.frame (tr.state y i)).tree) :
    (Node.frame (tr.state y i)).Anc B (Node.frame (tr.state y i)).F ∨
      B ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree := by
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, t, ht, hi, hy, h⟩
  have cache := store.cache y i t ht htb hi hy
  have height := store.height y i t ht htb hi hy
  have chain := store.chain y i t ht htb hi hy
  have lift := store.lift_anc y i t ht htb hi hy
  have hΦ := store.frameOK y i t ht htb hi hy
  have hJ : Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.J B := by
    rcases store.J_self_entry y i t ht htb hi hy with ⟨hg, _⟩ | ⟨hh, he⟩
    · rw [hg]
      exact Or.inl (((store.genesis y i t ht htb hi hy).2.2.2.2 B hBt.1).mono sub)
    · obtain ⟨W, hW, hr, hw⟩ := cache.2.2.2.1
      obtain ⟨J, hJ, hJr, hJW, hcase⟩ := store.J_entry y i t ht htb hi hy W hW
      obtain rfl : J = (tr.state y i).fg.J :=
        coherent.1 (sub hJ) (sub cache.2.1) (hJr.trans hr)
      exact hleft _ hJ W hW hJW he (by have := (chain W hW).2.1; omega)
  have below {E : (goldilocksNode sp).Blk} (hE : E ∈ (tr.state y i).fg.tree)
      (hc : Compatible (tr.HonestBlocksAt H) E B)
      (hlt : ((tr.state y i).fg.σ B.root).h < ((tr.state y i).fg.σ E.root).h) :
      (tr.state y i).fg.Anc B E := by
    rcases hc with h | h
    · have := (height E B (lift E B h hBt.1)).1
      omega
    · exact lift B E h hE
  have hW : ∃ W ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc B W ∧
      (tr.state y i).fg.IsViable W := by
    by_cases hpred : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ B.root).h
    · by_cases hv : (tr.state y i).fg.IsViable B
      · exact ⟨B, hBt.1, .refl, hv⟩
      have hlt : ¬ (tr.state y i).fg.hmax ≤ ((tr.state y i).fg.σ B.root).h :=
        fun h => hv (Or.inl h)
      have htop : (tr.state y i).fg.hmax = (tr.state y i).fg.hj + 1 := by
        have := store.hj_lt_hmax y i t ht htb hi hy
        by_contra hn
        exact hv (Or.inr ⟨by omega, Or.inl (by omega)⟩)
      have hJv : (tr.state y i).fg.IsViable (tr.state y i).fg.J := by
        rcases store.J_self_entry y i t ht htb hi hy with ⟨_, hz⟩ | ⟨hh, _⟩
        · exact Or.inl (by have := (chain _ cache.2.1).1; omega)
        · exact Or.inr ⟨by omega, Or.inr .refl⟩
      rcases hJ with h | h
      · exact (hv (Or.inr ⟨by omega, Or.inr (lift _ _ h hBt.1)⟩)).elim
      · exact ⟨_, cache.2.1, lift _ _ h cache.2.1, hJv⟩
    · obtain ⟨W, hW, hWh⟩ := cache.2.2.2.2.2.1
      obtain ⟨E, hE, hEW, hEh, hET⟩ := store.entry_at_height y i t ht htb hi hy W hW
        ((tr.state y i).fg.hmax - 1) (by have := (chain B hBt.1).1; omega) (by omega)
      have hBE := below hE (hleft E hE W hW hEW hET (by omega)) (by omega)
      exact ⟨W, hW, hBE.trans hEW, Or.inl hWh.ge⟩
  obtain ⟨W, hWs, hBW, hWv⟩ := hW
  have hΦU : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => sub h.1
  have hΦfB : (Node.frame (tr.state y i)).Anc (Node.frame (tr.state y i)).F B :=
    ProtocolBlocks.Frame.anc_tree_of_anc_U coherent hΦ hΦU hΦ.rooted.1 (hBt.2.mono sub) hBt
  have hWΦ : W ∈ (Node.frame (tr.state y i)).tree := ⟨hWs, hBt.2.trans hBW⟩
  exact Or.inr ⟨hBt, hΦfB, W, hWΦ, ⟨hWs, hWΦ.2, hWv⟩,
    ProtocolBlocks.Frame.anc_tree_of_anc_U coherent hΦ hΦU hBt (hBW.mono sub) hWΦ⟩

/-- Entry provenance reduces full-read viability to compatibility with actual
origins before the read. The provenance input is supplied by signed rows. -/
theorem held_viable_of_entry_origins
    (coherent : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (hentry : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W → ((tr.state y i).fg.σ E.root).Th = E.root →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ C s, OriginBefore tr H C s i ∧ Anc (tr.HonestBlocksAt H) E C)
    {B : (goldilocksNode sp).Blk}
    (hBc : ∀ C s, OriginBefore tr H C s i → Compatible (tr.HonestBlocksAt H) B C)
    (hBt : B ∈ (Node.frame (tr.state y i)).tree) :
    (Node.frame (tr.state y i)).Anc B (Node.frame (tr.state y i)).F ∨
      B ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree := by
  apply held_viable_of_left_entries coherent store ht htb hi hy ?_ hBt
  intro E hE W hW hEW hET hlt
  obtain ⟨C, s, hC, hEC⟩ := hentry E hE W hW hEW hET hlt
  rcases hBc C s hC with hBC | hCB
  · exact Anc.total coherent hEC hBC
  · exact Or.inl (hEC.trans hCB)

/-- Full-read viability from the selected execution's actual crossing rows.
The row supplier records only held payload membership, signer honesty at the
held observation and the entry target; provenance comes from the shared cut
induction, not an invariant or an arming premise. -/
theorem held_origin_viable_read
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (facts : Facts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (rows : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        a.val ∈ H t ∧ a.T = ((tr.state y i).fg.σ E.root).Th)
    {B : (goldilocksNode sp).Blk}
    (hBc : ∀ C s, OriginBefore tr H C s i → Compatible (tr.HonestBlocksAt H) B C)
    (hBt : B ∈ (Node.frame (tr.state y i)).tree) :
    (Node.frame (tr.state y i)).Anc B (Node.frame (tr.state y i)).F ∨
      B ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree := by
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, t, ht, hi, hy, h⟩
  apply held_viable_of_left_entries facts.coherent facts.store ht htb hi hy ?_ hBt
  intro E hE W hW hEW hET hlt
  obtain ⟨Z, hZ, a, ha, hav, haT⟩ := rows E hE W hW hEW hlt
  obtain ⟨k, hki, hs⟩ := Generic.held_att_signed_at_with facts.run.toLocalRun ht hi hy
    ⟨Z, hZ, ha⟩ hav
  obtain ⟨E', hE', hr, hbefore⟩ := signed_row_before facts ht htb (hi k hki) hav hs
  have heq : E' = E := facts.coherent.1 hE' (sub hE) (hr.trans (haT.trans hET))
  rw [heq] at hbefore
  rcases hbefore with hg | ⟨C, s, hC, hEC⟩
  · have heq : E = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
      facts.coherent.1 (sub hE) (sub (facts.store.genesis y i t ht htb hi hy).1) hg
    rw [heq]
    exact Or.inl (((facts.store.genesis y i t ht htb hi hy).2.2.2.2 B hBt.1).mono sub)
  · have hC' : OriginBefore tr H C s i := by
      obtain ⟨x, j, CV, hj, hx, ho⟩ := originBefore_iff.1 hC
      exact originBefore_iff.2 ⟨x, j, CV, hj.trans hki, hx, ho⟩
    rcases hBc C s hC' with hBC | hCB
    · exact Anc.total facts.coherent hEC hBC
    · exact Or.inl (hEC.trans hCB)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
