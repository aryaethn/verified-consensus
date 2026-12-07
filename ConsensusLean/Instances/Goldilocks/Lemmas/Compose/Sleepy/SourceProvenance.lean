module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordLocks
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client

public section

/-! # Shared cache, source and signed-row provenance

The cut induction follows the selected handler law. Geometry and an honest
cache witness are supplied at bounded cuts, independently of provenance.
-/

namespace Consensus.Goldilocks.Compose.SourceProvenance

open AC (ACParams Vote Payload)

variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}

/-- Genesis or an ancestor of an actual origin before a cut. -/
def Before (i : Nat) (B : (goldilocksNode sp).Blk) : Prop :=
  B.root = sp.genesisRoot ∨ ∃ C s, OriginBefore tr H C s i ∧ Anc (tr.HonestBlocks H) B C

theorem before_iff {i : Nat} {B : (goldilocksNode sp).Blk} :
    Before (tr := tr) (H := H) i B ↔ B.root = sp.genesisRoot ∨
      ∃ C s, OriginBefore tr H C s i ∧ Anc (tr.HonestBlocks H) B C := by rfl

private theorem before_mono {i j : Nat} {B : (goldilocksNode sp).Blk}
    (hij : i ≤ j) (h : Before (tr := tr) (H := H) i B) :
    Before (tr := tr) (H := H) j B := by
  rw [before_iff] at h ⊢
  rcases h with hg | ⟨C, s, hC, hBC⟩
  · exact Or.inl hg
  · obtain ⟨x, hx, k, hk, CV, ho⟩ := originBefore_iff.1 hC
    exact Or.inr ⟨C, s, originBefore_iff.2 ⟨x, hx, k, hk.trans_le hij, CV, ho⟩, hBC⟩

/-- Caches use earlier signed rows, sources use caches or live locks, and
signed rows use the source at the preceding cut. -/
theorem provenance_at
    (run : GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
    (coherent : Coherent (tr.HonestBlocks H)) (sources : AttestSources H tr)
    {bound : Nat}
    (frame : ∀ y ∈ H, ∀ k ≤ bound, FrameOK (Node.frame (tr.state y k)))
    (genesis : ∀ y ∈ H,
      sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ (tr.state y 0).fg.tree)
    (cache : ∀ y ∈ H, ∀ k ≤ bound,
      (tr.state y k).fg.F ∈ (tr.state y k).fg.tree ∧
      (tr.state y k).fg.J ∈ (tr.state y k).fg.tree)
    (cacheHonest : ∀ y ∈ H, ∀ k ≤ bound,
      ∀ X ∈ ({(tr.state y k).fg.J, (tr.state y k).fg.F} : Set (goldilocksNode sp).Blk),
        X.root = sp.genesisRoot ∨ ∃ v ∈ H, ∃ Z ∈ (tr.state y k).fg.tree,
          ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = X.root)
    (entry : ∀ y ∈ H, ∀ k ≤ bound, ∀ B ∈ (tr.state y k).fg.tree,
      ∃ E ∈ (tr.state y k).fg.tree, E.root = ((tr.state y k).fg.σ B.root).Th ∧
        (tr.state y k).fg.Anc E B ∧
        ((tr.state y k).fg.σ E.root).Th = ((tr.state y k).fg.σ B.root).Th)
    {i : Nat} (hib : i ≤ bound) :
    (∀ y ∈ H, Before (tr := tr) (H := H) i (tr.state y i).fg.F ∧
      Before (tr := tr) (H := H) i (tr.state y i).fg.J) ∧
    (∀ y ∈ H, ∀ ℓ C, AC.ToFGAt tr.projAC y i ℓ C → Before (tr := tr) (H := H) i C) ∧
    (∀ x ∈ H, ∀ a, tr.SignAt x i a →
      ∃ E ∈ tr.HonestBlocks H, E.root = a.T ∧ Before (tr := tr) (H := H) i E) := by
  let Reader := fun k => {y : Fin sp.n // y ∈ H ∧ k ≤ bound}
  have result := causal_provenance (tr := tr) coherent
    (Before (tr := tr) (H := H)) (fun h => before_mono h)
    (fun _ _ h => before_iff.2 (Or.inl h)) Reader (fun _ r => r.val)
    (fun k x => x ∈ H ∧ k ≤ bound)
    (fun k r C => ∃ ℓ, AC.ToFGAt tr.projAC r.val k ℓ C)
    (by
      intro k r X hX
      obtain ⟨y, hy, hk⟩ := r
      have h := cache y hy k hk
      rcases hX with rfl | rfl
      exacts [⟨y, hy, k, h.2⟩, ⟨y, hy, k, h.1⟩])
    (by
      intro i r X hX
      obtain ⟨y, hy, hib⟩ := r
      rcases cacheHonest y hy i hib X hX with hg | ⟨v, hv, Z, hZ, a, ha, hav, haT⟩
      · exact Or.inl hg
      rcases tree_casesWith run.toLocalRun hy hZ with rfl | ⟨k, hki, hk⟩
      · cases ha
      obtain ⟨j, hjk, hsign⟩ := run.att_unforgeable y hy k a
        (Or.inr ⟨Z, ⟨true, hk⟩, ha⟩) (hav ▸ hv)
      exact Or.inr ⟨a, haT, j, hjk.trans hki, ⟨hav ▸ hv, by omega⟩, hsign⟩)
    (by
      intro i r hF C h
      obtain ⟨y, hy, hib⟩ := r
      obtain ⟨ℓ, h⟩ := h
      have good := RecordLocks.good_iff.1
        (RecordLocks.good_state run coherent
          (fun z hz k hk => frame z hz k hk.le) genesis hy hib)
      obtain ⟨hpc, -, hC⟩ := h
      have hc := projAC_callAt.mp hpc
      have hfr := (run.cutLaw y hy i _ hc).1
      have hΦ : FrameOK ℓ.frame := hfr ▸ frame y hy i hib
      have hΦU : ℓ.frame.tree ⊆ tr.HonestBlocks H := by
        rw [hfr]
        exact fun _ h => ⟨y, hy, i, h.1⟩
      rw [projAC_stateWith run.toLocalRun hy i] at hC
      obtain ⟨hCv, hs⟩ := AC.toFG_source_below_lock_or_finalized hΦ hC
      rw [before_iff]
      rcases hs with ⟨a, ha, hCa⟩ | ⟨-, D, -, hdeep⟩
      · obtain ⟨l₀, hl₀, B, hB, hBr, -, rfl⟩ := AC.mem_liveLockBlocks hΦ ha
        have hva := (AC.viableAncestor_anc hΦ hB).2
        obtain ⟨L, hL, hLr, C', hC', hLC'⟩ := RecordLocks.lockOK_iff.1 (good.2 l₀ hl₀)
        obtain rfl : B = L := coherent.1 (hΦU hB) ⟨y, hy, i, hL⟩ (hBr.trans hLr.symm)
        exact Or.inr ⟨C', _, hC', ((hCa.mono hΦU).trans (hva.mono hΦU)).trans hLC'⟩
      · obtain rfl : C = ℓ.frame.F := Anc.antisymm hΦ.coherent hdeep.2.1 hCv.2.1
        rw [hfr]
        exact before_iff.1 hF)
    (by
      intro i x hx a h
      obtain ⟨hx, hib⟩ := hx
      obtain ⟨src, hc⟩ := h
      obtain ⟨j, rfl, ℓ, hcj, hcall, -, hsrc, hfg⟩ := attest_sourceWith sources hx hc
      have hpc : tr.projAC.CallAt x j ℓ := projAC_callAt.2 hcj
      have hsource : AC.ToFGAt tr.projAC x j ℓ src :=
        ⟨hpc, hcall, by rw [projAC_stateWith run.toLocalRun hx j]; exact hsrc⟩
      have hsrcT : src ∈ (tr.state x (j + 1)).fg.tree := by
        have hfr := (run.cutLaw x hx j _ hcj).1
        have hΦ : FrameOK ℓ.frame := hfr ▸ frame x hx j (by omega)
        have h' := (AC.toFG_source hΦ hsrc).1.1
        rw [hfr] at h'
        rw [hfg]
        exact h'.1
      obtain ⟨E, hE, hEr, hEsrc, hETh⟩ := entry x hx (j + 1) hib src hsrcT
      have haT : a.T = E.root := by
        rw [createAtt_T (run.cutLaw x hx (j + 1) _ hc).1, ← hEr, hETh, hEr]
      have hsub : (tr.state x (j + 1)).fg.tree ⊆ tr.HonestBlocks H := fun X hX => ⟨x, hx, j + 1, hX⟩
      refine ⟨j, Nat.lt_succ_self j, ⟨x, hx, by omega⟩, src, E,
        ⟨ℓ, hsource⟩, hsub hE, haT.symm, ?_⟩
      intro hch
      apply before_mono (Nat.le_succ j)
      exact before_iff.2 (chain_of_anc coherent ⟨x, hx, 0, genesis x hx⟩ (hsub hE)
        (hEsrc.mono hsub) (before_iff.1 hch))) i
  exact ⟨fun y hy => result.1 ⟨y, hy, hib⟩,
    fun y hy ℓ C h => result.2.1 ⟨y, hy, hib⟩ C ⟨ℓ, h⟩,
    fun x hx a ha => result.2.2 x ⟨hx, hib⟩ a ha⟩

end Consensus.Goldilocks.Compose.SourceProvenance
end
