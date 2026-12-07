module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}

/-- Only the origins supporting live held locks need comparison with the target.
The observation clock and veto clock may differ. -/
theorem target_not_vetoed_of_live_lock_origins
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hb : tr.time i ≤ b) {B : (goldilocksNode sp).Blk} (hB : B ∈ ell.frame.tree)
    (t : Time)
    (hlocks : ∀ l ∈ (tr.state y i).ac.locks,
      ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block ∧ OnOriginChainWithin tr H L b)
    (hcomp : ∀ l ∈ (tr.state y i).ac.locks, l.LiveAt sp t →
      ∀ L ∈ (tr.state y i).fg.tree, L.root = l.block →
        OnOriginChainWithin tr H L b → Compatible (tr.HonestBlocksAt H) B L) :
    ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ell.frame t B := by
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => run.time_mono hk.le
  have ht := run.time_nonneg i
  have hf := frame_of_projAC_at run hy hc
  have hPhi : FrameOK ell.frame := hf ▸ store.frameOK y i _ ht hb hi hy
  have sub : ell.frame.tree ⊆ tr.HonestBlocksAt H := by
    rw [hf]
    exact fun _ h => ⟨y, i, tr.time i, ht, hi, hy, h.1⟩
  apply AC.not_conflictsWithLock_of_forall
  intro X hX
  obtain ⟨l, hl, C, hC, hCr, hlive, rfl⟩ := AC.mem_liveLockBlocks hPhi hX
  obtain ⟨L, hL, hLr, hchain⟩ := hlocks l hl
  have hLC : L = C := hU.1
    ⟨y, i, tr.time i, ht, hi, hy, hL⟩ (sub hC) (hLr.trans hCr.symm)
  have hBC := hcomp l hl hlive L hL hLr hchain
  rw [hLC] at hBC
  obtain ⟨hXt, hXC⟩ := AC.viableAncestor_anc hPhi hC
  have hBX : Compatible (tr.HonestBlocksAt H) B (ell.frame.viableAncestor C) := by
    rcases hBC with h | h
    · exact AC.anc_total hU h (hXC.mono sub)
    · exact Or.inr ((hXC.mono sub).trans h)
  exact hBX.imp
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi sub hB h hXt)
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi sub hXt h hB)

/-- Historical locks suffice for the veto check at a selected honest call. -/
theorem origin_not_conflicts_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ℓ)
    (hb : tr.time i ≤ b) {C : (goldilocksNode sp).Blk} {s : Nat}
    (hCo : OriginWithin tr H C s b) (hCt : C ∈ ℓ.frame.tree) (t : Time) :
    ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ℓ.frame t C := by
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => run.time_mono hk.le
  have ht := run.time_nonneg i
  have hf := frame_of_projAC_at run hy hc
  have sub : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
    rw [hf]
    exact fun _ h => ⟨y, i, tr.time i, ht, hi, hy, h.1⟩
  have gen {B : (goldilocksNode sp).Blk} (hB : B ∈ ℓ.frame.tree) :=
    genesis_anc_at store ht hb hi hy ((hf ▸ hB).1)
  apply target_not_vetoed_of_live_lock_origins run hU store hy hc hb hCt t
    (hinv.locks y i _ ht hi hb hy)
  intro l hl _ L hL hLr hchain
  have hLU : L ∈ tr.HonestBlocksAt H := ⟨y, i, tr.time i, ht, hi, hy, hL⟩
  exact chain_compatible hU hinv.origins_compatible (sub hCt) hLU
    (gen hCt).1 (gen hCt).2 (genesis_anc_at store ht hb hi hy hL).2
    (Or.inr ⟨C, s, hCo, .refl⟩) (onOriginChainWithin_iff.mp hchain)

/-- A selected update's result is an origin at that same cut, so its locks cannot veto it. -/
theorem result_not_vetoed_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i s : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y i s ℓ)
    (hb : tr.time i ≤ b) {C : (goldilocksNode sp).Blk}
    (hC : AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some C) :
    ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ℓ.frame (tr.time i) C := by
  have hCo : OriginWithin tr H C s b := originWithin_iff.mpr
    ⟨y, i, _, hy, hb, Or.inl ⟨ℓ, hu, by rw [projAC_state_at run hy]; exact hC, rfl⟩⟩
  exact origin_not_conflicts_at run hU store hinv hy hu.1 hb hCo (AC.deepest_mem hC).1.1 _

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
