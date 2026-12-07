module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Facts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components

public section

/-! # Prefix transport independent of the selected execution law -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State} {d b : Time}

theorem mem_honestBlocksAt
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {B : (goldilocksNode sp).Blk} (hB : B ∈ (tr.state y i).fg.tree) :
    B ∈ tr.HonestBlocksAt H :=
  ⟨y, i, tr.time i, run.time_nonneg i, fun _ hk => run.time_mono hk.le, hy, hB⟩

theorem upTo_subset
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hd : 0 ≤ d) : (tr.upTo d).HonestBlocks (H d) ⊆ tr.HonestBlocksAt H :=
  RunTrace.honestBlocks_upTo_subset run.time_mono hd

/-- Bounded store geometry transports ancestry below a block of the retained prefix.
The original historical universe remains the source of the ancestry. -/
theorem anc_upTo_of_right
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (store : Generic.HeldStoreGeometry b tr H) (hd : 0 ≤ d) (hdb : d ≤ b)
    {B C : (goldilocksNode sp).Blk}
    (hC : C ∈ (tr.upTo d).HonestBlocks (H d))
    (h : Anc (tr.HonestBlocksAt H) B C) :
    Anc ((tr.upTo d).HonestBlocks (H d)) B C := by
  obtain ⟨y, hy, i, hC⟩ := hC
  obtain ⟨j, _, hj, hs⟩ := Trace.upTo_state_exists tr run.time_mono y i
  rw [hs] at hC
  exact (store.lift_anc y j d hd hdb hj hy B C h hC).mono
    (fun X hX => ⟨y, hy, i, by rwa [hs]⟩)

/-- Selected labels do not change the frame used by an honest AC cut. -/
theorem frame_of_projAC_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ℓ) :
    ℓ.frame = Node.frame (tr.state y i) :=
  (run.cutLaw y i _ (projAC_callAt.mp hc) hy).1

theorem projAC_state_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) :
    tr.projAC.state y i = (tr.state y i).ac := by
  have h := projAC_stateWith (run.upTo (run.time_nonneg i)).toLocalRun hy i
  rwa [RunTrace.upTo_projAC,
    Trace.upTo_state tr.projAC y (fun _ hk => run.time_mono hk.le),
    RunTrace.upTo_state_of_le run.time_mono le_rfl] at h

theorem mem_upTo_of_frame
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H d) (hkd : tr.time k ≤ d)
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y k ℓ)
    {B : (goldilocksNode sp).Blk} (hB : B ∈ ℓ.frame.tree) :
    B ∈ (tr.upTo d).HonestBlocks (H d) := by
  rw [frame_of_projAC_at run (run.antitone hkd hy) hc] at hB
  exact ⟨y, hy, k, by rw [RunTrace.upTo_state_of_le run.time_mono hkd]; exact hB.1⟩

theorem genesis_anc_at
    (store : Generic.HeldStoreGeometry b tr H)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {B : (goldilocksNode sp).Blk} (hB : B ∈ (tr.state y i).fg.tree) :
    sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H ∧
      Anc (tr.HonestBlocksAt H)
        (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B := by
  have hg := store.genesis y i t ht htb hi hy
  have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, t, ht, hi, hy, h⟩
  exact ⟨hsub hg.1, (hg.2.2.2.2 B hB).mono hsub⟩

theorem compatible_upTo
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (store : Generic.HeldStoreGeometry b tr H) (hd : 0 ≤ d) (hdb : d ≤ b)
    {B C : (goldilocksNode sp).Blk}
    (hB : B ∈ (tr.upTo d).HonestBlocks (H d))
    (hC : C ∈ (tr.upTo d).HonestBlocks (H d))
    (h : Compatible (tr.HonestBlocksAt H) B C) :
    Compatible ((tr.upTo d).HonestBlocks (H d)) B C :=
  h.imp (anc_upTo_of_right run store hd hdb hC)
    (anc_upTo_of_right run store hd hdb hB)

theorem mayVote_upTo
    (hmono : Monotone tr.time) {y : Fin sp.n} {s : Nat}
    (hmv : ∀ i, (∀ k < i, tr.time k ≤ d) → (tr.state y i).ac.mayVote s = true) :
    ∀ i, ((tr.upTo d).state y i).ac.mayVote s = true := fun i => by
  obtain ⟨i₀, -, hb, h⟩ := Trace.upTo_state_exists tr hmono y i
  rw [h]
  exact hmv i₀ hb

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
