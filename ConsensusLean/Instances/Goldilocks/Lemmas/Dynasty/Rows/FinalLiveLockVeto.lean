module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

/-- Only the origins supporting live held locks need comparison with the target. -/
theorem target_not_vetoed_of_live_lock_origins
    {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}
    (facts : Facts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hb : tr.time i ≤ b) {B : (goldilocksNode sp).Blk} (hB : B ∈ ell.frame.tree)
    (hwf : AC.LocksWF sp (tr.state y i).ac.locks)
    (hcomp : ∀ l ∈ (tr.state y i).ac.locks, sp.slot (tr.time i) ≤ l.slot + sp.k →
      ∀ L ∈ (tr.state y i).fg.tree, L.root = l.block →
        OnOriginChainWithin tr H L b → Compatible (tr.HonestBlocksAt H) B L) :
    ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ell.frame (tr.time i) B := by
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => facts.run.time_mono hk.le
  have ht := facts.run.time_nonneg i
  have hf := frame_of_projAC_at facts.run hy hc
  have hPhi : FrameOK ell.frame := hf ▸ facts.store.frameOK y i _ ht hb hi hy
  have sub : ell.frame.tree ⊆ tr.HonestBlocksAt H := by
    rw [hf]
    exact fun _ h => ⟨y, i, tr.time i, ht, hi, hy, h.1⟩
  apply AC.not_conflictsWithLock_of_forall
  intro X hX
  obtain ⟨l, hl, C, hC, hCr, hlive, rfl⟩ := AC.mem_liveLockBlocks_of_wf hPhi hwf hX
  obtain ⟨L, hL, hLr, hchain⟩ := held_locks_on_chain facts ht hb hi hy hl
  have hLC : L = C := facts.coherent.1
    ⟨y, i, tr.time i, ht, hi, hy, hL⟩ (sub hC) (hLr.trans hCr.symm)
  have hBC := hcomp l hl hlive L hL hLr hchain
  rw [hLC] at hBC
  obtain ⟨hXt, hXC⟩ := AC.viableAncestor_anc hPhi hC
  have hBX : Compatible (tr.HonestBlocksAt H) B (ell.frame.viableAncestor C) := by
    rcases hBC with h | h
    · exact AC.anc_total facts.coherent h (hXC.mono sub)
    · exact Or.inr ((hXC.mono sub).trans h)
  exact hBX.imp
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U facts.coherent hPhi sub hB h hXt)
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U facts.coherent hPhi sub hXt h hB)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- Native primitive facts discharge provenance and lock expiry; warm comparison
is needed only for the live held locks, not for all historical origins. -/
theorem final_no_veto_of_live_lock_compatibility (Q : FinalQueryAt S A V cfg M)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    {ell : ACLabel (goldilocksNode Q.params)} (hc : Q.trace.projAC.CallAt y i ell)
    (hb : Q.trace.time i ≤ Q.deadline) {B : Blk Q.params} (hB : B ∈ ell.frame.tree)
    (hcomp : ∀ l ∈ (Q.trace.state y i).ac.locks,
      Q.params.slot (Q.trace.time i) ≤ l.slot + Q.params.k →
      ∀ L ∈ (Q.trace.state y i).fg.tree, L.root = l.block →
        Compose.Growing.OnOriginChainWithin Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) L Q.run.2.horizon →
        Compatible (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B L) :
    ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state y i).locks ell.frame
      (Q.trace.time i) B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have facts := native_sleepy_facts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg i)
  have hwf := AC.locksWF_state hr hac.vstart hy i
  rw [Trace.upTo_state Q.trace.projAC y (fun k hk => hac.localRun.time_mono hk.le)] at hwf
  have hstate := Compose.Growing.SleepyKernel.projAC_state_at facts.run hy
  rw [hstate] at hwf ⊢
  exact Compose.Growing.SleepyKernel.target_not_vetoed_of_live_lock_origins facts hy hc
    (hb.trans Q.deadline_bounded) hB hwf hcomp

end Consensus.Goldilocks.Dynasty.FinalProgress

end
