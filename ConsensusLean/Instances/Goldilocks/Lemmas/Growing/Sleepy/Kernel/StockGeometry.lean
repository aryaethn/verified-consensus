module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Cache
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Client
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.RecordsCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Finality
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame

public section

/-! # Stock held-store geometry from reachability -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- The stock store supplies the same bounded geometry as a selected store. -/
theorem stock_geometry {sp : ACParams} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (b : Time) : Generic.HeldStoreGeometry b tr H := by
  have reach := @Healing.Growing.fg_reachable_at sp proposer dg H tr ini hrun
  have held (y : Fin sp.n) (i : Nat) (t : Time) (ht : 0 ≤ t)
      (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
      (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ hb => ⟨y, i, t, ht, hi, hy, hb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y i t ht _ hi hy
    dsimp only
    intro B W ha
    exact ⟨Healing.h_le_of_store_anc (reach ht hi hy) ha,
      Healing.Th_eq_of_anc (reach ht hi hy) ha⟩
  · intro y i t ht _ hi hy
    dsimp only
    intro B hb
    obtain ⟨c, _, _, _, hc⟩ := Store.chain_state_of_chain _ _ _ _ (reach ht hi hy) B hb
    obtain ⟨h1, _, h3, h4, h5, _⟩ := FG.chain_invariants _ _ _ hc
    exact ⟨h1, h3, h4, h5⟩
  · intro y i t ht _ hi hy
    have hr := reach ht hi hy
    refine ⟨(Store.accepted_tree _ _ _ _ hr).2.2.1, ?_, ?_, ?_,
      fun B hb => (Store.accepted_tree _ _ _ _ hr).2.2.2 B hb⟩ <;>
      rw [hr.σ_genesis] <;> rfl
  · intro y i t ht _ hi hy
    have hr := reach ht hi hy
    obtain ⟨hf, hj, hfj, hjc, hm, hmc, B, hb, hbf⟩ := Store.cache_invariants _ _ _ _ hr
    refine ⟨hf, hj, hfj, hjc, hm, hmc, ?_⟩
    by_cases hfg : (tr.state y i).fg.F = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload
    · refine ⟨_, (Store.accepted_tree _ _ _ _ hr).2.2.1, ?_, ?_⟩
      · rw [hfg]
        exact congrArg FG.ChainState.F hr.σ_genesis
      · exact (congrArg FG.ChainState.hF hr.σ_genesis) ▸ Nat.zero_le _
    refine ⟨B, hb, hbf, ?_⟩
    rcases Healing.Store.fin_pair_self_entry hr hb with ⟨_, he⟩ | ⟨E, he, her, heh, _⟩
    · exact he ▸ Nat.zero_le _
    have heq : E = (tr.state y i).fg.F :=
      (Store.accepted_tree _ _ _ _ hr).2.1.1 he hf (her.trans hbf)
    subst E
    rcases Store.J_self_entry hr with ⟨hg, hzero⟩ | ⟨hheight, _⟩
    · have hgf := (Store.accepted_tree _ _ _ _ hr).2.2.2 _ hf
      rw [← hg] at hgf
      have heq := Anc.antisymm (Store.accepted_tree _ _ _ _ hr).2.1 hfj hgf
      exact (hfg (heq.trans hg)).elim
    · exact heh ▸ (Healing.h_le_of_store_anc hr hfj).trans_eq hheight
  · intro y i t ht _ hi hy
    exact Healing.Store.hj_lt_hmax_of_reachable (reach ht hi hy)
  · intro y i t ht _ hi hy
    exact Store.J_self_entry (reach ht hi hy)
  · intro y i t ht _ hi hy
    dsimp only
    intro B hb
    exact Store.entry_state_of_source _ _ _ _ (reach ht hi hy) B hb
  · intro y i t ht _ hi hy
    dsimp only
    intro C hc h h1 hle
    exact Store.entry_at_height _ _ (reach ht hi hy) hc h1 hle
  · intro y i t ht _ hi hy B W ha hw
    exact Goldilocks.Growing.LocalRun.held_anc_at hrun.toLocalRun hnc ht hi hy ha hw
  · intro y i t z k u ht _ hi hy hu _ hk hz B hb hc
    exact Healing.Store.σ_eq_of_mem (reach ht hi hy) (reach hu hk hz)
      (honest_blocks_coherent hrun hnc).1 (held y i t ht hi hy) (held z k u hu hk hz) hb hc
  · intro y i t ht _ hi hy k hki
    exact Goldilocks.Growing.LocalRun.tree_mono_at hrun.toLocalRun ht hi hy hki
  · intro y i t ht _ hi hy k hki
    exact Goldilocks.Growing.LocalRun.finalized_mono_on_prefix hrun.toLocalRun ht hy hki hi
  · intro y i t ht _ hi hy
    exact Store.frame_realization _ _ _ _ (reach ht hi hy)
  · intro y i t ht _ hi hy
    dsimp only
    intro W hw p hp
    exact Healing.Store.pending_justified (reach ht hi hy) hw p hp
  · intro y i t ht _ hi hy k hki
    exact Goldilocks.Growing.LocalRun.hj_mono_at hrun.toLocalRun ht hi hy hki
  · intro y i t ht _ hi hy
    exact Goldilocks.Growing.LocalRun.jmax_at hrun.toLocalRun ht hi hy
  · intro y i t ht _ hi hy
    dsimp only
    intro D hd
    exact Store.J_entry_hj _ _ (reach ht hi hy) hd

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
