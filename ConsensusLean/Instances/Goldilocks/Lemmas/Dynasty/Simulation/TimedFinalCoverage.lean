module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CacheAdoption
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.SelectedAnchorStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Three actual selected anchor steps give replay finality coverage at any
honest native holder of the last anchor. Each step's two observations retain
their own honesty time; no stock handler execution is used. -/
theorem native_anchor_window_coverage (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {B : Fin 4 → Blk (S.params (pubOf E) hn)}
    {y : Fin (Fintype.card V)} {k : Nat} {t : Time}
    (ht : 0 ≤ t) (hprefix : ∀ q < k, (projectedTrace S P rho hn).time q ≤ t)
    (hy : rho.key y ∉ rho.faultyAt t)
    (hB : B 3 ∈ ((nativeTrace S P rho hn).state y k).fg.tree)
    (hchain : ∀ a, Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t})) (B a) (B 3))
    (hsteps : ∀ a : Fin 3, Obligations.Growing.AnchorStepAt
      (projectedTrace S P rho hn) (fun t => {z | rho.key z ∉ rho.faultyAt t})
      (B a.castSucc) (B a.succ))
    (hspan : (B 3).slot ≤ (B 0).slot + S.δt) :
    ∃ F, ((nativeTrace S P rho hn).state y k).fg.blocks
        (((nativeTrace S P rho hn).state y k).fg.σ (B 3).root).F = some F ∧
      Anc ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) (B 0) F := by
  let tr := projectedTrace S P rho hn
  let U := tr.HonestBlocksAt (fun t => {z | rho.key z ∉ rho.faultyAt t})
  let st := ((nativeTrace S P rho hn).state y k).fg
  have hr := nativeTrace_store_reachable S P rho hn y k
  have coh := projectedTrace_honest_blocks_coherent S P rho hn hv hcol
  have sub : st.toStore.tree ⊆ U := by
    intro C hC
    refine ⟨y, k, t, ht, hprefix, hy, ?_⟩
    rw [projectedTrace_state, project_eq]
    exact hC
  have hanc : ∀ a, st.toStore.Anc (B a) (B 3) := fun a =>
    store_lift_ancestry hr sub coh.1 (hchain a) hB
  have hmem : ∀ a, B a ∈ st.toStore.tree := by
    intro a
    by_cases he : B a = B 3
    · exact he ▸ hB
    · exact (Anc.mem (hanc a) he).1
  have hs : ∀ a : Fin 3, (st.σ (B a.castSucc).root).h + 1 ≤
      (st.σ (B a.succ).root).h := by
    intro a
    obtain ⟨z, i, j, hzi, hzj, hBi, hBj, hh⟩ :=
      Obligations.Growing.anchorStepAt_iff.mp (hsteps a)
    have shared {l : Nat} {C : Blk (S.params (pubOf E) hn)}
        (hz : rho.key z ∉ rho.faultyAt (tr.time l))
        (hC : C ∈ (tr.state z l).fg.tree) (hC' : C ∈ st.toStore.tree) :
        st.σ C.root = (tr.state z l).fg.σ C.root := by
      have hsub : ((nativeTrace S P rho hn).state z l).fg.toStore.tree ⊆ U := by
        intro X hX
        refine ⟨z, l, tr.time l, projectedTrace_time_nonneg S P rho hn hv l,
          fun q hq => projectedTrace_time_mono S P rho hn hv hq.le, hz, ?_⟩
        rw [projectedTrace_state, project_eq]
        exact hX
      rw [projectedTrace_state, project_eq] at hC ⊢
      exact congrArg ChainState.toChainState (stores_shared_state hr
        (nativeTrace_store_reachable S P rho hn z l)
        (coh.1.mono (Set.union_subset sub hsub)) hC' hC)
    rw [shared hzi hBi (hmem _), shared hzj hBj (hmem _)]
    exact hh
  have h0 : (st.σ (B 0).root).h + 1 ≤ (st.σ (B 1).root).h := hs 0
  have h1 : (st.σ (B 1).root).h + 1 ≤ (st.σ (B 2).root).h := hs 1
  have h2 : (st.σ (B 2).root).h + 1 ≤ (st.σ (B 3).root).h := hs 2
  have advance : (st.σ (B 0).root).h + 3 ≤ (st.σ (B 3).root).h := by omega
  obtain ⟨F, hF, ha⟩ := (store_execution hr).coverage_of_anchor_window
    (fun _ _ hY hZ hp => store_execution_step hr hY hZ hp)
    (coh.mono sub) (Store.tree_coherent hr).2.2 hB (hanc 0) advance hspan
  exact ⟨F, hF, ha.mono sub⟩

/-- Selected anchor coverage reaches the actual reader cache once native
admission of the last carrier is supplied under finalized ancestry. This
keeps processing, admission and cache adoption as distinct obligations. -/
theorem native_anchor_reader_cache_covers
    (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    {B : Fin 4 → Blk (S.params (pubOf run.1) hn)}
    {x y : Fin (Fintype.card V)} {i j : Nat} {t : Time}
    (ht : 0 ≤ t)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hx : run.2.key x ∉ run.2.faultyAt t)
    (hj : ∀ q < j, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    (hB : B 3 ∈ ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.tree)
    (hchain : ∀ a, Anc
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {z | run.2.key z ∉ run.2.faultyAt t})) (B a) (B 3))
    (hsteps : ∀ a : Fin 3, Obligations.Growing.AnchorStepAt
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {z | run.2.key z ∉ run.2.faultyAt t}) (B a.castSucc) (B a.succ))
    (hspan : (B 3).slot ≤ (B 0).slot + S.δt)
    (hacc : Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {z | run.2.key z ∉ run.2.faultyAt t}))
      ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.F (B 3) →
      ∃ k < j, (nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).CallAt y k
        (.fg (.block (B 3) true))) :
    Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {z | run.2.key z ∉ run.2.faultyAt t})) (B 0)
      ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y j).fg.F := by
  obtain ⟨F, hF, ha⟩ := native_anchor_window_coverage S
    (fun n => (P n).toFGPolicy) run.2 hn hv hcol ht hi hx hB hchain hsteps hspan
  have hr := nativeTrace_store_reachable S (fun n => (P n).toFGPolicy) run.2 hn x i
  have root := Store.root_eq_key hr hF
  have held : F ∈ ((nativeTrace S (fun n => (P n).toFGPolicy)
      run.2 hn).state x i).fg.tree := by
    change ((nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state x i).fg.blocks
      F.root = some F
    rwa [root]
  exact native_reader_cache_covers S P run hn hv hcol hb x y i j t ht hi hx hj hy
    hB held root ha hacc

end Consensus.Goldilocks.Dynasty.Simulation

end
