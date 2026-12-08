module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftReplay
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

/-! # Honest rows from native ancestor replay

An actual increase above a held ancestor's entry retains a payload row naming
that entry, with signer honesty charged at the run horizon.
-/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open ProtocolBlocks

set_option backward.isDefEq.respectTransparency false in
/-- Native replay and the horizon budget supply an actual honest held row,
without an assumed row-existence or terminal post-state budget. -/
theorem native_left_honest_row {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time) (ht : 0 ≤ t)
    (hk : ∀ q < k, (Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {E C : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hC : C ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree)
    (hEC : ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.Anc E C)
    (hlt : (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).h <
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ C.root).h) :
    ∃ W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree,
      ∃ att ∈ W.fgView.atts, run.2.key att.val ∉ run.2.faultyAt run.2.horizon ∧
        att.h =
          (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).h ∧
        att.T =
          (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).Th := by
  obtain ⟨chain, pre, sc, se, hc, hp, he, hvc, hve, held, budget⟩ :=
    native_left_replay S P run hn hv hb y k t ht hk hy hC hEC
  let exe := FGExecution.dynasty
    { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)).toFGPolicy }
  obtain ⟨b, hb, att, ha, hav, hah, haT⟩ :=
    Generic.honest_row_of_left_replay_with exe
      {v | run.2.key v ∉ run.2.faultyAt run.2.horizon} hc hp he budget
      (by rw [hve, hvc]; exact hlt)
  obtain ⟨W, hW, rfl⟩ := held b hb
  exact ⟨W, hW, att, ha, hav, hve ▸ hah, hve ▸ haT⟩

set_option backward.isDefEq.respectTransparency false in
/-- A non-genesis native cache retains an attestation by a signer honest
through the run horizon. Honesty is charged to its actual consumed pair. -/
theorem native_cache_honest_row {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time) (ht : 0 ≤ t)
    (hk : ∀ q < k, (Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {X : (goldilocksNode (S.params (Model.pubOf run.1) hn)).Blk}
    (hX : X ∈ ({((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.J,
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.F} : Set _))
    (hng : X.root ≠ S.genesisRoot) :
    ∃ Z ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree,
      ∃ att ∈ Z.fgPayload, run.2.key att.val ∉ run.2.faultyAt run.2.horizon ∧
        att.T = X.root := by
  classical
  obtain ⟨pair, Q, j, cert, held⟩ :=
    (projected_cache_quorum S (fun n => (P n).toFGPolicy) run.2 hn y k hX).resolve_left hng
  have budget := native_heldCounted_budget S P run hn hv hb y k t ht hk hy cert
  have quorum := heldCounted_quorum
    (Simulation.nativeTrace_store_reachable S (fun n => (P n).toFGPolicy) run.2 hn y k) cert
  let F := (run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding
  let model := (QuorumFamily.installed (Fintype.card V)).model pair
  obtain ⟨v, hvm, hvF⟩ := model.share F Q (Finset.univ \ F) budget quorum
    (model.honest F budget)
  obtain ⟨Z, hZ, att, ha, hav, haT⟩ := held v (Finset.mem_inter.mp hvm).1
  refine ⟨Z, hZ, att, ha, ?_, haT⟩
  rw [hav]
  intro hf
  exact hvF (Finset.mem_map.mpr ⟨run.2.key v, hf, by simp⟩)

end Consensus.Goldilocks.Dynasty

end
