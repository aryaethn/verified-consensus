module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected quorum facts under a pair budget

The outage rows read a held certificate only through one honest signer
(`cache_honest`). One honest signer in a dual quorum needs one installed member that is
not two-thirds faulty, the pair budget's bound, and no shared snapshot between
certificates. The live clauses (`honest_supply`, `compat`, `share`) are not charged:
their budget is empty, so they hold vacuously. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open ProtocolBlocks

section PairFacts
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {S : Setup} {P : ∀ n, Valset.FGPolicy n}
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)

/-- Some installed member is less than two-thirds faulty at `t`. -/
def selectedPairBudget (pair : InstalledPair (Fintype.card V)) (t : Time) : Prop :=
  Valset.Below pair.1.weights ((rho.faultyAt t).map rho.key.symm.toEmbedding) (2 / 3) ∨
    Valset.Below pair.2.weights ((rho.faultyAt t).map rho.key.symm.toEmbedding) (2 / 3)

omit [DecidableEq V] in
theorem selectedPairBudget_iff (pair : InstalledPair (Fintype.card V)) (t : Time) :
    selectedPairBudget rho pair t ↔
      Valset.Below pair.1.weights ((rho.faultyAt t).map rho.key.symm.toEmbedding) (2 / 3) ∨
        Valset.Below pair.2.weights ((rho.faultyAt t).map rho.key.symm.toEmbedding) (2 / 3) :=
  Iff.rfl

omit [DecidableEq V] in
private theorem below_two_thirds_mono {n : Nat} {w : Weight (Fin n)} {F F' : Finset (Fin n)}
    (h : F' ⊆ F) (hf : Valset.Below w F (2 / 3)) : Valset.Below w F' (2 / 3) := by
  refine ⟨hf.1, lt_of_le_of_lt ?_ hf.2⟩
  exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

omit [DecidableEq V] in
theorem selectedPairBudget_mono {pair : InstalledPair (Fintype.card V)} {t u : Time}
    (hb : selectedPairBudget rho pair t) (hut : u ≤ t) : selectedPairBudget rho pair u := by
  have hs : (rho.faultyAt u).map rho.key.symm.toEmbedding ⊆
      (rho.faultyAt t).map rho.key.symm.toEmbedding :=
    Finset.map_subset_map.mpr (rho.faultyAt_mono hut)
  rcases hb with h | h
  · exact Or.inl (below_two_thirds_mono hs h)
  · exact Or.inr (below_two_thirds_mono hs h)

omit [DecidableEq V] in
/-- A quorum of a snapshot is not inside a set below two thirds of its weight. -/
private theorem quorum_not_below {n : Nat} (p : Snapshot (Fin n)) {Q F : Finset (Fin n)}
    (hq : Dynasty.quorum p Q) (hf : Valset.Below p.weights F (2 / 3)) : ∃ v ∈ Q, v ∉ F := by
  by_contra hn
  push Not at hn
  have hle : mass p.weights Q ≤ mass p.weights F :=
    Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => Nat.zero_le _)
  have hq2 : (2 : ℚ) * total p.weights ≤ 3 * mass p.weights Q := by exact_mod_cast hq.2
  have hle' : (mass p.weights Q : ℚ) ≤ mass p.weights F := by exact_mod_cast hle
  have := hf.2
  linarith

omit [DecidableEq V] in
/-- **One honest signer in a dual quorum** under the pair budget. -/
theorem selectedPairBudget_honest {pair : InstalledPair (Fintype.card V)} {t : Time}
    {Q : Finset (Fin (Fintype.card V))}
    (hq : ((QuorumFamily.installed (Fintype.card V)).model pair).Q Q)
    (hb : selectedPairBudget rho pair t) : ∃ v ∈ Q, rho.key v ∉ rho.faultyAt t := by
  have hq' : Dynasty.dualQuorum
      (⟨0, 0, pair.1, pair.2, pair.2, ()⟩ : Dynasty.Cfg (Fintype.card V) Unit) Q := by
    rw [← QuorumFamily.installed_quorum]
    exact hq
  have key : ∀ p : Snapshot (Fin (Fintype.card V)), Dynasty.quorum p Q →
      Valset.Below p.weights ((rho.faultyAt t).map rho.key.symm.toEmbedding) (2 / 3) →
      ∃ v ∈ Q, rho.key v ∉ rho.faultyAt t := by
    intro p hp hf
    obtain ⟨v, hv, hvF⟩ := quorum_not_below p hp hf
    exact ⟨v, hv, fun h => hvF (Finset.mem_map.mpr ⟨rho.key v, h, by simp⟩)⟩
  rcases hb with h | h
  · exact key pair.1 hq'.1 h
  · exact key pair.2 hq'.2 h

end PairFacts

/-- **Native selected-quorum facts under a pair budget.** Certificates are the actual held
counting events; the cache budget is the pair budget; the live budget is empty, so honest
supply, compatibility and signer sharing are not claimed. No observation budget is used. -/
noncomputable def pairSelectedQuorumFacts
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) :
    Generic.SelectedQuorumFacts (QuorumFamily.installed (Fintype.card V))
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {v | run.2.key v ∉ run.2.faultyAt t}) := by
  classical
  let policy := fun n => (P n).toFGPolicy
  exact {
    H_antitone := fun t u h v hv hf => hv (run.2.faultyAt_mono h hf)
    Counted := fun y i => HeldCounted AsChainShape.encodeAC
      ((Simulation.nativeTrace S policy run.2 hn).state y i).fg
    CacheBudget := selectedPairBudget run.2
    LiveBudget := fun _ _ => False
    cache_mono := fun _ _ _ hb ht => selectedPairBudget_mono run.2 hb ht
    live_mono := fun _ _ _ hb _ => hb
    counted_quorum := fun y i _ _ _ _ hc => heldCounted_quorum
      (Simulation.nativeTrace_store_reachable S policy run.2 hn y i) hc
    cache_quorum := fun y i _ _ _ _ X hX => projected_cache_quorum S policy run.2 hn y i hX
    cache_honest := fun y i _ _ _ _ _ hc hb => selectedPairBudget_honest run.2
      (heldCounted_quorum (Simulation.nativeTrace_store_reachable S policy run.2 hn y i) hc) hb
    honest_supply := fun _ _ hb => hb.elim
    compat := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb _ => hb.elim
    share := fun _ _ _ _ _ _ hb _ _ _ => hb.elim }

theorem pairSelectedQuorumFacts_counted_iff
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (y : Fin (Fintype.card V)) (i : Nat) (pair : InstalledPair (Fintype.card V))
    (Q : Finset (Fin (Fintype.card V))) (root j : Nat) :
    (pairSelectedQuorumFacts S P run hn).Counted y i pair Q root j ↔
      HeldCounted AsChainShape.encodeAC
        ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg
        pair Q root j := by rfl

theorem pairSelectedQuorumFacts_cacheBudget_iff
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (pair : InstalledPair (Fintype.card V)) (t : Time) :
    (pairSelectedQuorumFacts S P run hn).CacheBudget pair t ↔
      selectedPairBudget run.2 pair t := by rfl

end Consensus.Goldilocks.Dynasty
end
