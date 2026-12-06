module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Events
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.RoleLogs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Accountable

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

private theorem event_chains {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (Sys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (v : V) (i : Nat) (e : Valset.TestEvent V)
    (he : (AsChainShape.execution S cfg M).eligibleTest r v i e) :
    e.previous.chain = e.candidate ∧ e.current.chain = e.candidate := by
  change e ∈ (AsChainShape.engineReadouts S
    (fun n => (cfg.policies M n).toFGPolicy) V).consumed r v i at he
  cases i with
  | zero => cases he
  | succ i =>
    simp only [Valset.EngineReadouts.consumed] at he
    split at he
    · cases he
    · split at he
      · dsimp only [AsChainShape.engineReadouts] at he
        split at he
        · obtain ⟨receipt, _, rfl⟩ := he
          exact ⟨rfl, rfl⟩
        · cases he
      · cases he

/-- Consumed test pairs are bound and name the installed roles of their exact
decoded predecessor on valid collision-free executions. -/
theorem tests_coverage_clean (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (hC : K.advertisement V = some C)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports)
    (r : (Sys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (a b : Valset.Source V)
    (hab : (a, b) ∈ (AsChainShape.interface S (cfg.policies M)).tests r v i) :
    let I := AsChainShape.interface S (cfg.policies M)
    Valset.Bound M I r a ∧ Valset.Bound M I r b ∧ a.chain = b.chain ∧
      a.log = (M.installedPair (I.commitLog r a.chain.dropLast)).previous ∧
      b.log = (M.installedPair (I.commitLog r a.chain.dropLast)).current := by
  obtain ⟨e, he, eq⟩ := hab
  cases eq
  have bounds := Binding.event_bounds S A V cfg C K hC M hM r v i e ⟨hv, hcol⟩ he
  obtain ⟨binding⟩ := K.serviceBinding V C hC M hM
  have roles := Binding.event_installed_logs S cfg M (C.serves M hM) K.service binding
    r v i e he
  have predecessor := Binding.event_predecessor_log S cfg M r hv hcol v i e he
  have chains := event_chains S cfg M r v i e he
  refine ⟨bounds.1, bounds.2, ?_, ?_, ?_⟩
  · exact chains.1.trans chains.2.symm
  · rw [chains.1, ← predecessor]
    exact roles.1
  · rw [chains.1, ← predecessor]
    exact roles.2

/-- Installed governing snapshots are captured on the node's exact stored
ancestry and bound at every bounded honest cut of a clean execution. -/
theorem governing_bounds_clean (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (hC : K.advertisement V = some C)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports)
    (r : (Sys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    (s : Valset.Source V)
    (hs : s ∈ (AsChainShape.interface S (cfg.policies M)).governing r v i) :
    Valset.Bound M (AsChainShape.interface S (cfg.policies M)) r s := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  simp only [AsChainShape.interface, AsChainShape.governing, dite_eq_left hn] at hs
  obtain ⟨p, hp, rfl⟩ := hs
  apply stored_source_bound S cfg C A K hC M hM r hn hv hcol v i hi hh
  have hr := Store.chains_replay
    (Simulation.engine_reachable S (fun n => (cfg.policies M n).toFGPolicy) r.2 hn v i)
  rcases hp with rfl | rfl
  · exact (replay_captured _ (hr _)).1
  · exact (replay_captured _ (hr _)).2.1

/-- Read-path captures use the exact local stored history on clean executions. -/
theorem read_bounds_clean (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (hC : K.advertisement V = some C)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports)
    (r : (Sys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    (g : Out) (s : Valset.Source V)
    (hs : (AsChainShape.interface S (cfg.policies M)).onReadPath r g v i s) :
    Valset.Bound M (AsChainShape.interface S (cfg.policies M)) r s := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let P := fun n => (cfg.policies M n).toFGPolicy
  obtain ⟨B, _, _, read⟩ := Binding.read_stored S P r hn g v i
  have resolved := Binding.resolve_stored S (cfg.policies M) r hn hv hcol v i hi hh B.root
  simp only [AsChainShape.interface, AsChainShape.onReadPath, dite_eq_left hn] at hs
  obtain ⟨chain, hc, p, rfl, hp⟩ := hs
  rw [read, resolved] at hc
  cases Option.some.inj hc
  apply stored_source_bound S cfg C A K hC M hM r hn hv hcol v i hi hh B.root p
  rcases hp with seed | ⟨j, c, votes, candidate, counted, uses⟩
  · exact Or.inl (Or.inl seed)
  · have captures := countedAt_snapshots _ counted
    rcases uses with rfl | rfl
    · exact captures.2.2.1
    · exact captures.2.2.2.1

end Consensus.Goldilocks.Dynasty
end
