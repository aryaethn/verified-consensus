module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Reads
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Governing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Metadata
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Run.Coverage

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- The installed pair always supplies a governing source, including at genesis. -/
theorem governing_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (v : V) (i : Nat) : ((AsChainShape.interface S P).governing r v i).Nonempty := by
  classical
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  dsimp only [AsChainShape.interface, AsChainShape.governing]
  rw [dite_eq_left hn]
  exact ⟨_, _, Or.inl rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Consumption observations and test pairs retain precisely the same receipts. -/
theorem uses_tests {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (v : V) (i : Nat) :
    ((WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).weights r v i).uses =
      (fun ab => (ab.1.snapshot, ab.2.snapshot)) ''
        (AsChainShape.interface S P).tests r v i := by
  classical
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change ((if h : 1 ≤ Fintype.card V then AsChainShape.observe
    (sp := S.params (Model.pubOf r.1) h) i
    ((r.2.stateBefore (i - 1) v).st.1 h) ((r.2.stateBefore i v).st.1 h)
    else ({ readSnapshots := fun _ => ∅, uses := ∅ } : Observations (Fin (Fintype.card V)) Out)
    ).reindex r.2.key.symm).uses = _
  rw [dite_eq_left hn]
  cases i with
  | zero => simp [Observations.reindex, AsChainShape.observe, AsChainShape.interface,
      Valset.EngineReadouts.consumed]
  | succ i =>
    dsimp only [AsChainShape.interface, Valset.EngineReadouts.consumed]
    cases he : r.2.events[i]? with
    | none =>
      have hs : r.2.stateBefore (i + 1) v = r.2.stateBefore i v := by
        simp only [Model.Run.stateBefore, List.take_add_one, he, Option.toList_none,
          List.append_nil]
      simp [Observations.reindex, AsChainShape.observe, hs]
    | some e =>
      by_cases hv : e.node = v
      · simp only [hv, ↓reduceIte, AsChainShape.engineReadouts, dite_eq_left hn]
        ext pq
        simp only [Observations.reindex, AsChainShape.observe, Nat.add_eq_zero_iff,
          Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Set.mem_image, Set.mem_ofPred_eq, AsChainShape.events,
          AsChainShape.reindexEvent, AsChainShape.testEvent, AsChainShape.reindexSource]
        aesop
      · have hs : r.2.stateBefore (i + 1) v = r.2.stateBefore i v := by
          rw [r.2.stateBefore_succ he]
          cases hevent : e <;>
            simp only [hevent, Model.Event.node] at hv <;>
            simp only [Model.Run.step, Function.update_of_ne (Ne.symm hv)]
        simp [Observations.reindex, AsChainShape.observe, hv, hs]

set_option backward.isDefEq.respectTransparency false in
/-- Every clean valid run satisfies the unchanged binding contract. -/
theorem bind_clean (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (hC : K.advertisement V = some C)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports)
    (r : (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) :
    Valset.Bind (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V) M
      (AsChainShape.interface S (cfg.policies M)) r := by
  classical
  obtain ⟨binding⟩ := K.serviceBinding V C hC M hM
  let Q := C.serves M hM
  let D := K.service
  have heq := cfg.policy_eq M
  let Q' : (cfg.policies M (Fintype.card V)).policy.Serves := heq.symm ▸ Q
  have bind : Valset.ServiceBinding (cfg.policies M (Fintype.card V)).policy Q' D := by
    have transport : ∀ (N : Valset.Policy (Valset.Slot V)) (h : N = M),
        Valset.ServiceBinding N (h.symm ▸ Q) D := by
      intro N h
      subst N
      exact binding
    exact transport _ heq
  intro v i hi hh
  refine ⟨governing_nonempty S _ r v i, ?_,
    tests_coverage_clean S A V cfg C K hC M hM r hv hcol v i,
    uses_tests S _ r v i⟩
  intro s hs
  have chain := governing_chain S _ r v i s hs
  refine ⟨governing_bounds_clean S A V cfg C K hC M hM r hv hcol v i hi hh s hs,
    ?_, chain⟩
  have logs := governing_logs_clean_all S (cfg.policies M) r hv hcol Q' D bind v i
  have member : s.log ∈ (fun s => s.log) ''
      (AsChainShape.interface S (cfg.policies M)).governing r v i := ⟨s, hs, rfl⟩
  rw [logs] at member
  change s.log ∈ M.installed _
  rw [chain]
  simpa only [heq, Set.mem_ofPred_eq] using member

end Consensus.Goldilocks.Dynasty.Binding
end
