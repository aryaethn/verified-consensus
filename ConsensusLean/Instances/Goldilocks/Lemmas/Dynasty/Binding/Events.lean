module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Source
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

private theorem test_verdict (gp : FGParams) {s : ChainState gp.n gp.registry.App}
    {B : FGBlock gp.n} {test : QuorumTest gp.n}
    (ht : test ∈ transitionTests gp s B) :
    test.passed = true ↔ quorum test.previous test.signers ∧ quorum test.current test.signers := by
  classical
  unfold transitionTests at ht
  split at ht
  · simp only [List.mem_append, List.mem_singleton, List.mem_map] at ht
    rcases ht with (⟨p, _, rfl⟩ | rfl) | ht
    · exact decide_eq_true_iff
    · exact decide_eq_true_iff
    · split at ht
      · cases ht
      · simp only [List.mem_singleton] at ht
        subst test
        exact decide_eq_true_iff
  · cases ht

private theorem receipt_verdict {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} {receipt : AsChainShape.Receipt sp R}
    (ho : AsChainShape.ReceiptOrigin (binding := binding) receipt) :
    receipt.test.passed = true ↔
      quorum receipt.test.previous receipt.test.signers ∧
      quorum receipt.test.current receipt.test.signers := by
  obtain ⟨st, B, hs, hr⟩ := (AsChainShape.receiptOrigin_iff receipt).mp ho
  have ht := (AsChainShape.mem_receipts st B hr).2.2
  have timely : ¬ sp.toParams.slotOf st.envelope.now < B.slot := by
    intro h
    unfold Node.blockTests at ht
    rw [ite_eq_left h] at ht
    cases ht
  obtain ⟨next, hn⟩ := AsChainShape.test_admission st B ht
  obtain ⟨pr, _, hp, _⟩ := Store.onBlock_eq_some hn
  rw [AsChainShape.blockTests_of_admitted st.node st.envelope.now B timely hn, hp] at ht
  exact test_verdict _ ht

theorem event_verdict {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (v : V) (i : Nat) (e : Valset.TestEvent V)
    (he : (AsChainShape.execution S cfg M).eligibleTest r v i e) :
    e.passed = true ↔
      (0 < total e.previous.snapshot.weights ∧
        2 * total e.previous.snapshot.weights ≤ 3 * mass e.previous.snapshot.weights e.signers) ∧
      (0 < total e.current.snapshot.weights ∧
        2 * total e.current.snapshot.weights ≤ 3 * mass e.current.snapshot.weights e.signers) := by
  classical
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
        · rename_i hn
          obtain ⟨receipt, hr, rfl⟩ := he
          have result := receipt_verdict (Simulation.consumed_origin S
            (fun n => (cfg.policies M n).toFGPolicy) r.2 hn v (i + 1) receipt
            (List.mem_of_mem_drop hr))
          simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
            AsChainShape.reindexSource, AsChainShape.source, Snapshot.reindex,
            quorum, Valset.pull, total, mass, Finset.sum_map, Equiv.toEmbedding_apply,
            Equiv.symm_apply_apply, Equiv.sum_comp] using result
        · cases he
      · cases he

set_option backward.isDefEq.respectTransparency false in
theorem event_candidate {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (e : Valset.TestEvent V)
    (he : (AsChainShape.execution S cfg M).eligibleTest r v i e) :
    e.previous.chain = e.candidate ∧ e.current.chain = e.candidate ∧
      (∀ root ∈ e.candidate, (AsChainShape.execution S cfg M).actualBlock r root) ∧
      (∀ pair ∈ e.candidate.zip e.candidate.tail,
        (AsChainShape.decoder S (cfg.policies M) r).parent pair.2 = pair.1) := by
  classical
  change e ∈ (AsChainShape.engineReadouts S
    (fun n => (cfg.policies M n).toFGPolicy) V).consumed r v i at he
  cases i with
  | zero => cases he
  | succ i =>
    simp only [Valset.EngineReadouts.consumed] at he
    split at he
    · cases he
    · rename_i event hevent
      split at he
      · rename_i hnode
        dsimp only [AsChainShape.engineReadouts] at he
        split at he
        · rename_i hn
          obtain ⟨receipt, hr, rfl⟩ := he
          have hi : i + 1 ≤ r.2.events.length := by
            have := (List.getElem?_eq_some_iff.mp hevent).1
            omega
          have hh : r.2.point.HonestAt v (r.2.cutTime (i + 1)) := by
            have h := hv.honest_only event (List.mem_of_getElem? hevent)
            change v ∉ r.2.faultyAt _
            simpa only [Model.Run.cutTime, hevent, hnode] using h
          have facts := AsChainShape.receipt_origin_facts (Simulation.consumed_origin S
            (fun n => (cfg.policies M n).toFGPolicy) r.2 hn v (i + 1) receipt
            (List.mem_of_mem_drop hr))
          have held := Simulation.consumed_candidate_held S
            (fun n => (cfg.policies M n).toFGPolicy) r.2 hn v (i + 1) receipt
            (List.mem_of_mem_drop hr)
          have fields : ∀ b ∈ receipt.candidate,
              (AsChainShape.decoder S (cfg.policies M) r).parent b.root = b.parent := by
            intro b hb
            obtain ⟨B, hB, rfl⟩ := held b hb
            exact (decoder_fields S (cfg.policies M) r hn hv hcol v (i + 1) hi hh hB).2.2
          refine ⟨rfl, rfl, ?_, ?_⟩
          · intro root hm
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
            obtain ⟨B, hB, eq⟩ := held b hb
            have block := heldBlock_eq S (fun n => (cfg.policies M n).toFGPolicy) r hn
              hv hcol v (i + 1) hi hh hB
            have rootid : B.root = b.root := congrArg (·.root) eq
            refine ⟨hn, ?_, facts.2.2.2.2.2.2.2.2 b hb⟩
            change (AsChainShape.heldBlock S _ r hn b.root).isSome
            rw [← rootid, block]; rfl
          · have aux : ∀ (c : List (FGBlock (Fintype.card V))) root,
                ParentLinked root c →
                (∀ b ∈ c, (AsChainShape.decoder S (cfg.policies M) r).parent b.root = b.parent) →
                ∀ pair ∈ (c.map (·.root)).zip (c.map (·.root)).tail,
                  (AsChainShape.decoder S (cfg.policies M) r).parent pair.2 = pair.1 := by
              intro c
              induction c with
              | nil => simp
              | cons X rest ih =>
                intro root hl hp pair hm
                cases rest with
                | nil => simp at hm
                | cons Y tail =>
                  simp only [List.map_cons, List.tail_cons, List.zip_cons_cons, List.mem_cons] at hm
                  rcases hm with rfl | hm
                  · exact (hp Y (by simp)).trans hl.2.1
                  · exact ih X.root hl.2 (fun b hb => hp b (by simp [hb])) pair hm
            exact aux receipt.candidate _ facts.1 fields
        · cases he
      · cases he

/-- A consumed receipt's predecessor log is the fixed interface's exact
committed log, independently of the bundled execution-binding theorem. -/
theorem consumed_predecessor_log (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    (receipt : AsChainShape.Receipt (S.params (Model.pubOf r.1) hn)
      (policyRegistry (P (Fintype.card V)).toFGPolicy))
    (hm : receipt ∈ (Simulation.stateAt S (fun n => (P n).toFGPolicy) r.2 hn v i).consumed) :
    receipt.preState.cfg.app.log = (AsChainShape.interface S P).commitLog r
      ((receipt.candidate.map (·.root)).dropLast) := by
  have ho := Simulation.consumed_origin S (fun n => (P n).toFGPolicy) r.2 hn v i receipt hm
  obtain ⟨hl, hp, _, _, _, _, _, _, hg⟩ := AsChainShape.receipt_origin_facts ho
  have held := Simulation.consumed_candidate_held S (fun n => (P n).toFGPolicy)
    r.2 hn v i receipt hm
  have hprefix : receipt.candidate.dropLast <+: receipt.candidate :=
    List.dropLast_prefix receipt.candidate
  have hlinked := (parentLinked_append S.genesisRoot _ _).mp
    (hprefix.choose_spec ▸ hl) |>.1
  have he := held_replay_log S P r hn hv hcol v i hi hh hp hlinked
    (fun b hb => hg b (hprefix.subset hb))
    (fun b hb => held b (hprefix.subset hb))
  simpa only [AsChainShape.interface, List.map_dropLast] using he

/-- Every eligible test names the exact committed predecessor, including
failed quorum tests; no unfinished execution-binding witness is assumed. -/
theorem event_predecessor_log {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (e : Valset.TestEvent V)
    (he : (AsChainShape.execution S cfg M).eligibleTest r v i e) :
    e.preState = (AsChainShape.interface S (cfg.policies M)).commitLog r
      e.candidate.dropLast := by
  classical
  change e ∈ (AsChainShape.engineReadouts S
    (fun n => (cfg.policies M n).toFGPolicy) V).consumed r v i at he
  cases i with
  | zero => cases he
  | succ i =>
    simp only [Valset.EngineReadouts.consumed] at he
    split at he
    · cases he
    · rename_i event hevent
      split at he
      · rename_i hnode
        dsimp only [AsChainShape.engineReadouts] at he
        split at he
        · rename_i hn
          obtain ⟨receipt, hr, rfl⟩ := he
          have hi : i + 1 ≤ r.2.events.length := by
            obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hevent
            omega
          have hh : r.2.point.HonestAt v (r.2.cutTime (i + 1)) := by
            have h := hv.honest_only event (List.mem_of_getElem? hevent)
            change v ∉ r.2.faultyAt _
            simpa only [Model.Run.cutTime, hevent, hnode] using h
          exact consumed_predecessor_log S (cfg.policies M) r hn hv hcol v (i + 1)
            hi hh receipt (List.mem_of_mem_drop hr)
        · cases he
      · cases he

/-- Both roles of every consumed test are bound, regardless of its pass bit. -/
theorem event_bounds (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (hC : K.advertisement V = some C)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports)
    (r : (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (v : V) (i : Nat) (e : Valset.TestEvent V)
    (hv : (WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Valid r ∧
      ¬ (WSys (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy)) V).Excuse r)
    (he : (AsChainShape.execution S cfg M).eligibleTest r v i e) :
    Valset.Bound M (AsChainShape.interface S (cfg.policies M)) r e.previous ∧
      Valset.Bound M (AsChainShape.interface S (cfg.policies M)) r e.current := by
  classical
  change e ∈ (AsChainShape.engineReadouts S
    (fun n => (cfg.policies M n).toFGPolicy) V).consumed r v i at he
  cases i with
  | zero => cases he
  | succ i =>
    simp only [Valset.EngineReadouts.consumed] at he
    split at he
    · cases he
    · rename_i event hevent
      split at he
      · rename_i hnode
        dsimp only [AsChainShape.engineReadouts] at he
        split at he
        · rename_i hn
          obtain ⟨receipt, hr, rfl⟩ := he
          have hi : i + 1 ≤ r.2.events.length := by
            obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hevent
            omega
          have hh : r.2.point.HonestAt v (r.2.cutTime (i + 1)) := by
            have h := hv.1.honest_only event (List.mem_of_getElem? hevent)
            change v ∉ r.2.faultyAt _
            simpa only [Model.Run.cutTime, hevent, hnode] using h
          have hmem := List.mem_of_mem_drop hr
          have ho := Simulation.consumed_origin S
            (fun n => (cfg.policies M n).toFGPolicy) r.2 hn v (i + 1) receipt hmem
          obtain ⟨hl, _, ⟨t, ht⟩, _, _, hp, hc, hu, hg⟩ :=
            AsChainShape.receipt_origin_facts ho
          have held := Simulation.new_consumed_candidate_held S
            (fun n => (cfg.policies M n).toFGPolicy) r.2 hn v i receipt hr
          obtain ⟨binding⟩ := K.serviceBinding V C hC M hM
          have heq := cfg.policy_eq M
          let Q : (cfg.policies M (Fintype.card V)).policy.Serves :=
            heq.symm ▸ C.serves M hM
          have bind : Valset.ServiceBinding (cfg.policies M (Fintype.card V)).policy
              Q K.service := by
            have transport : ∀ (N : Valset.Policy (Valset.Slot V)) (h : N = M),
                Valset.ServiceBinding N (h.symm ▸ C.serves M hM) K.service := by
              intro N h
              subst N
              exact binding
            exact transport _ heq
          have adm : (cfg.policies M (Fintype.card V)).policy.Admissible :=
            heq.symm ▸ C.admissible M hM
          have bound : ∀ p, Captured
              { (S.params (Model.pubOf r.1) hn).toParams.fg with
                registry := policyRegistry (cfg.policies M _).toFGPolicy }
              receipt.candidate p →
              Valset.Bound M (AsChainShape.interface S (cfg.policies M)) r
                (AsChainShape.reindexSource r.2.key
                  (AsChainShape.source (S.params (Model.pubOf r.1) hn).toParams.fg
                    (cfg.policies M _).toFGPolicy receipt.candidate p)) := by
            intro p hp
            have result := source_bound S (cfg.policies M) r hn hv.1 hv.2 v
              (i + 1) hi hh Q K.service bind adm ht hl hg hu held p hp (by
                simp only [AsChainShape.interface, AsChainShape.authentic, dite_eq_left hn]
                exact ⟨receipt.candidate, ⟨v, i + 1, hi, hh,
                  Or.inr ⟨receipt, hmem, rfl⟩⟩, hl,
                  by
                    dsimp only [Params.fg] at ht ⊢
                    rw [ht]
                    rfl,
                  p, hp, rfl⟩)
            simpa only [heq] using result
          exact ⟨bound _ hp, bound _ hc⟩
        · cases he
      · cases he

end Consensus.Goldilocks.Dynasty.Binding
end
