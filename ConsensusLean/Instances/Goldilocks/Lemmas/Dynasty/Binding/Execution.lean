module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Governing
public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V]

set_option backward.isDefEq.respectTransparency false in
theorem parent_slot_clean (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (r : (WSys (AsChainShape.goldilocks S
      cfg.epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (root : Nat)
    (hb : (AsChainShape.execution S cfg).actualBlock r root) :
    let D := AsChainShape.decoder S cfg.epochOf r
    D.slot (D.parent root) < D.slot root := by
  classical
  obtain ⟨hn, hb, hg⟩ := hb
  let epochOf := cfg.epochOf
  obtain ⟨B, he⟩ := Option.isSome_iff_exists.mp hb
  have witness : ∃ v i, i ≤ r.2.events.length ∧
      r.2.point.HonestAt v (r.2.cutTime i) ∧
      ((r.2.stateBefore i v).st.1 hn).fg.blocks root = some B := by
    unfold AsChainShape.heldBlock at he
    change (AsChainShape.firstHolder S epochOf r hn root).bind
      (fun ik => ((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.blocks root) = some B at he
    cases hf : AsChainShape.firstHolder S epochOf r hn root with
    | none => simp only [hf, Option.bind_none] at he; cases he
    | some ik =>
      have facts := firstHolder_facts S epochOf r hn root ik hf
      simp only [hf, Option.bind_some] at he
      exact ⟨r.2.key ik.2, ik.1, facts.1, facts.2.1, he⟩
  obtain ⟨v, i, hi, hh, held⟩ := witness
  have hs := Simulation.engine_reachable S epochOf r.2 hn v i
  have hr := Store.root_eq_key hs held
  have mem : B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree := by
    change _ = _
    rwa [hr]
  have fields := decoder_fields S cfg.epochOf r hn hv hcol v i hi hh mem
  rw [← hr] at hg ⊢
  obtain ⟨pr, hp, hpr, _, _⟩ := (Store.block_origin hs mem).resolve_left (by
    rintro ⟨rfl, _⟩
    exact hg rfl)
  obtain ⟨X, hx⟩ := Option.isSome_iff_exists.mp hpr
  have hxr := Store.root_eq_key hs hx
  have xm : X ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree := by
    change _ = _
    rwa [hxr]
  have xf := decoder_fields S cfg.epochOf r hn hv hcol v i hi hh xm
  dsimp only
  rw [fields.2.1, fields.2.2, hp, Option.getD_some, ← hxr, xf.2.1]
  exact (Store.tree_coherent hs).2.1.2 X xm B mem (by rw [hxr]; exact hp)

set_option backward.isDefEq.respectTransparency false in
private theorem authentic_source_of_captured (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (s : Valset.Source V) (ha : (AsChainShape.interface S epochOf).authentic r s)
    (property : Valset.Source V → Prop)
    (prove : ∀ (hn : 1 ≤ Fintype.card V) chain p (v : V) (i : Nat) state,
      i ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime i) →
      replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := canonicalRegistry _ epochOf } chain = some state →
      ParentLinked S.genesisRoot chain →
      (∀ b ∈ chain, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = b) →
      Captured { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := canonicalRegistry _ epochOf } chain p →
      (∀ B ∈ chain, B.root ≠ S.genesisRoot) → (chain.map (·.root)).Nodup →
      property (AsChainShape.reindexSource r.2.key
        (AsChainShape.source (S.params (Model.pubOf r.1) hn).toParams.fg
          epochOf chain p))) : property s := by
  classical
  change AsChainShape.authentic S _ r s at ha
  unfold AsChainShape.authentic at ha
  split at ha
  · rename_i hn
    obtain ⟨chain, origin, linked, replayed, p, captured, rfl⟩ := ha
    obtain ⟨state, hr⟩ := Option.isSome_iff_exists.mp replayed
    obtain ⟨v, i, hi, hh, held⟩ := origin
    have hs := Simulation.engine_reachable S epochOf r.2 hn v i
    have mem : ∀ b ∈ chain, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = b := by
      rcases held with ⟨root, rfl⟩ | ⟨receipt, hmrc, rfl⟩
      · intro b hb
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
        exact ⟨B, Store.chains_mem hs root B hB, rfl⟩
      · exact Simulation.consumed_candidate_held S epochOf
          r.2 hn v i receipt hmrc
    have unique : ∀ B ∈ chain, ∀ C ∈ chain, B.root = C.root → B = C := by
      intro B hB C hC he
      obtain ⟨X, hx, rfl⟩ := mem B hB
      obtain ⟨Y, hy, rfl⟩ := mem C hC
      exact congrArg (Store.blockView AsChainShape.encodeAC)
        ((Store.tree_coherent hs).2.1.1 hx hy he)
    have ng : ∀ B ∈ chain, B.root ≠ S.genesisRoot := by
      rcases held with ⟨root, rfl⟩ | ⟨receipt, hmrc, rfl⟩
      · exact held_chain_non_genesis hs root
      · exact (AsChainShape.receipt_origin_facts
          (Simulation.consumed_origin S epochOf
            r.2 hn v i receipt hmrc)).2.2.2.2.2.2.2.2
    have nodup : (chain.map (·.root)).Nodup := by
      apply replay_induction _ (P := fun c _ =>
        (∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) → (c.map (·.root)).Nodup)
        (by simp) ?_ hr unique
      intro pre u B t hp ih ht auth
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨ih (fun X hX Y hY => auth X (List.mem_append_left _ hX)
        Y (List.mem_append_left _ hY)), by simp, ?_⟩
      intro root hroot other hb he
      obtain ⟨X, hx, rfl⟩ := List.mem_map.mp hroot
      have eq := auth X (List.mem_append_left _ hx) B (by simp)
        (he.trans (List.mem_singleton.mp hb))
      have bound := (replay_slots _ hp).1 X hx
      have advance := (Store.stateTransition_slot ht).2.2
      rw [eq] at bound
      omega
    exact prove hn chain p v i state hi hh hr linked mem captured ng nodup
  · cases ha

/-- On a valid collision-free run every authenticated table is bound: its log is the
decoder's log of its ledger, it applies its whole log, and it carries canonical membership
of that log. -/
theorem authentic_bound (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (s : Valset.Source V) (ha : (AsChainShape.interface S epochOf).authentic r s) :
    Valset.Bound (AsChainShape.interface S epochOf) r s := by
  refine authentic_source_of_captured S epochOf r s ha
    (fun t => (AsChainShape.interface S epochOf).authentic r t →
      Valset.Bound (AsChainShape.interface S epochOf) r t) ?_ ha
  intro hn chain p v i _ hi hh hr linked mem captured ng nodup
  exact source_bound S epochOf r hn hv hcol v i hi hh hr linked ng nodup mem p captured

theorem authentic_root_exact (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (s : Valset.Source V) (ha : (AsChainShape.interface S epochOf).authentic r s) :
    s.ledger <+: s.chain ∧
      s.snapshot.captureRoot = s.ledger.getLastD S.genesisRoot := by
  apply authentic_source_of_captured S epochOf r s ha
  intro hn chain p _ _ _ _ _ _ _ _ captured ng nodup
  have result := captured_source_ledger (S.params (Model.pubOf r.1) hn).toParams.fg
    epochOf captured ng nodup
  exact ⟨result.2, result.1⟩

/-- Every authenticated table is canonical membership of an applied set of its log. -/
theorem authentic_provenance (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (s : Valset.Source V) (ha : (AsChainShape.interface S epochOf).authentic r s) :
    Valset.AppliedSet (Fintype.card V) s.log s.applied ∧
      s.snapshot.weights = Valset.pull r.2.key (Valset.membersOn s.log s.applied) := by
  apply authentic_source_of_captured S epochOf r s ha
  intro hn chain p _ _ _ _ _ _ _ _ captured ng nodup
  obtain ⟨happ, hw⟩ := captured_source_members (S.params (Model.pubOf r.1) hn).toParams.fg
    epochOf captured ng nodup
  refine ⟨?_, congrArg (Valset.pull r.2.key) hw⟩
  change Valset.AppliedSet _ (AsChainShape.source _ epochOf chain p).log
    (AsChainShape.source _ epochOf chain p).applied
  rw [happ]
  exact appliedSet_range _ _

/-- Every authenticated table applies its whole log. -/
theorem authentic_applied (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (s : Valset.Source V) (ha : (AsChainShape.interface S epochOf).authentic r s) :
    s.applied = Finset.range s.log.length := by
  apply authentic_source_of_captured S epochOf r s ha
  intro hn chain p _ _ _ _ _ _ _ _ captured ng nodup
  exact (captured_source_members (S.params (Model.pubOf r.1) hn).toParams.fg
    epochOf captured ng nodup).1

/-- Every authenticated table carries its dynasty capture index. -/
theorem authentic_capture_indexed (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (s : Valset.Source V) (ha : (AsChainShape.interface S epochOf).authentic r s) :
    CaptureIndexed s := by
  apply authentic_source_of_captured S epochOf r s ha
  intro hn chain p _ _ _ _ _ _ _ _ captured ng nodup
  exact captured_source_index (S.params (Model.pubOf r.1) hn).toParams.fg
    epochOf captured ng nodup

end Consensus.Goldilocks.Dynasty.Binding
end
