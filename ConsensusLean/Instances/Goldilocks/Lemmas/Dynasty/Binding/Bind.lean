module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Execution
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Events
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Adequacy
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Metadata

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- The installed pair always supplies a governing source, including at genesis. -/
theorem governing_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (v : V) (i : Nat) : ((AsChainShape.interface S epochOf).governing r v i).Nonempty := by
  classical
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change (AsChainShape.governingAt S epochOf r.1 r.2.key (r.2.stateBefore i v).st).Nonempty
  unfold AsChainShape.governingAt
  rw [dite_eq_left hn]
  exact ⟨_, _, Or.inl rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Consumption observations and test pairs retain precisely the same receipts. -/
theorem uses_tests {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (v : V) (i : Nat) :
    ((WSys (AsChainShape.goldilocks S epochOf) V).weights r v i).uses =
      (fun ab => (ab.1.snapshot, ab.2.snapshot)) ''
        (AsChainShape.interface S epochOf).tests r v i := by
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

/-- A list of blocks held by an honest reader at a bounded cut resolves to itself by root. -/
theorem resolve_held (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i)) (c : List (FGBlock (Fintype.card V)))
    (hm : ∀ b ∈ c, ∃ X ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC X = b) :
    AsChainShape.resolveChain S epochOf r hn (c.map (·.root)) = some c := by
  induction c with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨X, hX, rfl⟩ := hm b (by simp)
    have he : AsChainShape.heldBlock S epochOf r hn
        (Store.blockView AsChainShape.encodeAC X).root = some X :=
      heldBlock_eq S epochOf r hn hv hcol v i hi hh hX
    have ht := ih (fun x hx => hm x (by simp [hx]))
    simp only [AsChainShape.resolveChain, List.map_cons, List.mapM_cons, he, Option.map_some]
    change (do
      let bs ← AsChainShape.resolveChain S epochOf r hn
        (rest.map (fun b : FGBlock (Fintype.card V) => b.root))
      pure (Store.blockView AsChainShape.encodeAC X :: bs)) = _
    rw [ht]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Both roles of every consumed test are, table for table, the two dynasty roles that
the candidate's parent chain installs. -/
theorem event_dynasty_roles {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (r : (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (e : Valset.TestEvent V)
    (he : (AsChainShape.execution S cfg).eligibleTest r v i e) :
    ∃ p c, DynastyRoles (WSys (AsChainShape.goldilocks S cfg.epochOf) V)
        (AsChainShape.interface S cfg.epochOf) r e.candidate.dropLast p c ∧
      p.SameTable e.previous ∧ c.SameTable e.current := by
  classical
  have hlog := event_predecessor_log S cfg r hv hcol v i e he
  change e ∈ (AsChainShape.engineReadouts S cfg.epochOf V).consumed r v i at he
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
          have ho := Simulation.consumed_origin S cfg.epochOf r.2 hn v (i + 1) receipt
            (List.mem_of_mem_drop hr)
          obtain ⟨_, hpre, _, hprev, hcurr, _, _, hu, hg⟩ :=
            AsChainShape.receipt_origin_facts ho
          have held := Simulation.new_consumed_candidate_held S cfg.epochOf r.2 hn v i
            receipt hr
          have hprefix := List.dropLast_prefix receipt.candidate
          have hgpre : ∀ B ∈ receipt.candidate.dropLast, B.root ≠ S.genesisRoot :=
            fun B hB => hg B (hprefix.subset hB)
          have hupre : (receipt.candidate.dropLast.map (·.root)).Nodup :=
            hu.sublist (hprefix.sublist.map _)
          have hres := resolve_held S cfg.epochOf r hn hv hcol v (i + 1) hi hh
            receipt.candidate.dropLast (fun b hb => held b (hprefix.subset hb))
          have roles := dynasty_roles_of_replay S cfg.epochOf r hn _ hres hpre hgpre hupre
            (by simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
              List.map_dropLast] using hlog.symm)
          obtain ⟨suffix, hsuffix⟩ := hprefix
          have tables : ∀ p, Captured { (S.params (Model.pubOf r.1) hn).toParams.fg with
              registry := canonicalRegistry _ cfg.epochOf } receipt.candidate.dropLast p →
              (AsChainShape.reindexSource r.2.key (AsChainShape.source
                (S.params (Model.pubOf r.1) hn).toParams.fg cfg.epochOf
                (receipt.candidate.dropLast ++ suffix) p)).SameTable
              (AsChainShape.reindexSource r.2.key (AsChainShape.source
                (S.params (Model.pubOf r.1) hn).toParams.fg cfg.epochOf
                receipt.candidate.dropLast p)) := fun p hp =>
            source_append_sameTable _ cfg.epochOf r.2.key hp suffix
              (by rw [hsuffix]; exact hg) (by rw [hsuffix]; exact hu)
          have cap := replay_captured _ hpre
          have tp := tables _ cap.1
          have tc := tables _ cap.2.1
          rw [hsuffix] at tp tc
          have hcand : (AsChainShape.reindexEvent r.2.key
              (AsChainShape.testEvent _ cfg.epochOf receipt)).candidate.dropLast =
              receipt.candidate.dropLast.map (·.root) := by
            simp [AsChainShape.reindexEvent, AsChainShape.testEvent, List.map_dropLast]
          rw [hcand]
          refine ⟨_, _, roles, ?_, ?_⟩
          · simp only [AsChainShape.reindexEvent, AsChainShape.testEvent, hprev]
            exact ⟨tp.1.symm, tp.2.1.symm, tp.2.2.1.symm, tp.2.2.2.symm⟩
          · simp only [AsChainShape.reindexEvent, AsChainShape.testEvent, hcurr]
            exact ⟨tc.1.symm, tc.2.1.symm, tc.2.2.1.symm, tc.2.2.2.symm⟩
        · cases he
      · cases he

/-- The roles of every consumed test are nested captures of its pre-state: the previous
log is a prefix of the current one, which is a prefix of the pre-state, and the applied
sets nest. -/
theorem event_role_prefixes {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (r : (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Run)
    (hv : r.2.ExecutionValid) (v : V) (i : Nat) (e : Valset.TestEvent V)
    (he : (AsChainShape.execution S cfg).eligibleTest r v i e) :
    e.previous.log <+: e.current.log ∧ e.current.log <+: e.preState ∧
      e.previous.applied ⊆ e.current.applied := by
  obtain ⟨hp, hc⟩ := event_installed_logs S cfg r v i e he
  have logs : e.previous.log <+: e.current.log := by
    rw [hp, hc]
    exact markerCapture_mono _ (by omega) (by omega)
  obtain ⟨ap, ac⟩ := event_authentic S cfg.epochOf r hv v i e he
  refine ⟨logs, by rw [hc]; exact markerCapture_prefix _ _, ?_⟩
  rw [authentic_applied S cfg.epochOf r _ ap, authentic_applied S cfg.epochOf r _ ac]
  exact Finset.range_mono logs.length_le

/-- On a valid collision-free run, applied sets grow along nested ledgers. -/
theorem applied_monotone (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (a b : Valset.Source V)
    (ha : (AsChainShape.interface S epochOf).authentic r a)
    (hb : (AsChainShape.interface S epochOf).authentic r b) (hl : a.ledger <+: b.ledger) :
    a.applied ⊆ b.applied := by
  have la := (authentic_bound S epochOf r hv hcol a ha).1.2.1
  have lb := (authentic_bound S epochOf r hv hcol b hb).1.2.1
  have logs : a.log <+: b.log := by
    obtain ⟨t, ht⟩ := hl
    rw [la, lb, ← ht]
    change a.ledger.flatMap _ <+: (a.ledger ++ t).flatMap _
    rw [List.flatMap_append]
    exact List.prefix_append _ _
  rw [authentic_applied S epochOf r _ ha, authentic_applied S epochOf r _ hb]
  exact Finset.range_mono logs.length_le

set_option backward.isDefEq.respectTransparency false in
/-- Every clean valid run satisfies the binding contract. -/
theorem bind_clean (S : Setup) {V : Type} [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V)
    (r : (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) :
    Valset.Bind (WSys (AsChainShape.goldilocks S cfg.epochOf) V)
      (AsChainShape.interface S cfg.epochOf) r := by
  classical
  intro v i hi hh
  refine ⟨governing_nonempty S _ r v i, ?_, ?_, uses_tests S _ r v i⟩
  · intro s hs
    exact ⟨authentic_bound S _ r hv hcol s
        (governing_authentic S _ r hv v (honest_zero hv hh) v i hi s hs),
      governing_log_prefix S _ r hv hcol v i s hs, governing_chain S _ r v i s hs⟩
  · rintro a b ⟨e, he, eq⟩
    cases eq
    obtain ⟨ap, ac⟩ := event_authentic S cfg.epochOf r hv v i e he
    obtain ⟨hp, hc, _⟩ := event_candidate S cfg r hv hcol v i e he
    obtain ⟨logs, cur, applied⟩ := event_role_prefixes S cfg r hv v i e he
    obtain ⟨p, c, ⟨hset, _⟩, tp, tc⟩ := event_dynasty_roles S cfg r hv hcol v i e he
    have pre := event_predecessor_log S cfg r hv hcol v i e he
    rw [hp]
    refine ⟨authentic_bound S _ r hv hcol _ ap, authentic_bound S _ r hv hcol _ ac,
      hc.symm, logs, pre ▸ cur, applied, ⟨p, ?_, tp⟩, ⟨c, ?_, tc⟩⟩
    · rw [hset]
      exact Or.inl rfl
    · rw [hset]
      exact Or.inr rfl

/-- On a valid collision-free run the dynasty pair schedule holds. -/
theorem pair_schedule_clean (S : Setup) {V : Type} [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V)
    (r : (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) :
    PairSchedule (WSys (AsChainShape.goldilocks S cfg.epochOf) V)
      (AsChainShape.interface S cfg.epochOf) r := by
  refine ⟨fun s ha => authentic_capture_indexed S _ r s ha, ?_⟩
  intro v i _ _
  refine ⟨(governing_roles S _ r hv hcol v i).2, ?_⟩
  rintro a b ⟨e, he, eq⟩
  cases eq
  obtain ⟨hp, _⟩ := event_candidate S cfg r hv hcol v i e he
  obtain ⟨p, c, roles, tp, tc⟩ := event_dynasty_roles S cfg r hv hcol v i e he
  rw [hp]
  exact ⟨p, c, roles, tp, tc⟩

end Consensus.Goldilocks.Dynasty.Binding
end
