module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierDecoderInvariant
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ScheduledPublication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierBlockDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native carrier invariants shared by receipt and own-publication routes. -/
def Inventory
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  DecodesFromHeld rho.hash (st.1 hn) ∧
    Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload (st.1 hn).fg ∧
    WrappersHeld (st.1 hn).fg.tree (st.1 hn).envelope ∧
    WrappersCover (st.1 hn) ∧ 0 ≤ (st.1 hn).envelope.now

omit [DecidableEq V] in
theorem inventory_iff
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :
    Inventory S epochOf rho hn st ↔
      DecodesFromHeld rho.hash (st.1 hn) ∧
        Store.Reachable AsChainShape.encodeAC
          (goldilocksNode (S.params (pubOf E) hn)).genesisPayload (st.1 hn).fg ∧
        WrappersHeld (st.1 hn).fg.tree (st.1 hn).envelope ∧
        WrappersCover (st.1 hn) ∧ 0 ≤ (st.1 hn).envelope.now := by rfl

omit [DecidableEq V] in
theorem record_inventory
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) o hs
    (h : Inventory S epochOf rho hn st) :
    Inventory S epochOf rho hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
      st o hs) := by
  rw [inventory_iff] at h ⊢
  refine ⟨decodesFromHeld_recordOwn rho.hash (st.1 hn) o hs h.1 h.2.2.1
    h.2.2.2.1 h.2.1 h.2.2.2.2,
    recordOwn_reachable (st.1 hn) _ o hs h.2.1,
    wrappersHeld_recordOwn (st.1 hn) o hs h.2.2.1,
    wrappersCover_recordOwn (st.1 hn) o hs h.2.2.2.1, ?_⟩
  have ht := congrArg Prod.snd (recordOwn_identity (st.1 hn) o hs)
  dsimp only [Prod.snd] at ht
  exact ht.symm ▸ h.2.2.2.2

omit [DecidableEq V] in
theorem act_inventory
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : Inventory S epochOf rho hn st) :
    Inventory S epochOf rho hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  rw [inventory_iff] at h ⊢
  cases d with
  | act s k => exact h
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    refine ⟨decodesFromHeld_propose _ _ _ _ s h.1, ?_,
      wrappersHeld_propose _ _ _ s h.2.2.1,
      wrappersCover_propose _ _ _ s h.2.2.2.1, ?_⟩
    · simpa only [AsChainShape.nodeOps, propose_fg] using h.2.1
    · have ht := congrArg Prod.snd
        (propose_identity (st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) s)
      dsimp only [Prod.snd] at ht
      exact ht.symm ▸ h.2.2.2.2
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps]
    refine ⟨?_, ?_,
      ?_,
      ?_, ?_⟩
    · exact decodesFromHeld_ticked rho.hash _
        (decodesFromHeld_nodeTick rho.hash (S.sign (pubOf E)) (S.release (pubOf E))
          (st.1 hn) h.1)
    · simpa only [AsChainShape.nodeOps, nodeTick_fg] using h.2.1
    · simpa only [wrappersHeld_iff, pendingWrappers_eq] using
        wrappersHeld_nodeTick (S.sign (pubOf E)) (S.release (pubOf E))
          (st.1 hn) h.2.2.1
    · simpa only [wrappersCover_iff] using
        wrappersCover_nodeTick (S.sign (pubOf E)) (S.release (pubOf E))
          (st.1 hn) h.2.2.2.1
    · have ht := congrArg Prod.snd
        (nodeTick_identity (st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)))
      dsimp only [Prod.snd] at ht
      exact ht.symm ▸ h.2.2.2.2
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    refine ⟨decodesFromHeld_pollBatch _ _ _ (t : Time) h.1,
      pollBatch_reachable _ _ _ (t : Time) h.2.1,
      wrappersHeld_pollBatch _ _ (t : Time) h.2.2.1,
      wrappersCover_pollBatch _ _ (t : Time) h.2.2.2.1, ?_⟩
    have ht := congrArg Prod.snd (pollBatch_identity (st.1 hn) (S.release (pubOf E))
      (t : Time))
    dsimp only [Prod.snd] at ht
    exact ht.symm ▸ h.2.2.2.2

omit [DecidableEq V] in
private theorem process_inventory
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) o hs
    (h : Inventory S epochOf rho hn st) :
    Inventory S epochOf rho hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
      st o hs) := by
  rw [inventory_iff] at h ⊢
  refine ⟨decodesFromHeld_visit rho.hash _ hs (st.1 hn) o h.1 h.2.2.1
    h.2.2.2.1 h.2.1 h.2.2.2.2,
    process_reachable (st.1 hn) _ hs o h.2.1,
    wrappersHeld_visit _ hs (st.1 hn) o h.2.2.1,
    wrappersCover_process (st.1 hn) o hs h.2.2.2.1, ?_⟩
  have ht := congrArg Prod.snd (process_identity (st.1 hn) o hs)
  dsimp only [Prod.snd] at ht
  exact ht.symm ▸ h.2.2.2.2

omit [DecidableEq V] in
/-- Every actual duty prefix preserves the same carrier inventory, including
own recording after each released candidate. -/
theorem duties_inventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : Inventory S epochOf rho hn nd.st) :
    Inventory S epochOf rho hn (rho.runDuties v nd ds).1.st := by
  apply rho.runDuties_invariant (Inventory S epochOf rho hn) v ds nd
  · intro st d _ hi
    exact act_inventory S epochOf rho hn st d hi
  · intro st o hs _ hi
    exact record_inventory S epochOf rho hn st o hs hi
  · exact h

/-- Recursive decoder construction is preserved at every actual event cut.
Semantic validity of canonical held blocks is discharged separately. -/
theorem stateAt_decodesFromHeld (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    DecodesFromHeld rho.hash (stateAt S epochOf rho hn v i) := by
  induction i with
  | zero =>
    apply (decodesFromHeld_iff rho.hash _).mpr
    intro _
    exact wrappersDecoded_empty _ _ (fun _ => rfl) rfl
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      simpa only [stateAt, Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil] using ih
    | some e =>
      have h : Inventory S epochOf rho hn (rho.stateBefore i v).st :=
        (inventory_iff S epochOf rho hn _).mpr
          ⟨ih, engine_reachable S epochOf rho hn v i, stateAt_wrappersHeld S epochOf rho hn v i,
            stateAt_wrappersCover S epochOf rho hn v i, now_nonneg S epochOf rho hn hv v i⟩
      have hi := (inventory_iff S epochOf rho hn _).mp h
      rw [show stateAt S epochOf rho hn v (i + 1) = (rho.step (rho.stateBefore i) e v).st.1 hn
        from congrArg (fun w => (w v).st.1 hn) (rho.stateBefore_succ he)]
      cases e with
      | tick u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          have hclock : Inventory S epochOf rho hn
              ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
                (rho.stateBefore i v).st t (Model.mempool rho.inbox v t)) := by
            rw [inventory_iff]
            dsimp only [protoOf, compiled, compile, withMempool,
              Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
              Goldilocks.NodeAsChainShape.familyOps]
            dsimp only [AsChainShape.nodeOps]
            refine ⟨?_, hi.2.1, ?_, ?_, ?_⟩
            · exact hi.1.mono rho.hash (Set.Subset.refl _) rfl rfl
                (by simp only [pendingWrappers_eq]; exact Set.Subset.refl _)
                (now_le_event S epochOf rho hn hv v he)
            · simpa only [wrappersHeld_iff, pendingWrappers_eq] using hi.2.2.1
            · simpa only [wrappersCover_iff] using hi.2.2.2.1
            · exact (hv.in_horizon _ (List.mem_of_getElem? he)).1
          exact ((inventory_iff S epochOf rho hn _).mp
            (rho.tick_invariant (Inventory S epochOf rho hn) _ v t
            (fun st d _ hd => act_inventory S epochOf rho hn st d hd)
            (fun st o hs _ hd => record_inventory S epochOf rho hn st o hs hd) hclock)).1
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | deliver u o t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          exact ((inventory_iff S epochOf rho hn _).mp
            (rho.deliver_invariant (Inventory S epochOf rho hn) _ v o t
            (fun st d _ hd => act_inventory S epochOf rho hn st d hd)
            (fun st o hs _ hd => record_inventory S epochOf rho hn st o hs hd)
            (process_inventory S epochOf rho hn _ o _ h))).1
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | restart u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          exact decodesFromHeld_restore rho.hash _ _ _ _ _ ih
            (self_eq_ownKey S epochOf rho hn v i).symm (now_le_event S epochOf rho hn hv v he)
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih

/-- The actual native event boundary supplies the full carrier inventory. -/
theorem stateAt_inventory (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    Inventory S epochOf rho hn (rho.stateBefore i v).st :=
  (inventory_iff S epochOf rho hn _).mpr
    ⟨stateAt_decodesFromHeld S epochOf rho hn hv v i, engine_reachable S epochOf rho hn v i,
      stateAt_wrappersHeld S epochOf rho hn v i, stateAt_wrappersCover S epochOf rho hn v i,
      now_nonneg S epochOf rho hn hv v i⟩

/-- The clock write and actual leading proposal duties preserve inventory. -/
theorem proposalPrefix_inventory (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) :
    Inventory S epochOf rho hn (proposalPrefix S epochOf rho v i t).st := by
  rw [proposalPrefix_eq]
  apply duties_inventory S epochOf rho hn
  rw [inventory_iff]
  have h := (inventory_iff S epochOf rho hn _).mp (stateAt_inventory S epochOf rho hn hv v i)
  dsimp only [protoOf, compiled, compile, withMempool,
    Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
    Goldilocks.NodeAsChainShape.familyOps]
  dsimp only [AsChainShape.nodeOps]
  refine ⟨?_, h.2.1, ?_, ?_, ?_⟩
  · exact h.1.mono rho.hash (Set.Subset.refl _) rfl rfl
      (by simp only [pendingWrappers_eq]; exact Set.Subset.refl _)
      (now_le_event S epochOf rho hn hv v he)
  · simpa only [wrappersHeld_iff, pendingWrappers_eq] using h.2.2.1
  · simpa only [wrappersCover_iff] using h.2.2.2.1
  · exact (hv.in_horizon _ (List.mem_of_getElem? he)).1

/-- Stored and pending native carriers recursively decode with their actual
root and local-clock bounds on every valid execution. -/
theorem stateAt_wrappersDecoded (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    WrappersDecoded (digestsOf rho.hash) (stateAt S epochOf rho hn v i).envelope := by
  have h := stateAt_decodesFromHeld S epochOf rho hn hv v i
  have hd := (decodesFromHeld_iff rho.hash _).mp h
  apply hd
  intro C hc hp
  apply held_block_decodes S epochOf rho hn hv v i hc
  intro hg
  have hgen := held_genesis_eq S epochOf rho hn v i hc hg
  exact hp (hgen ▸ rfl)

end Consensus.Goldilocks.Dynasty.Simulation
