module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ForwardingWrappers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Coverage reads the actual dynasty held-root map, not an independently
reachable stock projection. The publication map itself is the shared publisher. -/
def WrappersCover (st : AsChainShape.State sp R binding) : Prop :=
  ∀ root, root ≠ sp.genesisRoot → (st.fg.blocks root).isSome →
    (st.envelope.wrappers root).isSome

theorem wrappersCover_iff (st : AsChainShape.State sp R binding) : WrappersCover st ↔
    ∀ root, root ≠ sp.genesisRoot → (st.fg.blocks root).isSome →
      (st.envelope.wrappers root).isSome := by rfl

/-- Every successful native handler call uses the exact durable parent wrapper
and queues the signed child carrier at this acceptance clock. -/
theorem onBlock_queues_acceptance_parent (st : AsChainShape.State sp R binding)
    (B : Blk sp) (hcover : WrappersCover st)
    (hacc : .fg (.block B true) ∈
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now B).2) :
    ∃ root p, B.parent = some root ∧
      (if root = sp.genesisRoot then some none else
        (st.envelope.wrappers root).map some) = some p ∧
      (AsChainShape.apply st none
        (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node
          st.envelope.now B)).envelope.wrappers =
        Function.update st.envelope.wrappers B.root
          (some (forwardObj sp st.envelope.self st.envelope.now p B)) ∧
      (AsChainShape.apply st none
        (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node
          st.envelope.now B)).envelope.forwards =
        st.envelope.forwards ++ [(st.envelope.now, p.toList ++ [blockObj sp B])] := by
  classical
  unfold Node.onBlock at hacc ⊢
  split at hacc
  · simp at hacc
  · rename_i htime
    simp only [htime, ↓reduceIte]
    split at hacc
    · simp at hacc
    · rename_i fg' hfg
      rw [hfg]
      obtain ⟨root, _, hr, _, hheld, _, _, _⟩ := Store.onBlock_eq_some hfg
      have hp : ∃ p : Option (Wire sp.n binding),
          (if root = sp.genesisRoot then some none else
            (st.envelope.wrappers root).map some) = some p := by
        by_cases hg : root = sp.genesisRoot
        · exact ⟨none, ite_eq_left hg⟩
        · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hcover root hg hheld)
          exact ⟨some p, by simp only [hg, ↓reduceIte, hp, Option.map_some]⟩
      obtain ⟨p, hp⟩ := hp
      exact ⟨root, p, hr, hp,
        Goldilocks.Simulation.queueAccepted_of_parent st.envelope B root p hr hp⟩

/-- Actual native block admission preserves carrier coverage. Refusal and
future-block suppression leave both held roots and the wrapper map unchanged. -/
theorem wrappersCover_onBlock (st : AsChainShape.State sp R binding) (B : Blk sp)
    (hcover : WrappersCover st) :
    WrappersCover (AsChainShape.apply st none
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now B)) := by
  classical
  unfold Node.onBlock
  split
  · exact hcover
  · split
    · exact hcover
    · rename_i fg' hfg
      obtain ⟨root, _, hr, _, hheld, _, _, _⟩ := Store.onBlock_eq_some hfg
      have hp : ∃ p : Option (Wire sp.n binding),
          (if root = sp.genesisRoot then some none else
            (st.envelope.wrappers root).map some) = some p := by
        by_cases hg : root = sp.genesisRoot
        · exact ⟨none, ite_eq_left hg⟩
        · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hcover root hg hheld)
          exact ⟨some p, by simp only [hg, ↓reduceIte, hp, Option.map_some]⟩
      obtain ⟨p, hp⟩ := hp
      have hw := (Goldilocks.Simulation.queueAccepted_of_parent st.envelope B root p hr hp).1
      obtain ⟨_, _, _, _, _, _, hb, _, _⟩ :=
        Goldilocks.Store.onBlock_fieldsWith (OnBlockLaw.dynasty_accept hfg)
      rw [wrappersCover_iff]
      intro r hrg hheld'
      change (fg'.blocks r).isSome at hheld'
      change ((queueAccepted st.envelope B).wrappers r).isSome
      rw [hw]
      rw [hb] at hheld'
      by_cases he : r = B.root
      · subst r
        simp only [Function.update_self, Option.isSome_some]
      · rw [Function.update_of_ne he] at hheld' ⊢
        exact hcover r hrg hheld'

/-- Own proposal recording uses the same native admission and durable wrapper map. -/
theorem wrappersCover_recordOwn (st : AsChainShape.State sp R binding) o hs
    (h : WrappersCover st) : WrappersCover (AsChainShape.recordOwn st o hs) := by
  unfold AsChainShape.recordOwn
  split
  · exact h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact wrappersCover_onBlock _ _ h
    · exact h
  · exact h

/-- Receipt dispatch preserves coverage, including native admission and the
attestation handler's stock-store projection. -/
theorem wrappersCover_processOne (io : VoteAuth sp.n binding)
    (st : AsChainShape.State sp R binding) o hs
    (h : WrappersCover st) :
    WrappersCover (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · rename_i B _
    dsimp only [AsChainShape.adapter]
    have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
        (Goldilocks.AsChainShape.relayIf e c o).wrappers = e.wrappers := by
      by_cases hc : c <;> simp only [Goldilocks.AsChainShape.relayIf, hc, ↓reduceIte]
    rw [wrappersCover_iff]
    intro root hroot hh
    dsimp only at hh ⊢
    rw (config := { transparency := .default }) [relay]
    exact wrappersCover_onBlock _ B h root hroot hh
  · exact h
  · rename_i a _
    obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq st.fg.toStore a
    simpa only [WrappersCover, ne_eq, AsChainShape.adapter,
      Goldilocks.AsChainShape.relayIf, ↓reduceIte, AsChainShape.apply,
      Node.onAttestation, AsChainShape.State.node, he, Goldilocks.AsChainShape.apply,
      List.foldl_cons, List.foldl_nil, not_and_self, decide_false,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.dedup_nil,
      List.filter_nil, List.map_nil] using h
  · exact h

mutual
private theorem wrappersCover_visit (io : VoteAuth sp.n binding)
    (st : AsChainShape.State sp R binding) hs (o : Wire sp.n binding)
    (h : WrappersCover st) :
    WrappersCover (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact wrappersCover_processOne io st _ hs h
    · exact wrappersCover_visits io _ hs cs (wrappersCover_processOne io st _ hs h)

private theorem wrappersCover_visits (io : VoteAuth sp.n binding)
    (st : AsChainShape.State sp R binding) hs (os : List (Wire sp.n binding))
    (h : WrappersCover st) :
    WrappersCover (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os) := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact wrappersCover_visits io _ hs os (wrappersCover_visit io st hs o h)
end

/-- Nested receipt traversal retains a carrier for every held non-genesis root. -/
theorem wrappersCover_process (st : AsChainShape.State sp R binding) o hs
    (h : WrappersCover st) : WrappersCover (AsChainShape.process st o hs) :=
  wrappersCover_visit _ st hs o h

theorem wrappersCover_nodeTick (sign release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (h : WrappersCover st) :
    WrappersCover (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st) := by
  classical
  unfold NodeAsChainShape.nodeTick
  split <;> exact h

theorem wrappersCover_propose (sign release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) s (h : WrappersCover st) :
    WrappersCover (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1 := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> exact h

theorem wrappersCover_restore (sign release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) k t (h : WrappersCover st) :
    WrappersCover (NodeAsChainShape.restore (AsChainShape.adapter sign release) k st t) := h

theorem wrappersCover_fgUpdate (sign release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (h : WrappersCover st) :
    WrappersCover (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st) := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact h
  · split
    · exact h
    · rename_i a record _
      obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq st.fg.toStore a
      dsimp only [AsChainShape.adapter]
      split
      · simpa only [WrappersCover, ne_eq, AsChainShape.State.setNode,
          AsChainShape.State.node, Node.onAttestation, he] using h
      · exact h

theorem wrappersCover_pollBatch (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t (h : WrappersCover st) :
    WrappersCover (AsChainShape.pollBatch release st t).1 := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg.blocks = node.fg.blocks := by
    intro as
    induction as with
    | nil => intro node; rfl
    | cons a as ih =>
      intro node
      exact (ih (Node.onAttestation node a).1).trans
        (Goldilocks.Store.onAttestation_fields node.fg.toStore a).1
  have hf : WrappersCover (st.setNode
      (st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node)) := by
    rw [wrappersCover_iff]
    dsimp only [AsChainShape.State.setNode]
    rw [fold]
    exact h
  unfold AsChainShape.pollBatch
  dsimp only
  split
  · split
    · exact wrappersCover_fgUpdate _ _ _ hf
    · exact hf
  · split
    · exact wrappersCover_fgUpdate _ _ _ h
    · exact h

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev Covered
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  WrappersCover (st.1 hn)

omit [DecidableEq V] in
private theorem act_covered
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : Covered S epochOf hn st) :
    Covered S epochOf hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [Covered, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact wrappersCover_propose _ _ _ s h
  | act s k => exact h
  | pollPropose t =>
    dsimp only [Covered, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact wrappersCover_nodeTick _ _ _ h
  | poll t =>
    dsimp only [Covered, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact wrappersCover_pollBatch _ _ (t : Time) h

omit [DecidableEq V] in
/-- Durable carrier coverage holds after any prefix of actual engine duties,
including the action state immediately before an own proposal is recorded. -/
theorem duties_wrappersCover (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : WrappersCover (nd.st.1 hn)) :
    WrappersCover ((rho.runDuties v nd ds).1.st.1 hn) := by
  apply rho.runDuties_invariant (Covered S epochOf hn) v ds nd
  · intro st d _ hi
    exact act_covered S epochOf hn st d hi
  · intro st o hs _ hi
    change WrappersCover (AsChainShape.recordOwn (st.1 hn) _ hs)
    exact wrappersCover_recordOwn _ _ hs hi
  · exact h

/-- Carrier coverage is preserved by every actual engine event, independently
of validity, honesty, synchrony or collision assumptions. -/
theorem step_wrappersCover
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) (v :
            V)
    (h : WrappersCover ((w v).st.1 hn)) :
    WrappersCover ((rho.step w e v).st.1 hn) := by
  have hr : ∀ st o hs, Covered S epochOf hn st → Covered S epochOf hn
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn st o
          hs) :=
          by
    intro st o hs h
    change WrappersCover (AsChainShape.recordOwn (st.1 hn) _ hs)
    exact wrappersCover_recordOwn _ _ hs h
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.tick_invariant (Covered S epochOf hn) _ _ _
        (fun st d _ h => act_covered S epochOf hn st d h)
        (fun st o hs _ h => hr st o hs h) h
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h
  | deliver u o t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.deliver_invariant (Covered S epochOf hn) _ _ _ _
        (fun st d _ h => act_covered S epochOf hn st d h)
        (fun st o hs _ h => hr st o hs h)
        (by
          change WrappersCover (AsChainShape.process ((w u).st.1 hn) _ _)
          exact wrappersCover_process _ _ _ h)
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h
  | restart u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact h
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h

/-- Every actual dynasty held non-genesis root has its own durable carrier at
every engine cut. This does not assume a valid, honest or collision-free run. -/
theorem stateAt_wrappersCover (v : V) (i : Nat) :
    WrappersCover (stateAt S epochOf rho hn v i) := by
  have init : ∀ v, WrappersCover ((rho.initWorld v).st.1 hn) := by
    intro v root hg hh
    change (if root = S.genesisRoot then some _ else none).isSome at hh
    have hne : root ≠ S.genesisRoot := hg
    simp only [hne, ↓reduceIte, Option.isSome_none] at hh
    contradiction
  have fold : ∀ (es : List (Model.Event V
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object))
      (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E)),
      (∀ v, WrappersCover ((w v).st.1 hn)) →
      ∀ v, WrappersCover (((es.foldl rho.step w) v).st.1 hn) := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih =>
      exact fun w h => ih _ (fun v => step_wrappersCover S epochOf rho hn w e v (h v))
  exact fold (rho.events.take i) rho.initWorld init v

end Consensus.Goldilocks.Dynasty.Simulation

end
