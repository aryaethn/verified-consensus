module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierPublication
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape Goldilocks.Simulation

variable {sp : AC.ACParams} {binding : VoteBinding}

/-- Every header-bearing object in a carrier is the canonical object of an
actually held block. Roots are deliberately retained in the witness, not
reconstructed by assuming injectivity of the root-erasing wire encoding. -/
def CarrierBlocks (U : Set (Blk sp)) (o : Wire sp.n binding) : Prop :=
  ∀ q, Model.Obj.Contains o q → ∀ h, q.msg = .item h →
    ∃ B ∈ U, B.parent ≠ none ∧ q = blockObj sp B

theorem carrierBlocks_iff (U : Set (Blk sp)) (o : Wire sp.n binding) :
    CarrierBlocks U o ↔ ∀ q, Model.Obj.Contains o q → ∀ h, q.msg = .item h →
      ∃ B ∈ U, B.parent ≠ none ∧ q = blockObj sp B := by rfl

theorem CarrierBlocks.mono {U U' : Set (Blk sp)} {o : Wire sp.n binding}
    (h : CarrierBlocks U o) (hm : U ⊆ U') : CarrierBlocks U' o := by
  rw [carrierBlocks_iff] at h ⊢
  intro q hq hd he
  obtain ⟨B, hb, hp, ho⟩ := h q hq hd he
  exact ⟨B, hm hb, hp, ho⟩

theorem CarrierBlocks.forward_origin {U : Set (Blk sp)} (x y : Fin sp.n)
    (t : Time) (cs : List (Wire sp.n binding))
    (h : CarrierBlocks U (.mk (.signed x .poll) (.data (.forward t)) cs)) :
    CarrierBlocks U (.mk (.signed y .poll) (.data (.forward t)) cs) := by
  intro q hq hd he
  rcases hq.cases with rfl | ⟨c, hc, hq⟩
  · cases he
  · exact h q (Model.Obj.Contains.step hc hq) hd he

private theorem attObj_no_item (a : FG.Att sp.n) (q : Wire sp.n binding)
    (hq : Model.Obj.Contains (attObj a) q) (h : Blocks.Header Info)
    (he : q.msg = .item h) : False := by
  rcases hq.cases with rfl | ⟨c, hc, _⟩
  · cases he
  · change c ∈ ([] : List (Wire sp.n binding)) at hc
    exact List.not_mem_nil hc

theorem carrierBlocks_blockObj (U : Set (Blk sp)) (B : Blk sp) (hb : B ∈ U)
    (hp : B.parent ≠ none) :
    CarrierBlocks U (blockObj sp (binding := binding) B) := by
  rw [carrierBlocks_iff]
  intro q hq h he
  rcases hq.cases with rfl | ⟨c, hc, hq⟩
  · exact ⟨B, hb, hp, rfl⟩
  · change c ∈ B.fgPayload.map (attObj (binding := binding)) at hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact False.elim (attObj_no_item a q hq h he)

/-- Wrapping a held child with an already inventoried parent introduces no
other header-bearing objects, including inside the child's attestations. -/
theorem carrierBlocks_forwardObj (U : Set (Blk sp)) (x : Fin sp.n) (t : Time)
    (p : Option (Wire sp.n binding)) (B : Blk sp) (hb : B ∈ U)
    (hB : B.parent ≠ none)
    (hp : ∀ o ∈ p.toList, CarrierBlocks U o) :
    CarrierBlocks U (forwardObj sp x t p B) := by
  rw [carrierBlocks_iff]
  intro q hq h he
  rcases hq.cases with rfl | ⟨c, hc, hq⟩
  · cases he
  · change c ∈ p.toList ++ [blockObj sp B] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hp c hc q hq h he
    · obtain rfl := List.mem_singleton.mp hc
      exact carrierBlocks_blockObj U B hb hB q hq h he

/-- Both durable and pending publication inventories refer to the native
held tree; draining a queue does not change the durable half. -/
structure WrappersHeld (U : Set (Blk sp)) (st : Goldilocks.AsChainShape.State sp binding) :
    Prop where
  stored : ∀ root o, st.wrappers root = some o → CarrierBlocks U o
  pending : ∀ o ∈ pendingWrappers st, CarrierBlocks U o

theorem wrappersHeld_iff (U : Set (Blk sp)) (st : Goldilocks.AsChainShape.State sp binding) :
    WrappersHeld U st ↔
      (∀ root o, st.wrappers root = some o → CarrierBlocks U o) ∧
      (∀ o ∈ pendingWrappers st, CarrierBlocks U o) := by
  exact ⟨fun h => ⟨h.stored, h.pending⟩, fun h => ⟨h.1, h.2⟩⟩

theorem WrappersHeld.mono {U U' : Set (Blk sp)}
    {st : Goldilocks.AsChainShape.State sp binding} (h : WrappersHeld U st)
    (hm : U ⊆ U') : WrappersHeld U' st :=
  ⟨fun r o ho => (h.stored r o ho).mono hm,
    fun o ho => (h.pending o ho).mono hm⟩

/-- The shared publisher only adds the accepted child and a durable parent;
its source inventory therefore needs no stock FG execution assumption. -/
theorem WrappersHeld.enqueue {U : Set (Blk sp)}
    {st : Goldilocks.AsChainShape.State sp binding} (h : WrappersHeld U st)
    (B : Blk sp) (hb : B ∈ U) (hB : B.parent ≠ none) :
    WrappersHeld U (queueAccepted st B) := by
  classical
  unfold queueAccepted
  split
  · exact h
  · rename_i root hr
    cases hp : (if root = sp.genesisRoot then some none else
        (st.wrappers root).map some) with
    | none => simpa only [hp] using h
    | some p =>
      have hparent : ∀ o ∈ p.toList, CarrierBlocks U o := by
        by_cases hg : root = sp.genesisRoot
        · simp only [hg, ↓reduceIte, Option.some.injEq] at hp
          subst p
          exact fun _ ho => False.elim (List.not_mem_nil ho)
        · simp only [hg, ↓reduceIte, Option.map_eq_some_iff] at hp
          obtain ⟨o, ho, rfl⟩ := hp
          intro q hq
          obtain rfl := List.mem_singleton.mp hq
          exact h.stored root _ ho
      have hnew := carrierBlocks_forwardObj U st.self st.now p B hb hB hparent
      constructor
      · intro r o ho
        change Function.update st.wrappers B.root
          (some (forwardObj sp st.self st.now p B)) r = some o at ho
        by_cases he : r = B.root
        · subst r
          rw [Function.update_self] at ho
          cases ho
          exact hnew
        · rw [Function.update_of_ne he] at ho
          exact h.stored r o ho
      · intro o ho
        change o ∈ pendingWrappers { st with
          wrappers := Function.update st.wrappers B.root
            (some (forwardObj sp st.self st.now p B)),
          forwards := st.forwards ++ [(st.now, p.toList ++ [blockObj sp B])] } at ho
        rw [pendingWrappers_eq, List.map_append] at ho
        rcases List.mem_append.mp ho with ho | ho
        · exact h.pending o ((pendingWrappers_eq st).symm ▸ ho)
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ho
          subst o
          exact hnew

/-- Source extraction uses an actual decoding witness for the held block.
Equality of serialized children alone would lose the digest-backed root. -/
theorem CarrierBlocks.decoded_mem {U : Set (Blk sp)} {o q : Wire sp.n binding}
    (h : CarrierBlocks U o) (hq : Model.Obj.Contains o q)
    (hs : List (Blocks.Header Info × Nat)) (B : Blk sp)
    (hd : decodeBlock sp hs q = some B)
    (hdecode : ∀ C ∈ U, C.parent ≠ none →
      decodeBlock sp (binding := binding) hs (blockObj sp C) = some C) :
    B ∈ U := by
  have he := eq_blockObj_of_decodeBlock hd
  have hm : q.msg = .item (headerOf sp B) := by rw [he]; rfl
  obtain ⟨C, hc, hpC, hqC⟩ := h q hq _ hm
  rw [hqC, hdecode C hc hpC] at hd
  cases hd
  exact hc

variable {R : Registry sp.n}

/-- Actual native block admission preserves the inventory and adds its newly
held child. This is the only publisher transition that creates a wrapper. -/
theorem wrappersHeld_onBlock (st : AsChainShape.State sp R binding) (B : Blk sp)
    (h : WrappersHeld st.fg.tree st.envelope) :
    WrappersHeld
      (AsChainShape.apply st none
        (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now B)).fg.tree
      (AsChainShape.apply st none
        (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node
          st.envelope.now B)).envelope := by
  classical
  unfold Node.onBlock
  split
  · simpa only [wrappersHeld_iff, pendingWrappers_eq, AsChainShape.apply,
      Goldilocks.AsChainShape.apply, List.foldl_nil, AsChainShape.State.node] using h
  · split
    · simpa only [wrappersHeld_iff, pendingWrappers_eq, AsChainShape.apply,
        Goldilocks.AsChainShape.apply, List.foldl_cons, List.foldl_nil,
        AsChainShape.State.node] using h
    · rename_i next ha
      have hm := onBlock_tree_mono ha
      have hb : B ∈ next.tree := by
        obtain ⟨_, _, _, _, _, _, hw, _, _⟩ :=
          Goldilocks.Store.onBlock_fieldsWith (OnBlockLaw.dynasty_accept ha)
        change next.blocks B.root = some B
        rw [hw, Function.update_self]
      have hpB : B.parent ≠ none := by
        obtain ⟨root, _, hp, _, _, _, _, _⟩ := Store.onBlock_eq_some ha
        rw [hp]
        exact Option.some_ne_none _
      have hself : (queueAccepted st.envelope B).self = st.envelope.self := by
        unfold queueAccepted
        split
        · rfl
        · rename_i root hr
          cases (if root = sp.genesisRoot then some none else
            (st.envelope.wrappers root).map some) <;> rfl
      simpa only [wrappersHeld_iff, pendingWrappers_eq, hself,
        Node.acCall, AsChainShape.apply, Goldilocks.AsChainShape.apply,
        List.foldl_cons, List.foldl_nil, AsChainShape.State.node] using
        (h.mono hm).enqueue B hb hpB

theorem wrappersHeld_recordOwn (st : AsChainShape.State sp R binding) o hs
    (h : WrappersHeld st.fg.tree st.envelope) :
    WrappersHeld (AsChainShape.recordOwn st o hs).fg.tree
      (AsChainShape.recordOwn st o hs).envelope := by
  unfold AsChainShape.recordOwn
  split
  · simpa only [wrappersHeld_iff, pendingWrappers_eq] using h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact wrappersHeld_onBlock _ _ h
    · exact h
  · exact h

theorem wrappersHeld_processOne (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o
    (h : WrappersHeld st.fg.tree st.envelope) :
    WrappersHeld
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  have relay (U : Set (Blk sp)) (e : Goldilocks.AsChainShape.State sp binding)
      (c : Prop) [Decidable c] :
      WrappersHeld U (relayIf e c o) ↔ WrappersHeld U e := by
    unfold relayIf
    split <;> simp only [wrappersHeld_iff, pendingWrappers_eq]
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact wrappersHeld_onBlock _ _ h
  · simpa only [wrappersHeld_iff, pendingWrappers_eq, Node.onMessage, Node.acCall,
      AsChainShape.adapter, AsChainShape.apply, AsChainShape.State.node,
      Goldilocks.AsChainShape.apply, List.foldl_cons, List.foldl_nil] using h
  · rename_i a _
    obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq st.fg.toStore a
    dsimp only [AsChainShape.adapter]
    rw [relay]
    simpa only [wrappersHeld_iff, pendingWrappers_eq, Node.onAttestation,
      AsChainShape.apply, AsChainShape.State.node, he,
      Goldilocks.AsChainShape.apply, List.foldl_cons, List.foldl_nil,
      Store.tree, Goldilocks.Store.tree] using h
  · exact h

mutual
theorem wrappersHeld_visit (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : WrappersHeld st.fg.tree st.envelope) :
    WrappersHeld
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact wrappersHeld_processOne io hs st _ h
    · exact wrappersHeld_visitList io hs _ cs (wrappersHeld_processOne io hs st _ h)

theorem wrappersHeld_visitList (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (h : WrappersHeld st.fg.tree st.envelope) :
    WrappersHeld
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).fg.tree
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact wrappersHeld_visitList io hs _ os (wrappersHeld_visit io hs st o h)
end

theorem wrappersHeld_nodeTick (sign release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (h : WrappersHeld st.fg.tree st.envelope) :
    WrappersHeld
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).fg.tree
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope := by
  classical
  unfold NodeAsChainShape.nodeTick
  split
  · simpa only [wrappersHeld_iff, pendingWrappers_eq, Node.acCall, AsChainShape.apply,
      AsChainShape.adapter, AsChainShape.State.node, Goldilocks.AsChainShape.apply,
      List.foldl_cons, List.foldl_nil] using h
  · exact h

theorem wrappersHeld_propose (sign release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) s (h : WrappersHeld st.fg.tree st.envelope) :
    WrappersHeld
      (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter sign release) st s).1.fg.tree
      (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter sign release) st s).1.envelope := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> simpa only [wrappersHeld_iff, pendingWrappers_eq,
    AsChainShape.adapter, AsChainShape.State.setNode, AsChainShape.State.node] using h

theorem wrappersHeld_fgUpdate (sign release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (h : WrappersHeld st.fg.tree st.envelope) :
    WrappersHeld
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).fg.tree
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).envelope := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · simpa only [wrappersHeld_iff, pendingWrappers_eq, AsChainShape.adapter,
      AsChainShape.State.setNode, AsChainShape.State.node] using h
  · split
    · simpa only [wrappersHeld_iff, pendingWrappers_eq, AsChainShape.adapter,
        AsChainShape.State.setNode, AsChainShape.State.node] using h
    · rename_i a record _
      obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq st.fg.toStore a
      dsimp only [AsChainShape.adapter]
      split
      · simpa only [wrappersHeld_iff, pendingWrappers_eq, AsChainShape.State.setNode,
          AsChainShape.State.node, Node.onAttestation, he, Store.tree,
          Goldilocks.Store.tree] using h
      · simpa only [wrappersHeld_iff, pendingWrappers_eq, AsChainShape.State.setNode,
          AsChainShape.State.node] using h

theorem wrappersHeld_pollBatch (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t (h : WrappersHeld st.fg.tree st.envelope) :
    WrappersHeld (AsChainShape.pollBatch release st t).1.fg.tree
      (AsChainShape.pollBatch release st t).1.envelope := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg.blocks = node.fg.blocks := by
    intro as
    induction as with
    | nil => intro node; rfl
    | cons a as ih =>
      intro node
      exact (ih (Node.onAttestation node a).1).trans
        (Goldilocks.Store.onAttestation_fields node.fg.toStore a).1
  have hd : WrappersHeld (st.setNode
      (st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node)).fg.tree
      (st.setNode
        (st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node)).envelope := by
    simp only [wrappersHeld_iff, pendingWrappers_eq, Store.tree, Goldilocks.Store.tree]
    dsimp only [AsChainShape.State.setNode]
    rw [fold]
    simpa only [wrappersHeld_iff, pendingWrappers_eq, Store.tree,
      Goldilocks.Store.tree, AsChainShape.State.node] using h
  have clear (next : AsChainShape.State sp R binding)
      (hh : WrappersHeld next.fg.tree next.envelope) (outbox : List Body) :
      WrappersHeld next.fg.tree
        { next.envelope with outbox := outbox, forwards := [], voteForwards := [] } := by
    constructor
    · exact hh.stored
    · intro o ho
      simp only [pendingWrappers_eq, List.map_nil, List.not_mem_nil] at ho
  unfold AsChainShape.pollBatch
  dsimp only
  split
  · split
    · apply clear
      apply wrappersHeld_fgUpdate
      simpa only [wrappersHeld_iff, pendingWrappers_eq] using hd
    · apply clear
      simpa only [wrappersHeld_iff, pendingWrappers_eq] using hd
  · split
    · apply clear
      exact wrappersHeld_fgUpdate _ _ _ h
    · exact clear _ h _

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev HeldInventory
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  WrappersHeld (st.1 hn).fg.tree (st.1 hn).envelope

omit [DecidableEq V] in
private theorem act_heldInventory
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : HeldInventory S epochOf hn st) :
    HeldInventory S epochOf hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [HeldInventory, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact wrappersHeld_propose _ _ _ s h
  | act s k => exact h
  | pollPropose t =>
    dsimp only [HeldInventory, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simpa only [wrappersHeld_iff, pendingWrappers_eq, AsChainShape.nodeOps] using
      wrappersHeld_nodeTick (S.sign (pubOf E)) (S.release (pubOf E)) (st.1 hn) h
  | poll t =>
    dsimp only [HeldInventory, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact wrappersHeld_pollBatch _ _ (t : Time) h

/-- Native wrapper sources survive all engine events, including recursive
receipts, own releases, queue draining and restart clock transport. -/
theorem step_wrappersHeld
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) (v :
            V)
    (h : WrappersHeld ((w v).st.1 hn).fg.tree ((w v).st.1 hn).envelope) :
    WrappersHeld ((rho.step w e v).st.1 hn).fg.tree
      ((rho.step w e v).st.1 hn).envelope := by
  have hr : ∀ st o hs, HeldInventory S epochOf hn st → HeldInventory S epochOf hn
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn st o
          hs) :=
          by
    intro st o hs h
    exact wrappersHeld_recordOwn (st.1 hn) _ hs h
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.tick_invariant (HeldInventory S epochOf hn) _ _ _
        (fun st d _ h => act_heldInventory S epochOf hn st d h)
        (fun st o hs _ h => hr st o hs h) (by
          simpa only [HeldInventory, wrappersHeld_iff, pendingWrappers_eq,
            protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
            Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps,
            dite_eq_left hn, AsChainShape.nodeOps] using h)
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h
  | deliver u o t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.deliver_invariant (HeldInventory S epochOf hn) _ _ _ _
        (fun st d _ h => act_heldInventory S epochOf hn st d h)
        (fun st o hs _ h => hr st o hs h)
        (wrappersHeld_visit _ _ ((w u).st.1 hn) o h)
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h
  | restart u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      change WrappersHeld
        (NodeAsChainShape.restore (AsChainShape.adapter (S.sign (pubOf E))
          (S.release (pubOf E))) (rho.ownKey u) ((w u).st.1 hn) t).fg.tree
        (NodeAsChainShape.restore (AsChainShape.adapter (S.sign (pubOf E))
          (S.release (pubOf E))) (rho.ownKey u) ((w u).st.1 hn) t).envelope
      simp only [NodeAsChainShape.restore, AsChainShape.adapter, Node.restart, Node.acCall,
        AsChainShape.apply, Goldilocks.AsChainShape.apply, List.foldl_cons,
        List.foldl_nil, AsChainShape.State.node]
      constructor
      · exact h.stored
      · intro o ho
        rw [pendingWrappers_eq] at ho
        obtain ⟨⟨stamp, cs⟩, hq, rfl⟩ := List.mem_map.mp ho
        apply CarrierBlocks.forward_origin ((w u).st.1 hn).envelope.self
        exact h.pending _ (by rw [pendingWrappers_eq]; exact List.mem_map.mpr ⟨_, hq, rfl⟩)
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h

/-- Every header in a durable or pending native carrier comes from the actual
held tree, without validity, honesty, synchrony or collision assumptions. -/
theorem stateAt_wrappersHeld (v : V) (i : Nat) :
    WrappersHeld (stateAt S epochOf rho hn v i).fg.tree
        (stateAt S epochOf rho hn v i).envelope := by
  have init : ∀ v, HeldInventory S epochOf hn (rho.initWorld v).st := by
    intro v
    constructor
    · intro root o ho
      change none = some o at ho
      cases ho
    · intro o ho
      change o ∈ pendingWrappers _ at ho
      rw [pendingWrappers_eq] at ho
      exact False.elim (List.not_mem_nil ho)
  have fold : ∀ (es : List (Model.Event V
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object))
      (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E)),
      (∀ v, HeldInventory S epochOf hn (w v).st) →
      ∀ v, HeldInventory S epochOf hn ((es.foldl rho.step w) v).st := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih =>
      exact fun w h => ih _ (fun v => step_wrappersHeld S epochOf rho hn w e v (h v))
  exact fold (rho.events.take i) rho.initWorld init v

/-- Root-sensitive equality of canonical children in a native carrier. No
collision premise is needed: both roots are the hash of the same header. -/
private theorem held_wire_eq (v : V) (i : Nat)
    {o : Wire (Fintype.card V) S.vote} {B C : Blk (S.params (pubOf E) hn)}
    (hc : C ∈ (stateAt S epochOf rho hn v i).fg.tree) (hpC : C.parent ≠ none)
    (hcontains : Model.Obj.Contains o (blockObj _ C))
    (hd : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (Model.digests rho.hash o)
      (blockObj _ B) = some B)
    (he : blockObj (S.params (pubOf E) hn) (binding := S.vote) B = blockObj _ C) : B = C := by
  have hgC : C.root ≠ (S.params (pubOf E) hn).genesisRoot := by
    intro hg
    have hgen := held_genesis_eq S epochOf rho hn v i hc hg
    exact hpC (hgen ▸ rfl)
  have hrC := (held_root_auth S epochOf rho hn v i hc hgC).1
  have hh := congrArg Model.Obj.msg he
  have ha := congrArg Model.Obj.auth he
  simp only [blockObj_eq, Model.Obj.msg, Model.Msg.item.injEq] at hh
  simp only [blockObj_eq, Model.Obj.auth, Model.Auth.signed.injEq] at ha
  obtain ⟨hrB, hpB, _, _⟩ := decodeBlock_wire hd
  have hhash : rootOf (Model.digests rho.hash o) (headerOf (S.params (pubOf E) hn) C) =
      some (rho.hash (headerOf (S.params (pubOf E) hn) C)) :=
    find?_map_pair rho.hash _ _ (List.mem_filterMap.mpr ⟨_, hcontains, rfl⟩)
  rw [hh, hhash] at hrB
  have hroot : B.root = C.root := (Option.some.inj hrB).symm.trans hrC.symm
  have hs := congrArg Blocks.Header.pos hh
  have hx := congrArg Blocks.Header.input hh
  have hi := congrArg (fun h => decodeInfo (Fintype.card V) h.info) hh
  simp only [headerOf_eq, decodeInfo_encodeInfo, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hpB
  obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.mp hpC
  have hp := congrArg (fun h => parentRoot S.genesisRoot h.parent) hh
  have hparent : B.parent = C.parent := by
    simpa only [headerOf_eq, hb, hc', parentRoot_parentRef] using hp
  change B.slot = C.slot at hs
  change B.input = C.input at hx
  have hv := ha.1
  clear hc hcontains hd he hh ha hrB hrC hhash hp hb hc' hgC hpB hpC
  cases B
  cases C
  simp_all only

/-- A recursively decoded forwarding child of an inventoried native carrier
is held in that same actual store, using the enclosing carrier's digests. -/
theorem carrierBlocks_forward_mem (v : V) (i : Nat)
    {o q : Wire (Fintype.card V) S.vote} {x : Fin (Fintype.card V)}
    {t : Time} {p : Option (Wire (Fintype.card V) S.vote)}
    {B : Blk (S.params (pubOf E) hn)}
    (h : CarrierBlocks (stateAt S epochOf rho hn v i).fg.tree o)
    (hq : Model.Obj.Contains o q)
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
      some (x, t, p, B)) : B ∈ (stateAt S epochOf rho hn v i).fg.tree := by
  have hchild : Model.Obj.Contains q (blockObj (S.params (pubOf E) hn) B) := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    exact Model.Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _))
      (Model.Obj.Contains.refl _)
  obtain ⟨C, hc, hpC, he⟩ := h _ (hq.trans hchild) _ rfl
  have hBC := held_wire_eq S epochOf rho hn v i hc hpC
    (he ▸ hq.trans hchild) (decodeForward_child hd).1 he
  exact hBC ▸ hc

theorem stored_forward_mem (v : V) (i : Nat) (root : Nat)
    {o q : Wire (Fintype.card V) S.vote} {x : Fin (Fintype.card V)}
    {t : Time} {p : Option (Wire (Fintype.card V) S.vote)}
    {B : Blk (S.params (pubOf E) hn)}
    (ho : (stateAt S epochOf rho hn v i).envelope.wrappers root = some o)
    (hq : Model.Obj.Contains o q)
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
      some (x, t, p, B)) : B ∈ (stateAt S epochOf rho hn v i).fg.tree :=
  carrierBlocks_forward_mem S epochOf rho hn v i
    ((stateAt_wrappersHeld S epochOf rho hn v i).stored root o ho) hq hd

theorem pending_forward_mem (v : V) (i : Nat)
    {o q : Wire (Fintype.card V) S.vote} {x : Fin (Fintype.card V)}
    {t : Time} {p : Option (Wire (Fintype.card V) S.vote)}
    {B : Blk (S.params (pubOf E) hn)}
    (ho : o ∈ pendingWrappers (stateAt S epochOf rho hn v i).envelope)
    (hq : Model.Obj.Contains o q)
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
      some (x, t, p, B)) : B ∈ (stateAt S epochOf rho hn v i).fg.tree :=
  carrierBlocks_forward_mem S epochOf rho hn v i
    ((stateAt_wrappersHeld S epochOf rho hn v i).pending o ho) hq hd

end Consensus.Goldilocks.Dynasty.Simulation
