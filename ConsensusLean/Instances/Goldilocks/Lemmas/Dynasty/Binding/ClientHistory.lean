module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Invariants
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
public import ConsensusLean.Instances.Goldilocks.DynastyAsChainShape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Operations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock
public import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLean.Lemmas.Model.Objects

public section
namespace Consensus.Goldilocks.Dynasty.Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

/-- Every fork-local state is a valid input to the unchanged durable client,
including keys whose chain remains the empty replay. -/
theorem entry_input {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) (r : Nat) :
    1 ≤ (st.σ r).h ∧ (st.σ r).hj < (st.σ r).h ∧
      ∀ p ∈ (st.σ r).pending, p.1 < (st.σ r).h := by
  have ho := replay_ordered { P.fg with registry := R } (chains_replay hs r)
  exact ⟨ho.one_le_h, ho.hj_lt_h, fun p hp => (ho.pending p hp).2.trans_lt ho.hj_lt_h⟩

end Consensus.Goldilocks.Dynasty.Store

namespace Consensus.Goldilocks.Dynasty
namespace Guard

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : Goldilocks.AsChainShape.VoteBinding}

private theorem block_record (encode : (goldilocksNode sp).Payload → Nat)
    (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R) (t : Time)
    (B : Goldilocks.AsChainShape.Blk sp) :
    (Node.onBlock encode self st t B).1.record = st.record := by
  classical
  unfold Node.onBlock
  split
  · rfl
  · split <;> rfl

private theorem one_record (io : Goldilocks.AsChainShape.VoteAuth sp.n binding)
    (hs : List (Blocks.Header Goldilocks.AsChainShape.Info × Nat))
    (st : AsChainShape.State sp R binding) (o : Goldilocks.AsChainShape.Wire sp.n binding) :
    (NodeAsChainShape.processOne (Goldilocks.AsChainShape.wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.node.record =
      st.envelope.node.record := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · simp only [AsChainShape.adapter, AsChainShape.apply, Goldilocks.AsChainShape.relayIf]
    split <;> exact block_record _ _ _ _ _
  · rfl
  · dsimp only [AsChainShape.adapter, AsChainShape.apply, Goldilocks.AsChainShape.relayIf]
    split <;> rfl
  · rfl

mutual
private theorem visit_record (io : Goldilocks.AsChainShape.VoteAuth sp.n binding)
    (hs : List (Blocks.Header Goldilocks.AsChainShape.Info × Nat))
    (st : AsChainShape.State sp R binding) (o : Goldilocks.AsChainShape.Wire sp.n binding) :
    (NodeAsChainShape.visit (Goldilocks.AsChainShape.wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.node.record =
      st.envelope.node.record := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact one_record io hs st _
    · exact (visits_record io hs _ cs).trans (one_record io hs st _)

private theorem visits_record (io : Goldilocks.AsChainShape.VoteAuth sp.n binding)
    (hs : List (Blocks.Header Goldilocks.AsChainShape.Info × Nat))
    (st : AsChainShape.State sp R binding) (os : List (Goldilocks.AsChainShape.Wire sp.n binding)) :
    (NodeAsChainShape.visitList (Goldilocks.AsChainShape.wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.node.record =
      st.envelope.node.record := by
  cases os with
  | nil => rfl
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact (visits_record io hs _ os).trans (visit_record io hs st o)
end

private theorem process_record (st : AsChainShape.State sp R binding)
    (o : Goldilocks.AsChainShape.Wire sp.n binding)
    (hs : List (Blocks.Header Goldilocks.AsChainShape.Info × Nat)) :
    (AsChainShape.process st o hs).envelope.node.record = st.envelope.node.record :=
  visit_record _ hs st o

private theorem recordOwn_record (st : AsChainShape.State sp R binding)
    (o : Goldilocks.AsChainShape.Wire sp.n binding)
    (hs : List (Blocks.Header Goldilocks.AsChainShape.Info × Nat)) :
    (AsChainShape.recordOwn st o hs).envelope.node.record = st.envelope.node.record := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · unfold NodeAsChainShape.recordBlock
    split
    · exact block_record _ _ _ _ _
    · rfl
  · rfl

private def HasHistory (key : Fin sp.n) (st : AsChainShape.State sp R binding)
    (signed : FG.Att sp.n → Prop) : Prop :=
  st.envelope.self = key ∧
    Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg ∧
    ∃ inputs : List (FG.ChainState sp.n), FG.EntryInputs sp.toParams.fg inputs ∧
      st.envelope.node.record = (FG.Record.run key FG.Record.empty inputs).1 ∧
      ∀ a, signed a → a ∈ (FG.Record.run key FG.Record.empty inputs).2

private theorem history_mono {key : Fin sp.n} {st : AsChainShape.State sp R binding}
    {p q : FG.Att sp.n → Prop} (h : HasHistory key st p) (hp : ∀ a, q a → p a) :
    HasHistory key st q := by
  obtain ⟨hk, hr, ins, hi, he, hout⟩ := h
  exact ⟨hk, hr, ins, hi, he, fun a ha => hout a (hp a ha)⟩

private theorem update_history (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool)
    (hreach : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    (inputs : List (FG.ChainState sp.n)) (hi : FG.EntryInputs sp.toParams.fg inputs)
    (hr : st.envelope.node.record = (FG.Record.run st.envelope.self FG.Record.empty inputs).1) :
    ∃ inputs' : List (FG.ChainState sp.n), FG.EntryInputs sp.toParams.fg inputs' ∧
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).envelope.node.record =
        (FG.Record.run st.envelope.self FG.Record.empty inputs').1 ∧
      (FG.Record.run st.envelope.self FG.Record.empty inputs).2 ⊆
        (FG.Record.run st.envelope.self FG.Record.empty inputs').2 := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact ⟨inputs, hi, hr, fun _ h => h⟩
  · rename_i C hC
    split
    · exact ⟨inputs, hi, hr, fun _ h => h⟩
    · rename_i a Λ' ha
      let σ := st.fg.σ (st.fg.σ C.root).Th
      have hsign : st.envelope.node.record.createAtt st.envelope.self σ = some (a, Λ') := ha
      have hrun : FG.Record.run st.envelope.self FG.Record.empty (inputs ++ [σ]) =
          (Λ', (FG.Record.run st.envelope.self FG.Record.empty inputs).2 ++ [a]) := by
        rw [Goldilocks.Store.run_append, ← hr, hsign]
      refine ⟨inputs ++ [σ], ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hi x hx
        · obtain rfl := List.mem_singleton.mp hx
          exact Store.entry_input hreach _
      · rw [hrun]
        dsimp only [AsChainShape.adapter]
        split <;> rfl
      · rw [hrun]
        exact List.subset_append_left _ _

private theorem update_history_sign (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool)
    (hreach : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    (inputs : List (FG.ChainState sp.n)) (hi : FG.EntryInputs sp.toParams.fg inputs)
    (hr : st.envelope.node.record = (FG.Record.run st.envelope.self FG.Record.empty inputs).1)
    {C : Goldilocks.AsChainShape.Blk sp} {a : FG.Att sp.n} {Λ' : FG.Record}
    (hC : ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 =
      some C)
    (ha : st.fg.toStore.attest st.envelope.node.record st.envelope.self C = some (a, Λ')) :
    FG.EntryInputs sp.toParams.fg (inputs ++ [st.fg.σ (st.fg.σ C.root).Th]) ∧
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).envelope.node.record =
        (FG.Record.run st.envelope.self FG.Record.empty
          (inputs ++ [st.fg.σ (st.fg.σ C.root).Th])).1 ∧
      a ∈ (FG.Record.run st.envelope.self FG.Record.empty
        (inputs ++ [st.fg.σ (st.fg.σ C.root).Th])).2 := by
  have hsign : st.envelope.node.record.createAtt st.envelope.self
      (st.fg.σ (st.fg.σ C.root).Th) = some (a, Λ') := ha
  have hrun : FG.Record.run st.envelope.self FG.Record.empty
      (inputs ++ [st.fg.σ (st.fg.σ C.root).Th]) =
      (Λ', (FG.Record.run st.envelope.self FG.Record.empty inputs).2 ++ [a]) := by
    rw [Goldilocks.Store.run_append, ← hr, hsign]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hi x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact Store.entry_input hreach _
  · unfold NodeAsChainShape.fgUpdate
    dsimp only [AsChainShape.adapter] at hC ⊢
    change (AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 = some C at hC
    rw [hC]
    dsimp only [AsChainShape.State.node]
    rw [ha, hrun]
    by_cases hrel : release st.envelope.self st.envelope.now = true
    · simp [AsChainShape.State.setNode, hrel, Node.onAttestation]
    · simp [AsChainShape.State.setNode, hrel]
  · rw [hrun]
    exact List.mem_append_right _ List.mem_cons_self

private theorem history_recordOwn {key : Fin sp.n}
    {st : AsChainShape.State sp R binding} {signed : FG.Att sp.n → Prop}
    (h : HasHistory key st signed) (o : Goldilocks.AsChainShape.Wire sp.n binding)
    (hs : List (Blocks.Header Goldilocks.AsChainShape.Info × Nat)) :
    HasHistory key (AsChainShape.recordOwn st o hs) signed := by
  obtain ⟨hk, hr, ins, hi, he, hout⟩ := h
  exact ⟨(congrArg Prod.fst (Simulation.recordOwn_identity st o hs)).trans hk,
    Simulation.recordOwn_reachable st _ o hs hr,
    ins, hi, (recordOwn_record st o hs).trans he, hout⟩

private theorem history_pollBatch {key : Fin sp.n}
    {st : AsChainShape.State sp R binding} {signed : FG.Att sp.n → Prop}
    (h : HasHistory key st signed) (t : Time) (release : Fin sp.n → Time → Bool) :
    HasHistory key (AsChainShape.pollBatch release st t).1 signed := by
  obtain ⟨hk, hr, ins, hi, he, hout⟩ := h
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      (as.foldl (fun n a => (Node.onAttestation n a).1) node).record = node.record := by
    intro as
    induction as with
    | nil => exact fun _ => rfl
    | cons a as ih => exact fun node => ih _
  have foldReach : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload node.fg →
      Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload
        (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg := by
    intro as
    induction as with
    | nil => exact fun _ h => h
    | cons a as ih => exact fun node h => ih _ (Simulation.onAttestation_reachable _ _ node a h)
  refine ⟨(congrArg Prod.fst (Simulation.pollBatch_identity st release t)).trans hk,
    Simulation.pollBatch_reachable st _ release t hr, ?_⟩
  unfold AsChainShape.pollBatch
  dsimp only
  split
  · rename_i hflush
    have hrec : ({ (st.setNode
        (st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node)) with
        envelope := { (st.setNode
          (st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node)).envelope
          with held := [] } }).envelope.node.record =
        (FG.Record.run st.envelope.self FG.Record.empty ins).1 := by
      exact (fold _ _).trans (hk ▸ he)
    split
    · obtain ⟨ins', hi', he', ho⟩ := update_history _ _ release
        (foldReach _ _ hr) ins hi hrec
      refine ⟨ins', hi', ?_, fun a ha => ?_⟩
      · simpa only [AsChainShape.State.setNode, hk] using he'
      · simpa only [AsChainShape.State.setNode, hk] using ho (hk ▸ hout a ha)
    · exact ⟨ins, hi, (fold _ _).trans he, hout⟩
  · split
    · obtain ⟨ins', hi', he', ho⟩ := update_history st _ release hr ins hi (hk ▸ he)
      exact ⟨ins', hi', by simpa only [hk] using he',
        fun a ha => by simpa only [hk] using ho (hk ▸ hout a ha)⟩
    · exact ⟨ins, hi, he, hout⟩

private theorem history_process {key : Fin sp.n}
    {st : AsChainShape.State sp R binding} {signed : FG.Att sp.n → Prop}
    (h : HasHistory key st signed) (o : Goldilocks.AsChainShape.Wire sp.n binding)
    (hs : List (Blocks.Header Goldilocks.AsChainShape.Info × Nat)) :
    HasHistory key (AsChainShape.process st o hs) signed := by
  obtain ⟨hk, hr, ins, hi, he, hout⟩ := h
  exact ⟨(congrArg Prod.fst (Simulation.process_identity st o hs)).trans hk,
    Simulation.process_reachable st _ hs o hr,
    ins, hi, (process_record st o hs).trans he, hout⟩

private theorem history_tick {key : Fin sp.n}
    {st : AsChainShape.State sp R binding} {signed : FG.Att sp.n → Prop}
    (h : HasHistory key st signed) (sign release : Fin sp.n → Time → Bool) :
    HasHistory key (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st) signed := by
  classical
  obtain ⟨hk, hr, ins, hi, he, hout⟩ := h
  refine ⟨(congrArg Prod.fst (Simulation.nodeTick_identity st sign release)).trans hk,
    ?_, ins, hi, ?_, hout⟩
  · rw [Simulation.nodeTick_fg]; exact hr
  · unfold NodeAsChainShape.nodeTick
    split <;> exact he

private theorem history_propose {key : Fin sp.n}
    {st : AsChainShape.State sp R binding} {signed : FG.Att sp.n → Prop}
    (h : HasHistory key st signed) (sign release : Fin sp.n → Time → Bool) (slot : Blocks.Slot) :
    HasHistory key (NodeAsChainShape.propose
      (Goldilocks.AsChainShape.wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st slot).1 signed := by
  obtain ⟨hk, hr, ins, hi, he, hout⟩ := h
  refine ⟨(congrArg Prod.fst (Simulation.propose_identity st sign release slot)).trans hk,
    ?_, ins, hi, ?_, hout⟩
  · rw [Simulation.propose_fg]; exact hr
  · unfold NodeAsChainShape.propose
    dsimp only
    split <;> exact he

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev History (key : Fin (Fintype.card V))
    (st : (protoOf (compiled (AsChainShape.goldilocks S P)) E).State) :=
  HasHistory key (st.1 hn) (fun _ => False)

omit [DecidableEq V] in
private theorem act_history (key : Fin (Fintype.card V))
    (st : (protoOf (compiled (AsChainShape.goldilocks S P)) E).State)
    (d : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (h : History S P hn key st) :
    History S P hn key ((protoOf (compiled (AsChainShape.goldilocks S P)) E).act st d).1 := by
  cases d with
  | act s k => exact h
  | propose s hs =>
    dsimp only [History, protoOf, compiled, compile, withMempool,
      AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact history_propose h _ _ s
  | pollPropose t =>
    dsimp only [History, protoOf, compiled, compile, withMempool,
      AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact history_tick h _ _
  | poll t =>
    dsimp only [History, protoOf, compiled, compile,
      AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact history_pollBatch h (t : Time) _

/-- Every actual durable client record has a valid unchanged-client input history,
even across dynasty rotations, queued release and engine restart. -/
theorem engine_record_history (v : V) (i : Nat) :
    ∃ inputs : List (FG.ChainState (Fintype.card V)),
      FG.EntryInputs (S.params (pubOf E) hn).toParams.fg inputs ∧
      (Simulation.stateAt S P rho hn v i).envelope.node.record =
        (FG.Record.run (rho.ownKey v) FG.Record.empty inputs).1 := by
  have record : ∀ key st o hs, History S P hn key st →
      History S P hn key
        ((protoOf (compiled (AsChainShape.goldilocks S P)) E).recordOwn st o hs) := by
    intro key st o hs h
    exact history_recordOwn h o hs
  have hist : ∀ i v, History S P hn (rho.ownKey v) (rho.stateBefore i v).st := by
    intro i
    induction i with
    | zero =>
      intro v
      exact ⟨rfl, .refl, [], (by intro x hx; cases hx), rfl, (by simp)⟩
    | succ i ih =>
      intro v
      cases he : rho.events[i]? with
      | none =>
        simpa only [Model.Run.stateBefore, List.take_add_one, he,
          Option.toList_none, List.append_nil] using ih v
      | some ev =>
        rw [rho.stateBefore_succ he]
        cases ev with
        | tick u t =>
          by_cases huv : u = v
          · subst u
            simp only [Model.Run.step, Function.update_self]
            apply rho.tick_invariant (History S P hn (rho.ownKey v)) _ v t
            · intro st d _ hd
              exact act_history S P hn _ st d hd
            · intro st o hs _ hr
              exact record _ st o hs hr
            · exact ih v
          · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih v
        | deliver u o t =>
          by_cases huv : u = v
          · subst u
            simp only [Model.Run.step, Function.update_self]
            apply rho.deliver_invariant (History S P hn (rho.ownKey v)) _ v o t
            · intro st d _ hd
              exact act_history S P hn _ st d hd
            · intro st o hs _ hr
              exact record _ st o hs hr
            · exact history_process (ih v) o _
          · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih v
        | restart u t =>
          by_cases huv : u = v
          · subst u
            simp only [Model.Run.step, Function.update_self]
            obtain ⟨_, hr, ins, hi, he, hout⟩ := ih v
            exact ⟨rfl, hr, ins, hi, he, hout⟩
          · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih v
  obtain ⟨_, _, ins, hi, hr, _⟩ := hist i v
  exact ⟨ins, hi, hr⟩

end Guard
end Consensus.Goldilocks.Dynasty
end
