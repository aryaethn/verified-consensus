module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Invariants
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
public import ConsensusLean.Instances.Goldilocks.DynastyAsChainShape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Operations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Outbox
public import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.DutyFold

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

/-- Admission of delayed own attestations preserves the durable signing history. -/
private theorem history_pollAdmitted {key : Fin sp.n}
    {st : AsChainShape.State sp R binding} {signed : FG.Att sp.n → Prop}
    (h : HasHistory key st signed) (release : Fin sp.n → Time → Bool) :
    HasHistory key (Simulation.pollAdmitted release st) signed := by
  obtain ⟨hk, hr, ins, hi, he, hout⟩ := h
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      (as.foldl (fun n a => (Node.onAttestation n a).1) node).record = node.record ∧
      (Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload node.fg →
        Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload
          (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg) := by
    intro as
    induction as with
    | nil => exact fun _ => ⟨rfl, id⟩
    | cons a as ih =>
      intro node
      exact ⟨(ih _).1, fun h => (ih _).2 (Simulation.onAttestation_reachable _ _ node a h)⟩
  rw [Simulation.pollAdmitted_eq]
  split
  · exact ⟨hk, (fold _ _).2 hr, ins, hi, (fold _ _).1.trans he, hout⟩
  · exact ⟨hk, hr, ins, hi, he, hout⟩

/-- A source update extends the valid client history by its exact generated attestation. -/
private theorem history_update_sign {key : Fin sp.n}
    {st : AsChainShape.State sp R binding} {signed : FG.Att sp.n → Prop}
    (h : HasHistory key st signed) (release : Fin sp.n → Time → Bool)
    {C : Goldilocks.AsChainShape.Blk sp} {a : FG.Att sp.n} {Λ' : FG.Record}
    (hC : ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 =
      some C)
    (ha : st.fg.toStore.attest st.envelope.node.record st.envelope.self C = some (a, Λ')) :
    HasHistory key
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release) st)
      (fun b => signed b ∨ b = a) := by
  obtain ⟨hk, hr, ins, hi, he, hout⟩ := h
  obtain ⟨hi', he', ha'⟩ := update_history_sign st (fun _ _ => true) release hr ins hi
    (hk ▸ he) hC ha
  refine ⟨(congrArg Prod.fst (Simulation.fgUpdate_identity st _ release)).trans hk,
    Simulation.fgUpdate_reachable st _ _ release hr, _, hi', ?_, ?_⟩
  · simpa only [hk] using he'
  · intro b hb
    rcases hb with hb | rfl
    · have hrun : FG.Record.run key FG.Record.empty
          (ins ++ [st.fg.σ (st.fg.σ C.root).Th]) =
          (Λ', (FG.Record.run key FG.Record.empty ins).2 ++ [a]) := by
        have hs : st.envelope.node.record.createAtt key
            (st.fg.σ (st.fg.σ C.root).Th) = some (a, Λ') := by
          change st.envelope.node.record.createAtt st.envelope.self
            (st.fg.σ (st.fg.σ C.root).Th) = some (a, Λ') at ha
          simpa only [hk] using ha
        rw [Goldilocks.Store.run_append, ← he, hs]
      rw [hrun]
      exact List.mem_append_left _ (hout b hb)
    · simpa only [hk] using ha'

/-- The native poll signs only after flushing, from that exact admitted state. -/
private theorem history_pollBatch_sign {key : Fin sp.n}
    {st : AsChainShape.State sp R binding} {signed : FG.Att sp.n → Prop}
    (h : HasHistory key st signed) (t : Time) (release : Fin sp.n → Time → Bool)
    (hdue : (Simulation.pollAdmitted release st).envelope.fgDue = true)
    {C : Goldilocks.AsChainShape.Blk sp} {a : FG.Att sp.n} {Λ' : FG.Record}
    (hC : ((goldilocksNode sp).toFG (Simulation.pollAdmitted release st).node.ac
      (Simulation.pollAdmitted release st).node.fg.toStore.toFrame
      (Simulation.pollAdmitted release st).envelope.now).2 = some C)
    (ha : (Simulation.pollAdmitted release st).fg.toStore.attest
      (Simulation.pollAdmitted release st).envelope.node.record
      (Simulation.pollAdmitted release st).envelope.self C = some (a, Λ')) :
    HasHistory key (AsChainShape.pollBatch release st t).1
      (fun b => signed b ∨ b = a) := by
  have h' := history_update_sign (history_pollAdmitted h release) release hC ha
  have he : (AsChainShape.pollBatch release st t).1.envelope.self =
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release)
        (Simulation.pollAdmitted release st)).envelope.self := by
    rw [Simulation.pollAdmitted_eq] at hdue ⊢
    unfold AsChainShape.pollBatch
    dsimp only
    rw [hdue]
    rfl
  have hf : (AsChainShape.pollBatch release st t).1.fg =
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release)
        (Simulation.pollAdmitted release st)).fg := by
    rw [Simulation.pollAdmitted_eq] at hdue ⊢
    unfold AsChainShape.pollBatch
    dsimp only
    rw [hdue]
    rfl
  have hr : (AsChainShape.pollBatch release st t).1.envelope.node.record =
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release)
        (Simulation.pollAdmitted release st)).envelope.node.record := by
    rw [Simulation.pollAdmitted_eq] at hdue ⊢
    unfold AsChainShape.pollBatch
    dsimp only
    rw [hdue]
    rfl
  obtain ⟨hk, hreach, ins, hi, hrec, hout⟩ := h'
  exact ⟨he.trans hk, hf ▸ hreach, ins, hi, hr.trans hrec, hout⟩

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

private def Queued (st : Goldilocks.AsChainShape.State sp binding)
    (signed : FG.Att sp.n → Prop) : Prop :=
  (∀ w, Goldilocks.AsChainShape.Body.att w ∈ st.outbox →
    ∃ a : FG.Att sp.n, w = Goldilocks.AsChainShape.encodeAtt a ∧ signed a) ∧
    ∀ a ∈ st.held, signed a

private theorem queued_mono {st : Goldilocks.AsChainShape.State sp binding}
    {p q : FG.Att sp.n → Prop} (h : Queued st p) (hp : ∀ a, p a → q a) : Queued st q :=
  ⟨fun w hw => (h.1 w hw).imp fun a ⟨he, ha⟩ => ⟨he, hp a ha⟩,
    fun a ha => hp a (h.2 a ha)⟩

private theorem queued_apply (st : AsChainShape.State sp R binding) origin r
    {signed : FG.Att sp.n → Prop} (h : Queued st.envelope signed) :
    Queued (AsChainShape.apply st origin r).envelope signed := by
  constructor
  · intro w hw
    change Goldilocks.AsChainShape.Body.att w ∈ st.envelope.outbox ++
      AsChainShape.emitted st.envelope.voteIO r.2 at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact h.1 w hw
    · simp only [AsChainShape.emitted, List.mem_flatMap] at hw
      obtain ⟨c, _, hc⟩ := hw
      cases c with
      | fg _ => exact False.elim (List.not_mem_nil hc)
      | ac l =>
        obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hc
        cases AsChainShape.ownToken st.envelope.voteIO e.msg <;> simp at he
  · exact h.2

private theorem queued_propose (st : AsChainShape.State sp R binding) sign release s
    {signed : FG.Att sp.n → Prop} (h : Queued st.envelope signed) :
    Queued (NodeAsChainShape.propose
      (Goldilocks.AsChainShape.wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1.envelope signed := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> exact h

private theorem queued_tick (st : AsChainShape.State sp R binding) sign release
    {signed : FG.Att sp.n → Prop} (h : Queued st.envelope signed) :
    Queued (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope signed := by
  classical
  unfold NodeAsChainShape.nodeTick
  split
  · exact queued_apply _ none _ h
  · exact h

private theorem queued_relay (st : Goldilocks.AsChainShape.State sp binding)
    (c : Prop) [Decidable c] (o : Goldilocks.AsChainShape.Wire sp.n binding)
    {signed : FG.Att sp.n → Prop} (h : Queued st signed) :
    Queued (Goldilocks.AsChainShape.relayIf st c o) signed := by
  unfold Goldilocks.AsChainShape.relayIf
  split <;> exact h

private theorem queued_one (io : Goldilocks.AsChainShape.VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o {signed : FG.Att sp.n → Prop}
    (h : Queued st.envelope signed) :
    Queued (NodeAsChainShape.processOne (Goldilocks.AsChainShape.wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope signed := by
  classical
  unfold NodeAsChainShape.processOne
  split <;> (try exact h)
  all_goals dsimp only [AsChainShape.adapter]
  all_goals first
    | exact queued_apply _ _ _ h
    | exact queued_relay _ _ _ (queued_apply _ _ _ h)

mutual
private theorem queued_visit (io : Goldilocks.AsChainShape.VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Goldilocks.AsChainShape.Wire sp.n binding)
    {signed : FG.Att sp.n → Prop} (h : Queued st.envelope signed) :
    Queued (NodeAsChainShape.visit (Goldilocks.AsChainShape.wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope signed := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact queued_one io hs st _ h
    · exact queued_visits io hs _ cs (queued_one io hs st _ h)

private theorem queued_visits (io : Goldilocks.AsChainShape.VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Goldilocks.AsChainShape.Wire sp.n binding))
    {signed : FG.Att sp.n → Prop} (h : Queued st.envelope signed) :
    Queued (NodeAsChainShape.visitList (Goldilocks.AsChainShape.wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope signed := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact queued_visits io hs _ os (queued_visit io hs st o h)
end

private theorem queued_process (st : AsChainShape.State sp R binding) o hs
    {signed : FG.Att sp.n → Prop} (h : Queued st.envelope signed) :
    Queued (AsChainShape.process st o hs).envelope signed :=
  queued_visit _ hs st o h

private theorem queued_recordOwn (st : AsChainShape.State sp R binding) o hs
    {signed : FG.Att sp.n → Prop} (h : Queued st.envelope signed) :
    Queued (AsChainShape.recordOwn st o hs).envelope signed := by
  classical
  unfold AsChainShape.recordOwn
  split
  · exact h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact queued_apply _ _ _ h
    · exact h
  · exact h

private theorem queued_update (st : AsChainShape.State sp R binding)
    (release : Fin sp.n → Time → Bool) {signed : FG.Att sp.n → Prop}
    (h : Queued st.envelope signed) :
    Queued (NodeAsChainShape.fgUpdate
      (AsChainShape.adapter (fun _ _ => true) release) st).envelope
      (fun a => signed a ∨ ∃ C Λ',
        ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 =
          some C ∧
        st.fg.toStore.attest st.envelope.node.record st.envelope.self C = some (a, Λ')) := by
  have hold : Queued st.envelope (fun a => signed a ∨ ∃ C Λ',
      ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 =
        some C ∧
      st.fg.toStore.attest st.envelope.node.record st.envelope.self C = some (a, Λ')) :=
    queued_mono h (fun a ha => Or.inl ha)
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact hold
  · rename_i C hC
    split
    · exact hold
    · rename_i a Λ' ha
      have fresh : signed a ∨ ∃ C Λ',
          ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 =
            some C ∧
          st.fg.toStore.attest st.envelope.node.record st.envelope.self C = some (a, Λ') :=
        Or.inr ⟨C, Λ', hC, ha⟩
      dsimp only [AsChainShape.adapter]
      split
      · constructor
        · intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · exact hold.1 w hw
          · exact ⟨a, Goldilocks.AsChainShape.Body.att.inj (List.mem_singleton.mp hw), fresh⟩
        · exact hold.2
      · constructor
        · exact hold.1
        · intro b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact hold.2 b hb
          · exact (List.mem_singleton.mp hb) ▸ fresh

private theorem queued_pollBatch (st : AsChainShape.State sp R binding)
    (release : Fin sp.n → Time → Bool) (t : Time) {signed : FG.Att sp.n → Prop}
    (h : Queued st.envelope signed) :
    let fresh := fun a => (Simulation.pollAdmitted release st).envelope.fgDue = true ∧
      ∃ C Λ', ((goldilocksNode sp).toFG (Simulation.pollAdmitted release st).node.ac
        (Simulation.pollAdmitted release st).node.fg.toStore.toFrame
        (Simulation.pollAdmitted release st).envelope.now).2 = some C ∧
        (Simulation.pollAdmitted release st).fg.toStore.attest
          (Simulation.pollAdmitted release st).envelope.node.record
          (Simulation.pollAdmitted release st).envelope.self C = some (a, Λ')
    Queued (AsChainShape.pollBatch release st t).1.envelope (fun a => signed a ∨ fresh a) ∧
      ∀ w cs, (Goldilocks.AsChainShape.Body.att w, cs) ∈
        (AsChainShape.pollBatch release st t).2 →
        ∃ a : FG.Att sp.n, w = Goldilocks.AsChainShape.encodeAtt a ∧ cs = [] ∧
          (signed a ∨ fresh a) := by
  dsimp only
  have had : Queued (Simulation.pollAdmitted release st).envelope signed := by
    rw [Simulation.pollAdmitted_eq]
    split
    · exact ⟨h.1, fun _ ha => False.elim (List.not_mem_nil ha)⟩
    · exact h
  have hpre : Queued (Simulation.pollPrepared release st).envelope
      (fun a => signed a ∨ (Simulation.pollAdmitted release st).envelope.fgDue = true ∧
        ∃ C Λ', ((goldilocksNode sp).toFG (Simulation.pollAdmitted release st).node.ac
          (Simulation.pollAdmitted release st).node.fg.toStore.toFrame
          (Simulation.pollAdmitted release st).envelope.now).2 = some C ∧
          (Simulation.pollAdmitted release st).fg.toStore.attest
            (Simulation.pollAdmitted release st).envelope.node.record
            (Simulation.pollAdmitted release st).envelope.self C = some (a, Λ')) := by
    rw [Simulation.pollPrepared_eq]
    dsimp only
    split
    · rename_i hd
      exact queued_mono (queued_update _ release had)
        (fun a ha => ha.imp_right fun hs => ⟨hd, hs⟩)
    · exact queued_mono had (fun _ ha => Or.inl ha)
  constructor
  · have hh : (AsChainShape.pollBatch release st t).1.envelope.held =
        (Simulation.pollPrepared release st).envelope.held := by
      rw [Simulation.pollPrepared_eq, Simulation.pollAdmitted_eq]
      rfl
    exact ⟨fun w hw => hpre.1 w (List.mem_of_mem_drop
      (Simulation.pollBatch_outbox release st t ▸ hw)), hh ▸ hpre.2⟩
  · intro w cs hm
    have heq : (AsChainShape.pollBatch release st t).2 =
        ((Simulation.pollPrepared release st).envelope.outbox.head?.map
          (fun b => (b, []))).toList ++
        (st.envelope.forwards.map fun p => (.forward p.1, p.2)) ++
        (st.envelope.voteForwards.map fun p =>
          (.voteForward p.1 (Goldilocks.AsChainShape.encodeVote p.2.1), [p.2.2])) ++
        (if release st.envelope.self st.envelope.now && st.envelope.ticked then
          st.envelope.held.map fun a => (.att (Goldilocks.AsChainShape.encodeAtt a), [])
          else []) := by
      rw [Simulation.pollPrepared_eq, Simulation.pollAdmitted_eq]
      rfl
    rw [heq] at hm
    simp only [List.mem_append] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · obtain ⟨body, hb, he⟩ := Option.mem_toList.mp hm |> Option.mem_map.mp
      have he' := Prod.mk.inj he
      obtain ⟨a, hw, ha⟩ := hpre.1 w (he'.1 ▸ List.mem_of_head? hb)
      exact ⟨a, hw, he'.2.symm, ha⟩
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      cases he
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      cases he
    · split at hm
      · obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
        have he' := Prod.mk.inj he
        exact ⟨a, (Goldilocks.AsChainShape.Body.att.inj he'.1).symm,
          he'.2.symm, Or.inl (h.2 a ha)⟩
      · exact False.elim (List.not_mem_nil hm)

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev History (key : Fin (Fintype.card V))
    (st : (protoOf (compiled (AsChainShape.goldilocks S P)) E).State)
    (signed : FG.Att (Fintype.card V) → Prop := fun _ => False) :=
  HasHistory key (st.1 hn) signed

omit [DecidableEq V] in
private theorem act_history {signed : FG.Att (Fintype.card V) → Prop}
    (key : Fin (Fintype.card V))
    (st : (protoOf (compiled (AsChainShape.goldilocks S P)) E).State)
    (d : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (h : History S P hn key st signed) :
    History S P hn key ((protoOf (compiled (AsChainShape.goldilocks S P)) E).act st d).1
      signed := by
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

omit [DecidableEq V] in
private theorem history_release (key : Fin (Fintype.card V))
    {signed : FG.Att (Fintype.card V) → Prop} :
    ∀ (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) cs,
      History S P hn key nd.st signed →
      History S P hn key ((Model.releaseAll
        (protoOf (compiled (AsChainShape.goldilocks S P)) E)
        rho.hash key nd cs).1.st) signed
  | nd, [], h => h
  | nd, c :: cs, h => by
    unfold Model.releaseAll
    split
    · exact history_release key _ cs (history_recordOwn h c _)
    · exact history_release key nd cs h

omit [DecidableEq V] in
private theorem history_duty {v : V} {signed : FG.Att (Fintype.card V) → Prop}
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) (d)
    (h : History S P hn (rho.ownKey v) nd.st signed) :
    History S P hn (rho.ownKey v) (rho.dutyStep v nd d).1.st signed := by
  unfold Model.Run.dutyStep
  split
  · exact history_release S P rho hn _ _ _ (act_history S P hn _ _ _ h)
  · exact h

/-- A selected poll generates from the state after held-attestation admission. -/
private def Signs (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (d : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (a : FG.Att (Fintype.card V)) : Prop :=
  ∃ k : Nat, d = .poll k ∧ rho.ownKey v ∈ rho.sel .poll ∧
    let st := Simulation.pollAdmitted (S.release (pubOf E)) (nd.st.1 hn)
    st.envelope.fgDue = true ∧ ∃ C Λ',
      ((goldilocksNode (S.params (pubOf E) hn)).toFG st.node.ac
        st.node.fg.toStore.toFrame st.envelope.now).2 = some C ∧
      st.fg.toStore.attest st.envelope.node.record st.envelope.self C = some (a, Λ')

omit [DecidableEq V] in
private theorem history_duty_sign {v : V} {signed : FG.Att (Fintype.card V) → Prop}
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) (d)
    (h : History S P hn (rho.ownKey v) nd.st signed) :
    History S P hn (rho.ownKey v) (rho.dutyStep v nd d).1.st
      (fun a => signed a ∨ Signs S P rho hn v nd d a) := by
  classical
  by_cases hex : ∃ a, Signs S P rho hn v nd d a
  · obtain ⟨a, k, rfl, hsel, hdue, C, Λ', hC, ha⟩ := hex
    have hsign := history_pollBatch_sign h k (S.release (pubOf E)) hdue hC ha
    have hall : History S P hn (rho.ownKey v) (rho.dutyStep v nd (.poll k)).1.st
        (fun b => signed b ∨ b = a) := by
      unfold Model.Run.dutyStep
      simp only [show (protoOf (compiled (AsChainShape.goldilocks S P)) E).role (.poll k)
          = .poll from rfl, hsel, ↓reduceIte]
      apply history_release S P rho hn
      dsimp only [protoOf, compiled, compile, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact hsign
    apply history_mono hall
    intro b hb
    rcases hb with hb | ⟨k', hk', _, _, C', Λ'', hC', hb⟩
    · exact Or.inl hb
    · have heq : C' = C := Option.some.inj (hC'.symm.trans hC)
      subst C'
      exact Or.inr (congrArg Prod.fst (Option.some.inj (hb.symm.trans ha)))
  · apply history_mono (history_duty S P rho hn nd d h)
    intro a ha
    exact ha.elim id (fun hs => False.elim (hex ⟨a, hs⟩))

omit [DecidableEq V] in
private theorem history_duties_sign {v : V} {signed : FG.Att (Fintype.card V) → Prop}
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) (ds)
    (h : History S P hn (rho.ownKey v) nd.st signed) :
    History S P hn (rho.ownKey v) (rho.runDuties v nd ds).1.st
      (fun a => signed a ∨ ∃ q d, ds[q]? = some d ∧
        Signs S P rho hn v (rho.runDuties v nd (ds.take q)).1 d a) := by
  induction ds using List.reverseRecOn with
  | nil =>
    apply history_mono h
    intro a ha
    rcases ha with ha | ⟨q, d, hq, _⟩
    · exact ha
    · simp at hq
  | append_singleton ds d ih =>
    rw [rho.runDuties_append_fst]
    change HasHistory _ ((rho.dutyStep v (rho.runDuties v nd ds).1 d).1.st.1 hn) _
    apply history_mono (history_duty_sign S P rho hn _ d ih)
    intro a ha
    rcases ha with ha | ⟨q, d', hq, hs⟩
    · exact Or.inl (Or.inl ha)
    · by_cases hlt : q < ds.length
      · have hq' : ds[q]? = some d' := by simpa [List.getElem?_append, hlt] using hq
        exact Or.inl (Or.inr ⟨q, d', hq', by
          simpa only [List.take_append_of_le_length (Nat.le_of_lt hlt)] using hs⟩)
      · have hbound : q < (ds ++ [d]).length := List.getElem?_eq_some_iff.mp hq |>.1
        have heq : q = ds.length := by
          simp only [List.length_append, List.length_singleton] at hbound
          omega
        subst q
        have hd : d' = d := by simpa using hq.symm
        subst d'
        exact Or.inr (by simpa using hs)

/-- An actual duty prefix, after event clock installation or delivery processing. -/
inductive EngineDutyCut (v : V) (i p : Nat) :
    Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) → Prop where
  | tick {t : Time} (he : rho.events[i]? = some (.tick v t))
      (hw : E.awake v t = true)
      (hp : p ≤ ((protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t).length) :
      EngineDutyCut v i p
        (rho.runDuties v
          ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
            (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
            (rho.stateBefore i v).seen⟩
          (((protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t).take p)).1
  | deliver {t : Time} {o : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object}
      (he : rho.events[i]? = some (.deliver v o t))
      (hp : p ≤ ((protoOf (compiled (AsChainShape.goldilocks S P)) E).deliverDuties t).length) :
      EngineDutyCut v i p
        (rho.runDuties v
          ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).process
            (rho.stateBefore i v).st o (Model.digests rho.hash o),
            (rho.stateBefore i v).seen ++ [o]⟩
          (((protoOf (compiled (AsChainShape.goldilocks S P)) E).deliverDuties t).take p)).1

/-- A selected poll's exact native signing, including the preceding held flush. -/
def EngineSignsAt (v : V) (i p : Nat) (a : FG.Att (Fintype.card V)) : Prop :=
  ∃ nd, EngineDutyCut S P rho v i p nd ∧ ∃ k : Nat,
    ((∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ((protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t)[p]? = some (.poll k)) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (AsChainShape.goldilocks S P)) E).deliverDuties t)[p]? =
          some (.poll k)) ∧
    rho.ownKey v ∈ rho.sel .poll ∧
    let st := Simulation.pollAdmitted (S.release (pubOf E)) (nd.st.1 hn)
    st.envelope.fgDue = true ∧ ∃ C Λ',
      ((goldilocksNode (S.params (pubOf E) hn)).toFG st.node.ac
        st.node.fg.toStore.toFrame st.envelope.now).2 = some C ∧
      st.fg.toStore.attest st.envelope.node.record st.envelope.self C = some (a, Λ')

private theorem signs_tick {v : V} {i q : Nat} {a : FG.Att (Fintype.card V)} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (hs : EngineSignsAt S P rho hn v i q a) :
    ∃ d, ((protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t)[q]? = some d ∧
      Signs S P rho hn v (rho.runDuties v
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
        (((protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t).take q)).1 d a := by
  obtain ⟨nd, hc, k, hk, hsel, hdue, C, Λ', hC, ha⟩ := hs
  cases hc with
  | tick he' hw hp =>
    cases Option.some.inj (he'.symm.trans he)
    rcases hk with ⟨t', he'', _, hlookup⟩ | ⟨t', o, he'', _⟩
    · cases Option.some.inj (he''.symm.trans he)
      exact ⟨.poll k, hlookup, k, rfl, hsel, hdue, C, Λ', hC, ha⟩
    · cases Option.some.inj (he''.symm.trans he)
  | deliver he' hp => cases Option.some.inj (he'.symm.trans he)

private theorem signs_deliver {v : V} {i q : Nat} {a : FG.Att (Fintype.card V)} {t : Time} {o}
    (he : rho.events[i]? = some (.deliver v o t)) (hs : EngineSignsAt S P rho hn v i q a) :
    ∃ d, ((protoOf (compiled (AsChainShape.goldilocks S P)) E).deliverDuties t)[q]? = some d ∧
      Signs S P rho hn v (rho.runDuties v
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).process
          (rho.stateBefore i v).st o (Model.digests rho.hash o),
          (rho.stateBefore i v).seen ++ [o]⟩
        (((protoOf (compiled (AsChainShape.goldilocks S P)) E).deliverDuties t).take q)).1 d a := by
  obtain ⟨nd, hc, k, hk, hsel, hdue, C, Λ', hC, ha⟩ := hs
  cases hc with
  | tick he' hw hp => cases Option.some.inj (he'.symm.trans he)
  | deliver he' hp =>
    cases Option.some.inj (he'.symm.trans he)
    rcases hk with ⟨t', he'', _, _⟩ | ⟨t', o', he'', hlookup⟩
    · cases Option.some.inj (he''.symm.trans he)
    · cases Option.some.inj (he''.symm.trans he)
      exact ⟨.poll k, hlookup, k, rfl, hsel, hdue, C, Λ', hC, ha⟩

private theorem signs_event {v : V} {i q : Nat} {a : FG.Att (Fintype.card V)}
    (hs : EngineSignsAt S P rho hn v i q a) :
    ∃ e, rho.events[i]? = some e ∧ e.node = v := by
  obtain ⟨nd, hc, _⟩ := hs
  cases hc with
  | tick he hw hp => exact ⟨_, he, rfl⟩
  | deliver he hp => exact ⟨_, he, rfl⟩

private theorem history_events (v : V) (i : Nat) :
    History S P hn (rho.ownKey v) (rho.stateBefore i v).st
      (fun a => ∃ j q, j < i ∧ EngineSignsAt S P rho hn v j q a) := by
  induction i with
  | zero =>
    exact ⟨rfl, .refl, [], (by intro x hx; cases hx), rfl,
      (by rintro a ⟨j, q, hj, _⟩; omega)⟩
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      have hst : rho.stateBefore (i + 1) = rho.stateBefore i := by
        simp only [Model.Run.stateBefore, List.take_add_one, he,
          Option.toList_none, List.append_nil]
      rw [hst]
      apply history_mono ih
      rintro a ⟨j, q, hj, hs⟩
      refine ⟨j, q, ?_, hs⟩
      by_contra hnlt
      have : j = i := by omega
      subst j
      obtain ⟨e, he', _⟩ := signs_event S P rho hn hs
      simp [he] at he'
    | some e =>
      rw [rho.stateBefore_succ he]
      cases e with
      | tick u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self, Model.Run.tick]
          split
          · apply history_release S P rho hn
            apply history_mono (history_duties_sign S P rho hn
              ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
                (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
                (rho.stateBefore i v).seen⟩ _ ih)
            rintro a ⟨j, q, hj, hs⟩
            by_cases hji : j < i
            · exact Or.inl ⟨j, q, hji, hs⟩
            · have : j = i := by omega
              subst j
              obtain ⟨d, hd, hsign⟩ := signs_tick S P rho hn he hs
              exact Or.inr ⟨q, d, hd, hsign⟩
          · rename_i hw
            apply history_mono ih
            rintro a ⟨j, q, hj, hs⟩
            refine ⟨j, q, ?_, hs⟩
            by_contra hnlt
            have : j = i := by omega
            subst j
            obtain ⟨nd, hc, _⟩ := hs
            cases hc with
            | tick he' hw' hp =>
              cases Option.some.inj (he'.symm.trans he)
              exact hw hw'
            | deliver he' hp => cases Option.some.inj (he'.symm.trans he)
        · simp only [Model.Run.step, Function.update_of_ne (Ne.symm huv)]
          apply history_mono ih
          rintro a ⟨j, q, hj, hs⟩
          refine ⟨j, q, ?_, hs⟩
          by_contra hnlt
          have : j = i := by omega
          subst j
          obtain ⟨e', he', hv'⟩ := signs_event S P rho hn hs
          cases Option.some.inj (he'.symm.trans he)
          exact huv hv'
      | deliver u o t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self, Model.Run.deliver]
          apply history_release S P rho hn
          apply history_mono (history_duties_sign S P rho hn _ _
            (history_process ih o (Model.digests rho.hash o)))
          rintro a ⟨j, q, hj, hs⟩
          by_cases hji : j < i
          · exact Or.inl ⟨j, q, hji, hs⟩
          · have : j = i := by omega
            subst j
            obtain ⟨d, hd, hsign⟩ := signs_deliver S P rho hn he hs
            exact Or.inr ⟨q, d, hd, hsign⟩
        · simp only [Model.Run.step, Function.update_of_ne (Ne.symm huv)]
          apply history_mono ih
          rintro a ⟨j, q, hj, hs⟩
          refine ⟨j, q, ?_, hs⟩
          by_contra hnlt
          have : j = i := by omega
          subst j
          obtain ⟨e', he', hv'⟩ := signs_event S P rho hn hs
          cases Option.some.inj (he'.symm.trans he)
          exact huv hv'
      | restart u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          have hi : History S P hn (rho.ownKey v)
              (((protoOf (compiled (AsChainShape.goldilocks S P)) E).restore (rho.ownKey v)
                ((protoOf (compiled (AsChainShape.goldilocks S P)) E).durable
                  (rho.stateBefore i v).st) t))
              (fun a => ∃ j q, j < i ∧ EngineSignsAt S P rho hn v j q a) := by
            obtain ⟨_, hr, ins, hi, he', hout⟩ := ih
            exact ⟨rfl, hr, ins, hi, he', hout⟩
          apply history_mono hi
          rintro a ⟨j, q, hj, hs⟩
          refine ⟨j, q, ?_, hs⟩
          by_contra hnlt
          have : j = i := by omega
          subst j
          obtain ⟨nd, hc, _⟩ := hs
          cases hc with
          | tick he' hw hp => cases Option.some.inj (he'.symm.trans he)
          | deliver he' hp => cases Option.some.inj (he'.symm.trans he)
        · simp only [Model.Run.step, Function.update_of_ne (Ne.symm huv)]
          apply history_mono ih
          rintro a ⟨j, q, hj, hs⟩
          refine ⟨j, q, ?_, hs⟩
          by_contra hnlt
          have : j = i := by omega
          subst j
          obtain ⟨e', he', hv'⟩ := signs_event S P rho hn hs
          cases Option.some.inj (he'.symm.trans he)
          exact huv hv'

/-- Every generated attestation before an event belongs to one valid durable-client run. -/
theorem engine_event_signing_history (v : V) (i : Nat) :
    ∃ inputs, FG.EntryInputs (S.params (pubOf E) hn).toParams.fg inputs ∧
      (Simulation.stateAt S P rho hn v i).envelope.node.record =
        (FG.Record.run (rho.ownKey v) FG.Record.empty inputs).1 ∧
      ∀ j q a, j < i → EngineSignsAt S P rho hn v j q a →
        a ∈ (FG.Record.run (rho.ownKey v) FG.Record.empty inputs).2 := by
  obtain ⟨_, _, ins, hi, hr, hout⟩ := history_events S P rho hn v i
  exact ⟨ins, hi, hr, fun j q a hj hs => hout a ⟨j, q, hj, hs⟩⟩

/-- Durable-client safety applies to any two actual native engine signings. -/
theorem engine_signings_nonFraming {v : V} {i p j q : Nat}
    {a b : FG.Att (Fintype.card V)}
    (ha : EngineSignsAt S P rho hn v i p a) (hb : EngineSignsAt S P rho hn v j q b) :
    ¬ FG.slashable a b := by
  obtain ⟨inputs, hi, _, hs⟩ := engine_event_signing_history S P rho hn v (max i j + 1)
  exact FG.client_safety _ _ inputs hi a (hs i p a (by omega) ha)
    b (hs j q b (by omega) hb)

/-- Every actual durable client record has a valid unchanged-client input history,
even across dynasty rotations, queued release and engine restart. -/
theorem engine_record_history (v : V) (i : Nat) :
    ∃ inputs : List (FG.ChainState (Fintype.card V)),
      FG.EntryInputs (S.params (pubOf E) hn).toParams.fg inputs ∧
      (Simulation.stateAt S P rho hn v i).envelope.node.record =
        (FG.Record.run (rho.ownKey v) FG.Record.empty inputs).1 := by
  obtain ⟨_, _, ins, hi, hr, _⟩ := history_events S P rho hn v i
  exact ⟨ins, hi, hr⟩

end Guard
end Consensus.Goldilocks.Dynasty
end
