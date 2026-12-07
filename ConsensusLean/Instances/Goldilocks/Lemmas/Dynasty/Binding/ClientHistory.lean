module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Invariants
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Operations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Outbox
public import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.AttGuard

set_option linter.style.longFile 2000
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
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev History (key : Fin (Fintype.card V))
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).State)
    (signed : FG.Att (Fintype.card V) → Prop := fun _ => False) :=
  HasHistory key (st.1 hn) signed

omit [DecidableEq V] in
private theorem act_history {signed : FG.Att (Fintype.card V) → Prop}
    (key : Fin (Fintype.card V))
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty)
    (h : History S P hn key st signed) :
    History S P hn key
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act st d).1
      signed := by
  cases d with
  | act s k => exact h
  | propose s hs =>
    dsimp only [History, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact history_propose h _ _ s
  | pollPropose t =>
    dsimp only [History, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact history_tick h _ _
  | poll t =>
    dsimp only [History, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact history_pollBatch h (t : Time) _

omit [DecidableEq V] in
private theorem history_release (key : Fin (Fintype.card V))
    {signed : FG.Att (Fintype.card V) → Prop} :
    ∀ (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) cs,
      History S P hn key nd.st signed →
      History S P hn key ((Model.releaseAll
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
        rho.hash key nd cs).1.st) signed
  | nd, [], h => h
  | nd, c :: cs, h => by
    unfold Model.releaseAll
    split
    · exact history_release key _ cs (history_recordOwn h c _)
    · exact history_release key nd cs h

omit [DecidableEq V] in
private theorem history_duty {v : V} {signed : FG.Att (Fintype.card V) → Prop}
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) (d)
    (h : History S P hn (rho.ownKey v) nd.st signed) :
    History S P hn (rho.ownKey v) (rho.dutyStep v nd d).1.st signed := by
  unfold Model.Run.dutyStep
  split
  · exact history_release S P rho hn _ _ _ (act_history S P hn _ _ _ h)
  · exact h

/-- A selected poll generates from the state after held-attestation admission. -/
private def Signs (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty)
    (a : FG.Att (Fintype.card V)) : Prop :=
  ∃ k : Nat, d = .poll k ∧ rho.ownKey v ∈ rho.sel .poll ∧
    let st := Simulation.pollAdmitted (S.release (pubOf E)) (nd.st.1 hn)
    st.envelope.fgDue = true ∧ ∃ C Λ',
      ((goldilocksNode (S.params (pubOf E) hn)).toFG st.node.ac
        st.node.fg.toStore.toFrame st.envelope.now).2 = some C ∧
      st.fg.toStore.attest st.envelope.node.record st.envelope.self C = some (a, Λ')

omit [DecidableEq V] in
private theorem queued_release (key : Fin (Fintype.card V))
    {signed : FG.Att (Fintype.card V) → Prop} :
    ∀ (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) cs,
      Queued (nd.st.1 hn).envelope signed →
      Queued
          ((Model.releaseAll (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
        rho.hash key nd cs).1.st.1 hn).envelope signed
  | nd, [], h => h
  | nd, c :: cs, h => by
    unfold Model.releaseAll
    split
    · exact queued_release key _ cs
        (queued_recordOwn (nd.st.1 hn) c (Model.digests rho.hash c) h)
    · exact queued_release key nd cs h

omit [DecidableEq V] in
private theorem queued_duty {v : V} {signed : FG.Att (Fintype.card V) → Prop}
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) (d)
    (h : Queued (nd.st.1 hn).envelope signed) :
    Queued ((rho.dutyStep v nd d).1.st.1 hn).envelope
      (fun a => signed a ∨ Signs S P rho hn v nd d a) := by
  unfold Model.Run.dutyStep
  split
  · rename_i hsel
    apply queued_release S P rho hn
    cases d with
    | act s k => exact queued_mono h fun _ ha => Or.inl ha
    | propose s hs =>
      dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact queued_mono (queued_propose _ _ _ _ h) fun _ ha => Or.inl ha
    | pollPropose t =>
      dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact queued_mono (queued_tick _ _ _ h) fun _ ha => Or.inl ha
    | poll t =>
      dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      apply queued_mono (queued_pollBatch (nd.st.1 hn) (S.release (pubOf E)) t h).1
      intro a ha
      rcases ha with ha | ⟨hd, ha⟩
      · exact Or.inl ha
      · exact Or.inr ⟨t, rfl, hsel, hd, ha⟩
  · exact queued_mono h (fun _ ha => Or.inl ha)

omit [DecidableEq V] in
private theorem queued_duties {v : V} {signed : FG.Att (Fintype.card V) → Prop}
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) (ds)
    (h : Queued (nd.st.1 hn).envelope signed) :
    Queued ((rho.runDuties v nd ds).1.st.1 hn).envelope
      (fun a => signed a ∨ ∃ q d, ds[q]? = some d ∧
        Signs S P rho hn v (rho.runDuties v nd (ds.take q)).1 d a) := by
  induction ds using List.reverseRecOn with
  | nil => exact queued_mono h (fun _ ha => Or.inl ha)
  | append_singleton ds d ih =>
    rw [rho.runDuties_append_fst]
    change Queued ((rho.dutyStep v (rho.runDuties v nd ds).1 d).1.st.1 hn).envelope _
    apply queued_mono (queued_duty S P rho hn _ d ih)
    intro a ha
    rcases ha with (ha | ⟨q, d', hq, hs⟩) | hs
    · exact Or.inl ha
    · have hlt : q < ds.length := List.getElem?_eq_some_iff.mp hq |>.1
      refine Or.inr ⟨q, d', ?_, ?_⟩
      · simpa [List.getElem?_append, hlt] using hq
      · simpa only [List.take_append_of_le_length (Nat.le_of_lt hlt)] using hs
    · exact Or.inr ⟨ds.length, d, by simp, by simpa using hs⟩

omit [DecidableEq V] in
private theorem history_duty_sign {v : V} {signed : FG.Att (Fintype.card V) → Prop}
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) (d)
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
      simp only
          [show (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).role
          (.poll k)
          = .poll from rfl, hsel, ↓reduceIte]
      apply history_release S P rho hn
      dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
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
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) (ds)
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
    Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E) → Prop where
  | tick {t : Time} (he : rho.events[i]? = some (.tick v t))
      (hw : E.awake v t = true)
      (hp : p ≤
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t).length)
          :
      EngineDutyCut v i p
        (rho.runDuties v
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
            (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
            (rho.stateBefore i v).seen⟩
          (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t).take
              p)).1
  | deliver {t : Time}
      {o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object}
      (he : rho.events[i]? = some (.deliver v o t))
      (hp : p ≤
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
          t).length) :
      EngineDutyCut v i p
        (rho.runDuties v
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process
            (rho.stateBefore i v).st o (Model.digests rho.hash o),
            (rho.stateBefore i v).seen ++ [o]⟩
          (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
              t).take p)).1

/-- A selected poll's exact native signing, including the preceding held flush. -/
def EngineSignsAt (v : V) (i p : Nat) (a : FG.Att (Fintype.card V)) : Prop :=
  ∃ nd, EngineDutyCut S P rho v i p nd ∧ ∃ k : Nat,
    ((∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t)[p]? =
            some (.poll k)) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
            t)[p]? =
          some (.poll k)) ∧
    rho.ownKey v ∈ rho.sel .poll ∧
    let st := Simulation.pollAdmitted (S.release (pubOf E)) (nd.st.1 hn)
    st.envelope.fgDue = true ∧ ∃ C Λ',
      ((goldilocksNode (S.params (pubOf E) hn)).toFG st.node.ac
        st.node.fg.toStore.toFrame st.envelope.now).2 = some C ∧
      st.fg.toStore.attest st.envelope.node.record st.envelope.self C = some (a, Λ')

/-- Exact introduction and elimination rule for native signing provenance. -/
theorem engineSignsAt_iff (v : V) (i p : Nat) (a : FG.Att (Fintype.card V)) :
    EngineSignsAt S P rho hn v i p a ↔
      ∃ nd, EngineDutyCut S P rho v i p nd ∧ ∃ k : Nat,
        ((∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
            ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t)[p]? =
              some (.poll k)) ∨
          ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
            ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
                t)[p]? =
              some (.poll k)) ∧
        rho.ownKey v ∈ rho.sel .poll ∧
        let st := Simulation.pollAdmitted (S.release (pubOf E)) (nd.st.1 hn)
        st.envelope.fgDue = true ∧ ∃ C Λ',
          ((goldilocksNode (S.params (pubOf E) hn)).toFG st.node.ac
            st.node.fg.toStore.toFrame st.envelope.now).2 = some C ∧
          st.fg.toStore.attest st.envelope.node.record st.envelope.self C = some (a, Λ') := by
  rfl

private theorem signs_tick {v : V} {i q : Nat} {a : FG.Att (Fintype.card V)} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (hs : EngineSignsAt S P rho hn v i q a) :
    ∃ d, ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t)[q]? =
        some d ∧
      Signs S P rho hn v (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t).take
            q)).1 d a := by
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
    ∃ d,
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
        t)[q]? = some d ∧
      Signs S P rho hn v (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process
          (rho.stateBefore i v).st o (Model.digests rho.hash o),
          (rho.stateBefore i v).seen ++ [o]⟩
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
            t).take q)).1 d a := by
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

private theorem signs_of_tick {v : V} {i q : Nat} {t : Time} {d} {a}
    (he : rho.events[i]? = some (.tick v t)) (hw : E.awake v t = true)
    (hd : ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t)[q]? =
        some d)
    (hs : Signs S P rho hn v (rho.runDuties v
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
        (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
        (rho.stateBefore i v).seen⟩
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t).take q)).1
          d a) :
    EngineSignsAt S P rho hn v i q a := by
  obtain ⟨k, rfl, hsel, hdue, C, Λ', hC, ha⟩ := hs
  exact ⟨_, .tick he hw (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1),
    k, Or.inl ⟨t, he, hw, hd⟩, hsel, hdue, C, Λ', hC, ha⟩

private theorem signs_of_deliver {v : V} {i q : Nat} {t : Time} {o d a}
    (he : rho.events[i]? = some (.deliver v o t))
    (hd :
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
        t)[q]? = some d)
    (hs : Signs S P rho hn v (rho.runDuties v
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process
        (rho.stateBefore i v).st o (Model.digests rho.hash o),
        (rho.stateBefore i v).seen ++ [o]⟩
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
          t).take q)).1 d a) :
    EngineSignsAt S P rho hn v i q a := by
  obtain ⟨k, rfl, hsel, hdue, C, Λ', hC, ha⟩ := hs
  exact ⟨_, .deliver he (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1),
    k, Or.inr ⟨t, o, he, hd⟩, hsel, hdue, C, Λ', hC, ha⟩

private theorem queued_before (v : V) (i : Nat) :
    Queued ((rho.stateBefore i v).st.1 hn).envelope
      (fun a => ∃ j q, j < i ∧ EngineSignsAt S P rho hn v j q a) := by
  induction i with
  | zero => constructor <;> intro _ h <;> cases h
  | succ i ih =>
    have hold : ∀ a, (∃ j q, j < i ∧ EngineSignsAt S P rho hn v j q a) →
        ∃ j q, j < i + 1 ∧ EngineSignsAt S P rho hn v j q a := by
      rintro a ⟨j, q, hj, hs⟩
      exact ⟨j, q, by omega, hs⟩
    cases he : rho.events[i]? with
    | none =>
      have hst : rho.stateBefore (i + 1) = rho.stateBefore i := by
        simp only [Model.Run.stateBefore, List.take_add_one, he,
          Option.toList_none, List.append_nil]
      rw [hst]
      exact queued_mono ih hold
    | some e =>
      rw [rho.stateBefore_succ he]
      cases e with
      | tick u t =>
        by_cases hu : v = u
        · subst u
          simp only [Model.Run.step, Function.update_self, Model.Run.tick]
          split
          · rename_i hw
            apply queued_release S P rho hn
            apply queued_mono (queued_duties S P rho hn
              ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
                (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
                (rho.stateBefore i v).seen⟩ _ ih)
            rintro a (ha | ⟨q, d, hd, hs⟩)
            · exact hold a ha
            · exact ⟨i, q, by omega, signs_of_tick S P rho hn he hw hd hs⟩
          · exact queued_mono ih hold
        · simpa only [Model.Run.step, Function.update_of_ne hu] using queued_mono ih hold
      | deliver u o t =>
        by_cases hu : v = u
        · subst u
          simp only [Model.Run.step, Function.update_self, Model.Run.deliver]
          apply queued_release S P rho hn
          apply queued_mono (queued_duties S P rho hn
            ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process
              (rho.stateBefore i v).st o (Model.digests rho.hash o),
              (rho.stateBefore i v).seen ++ [o]⟩ _
            (queued_process ((rho.stateBefore i v).st.1 hn) o (Model.digests rho.hash o) ih))
          rintro a (ha | ⟨q, d, hd, hs⟩)
          · exact hold a ha
          · exact ⟨i, q, by omega, signs_of_deliver S P rho hn he hd hs⟩
        · simpa only [Model.Run.step, Function.update_of_ne hu] using queued_mono ih hold
      | restart u t =>
        by_cases hu : v = u
        · subst u
          simp only [Model.Run.step, Function.update_self]
          apply queued_mono (p := fun a => ∃ j q,
            j < i ∧ EngineSignsAt S P rho hn v j q a) (hp := hold)
          change Queued (NodeAsChainShape.restore
            (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
            (rho.ownKey v) ((rho.stateBefore i v).st.1 hn) t).envelope _
          unfold NodeAsChainShape.restore
          dsimp only [AsChainShape.adapter]
          exact queued_apply _ none _ ih
        · simpa only [Model.Run.step, Function.update_of_ne hu] using queued_mono ih hold

private theorem queued_cut {v : V} {i p : Nat} {nd}
    (hc : EngineDutyCut S P rho v i p nd) :
    Queued (nd.st.1 hn).envelope (fun a => ∃ j q, (j < i ∨ j = i ∧ q < p) ∧
      EngineSignsAt S P rho hn v j q a) := by
  cases hc with
  | tick he hw hp =>
    rename_i t
    apply queued_mono (queued_duties S P rho hn
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
        (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
        (rho.stateBefore i v).seen⟩ _ (queued_before S P rho hn v i))
    rintro a (⟨j, q, hj, ha⟩ | ⟨q, d, hd, ha⟩)
    · exact ⟨j, q, Or.inl hj, ha⟩
    · have hq : q < p := lt_of_lt_of_le
        (List.getElem?_eq_some_iff.mp hd).1 (List.length_take_le _ _)
      rw [List.getElem?_take_of_lt hq] at hd
      simp only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hq)] at ha
      exact ⟨i, q, Or.inr ⟨rfl, hq⟩, signs_of_tick S P rho hn he hw hd ha⟩
  | deliver he hp =>
    rename_i t o
    apply queued_mono (queued_duties S P rho hn
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process
        (rho.stateBefore i v).st o (Model.digests rho.hash o),
        (rho.stateBefore i v).seen ++ [o]⟩ _
      (queued_process ((rho.stateBefore i v).st.1 hn) o (Model.digests rho.hash o)
        (queued_before S P rho hn v i)))
    rintro a (⟨j, q, hj, ha⟩ | ⟨q, d, hd, ha⟩)
    · exact ⟨j, q, Or.inl hj, ha⟩
    · have hq : q < p := lt_of_lt_of_le
        (List.getElem?_eq_some_iff.mp hd).1 (List.length_take_le _ _)
      rw [List.getElem?_take_of_lt hq] at hd
      simp only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hq)] at ha
      exact ⟨i, q, Or.inr ⟨rfl, hq⟩, signs_of_deliver S P rho hn he hd ha⟩

/-- Delayed release retains the actual earlier engine signing. -/
theorem engine_held_att_signed {v : V} {i p : Nat} {nd}
    (hc : EngineDutyCut S P rho v i p nd) {a : FG.Att (Fintype.card V)}
    (hm : a ∈ (nd.st.1 hn).envelope.held) :
    ∃ j q, (j < i ∨ j = i ∧ q < p) ∧ EngineSignsAt S P rho hn v j q a :=
  (queued_cut S P rho hn hc).2 a hm

/-- Every emitted attestation was generated no later than its releasing poll. -/
theorem engine_batch_att_signed_bounded {v : V} {i p : Nat} {nd} {k : Nat}
    (hc : EngineDutyCut S P rho v i p nd)
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t)[p]? =
            some (.poll k)) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
            t)[p]? =
          some (.poll k))
    (hsel : rho.ownKey v ∈ rho.sel .poll) {w cs}
    (hm : (Body.att w, cs) ∈
      (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) k).2) :
    ∃ a j q, w = encodeAtt a ∧ cs = [] ∧ (j < i ∨ j = i ∧ q ≤ p) ∧
      EngineSignsAt S P rho hn v j q a := by
  have hq : Queued (nd.st.1 hn).envelope
      (fun a => ∃ j q, (j < i ∨ j = i ∧ q ≤ p) ∧ EngineSignsAt S P rho hn v j q a) :=
    queued_mono (queued_cut S P rho hn hc)
    (fun _ ⟨j, q, hj, ha⟩ =>
      ⟨j, q, hj.imp_right (fun h => ⟨h.1, h.2.le⟩), ha⟩)
  obtain ⟨a, he, hcs, ha⟩ :=
    (queued_pollBatch (nd.st.1 hn) (S.release (pubOf E)) k hq).2 w cs hm
  rcases ha with ⟨j, q, hj, ha⟩ | ⟨hdue, C, Λ', hC, ha⟩
  · exact ⟨a, j, q, he, hcs, hj, ha⟩
  · exact ⟨a, i, p, he, hcs, Or.inr ⟨rfl, le_refl _⟩,
      nd, hc, k, hd, hsel, hdue, C, Λ', hC, ha⟩

/-- Every emitted attestation was generated by an actual engine poll. -/
theorem engine_batch_att_signed {v : V} {i p : Nat} {nd} {k : Nat}
    (hc : EngineDutyCut S P rho v i p nd)
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t)[p]? =
            some (.poll k)) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
            t)[p]? =
          some (.poll k))
    (hsel : rho.ownKey v ∈ rho.sel .poll) {w cs}
    (hm : (Body.att w, cs) ∈
      (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) k).2) :
    ∃ a j q, w = encodeAtt a ∧ cs = [] ∧ EngineSignsAt S P rho hn v j q a := by
  obtain ⟨a, j, q, he, hcs, _, hs⟩ := engine_batch_att_signed_bounded S P rho hn hc hd hsel hm
  exact ⟨a, j, q, he, hcs, hs⟩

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
              ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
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
              (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).restore
                  (rho.ownKey v)
                ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).durable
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

private theorem cut_self {v : V} {i p : Nat} {nd}
    (hc : EngineDutyCut S P rho v i p nd) :
    (nd.st.1 hn).envelope.self = rho.ownKey v := by
  have hi := history_events S P rho hn v i
  cases hc with
  | tick he hw hp =>
    rename_i t
    have hclock : History S P hn (rho.ownKey v)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t))
        (fun a => ∃ j q, j < i ∧ EngineSignsAt S P rho hn v j q a) := hi
    exact (history_duties_sign S P rho hn
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
        (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
        (rho.stateBefore i v).seen⟩ _ hclock).1
  | deliver he hp =>
    exact (history_duties_sign S P rho hn _ _
      (history_process hi _ _)).1

private theorem signing_val {v : V} {i p : Nat} {a : FG.Att (Fintype.card V)}
    (ha : EngineSignsAt S P rho hn v i p a) : a.val = rho.ownKey v := by
  obtain ⟨nd, hc, k, hd, hsel, hdue, C, Λ', hC, ha⟩ := ha
  have hv := (FG.Record.createAtt_some ha).1
  have hk : (Simulation.pollAdmitted (S.release (pubOf E)) (nd.st.1 hn)).envelope.self =
      (nd.st.1 hn).envelope.self := by
    rw [Simulation.pollAdmitted_eq]
    split <;> rfl
  exact hv.trans (hk.trans (cut_self S P rho hn hc))

omit [DecidableEq V] in
private theorem release_duty_at (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) (ds)
    {o} (ho : o ∈ (rho.runDuties v nd ds).2) :
    ∃ p d, ds[p]? = some d ∧
      o ∈ (rho.dutyStep v (rho.runDuties v nd (ds.take p)).1 d).2 := by
  induction ds using List.reverseRecOn with
  | nil => cases ho
  | append_singleton ds d ih =>
    rw [rho.runDuties_append] at ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨p, d', hp, ho⟩ := ih ho
      have hlt := (List.getElem?_eq_some_iff.mp hp).1
      refine ⟨p, d', ?_, ?_⟩
      · simpa [List.getElem?_append, hlt] using hp
      · simpa only [List.take_append_of_le_length (Nat.le_of_lt hlt)] using ho
    · exact ⟨ds.length, d, by simp,
        by simpa only [List.take_left, rho.runDuties_cons, rho.runDuties_nil,
          List.append_nil] using ho⟩

private theorem released_poll_at_bounded {v : V} {i p : Nat} {nd}
    (hc : EngineDutyCut S P rho v i p nd) {d} {a : FG.Att (Fintype.card V)}
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t)[p]? =
            some d) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
            t)[p]? = some d)
    (hr : attObj a ∈ (rho.dutyStep v nd d).2) :
    a.val = rho.ownKey v ∧ ∃ j q, (j < i ∨ j = i ∧ q ≤ p) ∧
      EngineSignsAt S P rho hn v j q a := by
  unfold Model.Run.dutyStep at hr
  split at hr
  · rename_i hsel
    have hcand := Model.releaseAll_subset _ _ _ _ _ hr
    obtain ⟨m, cs, hm, _, _, he⟩ := rho.mem_signedCandidate.mp hcand
    change (Model.Obj.mk (.signed a.val (ShapeRole.poll : ShapeRole S.vote.Kind))
      (.data (Body.att (encodeAtt a))) [] : Wire (Fintype.card V) S.vote) = _ at he
    obtain ⟨hauth, hmsg, hcs⟩ := Model.Obj.mk.inj he
    subst m cs
    cases d with
    | act s k => exact absurd hm List.not_mem_nil
    | propose s hs =>
      have hh : (ShapeRole.poll : ShapeRole S.vote.Kind) = .proposer s := by
        injection hauth with _ h
        have hr :
            (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).candidateRole
            (.propose s hs) (.data (.att (encodeAtt a))) = .proposer s := by
          change (S.vote.candidateRole _ (.propose s hs) (.data (.att (encodeAtt a)))).getD
            (.proposer s) = .proposer s
          rw [Goldilocks.Simulation.candidateRole_of_not_vote _ _ _ _ fun _ _ h => by cases h]
          rfl
        exact h.trans hr
      cases hh
    | pollPropose t =>
      dsimp only [protoOf, compiled, compile, withMempool,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps] at hm
      rw [dite_eq_left hn] at hm
      cases hm
    | poll t =>
      dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps] at hm
      rw [dite_eq_left hn] at hm
      obtain ⟨⟨b, cs⟩, hb, heq⟩ := List.mem_map.mp hm
      obtain ⟨hb', hcs'⟩ := Prod.mk.inj heq
      cases Model.Msg.data.inj hb'
      change cs = [] at hcs'
      subst cs
      obtain ⟨b, j, q, heq, _, hj, hs⟩ := engine_batch_att_signed_bounded S P rho hn hc hd hsel hb
      have hab : a = b := by
        have hh := congrArg (decodeAtt (Fintype.card V)) heq
        simpa only [Goldilocks.Simulation.decodeAtt_encodeAtt, Option.some.injEq] using hh
      subst b
      exact ⟨signing_val S P rho hn hs, j, q, hj, hs⟩
  · cases hr

private theorem released_poll_at {v : V} {i p : Nat} {nd}
    (hc : EngineDutyCut S P rho v i p nd) {d} {a : FG.Att (Fintype.card V)}
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t)[p]? =
            some d) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
            t)[p]? = some d)
    (hr : attObj a ∈ (rho.dutyStep v nd d).2) :
    a.val = rho.ownKey v ∧ ∃ j q, EngineSignsAt S P rho hn v j q a := by
  obtain ⟨hv, j, q, _, hs⟩ := released_poll_at_bounded S P rho hn hc hd hr
  exact ⟨hv, j, q, hs⟩

omit [DecidableEq V] in
private theorem att_not_gossip
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (k : Fin (Fintype.card V)) (t : Time) (a : FG.Att (Fintype.card V)) :
    attObj a ∉
        (Model.releaseAll (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
      rho.hash k nd
      (Model.gossipCandidates
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E) nd.st t)).2 := by
  intro ha
  obtain ⟨mc, _, he⟩ := Model.mem_gossipCandidates.mp
    (Model.releaseAll_subset _ _ _ _ _ ha)
  have hh := congrArg Model.Obj.auth he
  cases hh

/-- Release retains a signing source no later than its engine event. -/
theorem released_att_signed_at_bounded {v : V} {i : Nat} {t : Time}
    (hs : rho.SendsAt v i t) {a : FG.Att (Fintype.card V)}
    (ha : attObj a ∈ rho.releasesAt i) :
    ∃ j q, j ≤ i ∧ EngineSignsAt S P rho hn v j q a := by
  rcases hs with he | ⟨o, he⟩
  · simp only [Model.Run.releasesAt, he] at ha
    unfold Model.Run.tick at ha
    split at ha
    · rename_i hw
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨p, d, hd, hr⟩ := release_duty_at S P rho v _ _ ha
        obtain ⟨_, j, q, hj, hs⟩ := released_poll_at_bounded S P rho hn
          (.tick he hw (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1))
          (Or.inl ⟨t, he, hw, hd⟩) hr
        exact ⟨j, q, hj.elim Nat.le_of_lt (fun h => h.1.le), hs⟩
      · exact False.elim (att_not_gossip S P rho _ _ t a ha)
    · cases ha
  · simp only [Model.Run.releasesAt, he, Model.Run.deliver] at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨p, d, hd, hr⟩ := release_duty_at S P rho v _ _ ha
      obtain ⟨_, j, q, hj, hs⟩ := released_poll_at_bounded S P rho hn
        (.deliver he (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1))
        (Or.inr ⟨t, o, he, hd⟩) hr
      exact ⟨j, q, hj.elim Nat.le_of_lt (fun h => h.1.le), hs⟩
    · exact False.elim (att_not_gossip S P rho _ _ t a ha)

private theorem released_att_signed_at {v : V} {i : Nat} {t : Time}
    (hs : rho.SendsAt v i t) {a : FG.Att (Fintype.card V)}
    (ha : attObj a ∈ rho.releasesAt i) :
    ∃ j q, EngineSignsAt S P rho hn v j q a := by
  obtain ⟨j, q, _, hs⟩ := released_att_signed_at_bounded S P rho hn hs ha
  exact ⟨j, q, hs⟩

omit [DecidableEq V] in
private theorem att_mem_closure_duties (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) (ds)
    (a : FG.Att (Fintype.card V))
    (ha : attObj a ∈ Model.closure (rho.runDuties v nd ds).1.seen) :
    attObj a ∈ Model.closure nd.seen ∨ attObj a ∈ (rho.runDuties v nd ds).2 := by
  induction ds using List.reverseRecOn with
  | nil => exact Or.inl ha
  | append_singleton ds d ih =>
    rw [rho.runDuties_append] at ha ⊢
    change _ ∨ attObj a ∈ _ ++ (rho.dutyStep v (rho.runDuties v nd ds).1 d).2
    change attObj a ∈ Model.closure (rho.dutyStep v (rho.runDuties v nd ds).1 d).1.seen at ha
    unfold Model.Run.dutyStep at ha ⊢
    split at ha
    · rename_i hsel
      simp only [hsel, ↓reduceIte]
      let Q := fun o => o = attObj (binding := S.vote) a →
        attObj a ∈ Model.closure (rho.runDuties v nd ds).1.seen ∨
          attObj a ∈
              (Model.releaseAll
              (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
            rho.hash (rho.ownKey v)
            ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act
              (rho.runDuties v nd ds).1.st d).1, (rho.runDuties v nd ds).1.seen⟩
            (rho.signedCandidate v d
              ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act
                (rho.runDuties v nd ds).1.st d).2)).2
      have hp := Model.releaseAll_preserves rho.hash (rho.ownKey v) Q
        ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act
          (rho.runDuties v nd ds).1.st d).1, (rho.runDuties v nd ds).1.seen⟩
        (rho.signedCandidate v d
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act
            (rho.runDuties v nd ds).1.st d).2)
        (fun o ho b hb he => Or.inl (he ▸ (Model.mem_closure_iff _ _).mpr ⟨o, ho, hb⟩))
        (fun o ho he => Or.inr (he ▸ ho))
      obtain ⟨o, ho, hc⟩ := (Model.mem_closure_iff _ _).mp ha
      rcases hp.1 o ho _ hc rfl with hh | hh
      · rcases ih hh with hh | hh
        · exact Or.inl hh
        · exact Or.inr (List.mem_append_left _ hh)
      · exact Or.inr (List.mem_append_right _ hh)
    · rename_i hsel
      simp only [hsel, ↓reduceIte, List.append_nil]
      exact ih ha

/-- Seen attestations retain their earlier event or same-event duty source. -/
theorem engine_seen_att_signed_at_bounded (hv : rho.ExecutionValid) {v u : V}
    {i p : Nat}
        {nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)}
    (hc : EngineDutyCut S P rho v i p nd) (hu : u ∉ rho.faultyAt (rho.cutTime (i + 1)))
    {a : FG.Att (Fintype.card V)} (ha : a.val = rho.ownKey u)
    (hm : attObj a ∈ Model.closure nd.seen) :
    ∃ j q, (j < i ∨ j = i ∧ q < p) ∧ EngineSignsAt S P rho hn u j q a := by
  have hsigner : rho.signerOf (attObj a) = some u := by
    change Option.map rho.key (some a.val) = some u
    simp [ha, Model.Run.ownKey]
  have hbefore (hi : i < rho.events.length)
      (hm : attObj a ∈ Model.closure (rho.stateBefore i v).seen) :
      ∃ j q, (j < i ∨ j = i ∧ q < p) ∧ EngineSignsAt S P rho hn u j q a := by
    have hlaws :=
        (Model.sysOf_laws schema (compiled (Shape.unweighted (AsChainShape.goldilocks S P)))
        V).trace
      ⟨E, rho⟩ hv
    have ht := hlaws.cutTime_mono i (i + 1) (by omega)
      (by change i + 1 ≤ rho.events.length; omega)
    obtain ⟨j, hj, t, hs, hr⟩ := rho.signed_seen_released hv (Nat.le_of_lt hi) hm
      (fun hf => hu (rho.faultyAt_mono ht hf)) hsigner
    obtain ⟨r, q, hrj, hs⟩ := released_att_signed_at_bounded S P rho hn hs hr
    exact ⟨r, q, Or.inl (hrj.trans_lt hj), hs⟩
  cases hc with
  | tick he hw hp =>
    rename_i t
    rcases att_mem_closure_duties S P rho v _ _ a hm with hm | hm
    · exact hbefore (List.getElem?_eq_some_iff.mp he).1 hm
    · obtain ⟨q, d, hd, hr⟩ := release_duty_at S P rho v _ _ hm
      have hq : q < p := lt_of_lt_of_le
        (List.getElem?_eq_some_iff.mp hd).1 (List.length_take_le _ _)
      rw [List.getElem?_take_of_lt hq] at hd
      simp only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hq)] at hr
      obtain ⟨hval, j, r, hj, hs⟩ := released_poll_at_bounded S P rho hn
        (.tick he hw (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1))
        (Or.inl ⟨t, he, hw, hd⟩) hr
      have huv := rho.key.symm.injective (ha.symm.trans hval)
      exact huv ▸ ⟨j, r, hj.imp_right (fun h => ⟨h.1, h.2.trans_lt hq⟩), hs⟩
  | deliver he hp =>
    rename_i t o
    rcases att_mem_closure_duties S P rho v _ _ a hm with hm | hm
    · rw [Model.closure_append] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hbefore (List.getElem?_eq_some_iff.mp he).1 hm
      · have hcontains : Model.Obj.Contains o (attObj a) := by
          simp only [Model.closure, List.flatMap_singleton] at hm
          exact hm
        have hut : u ∉ rho.faultyAt t := by
          simpa only [Model.Run.cutTime, he, Model.Event.time] using hu
        obtain ⟨j, t', hj, hs, hr⟩ := hv.unforgeable i v o t he _ hcontains u hsigner hut
        obtain ⟨r, q, hrj, hs⟩ := released_att_signed_at_bounded S P rho hn hs hr
        exact ⟨r, q, Or.inl (hrj.trans_lt hj), hs⟩
    · obtain ⟨q, d, hd, hr⟩ := release_duty_at S P rho v _ _ hm
      have hq : q < p := lt_of_lt_of_le
        (List.getElem?_eq_some_iff.mp hd).1 (List.length_take_le _ _)
      rw [List.getElem?_take_of_lt hq] at hd
      simp only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hq)] at hr
      obtain ⟨hval, j, r, hj, hs⟩ := released_poll_at_bounded S P rho hn
        (.deliver he (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1))
        (Or.inr ⟨t, o, he, hd⟩) hr
      have huv := rho.key.symm.injective (ha.symm.trans hval)
      exact huv ▸ ⟨j, r, hj.imp_right (fun h => ⟨h.1, h.2.trans_lt hq⟩), hs⟩

/-- Own attestations in an actual duty log have genuine native engine signings. -/
theorem engine_seen_att_signed_at (hv : rho.ExecutionValid) {v u : V}
    {i p : Nat}
        {nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)}
    (hc : EngineDutyCut S P rho v i p nd) (hu : u ∉ rho.faultyAt (rho.cutTime (i + 1)))
    {a : FG.Att (Fintype.card V)} (ha : a.val = rho.ownKey u)
    (hm : attObj a ∈ Model.closure nd.seen) :
    ∃ j q, EngineSignsAt S P rho hn u j q a := by
  obtain ⟨j, q, _, hs⟩ := engine_seen_att_signed_at_bounded S P rho hn hv hc hu ha hm
  exact ⟨j, q, hs⟩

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

private theorem batch_att_candidate {v : V} {i p : Nat} {nd} {k : Nat}
    (hc : EngineDutyCut S P rho v i p nd)
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t)[p]? =
            some (.poll k)) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
            t)[p]? =
          some (.poll k))
    (hsel : rho.ownKey v ∈ rho.sel .poll) {c}
    (hm : c ∈ rho.signedCandidate v (.poll k)
      ((AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) k).2.map
        fun bc => (Model.Msg.data bc.1, bc.2)))
    {x w} (he : c = .mk (.signed x .poll) (.data (.att w)) []) :
    ∃ a j q, c = attObj a ∧ EngineSignsAt S P rho hn v j q a := by
  obtain ⟨m, cs, hmc, _, _, rfl⟩ := rho.mem_signedCandidate.mp hm
  obtain ⟨hauth, hmsg, rfl⟩ := Model.Obj.mk.inj he
  subst hmsg
  obtain ⟨⟨b, cs'⟩, hb, heq⟩ := List.mem_map.mp hmc
  obtain ⟨hb', rfl⟩ := Prod.mk.inj heq
  cases Model.Msg.data.inj hb'
  obtain ⟨a, j, q, rfl, _, ha⟩ := engine_batch_att_signed S P rho hn hc hd hsel hb
  have hav := signing_val S P rho hn ha
  refine ⟨a, j, q, ?_, ha⟩
  injection hauth with _ hr
  unfold attObj
  rw [hav, hr]
  rfl

omit [DecidableEq V] in
private theorem protects_not_att (k : Fin (Fintype.card V))
    (seen : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object) (c)
    (h : ∀ x w, c ≠ .mk (.signed x .poll) (.data (.att w)) []) :
    Model.protects (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E) k seen c
        = true := by
  unfold Model.protects
  split
  · have hc : ∀ o, conflicts c o = false := by
      intro o
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨a, b, he, _, _⟩ :=
        (Goldilocks.Simulation.conflictsIff_iff.mp
          Goldilocks.Simulation.conflicts_iff _ _ _ _).mp hh
      exact h _ _ he
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hc c, ?_⟩
    simp only [List.all_eq_true]
    intro o _
    have hc' : conflicts o c = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨a, b, _, he, _⟩ :=
        (Goldilocks.Simulation.conflictsIff_iff.mp
          Goldilocks.Simulation.conflicts_iff _ _ _ _).mp hh
      exact h _ _ he
    change (_ != _ || !(conflicts c o || conflicts o c)) = true
    simp [hc o, hc']
  · rfl

private theorem att_protected {v : V}
    (seen : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object)
    (hseen : ∀ {a : FG.Att (Fintype.card V)}, a.val = rho.ownKey v →
      attObj a ∈ Model.closure seen → ∃ j q, EngineSignsAt S P rho hn v j q a)
    {j q : Nat} {a : FG.Att (Fintype.card V)} (ha : EngineSignsAt S P rho hn v j q a) :
    Model.protects (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
        (rho.ownKey v)
      seen (attObj a) = true := by
  have hself : conflicts (binding := S.vote) (attObj a) (attObj a) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨b, c, hb, hc, hbc⟩ :=
      (Goldilocks.Simulation.conflictsIff_iff.mp Goldilocks.Simulation.conflicts_iff _ _ _ _).mp h
    obtain rfl := Goldilocks.Simulation.attObj_inj S hb
    obtain rfl := Goldilocks.Simulation.attObj_inj S hc
    exact engine_signings_nonFraming S P rho hn ha ha hbc
  unfold Model.protects
  split
  · simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hself, ?_⟩
    rw [List.all_eq_true]
    intro o ho
    by_cases hk : o.signer? = some (rho.ownKey v)
    · have hconf : conflicts (attObj a) o = false ∧ conflicts o (attObj a) = false := by
        constructor <;> apply Bool.eq_false_iff.mpr <;> intro h
        · obtain ⟨b, c, hb, rfl, hbc⟩ :=
            (Goldilocks.Simulation.conflictsIff_iff.mp
              Goldilocks.Simulation.conflicts_iff _ _ _ _).mp h
          obtain rfl := Goldilocks.Simulation.attObj_inj S hb
          obtain ⟨j', q', hc⟩ := hseen (Option.some.inj hk) ho
          exact engine_signings_nonFraming S P rho hn ha hc hbc
        · obtain ⟨b, c, rfl, hc, hbc⟩ :=
            (Goldilocks.Simulation.conflictsIff_iff.mp
              Goldilocks.Simulation.conflicts_iff _ _ _ _).mp h
          obtain rfl := Goldilocks.Simulation.attObj_inj S hc
          obtain ⟨j', q', hb⟩ := hseen (Option.some.inj hk) ho
          exact engine_signings_nonFraming S P rho hn hb ha hbc
      change (_ != _ || !(conflicts (attObj a) o || conflicts o (attObj a))) = true
      simp [hconf.1, hconf.2]
    · simp [hk]
  · rfl

private theorem guardRefusals_nil {pub : Model.Public} {Out : Type}
    {Q : Model.Protocol pub Out} (hash : Q.Item → Nat) (k : Model.Key pub)
    {cs : List Q.Object}
    (h : ∀ c ∈ cs, ∀ seen, Model.protects Q k seen c = true) :
    ∀ nd, Model.guardRefusals Q hash k nd cs = [] := by
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro nd
    simp only [Model.guardRefusals, h c List.mem_cons_self, ↓reduceIte, List.nil_append]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

omit [DecidableEq V] in
private theorem gossipRefusals_nil (k : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) (st)
        (t : Time) :
    Model.guardRefusals (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
        rho.hash k nd
      (Model.gossipCandidates
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E) st t) = [] :=
  guardRefusals_nil _ _ (fun c hc seen => by
    obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp hc
    exact protects_not_att S P k seen _ fun _ _ h => by cases h) _

private theorem duty_honest (hv : rho.ExecutionValid) {v : V} {i p : Nat} {nd}
    (hc : EngineDutyCut S P rho v i p nd) : v ∉ rho.faultyAt (rho.cutTime (i + 1)) := by
  cases hc with
  | tick he _ _ =>
    simpa only [Model.Run.cutTime, he, Model.Event.time, Model.Event.node] using
      hv.honest_only _ (List.mem_of_getElem? he)
  | deliver he _ =>
    simpa only [Model.Run.cutTime, he, Model.Event.time, Model.Event.node] using
      hv.honest_only _ (List.mem_of_getElem? he)

private theorem dutyRefusals_nil (hv : rho.ExecutionValid) {v : V} {i p : Nat} {nd}
    (hc : EngineDutyCut S P rho v i p nd) {d}
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t)[p]? =
            some d) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
            t)[p]? = some d) :
    rho.dutyRefusals v nd d = [] := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  unfold Model.Run.dutyRefusals
  split
  · rename_i hsel
    cases d with
    | poll k =>
      have hact :
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act nd.st
          (.poll k)).2 =
          (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) k).2.map
            fun bc => (Model.Msg.data bc.1, bc.2) := by
        dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        rfl
      dsimp only
      rw [hact]
      refine Goldilocks.Simulation.guardRefusals_eq_nil_of_preserves _ _
        (fun x => ∀ a : FG.Att (Fintype.card V), a.val = rho.ownKey v → x = attObj a →
          ∃ j q, EngineSignsAt S P rho hn v j q a) _
        (fun c hc' a hav he => ?_) (fun c hc' seen hseen => ?_) _
        (fun o ho d hd a hav he => ?_)
      · obtain ⟨b, j, q, hb, hs⟩ := batch_att_candidate S P rho hn hc hd hsel hc' he
        cases Goldilocks.Simulation.attObj_inj S (he.symm.trans hb)
        exact ⟨j, q, hs⟩
      · by_cases hatt : ∃ x w, c = .mk (.signed x .poll) (.data (.att w)) []
        · obtain ⟨x, w, he⟩ := hatt
          obtain ⟨a, j, q, rfl, ha⟩ := batch_att_candidate S P rho hn hc hd hsel hc' he
          exact att_protected S P rho hn seen
            (fun {b} hbv hm => by
              obtain ⟨o, ho, hco⟩ := (Model.mem_closure_iff _ _).mp hm
              exact hseen o ho _ hco b hbv rfl) ha
        · exact protects_not_att S P _ _ _ fun x w he => hatt ⟨x, w, he⟩
      · subst he
        exact engine_seen_att_signed_at S P rho hn hv hc (duty_honest S P rho hv hc) hav
          ((Model.mem_closure_iff _ _).mpr ⟨o, ho, hd⟩)
    | propose s hs =>
      apply guardRefusals_nil
      intro c hc' seen
      obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp hc'
      apply protects_not_att
      intro x w he
      have hmsg := (Model.Obj.mk.inj he).2.1
      subst m
      dsimp only [protoOf, compiled, compile, withMempool,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps] at hm
      rw [dite_eq_left hn] at hm
      obtain ⟨⟨par, info, cs'⟩, _, he⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hm)
      cases (Prod.mk.inj he).1
    | act s k =>
      apply guardRefusals_nil
      intro c hc' seen
      obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp hc'
      exact absurd hm List.not_mem_nil
    | pollPropose t =>
      apply guardRefusals_nil
      intro c hc' seen
      obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp hc'
      dsimp only [protoOf, compiled, compile, withMempool,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps] at hm
      rw [dite_eq_left hn] at hm
      cases hm
  · rfl

omit [DecidableEq V] in
private theorem runDutiesRefusals_nil (v : V)
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    ∀ nd, (∀ p d, ds[p]? = some d → rho.dutyRefusals v (rho.runDuties v nd (ds.take p)).1 d = []) →
      rho.runDutiesRefusals v nd ds = [] := by
  induction ds with
  | nil => intro _ _; rfl
  | cons d ds ih =>
    intro nd h
    simp only [Model.Run.runDutiesRefusals]
    rw [show rho.dutyRefusals v nd d = [] from h 0 d rfl, List.nil_append]
    refine ih _ fun p d' hp => ?_
    have h' := h (p + 1) d' (by simpa using hp)
    simpa only [List.take_succ_cons, rho.runDuties_cons] using h'

/-- No actual native dynasty engine event refuses a candidate at its slashing guard. -/
theorem engine_guardIdle (hv : rho.ExecutionValid) : rho.GuardIdle := by
  intro i
  unfold Model.Run.guardRefusalsAt
  split
  · rename_i v t he
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    unfold Model.Run.tickRefusals
    split
    · rename_i hw
      dsimp only
      rw [runDutiesRefusals_nil S P rho v _ _ fun p d hp =>
          dutyRefusals_nil S P rho hv
            (.tick he hw (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1))
            (Or.inl ⟨t, he, hw, hp⟩),
        gossipRefusals_nil, List.append_nil]
    · rfl
  · rename_i v o t he
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    unfold Model.Run.deliverRefusals
    dsimp only
    rw [runDutiesRefusals_nil S P rho v _ _ fun p d hp =>
        dutyRefusals_nil S P rho hv
          (.deliver he (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1))
          (Or.inr ⟨t, o, he, hp⟩),
      gossipRefusals_nil, List.append_nil]
  · rfl

end Guard
end Consensus.Goldilocks.Dynasty
end
