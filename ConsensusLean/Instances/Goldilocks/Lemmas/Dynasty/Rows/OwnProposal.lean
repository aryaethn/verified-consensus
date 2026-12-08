module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DutyProposal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Replay
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Reach

public section
namespace Consensus.Goldilocks.Dynasty
open Goldilocks.AsChainShape

/-- Own recording decodes the canonical proposal into the exact native handler
cuts, rather than merely an equal released wire object. -/
theorem own_record_cuts {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : AsChainShape.State sp R binding) (B : Blk sp)
    (hash : Blocks.Header Info → Nat)
    (hb : B.parent ≠ none)
    (hr : B.root = taggedRoot sp.genesisRoot (hash (headerOf sp B))) :
    Simulation.recordOwnCuts st (blockObj sp B)
      (((blockObj sp B : Wire sp.n binding).parts.filterMap Model.Obj.item?).map
        fun hd => (hd, hash hd)) =
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now B).2 := by
  classical
  rw [Simulation.recordOwnCuts_eq, blockObj_eq]
  dsimp only
  rw [Simulation.recordBlockCuts_eq]
  have hd : (wireCodec sp binding st.envelope.voteIO).decode (headerOf sp B).info =
      some (B.fgPayload, B.acPayload) :=
    Goldilocks.Simulation.decodeInfo_encodeInfo _ _
  have hh : Goldilocks.NodeAsChainShape.rootOf
      (((blockObj sp B : Wire sp.n binding).parts.filterMap Model.Obj.item?).map
        fun hd => (hd, hash hd)) (headerOf sp B) =
      some (hash (headerOf sp B)) :=
    Goldilocks.Simulation.find?_map_pair hash _ _
      (List.mem_filterMap.mpr ⟨_, Model.Obj.Contains.refl _, rfl⟩)
  rw [hd]
  rw [blockObj_eq] at hh
  rw [hh]
  have he : Goldilocks.NodeAsChainShape.blockOf (P := sp.toParams)
      (hash (headerOf sp B)) (headerOf sp B) B.proposer B.fgPayload B.acPayload = B := by
    obtain ⟨r, hp⟩ := Option.ne_none_iff_exists'.mp hb
    change AsChainShape.blockOf sp (hash (headerOf sp B)) (headerOf sp B)
      B.proposer B.fgPayload B.acPayload = B
    cases B
    simp_all only [blockOf_eq, headerOf_eq, Goldilocks.Simulation.parentRoot_parentRef]
  simp only [he]

/-- Even an unused registry key replays the initial chain, so a native client
never creates an ill-formed attestation from a reachable store. -/
theorem native_attest_wellFormed {sp : AC.ACParams} {R : Registry sp.n}
    {acp₀ : AC.Payload sp.n} {st : Store sp.toParams (AC.Payload sp.n) R}
    (reach : Store.Reachable AsChainShape.encodeAC acp₀ st)
    {record next : FG.Record} {self : Fin sp.n} {H : Blk sp} {a : FG.Att sp.n}
    (ha : st.toStore.attest record self H = some (a, next)) : a.WellFormed := by
  have ordered := replay_ordered _
    (Store.chains_replay reach (st.σ H.root).Th)
  exact Compose.createAtt_wellFormed ordered.one_le_h ordered.hj_lt_h
    (fun p hp => lt_of_le_of_lt (ordered.pending p hp).2 ordered.hj_lt_h) ha

/-- Proposal filtering supplies the replay validity check at its held parent.
Only well-formedness of the actual pool remains external to the filter. -/
theorem proposalAttestations_valid {sp : AC.ACParams} {R : Registry sp.n}
    (st : Store sp.toParams (AC.Payload sp.n) R) (H : Blk sp)
    (wf : ∀ a ∈ st.atts, a.WellFormed) :
    ∀ a ∈ st.toStore.proposalAttestations H,
      a.WellFormed ∧ (st.chainState H.root).toChainState.validAtt a := by
  classical
  intro a ha
  obtain ⟨ha, hv⟩ := List.mem_filter.mp ha
  exact ⟨wf a ha, (of_decide_eq_true hv).1⟩

/-- An own proposal with a fresh root is admitted by the native registry-indexed
handler. The parent comes from the actual frame, not a second store. -/
theorem own_proposal_admitted {sp : AC.ACParams} {R : Registry sp.n}
    {acp₀ : AC.Payload sp.n} {st : Store sp.toParams (AC.Payload sp.n) R}
    (reach : Store.Reachable AsChainShape.encodeAC acp₀ st)
    {H B : Blk sp} (head : H ∈ st.toStore.toFrame.tree)
    (parent : B.parent = some H.root) (fresh : st.blocks B.root = none)
    (slot : H.slot < B.slot)
    (atts : B.fgPayload = st.toStore.proposalAttestations H)
    (wf : ∀ a ∈ st.atts, a.WellFormed) :
    ∃ next, st.onBlock AsChainShape.encodeAC B = some next := by
  have held : H ∈ st.toStore.tree := head.1
  have ancestry : Goldilocks.Anc (insert B st.toStore.tree) st.F B :=
    (head.2.mono (Set.subset_insert _ _)).tail
      ⟨Set.mem_insert_of_mem _ held, Set.mem_insert _ _, parent⟩
  have prior : (st.chainState H.root).s < (Store.blockView AsChainShape.encodeAC B).slot := by
    change (st.σ H.root).s < B.slot
    rw [Store.block_slot reach held]
    exact slot
  have valid : ∀ a ∈ (Store.blockView AsChainShape.encodeAC B).atts,
      a.WellFormed ∧ (st.chainState H.root).toChainState.validAtt a := by
    change ∀ a ∈ B.fgPayload, _
    rw [atts]
    exact proposalAttestations_valid st H wf
  obtain ⟨next, transition⟩ : ∃ next,
      stateTransition { sp.toParams.fg with registry := R } (st.chainState H.root)
        (Store.blockView AsChainShape.encodeAC B) = some next :=
    ⟨_, (stateTransition_eq_some _).mpr ⟨⟨prior, valid⟩, rfl⟩⟩
  exact Simulation.onBlock_of_ready st B H.root parent fresh
    (Option.isSome_iff_exists.mpr ⟨H, held⟩) ancestry next transition

private theorem pool_wellFormed_onBlock {sp : AC.ACParams} {R : Registry sp.n}
    {st next : Store sp.toParams (AC.Payload sp.n) R} {B : Blk sp}
    (wf : ∀ a ∈ st.atts, a.WellFormed)
    (ha : st.onBlock AsChainShape.encodeAC B = some next) :
    ∀ a ∈ next.atts, a.WellFormed := by
  obtain ⟨pr, cs, _, _, _, _, ht, rfl⟩ := Store.onBlock_eq_some ha
  intro a ha
  rcases (Goldilocks.Store.addAtts_fields _ B.fgPayload).2.2 a ha with ha | ha
  · rw [(Goldilocks.Store.updateFinality_spec _ _).2.2.1] at ha
    exact wf a ha
  · exact ((stateTransition_eq_some _).mp ht).1.2 a ha |>.1

private theorem pool_wellFormed_onAttestation {sp : AC.ACParams} {R : Registry sp.n}
    (st : Store sp.toParams (AC.Payload sp.n) R)
    (wf : ∀ a ∈ st.atts, a.WellFormed) (a : FG.Att sp.n) (ha : a.WellFormed) :
    ∀ b ∈ (st.toStore.onAttestation a).atts, b.WellFormed := by
  intro b hb
  rcases (Goldilocks.Store.onAttestation_fields st.toStore a).2.2 b hb with hb | rfl
  · exact wf b hb
  · exact ha

private theorem pool_wellFormed_node_onBlock {sp : AC.ACParams} {R : Registry sp.n}
    (st : NodeState (goldilocksNode sp) R) (self : Fin sp.n) (t : Time) (B : Blk sp)
    (wf : ∀ a ∈ st.fg.atts, a.WellFormed) :
    ∀ a ∈ (Node.onBlock AsChainShape.encodeAC self st t B).1.fg.atts, a.WellFormed := by
  classical
  unfold Node.onBlock
  split
  · exact wf
  · split
    · exact wf
    · exact pool_wellFormed_onBlock wf ‹_›

private theorem decoded_att_wellFormed {sp : AC.ACParams} {binding : VoteBinding}
    {o : Wire sp.n binding} {a : FG.Att sp.n} (ha : decodeAttObj sp o = some a) :
    a.WellFormed := by
  cases o with
  | mk auth msg cs =>
    unfold decodeAttObj at ha
    split at ha
    · exact (of_decide_eq_true (Option.filter_eq_some_iff.mp ha).2).2
    · cases ha

private theorem pool_wellFormed_processOne {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (wf : ∀ a ∈ st.fg.atts, a.WellFormed) :
    ∀ a ∈ (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.atts,
      a.WellFormed := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · exact pool_wellFormed_node_onBlock st.node _ _ _ wf
  · exact wf
  · rename_i a ha
    have hd : decodeAttObj sp o = some a := by
      unfold Goldilocks.NodeAsChainShape.canonEvent at ha
      split at ha <;> cases ha
      assumption
    exact pool_wellFormed_onAttestation st.fg wf a (decoded_att_wellFormed hd)
  · exact wf

mutual
private theorem pool_wellFormed_visit {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (wf : ∀ a ∈ st.fg.atts, a.WellFormed) :
    ∀ a ∈ (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.atts,
      a.WellFormed := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact pool_wellFormed_processOne io hs st _ wf
    · exact pool_wellFormed_visitList io hs _ cs (pool_wellFormed_processOne io hs st _ wf)

private theorem pool_wellFormed_visitList {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (wf : ∀ a ∈ st.fg.atts, a.WellFormed) :
    ∀ a ∈ (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).fg.atts,
      a.WellFormed := by
  cases os with
  | nil => exact wf
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact pool_wellFormed_visitList io hs _ os (pool_wellFormed_visit io hs st o wf)
end

private theorem pool_wellFormed_recordOwn {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : AsChainShape.State sp R binding) o hs
    (wf : ∀ a ∈ st.fg.atts, a.WellFormed) :
    ∀ a ∈ (AsChainShape.recordOwn st o hs).fg.atts, a.WellFormed := by
  unfold AsChainShape.recordOwn
  split
  · exact wf
  · unfold NodeAsChainShape.recordBlock
    split
    · exact pool_wellFormed_node_onBlock st.node _ _ _ wf
    · exact wf
  · exact wf

private structure NativeForms {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (acp₀ : AC.Payload sp.n)
    (st : AsChainShape.State sp R binding) : Prop where
  reach : Store.Reachable AsChainShape.encodeAC acp₀ st.fg
  pool : ∀ a ∈ st.fg.atts, a.WellFormed
  held : ∀ a ∈ st.envelope.held, a.WellFormed

private theorem forms_recordOwn {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} {acp₀ : AC.Payload sp.n}
    (st : AsChainShape.State sp R binding) o hs (h : NativeForms acp₀ st) :
    NativeForms acp₀ (AsChainShape.recordOwn st o hs) := by
  refine ⟨Simulation.recordOwn_reachable st acp₀ o hs h.reach,
    pool_wellFormed_recordOwn st o hs h.pool, ?_⟩
  unfold AsChainShape.recordOwn
  split
  · exact h.held
  · unfold NodeAsChainShape.recordBlock
    split <;> exact h.held
  · exact h.held

private theorem forms_fgUpdate {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} {acp₀ : AC.Payload sp.n}
    (st : AsChainShape.State sp R binding) sign release (h : NativeForms acp₀ st) :
    NativeForms acp₀ (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st) := by
  classical
  refine ⟨Simulation.fgUpdate_reachable st acp₀ sign release h.reach, ?_, ?_⟩
  all_goals
    unfold NodeAsChainShape.fgUpdate
    dsimp only
    split
    · first | exact h.pool | exact h.held
    · split
      · first | exact h.pool | exact h.held
      · rename_i b a record ha
        have hwf := native_attest_wellFormed h.reach ha
        dsimp only [AsChainShape.adapter]
        split
        · first
          | exact pool_wellFormed_onAttestation st.fg h.pool a hwf
          | exact h.held
        · first
          | exact h.pool
          | intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact h.held x hx
            · exact List.mem_singleton.mp hx ▸ hwf

private theorem forms_pollBatch {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} {acp₀ : AC.Payload sp.n}
    (st : AsChainShape.State sp R binding) release t (h : NativeForms acp₀ st) :
    NativeForms acp₀ (AsChainShape.pollBatch release st t).1 := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      (∀ a ∈ node.fg.atts, a.WellFormed) → (∀ a ∈ as, a.WellFormed) →
      ∀ a ∈ (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg.atts,
        a.WellFormed := by
    intro as
    induction as with
    | nil => exact fun _ h _ => h
    | cons a as ih =>
      intro node hwf has
      exact ih _ (pool_wellFormed_onAttestation node.fg hwf a (has a List.mem_cons_self))
        (fun a ha => has a (List.mem_cons_of_mem _ ha))
  let flushed := st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node
  have hr : Store.Reachable AsChainShape.encodeAC acp₀ flushed.fg := by
    have reachable : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
        Store.Reachable AsChainShape.encodeAC acp₀ node.fg →
        Store.Reachable AsChainShape.encodeAC acp₀
          (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg := by
      intro as
      induction as with
      | nil => exact fun _ h => h
      | cons a as ih =>
        exact fun node h => ih _ (Simulation.onAttestation_reachable _ _ node a h)
    exact reachable _ _ h.reach
  have hf : NativeForms acp₀
      { st.setNode flushed with envelope := { (st.setNode flushed).envelope with held := [] } } :=
    ⟨hr, fold _ _ h.pool h.held, fun _ ha => nomatch ha⟩
  unfold AsChainShape.pollBatch
  dsimp only
  split
  · split
    · have h := forms_fgUpdate _ (fun _ _ => true) release hf
      exact ⟨h.reach, h.pool, h.held⟩
    · exact ⟨hf.reach, hf.pool, hf.held⟩
  · split
    · have h := forms_fgUpdate _ (fun _ _ => true) release h
      exact ⟨h.reach, h.pool, h.held⟩
    · exact ⟨h.reach, h.pool, h.held⟩

private theorem forms_processOne {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} {acp₀ : AC.Payload sp.n}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (h : NativeForms acp₀ st) :
    NativeForms acp₀ (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  refine ⟨Simulation.processOne_reachable st acp₀ io hs o h.reach,
    pool_wellFormed_processOne io hs st o h.pool, ?_⟩
  unfold NodeAsChainShape.processOne
  split <;> (try exact h.held)
  dsimp +instances only [AsChainShape.adapter]
  have relay_held (e : Goldilocks.AsChainShape.State sp binding) (c : Prop)
      [Decidable c] (o : Wire sp.n binding) :
      (Goldilocks.AsChainShape.relayIf e c o).held = e.held := by
    unfold Goldilocks.AsChainShape.relayIf
    split <;> rfl
  rw [relay_held]
  exact h.held

mutual
private theorem forms_visit {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} {acp₀ : AC.Payload sp.n}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (h : NativeForms acp₀ st) :
    NativeForms acp₀ (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact forms_processOne io hs st _ h
    · exact forms_visitList io hs _ cs (forms_processOne io hs st _ h)

private theorem forms_visitList {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} {acp₀ : AC.Payload sp.n}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (h : NativeForms acp₀ st) :
    NativeForms acp₀ (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os) := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact forms_visitList io hs _ os (forms_visit io hs st o h)
end

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev Forms
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  NativeForms (goldilocksNode (S.params (pubOf E) hn)).genesisPayload (st.1 hn)

omit [DecidableEq V] in
private theorem forms_act
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : Forms S epochOf hn st) :
    Forms S epochOf hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [Forms, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps]
    unfold NodeAsChainShape.propose
    dsimp only
    split <;> exact ⟨h.reach, h.pool, h.held⟩
  | act s k => exact h
  | pollPropose t =>
    dsimp only [Forms, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps]
    unfold NodeAsChainShape.nodeTick
    split <;> exact ⟨h.reach, h.pool, h.held⟩
  | poll t =>
    dsimp only [Forms, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact forms_pollBatch _ _ (t : Time) h

omit [DecidableEq V] in
private theorem forms_record
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) hs
    (h : Forms S epochOf hn st) :
    Forms S epochOf hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
            st o
        hs) := by
  dsimp only [Forms, protoOf, compiled, compile, withMempool,
    Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
    Goldilocks.NodeAsChainShape.familyOps]
  exact forms_recordOwn _ o hs h

omit [DecidableEq V] in
private theorem forms_tick
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (v : V) (t : Time) (h : Forms S epochOf hn nd.st) :
    Forms S epochOf hn (rho.tick nd v t).1.st := by
  apply rho.tick_invariant (Forms S epochOf hn) nd v t
  · intro st d _ hd
    exact forms_act S epochOf hn st d hd
  · intro st o hs _ hr
    exact forms_record S epochOf hn st o hs hr
  · exact ⟨h.reach, h.pool, h.held⟩

omit [DecidableEq V] in
private theorem forms_deliver
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (v : V) (o :
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
        (t : Time)
    (h : Forms S epochOf hn nd.st) :
    Forms S epochOf hn (rho.deliver nd v o t).1.st := by
  apply rho.deliver_invariant (Forms S epochOf hn) nd v o t
  · intro st d _ hd
    exact forms_act S epochOf hn st d hd
  · intro st o hs _ hr
    exact forms_record S epochOf hn st o hs hr
  · exact forms_visit _ _ _ o h

private theorem forms_engine (v : V) (i : Nat) :
    Forms S epochOf hn (rho.stateBefore i v).st := by
  have step : ∀ w, (∀ v, Forms S epochOf hn (w v).st) →
      ∀ e v, Forms S epochOf hn (rho.step w e v).st := by
    intro w hw e v
    cases e with
    | tick u t =>
      by_cases he : u = v
      · subst v
        simpa only [Model.Run.step, Function.update_self] using
          forms_tick S epochOf rho hn (w u) u t (hw u)
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
    | deliver u o t =>
      by_cases he : u = v
      · subst v
        simpa only [Model.Run.step, Function.update_self] using
          forms_deliver S epochOf rho hn (w u) u o t (hw u)
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
    | restart u t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact ⟨(hw u).reach, (hw u).pool, (hw u).held⟩
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
  have init : ∀ v, Forms S epochOf hn (rho.initWorld v).st := by
    intro v
    refine ⟨.refl, ?_, ?_⟩
    · exact fun _ ha => nomatch ha
    · exact fun _ ha => nomatch ha
  have fold : ∀ (es : List (Model.Event V
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object))
      (w : V → Model.Node
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)),
      (∀ v, Forms S epochOf hn (w v).st) →
      ∀ v, Forms S epochOf hn ((es.foldl rho.step w) v).st := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun w h => ih _ (step w h e)
  exact fold (rho.events.take i) rho.initWorld init v

/-- Native receipt decoding and delayed-release queues keep the actual FG pool
well-formed, without requiring the unfiltered abstract store transitions to do so. -/
theorem engine_pool_wellFormed (v : V) (i : Nat) :
    ∀ a ∈ (Simulation.stateAt S epochOf rho hn v i).fg.atts, a.WellFormed :=
  (forms_engine S epochOf rho hn v i).pool

/-- Durable native rows retain the same well-formedness as the active pool. -/
theorem engine_held_wellFormed (v : V) (i : Nat) :
    ∀ a ∈ (Simulation.stateAt S epochOf rho hn v i).envelope.held, a.WellFormed :=
  (forms_engine S epochOf rho hn v i).held

/-- The two polls and proposer preparation before the selected duty preserve the
native pool invariant, including attestations flushed at the slot boundary. -/
theorem proposalPrefix_pool_wellFormed (v : V) (i : Nat) (t : Time) :
    ∀ a ∈ ((Simulation.proposalPrefix S epochOf rho v i t).st.1 hn).fg.atts,
      a.WellFormed := by
  have hf : Forms S epochOf hn (Simulation.proposalPrefix S epochOf rho v i t).st := by
    rw [Simulation.proposalPrefix_eq]
    apply rho.runDuties_invariant (Forms S epochOf hn)
    · intro st d _ h
      exact forms_act S epochOf hn st d h
    · intro st o hs _ h
      exact forms_record S epochOf hn st o hs h
    · have h := forms_engine S epochOf rho hn v i
      exact ⟨h.reach, h.pool, h.held⟩
  exact hf.pool

section ProposalCut

open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The projected proposal cut retains the complete native prefix, including
the actual FG frame after the leading duties. -/
theorem scheduled_proposal_projected_call (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s)) :
    ∃ k l, (projectedTrace S epochOf rho hn).CallAt (rho.ownKey v) k (.ac l) ∧
      l.call = .proposal ∧
      (projectedTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts s ∧
      (projectedTrace S epochOf rho hn).state (rho.ownKey v) k =
        Simulation.project ((Simulation.proposalPrefix S epochOf rho v i
          ((S.params (pubOf E) hn).ts s)).st.1 hn).node ∧
      l.frame = ((Simulation.proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame := by
  obtain ⟨k, l, hc, hl, ht, hstate, hframe⟩ :=
    scheduled_proposal_native_call S epochOf rho hn hv hs he hsel
  refine ⟨k, l, (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hc, hl, ?_, ?_, hframe⟩
  · rw [projectedTrace_time]; exact ht
  · rw [projectedTrace_state, hstate]

end ProposalCut

end Consensus.Goldilocks.Dynasty
end
