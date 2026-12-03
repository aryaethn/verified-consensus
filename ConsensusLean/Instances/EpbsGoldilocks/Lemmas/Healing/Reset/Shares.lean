module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.FrameLag
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.FrameWindow
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

public section

/-! # The FG share boundary at the reset -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {g : Time}

private theorem hmax_le_of_onBlock {P : Goldilocks.Params} {A : Type}
    {st st' : Goldilocks.Store P A} {B : Goldilocks.NodeBlock P A}
    (h : st.onBlock B = some st') : st.hmax ≤ st'.hmax := by
  obtain ⟨parent, σ, _, _, _, _, _, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  let inserted : Goldilocks.Store P A := { st with
    blocks := Function.update st.blocks B.root (some B)
    σ := Function.update st.σ B.root σ }
  change st.hmax ≤ ((inserted.updateFinality σ).addAtts B.fgPayload).hmax
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq (inserted.updateFinality σ) B.fgPayload
  rw [he]
  change st.hmax ≤ (inserted.updateFinality σ).hmax
  rw [(Goldilocks.Store.updateFinality_spec inserted σ).2.2.2.1]
  exact le_max_left _ _

private theorem hmax_le_of_onAttestation {P : Goldilocks.Params} {A : Type}
    (st : Goldilocks.Store P A) (a : Goldilocks.FG.Att P.n) :
    st.hmax ≤ (st.onAttestation a).hmax := by
  obtain ⟨atts, h⟩ := st.onAttestation_eq a
  rw [h]

private theorem sign_cut_le_endCut {y i att} (hs : SignAt r y i att)
    {t : Time} (ht : evtTime r i ≤ t) :
    i + 1 ≤ ((epbsSystem ep V).trace r).endCut t := by
  obtain ⟨_, hi, _⟩ := hs
  exact Nat.le_findGreatest (show i + 1 ≤ r.2.events.length from hi) ht

section Log

open Goldilocks Family Wire

variable {p : Model.Public}

private noncomputable def replayStep {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :=
  match e.cut with
  | .fg (.block B true) => (fg.onBlock B).getD fg
  | .fg (.attestation a) => fg.onAttestation a
  | _ => fg

private theorem replayStep_height {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :
    fg.hmax ≤ (replayStep fg e).hmax := by
  unfold replayStep
  split
  · rename_i B _
    cases hb : fg.onBlock B with
    | none => exact le_rfl
    | some st => exact hmax_le_of_onBlock hb
  · exact hmax_le_of_onAttestation _ _
  · exact le_rfl

private theorem replay_height {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) :
    fg.hmax ≤ (log.foldl replayStep fg).hmax := by
  induction log generalizing fg with
  | nil => exact le_rfl
  | cons e log ih => exact (replayStep_height fg e).trans (ih (replayStep fg e))

private def RowsBacked (L : Local ep p) : Prop :=
  ∀ X ∈ L.node.fg.tree, ∀ a ∈ X.fgPayload,
    ∃ o ∈ L.seen, ∃ w ∈ o.parts, w.auth = .signed a.val .fg ∧ w.msg = .data (.fg a)

private theorem RowsBacked.of {L U : Local ep p} (h : RowsBacked L)
    (ht : U.node.fg.tree ⊆ L.node.fg.tree) (hs : L.seen ⊆ U.seen) : RowsBacked U := by
  intro X hX a ha
  obtain ⟨o, ho, hw⟩ := h X (ht hX) a ha
  exact ⟨o, hs ho, hw⟩

/-- A logged fragment replays the FG store and, from a reachable store, bounds
every signature by the store at the end of the fragment. Its signed entries are still
held there with the same chain states. -/
private structure ShareFrame (L U : Local ep p) (log : List (LogEntry (params L))) : Prop where
  replay : log.foldl replayStep L.node.fg = U.node.fg
  reach : L.node.fg.Reachable (epbsAC (params L)).genesisPayload →
    U.node.fg.Reachable (epbsAC (params L)).genesisPayload
  held : ∀ X ∈ L.node.fg.tree, X ∈ U.node.fg.tree ∧ U.node.fg.σ X.root = L.node.fg.σ X.root
  backed : RowsBacked L → RowsBacked U
  sign : L.node.fg.Reachable (epbsAC (params L)).genesisPayload →
    ∀ e ∈ log, ∀ B a, e.cut = .fg (.attest B (some a)) →
      ∃ X ∈ U.node.fg.tree, X.root = a.T ∧ (U.node.fg.σ X.root).h = a.h
  tree : ∀ B, B ∈ U.node.fg.tree ↔
    B ∈ L.node.fg.tree ∨ ∃ e ∈ log, e.cut = .fg (.block B true)

private theorem ShareFrame.empty {L U : Local ep p} (h : L.node.fg = U.node.fg)
    (hs : L.seen ⊆ U.seen := by exact fun _ hm => hm) :
    ShareFrame L U [] := by
  exact ⟨h, fun hr => h ▸ hr,
    fun X hX => ⟨h ▸ hX, congrArg (fun st => st.σ X.root) h.symm⟩,
    fun hb => hb.of (fun _ hx => h.symm ▸ hx) hs, by simp, by simp [h]⟩

private theorem ShareFrame.append {L U W : Local ep p} {pre : List (LogEntry (params L))}
    {post : List (LogEntry (params U))} (h : ShareFrame L U pre) (k : ShareFrame U W post) :
    ShareFrame L W (pre ++ post) := by
  refine ⟨by rw [List.foldl_append, h.replay, k.replay],
    fun hr => k.reach (h.reach hr), ?_, k.backed ∘ h.backed, ?_, ?_⟩
  · intro X hX
    obtain ⟨hU, hσ⟩ := h.held X hX
    obtain ⟨hW, hσ'⟩ := k.held X hU
    exact ⟨hW, hσ'.trans hσ⟩
  · intro hr e he B a ha
    rcases List.mem_append.mp he with he | he
    · obtain ⟨X, hX, hT, hh⟩ := h.sign hr e he B a ha
      obtain ⟨hX', hσ⟩ := k.held X hX
      exact ⟨X, hX', hT, (congrArg FG.ChainState.h hσ).trans hh⟩
    · exact k.sign (h.reach hr) e he B a ha
  · intro B
    rw [k.tree, h.tree]
    simp only [List.mem_append, or_and_right, exists_or, or_assoc]

private theorem ShareFrame.block (L M : Local ep p) (hfg : M.node.fg = L.node.fg)
    (B : Beacon p.n) (origin : Origin p.n) (hs : L.seen ⊆ M.seen)
    (hB : ∀ a ∈ B.fgPayload,
      ∃ o ∈ M.seen, ∃ w ∈ o.parts, w.auth = .signed a.val .fg ∧ w.msg = .data (.fg a)) :
    let result := Node.onBlock M.key M.node M.time B
    ShareFrame L (transition M result) (CallLog.entries M origin result) := by
  unfold Node.onBlock
  split
  · exact ShareFrame.empty hfg.symm hs
  · split
    · refine ⟨?_, ?_, ?_, fun h => h.of (fun _ hx => hfg ▸ hx) hs, by simp [CallLog.entries], ?_⟩
      · exact hfg.symm
      · intro hr
        exact hfg.symm ▸ hr
      · intro X hX
        change X ∈ M.node.fg.tree ∧ M.node.fg.σ X.root = L.node.fg.σ X.root
        rw [hfg]
        exact ⟨hX, rfl⟩
      · intro X
        simp [CallLog.entries, ← hfg]
        exact ⟨Or.inl, fun h => h.elim id (by intro he; cases he)⟩
    · rename_i st hst
      refine ⟨?_, ?_, ?_, ?_, by simp [CallLog.entries, Node.acCall], ?_⟩
      · simp [CallLog.entries, Node.acCall, replayStep, ← hfg, hst, transition]
      · intro hr
        change st.Reachable (epbsAC (params L)).genesisPayload
        rw [← hfg] at hr
        exact hr.tail (Or.inl ⟨B, hst⟩)
      · intro X hX
        change st.blocks X.root = some X ∧ st.σ X.root = L.node.fg.σ X.root
        obtain ⟨_, _, hfree, _, _, _, hb, hσ, _⟩ := Store.onBlock_fields hst
        change L.node.fg.blocks X.root = some X at hX
        rw [← hfg] at hX ⊢
        have hne : X.root ≠ B.root := by
          intro he
          rw [he, hfree] at hX
          cases hX
        rw [hb, hσ, Function.update_of_ne hne, Function.update_of_ne hne]
        exact ⟨hX, rfl⟩
      · intro h X hX a ha
        change st.blocks X.root = some X at hX
        obtain ⟨_, _, _, _, _, _, hb, _, _⟩ := Store.onBlock_fields hst
        rw [hb, Function.update_apply] at hX
        split at hX
        · cases Option.some.inj hX
          exact hB a ha
        · obtain ⟨o, ho, hw⟩ := h X (hfg ▸ hX) a ha
          exact ⟨o, hs ho, hw⟩
      · intro X
        obtain ⟨_, _, hfree, _, _, _, hb, _, _⟩ := Store.onBlock_fields hst
        change st.blocks X.root = some X ↔ _
        rw [hb]
        by_cases he : X.root = B.root
        · rw [he, Function.update_self]
          simp [← hfg, CallLog.entries, Node.acCall, Store.tree, he, hfree]
          exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
        · rw [Function.update_of_ne he]
          have hn : X ≠ B := fun h => he (congrArg Block.root h)
          simp [← hfg, CallLog.entries, Node.acCall, Store.tree]
          intro h
          cases h
          exact (hn rfl).elim

private theorem ShareFrame.ingest (L : Local ep p) (o : Wire.Object p.n) (ds) (origin) :
    ShareFrame L (CallLog.ingestLog L o ds origin).1 (CallLog.ingestLog L o ds origin).2 := by
  classical
  unfold CallLog.ingestLog
  split
  · exact ShareFrame.empty rfl
  split
  · exact ShareFrame.empty rfl
  split
  · exact ShareFrame.empty rfl
  dsimp only
  split
  · split
    · refine ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩,
        fun h => h.of (fun _ hx => hx) (fun _ hm => List.mem_cons_of_mem _ hm), ?_, ?_⟩
      · simp [CallLog.entries, Node.onMessage, Node.acCall]
      · simp [CallLog.entries, Node.onMessage, Node.acCall]
        intro B
        rfl
    · exact ShareFrame.empty rfl (fun _ hm => List.mem_cons_of_mem _ hm)
  · split
    · rename_i a _ _
      refine ⟨rfl, fun hr => hr.tail (Or.inr ⟨a, rfl⟩),
        ?_, ?_, ?_, ?_⟩
      · intro X hX
        change (L.node.fg.onAttestation a).blocks X.root = some X ∧ _
        obtain ⟨hb, hσ, _⟩ := Store.onAttestation_fields L.node.fg a
        exact ⟨hb.symm ▸ hX, congrFun hσ X.root⟩
      · intro h
        refine h.of (fun X hX => ?_) (fun _ hm => List.mem_cons_of_mem _ hm)
        change (L.node.fg.onAttestation a).blocks X.root = some X at hX
        rw [(Store.onAttestation_fields L.node.fg a).1] at hX
        exact hX
      · simp [CallLog.entries, Node.onAttestation]
      · intro B
        simp [CallLog.entries, Node.onAttestation]
        change (L.node.fg.onAttestation a).blocks B.root = some B ↔ L.node.fg.blocks B.root = some B
        rw [(Store.onAttestation_fields L.node.fg a).1]
    · exact ShareFrame.empty rfl (fun _ hm => List.mem_cons_of_mem _ hm)
  · exact ShareFrame.empty rfl (fun _ hm => List.mem_cons_of_mem _ hm)
  · split <;> try exact ShareFrame.empty rfl (fun _ hm => List.mem_cons_of_mem _ hm)
    split
    · rename_i i hmsg _ _ k s digest ha hd hbind
      let B := i.beacon ep.genesisRoot digest k
      let held := i.header.heads.held.filter fun v => v.slot + 1 = s
      let decl := Function.update L.node.ac.declarations B.root
        ⟨held, i.header.heads.support ∩ held⟩
      let M : Local ep p := {L with
        seen := o :: L.seen
        relay := if o.auth = .none then L.relay else o :: L.relay
        node := {L.node with ac := {L.node.ac with declarations := decl}}}
      let result := Node.onBlock M.key M.node M.time B
      let U := transition M result
      have h := ShareFrame.block L M rfl B origin (fun _ hm => List.mem_cons_of_mem _ hm)
        (fun a ha => by
          obtain ⟨_, w, hw, hwa, hwm⟩ := hbind.2.2.2.2.1 a ha
          exact ⟨o, List.mem_cons_self, w, hw, hwa, hwm⟩)
      change ShareFrame L U (CallLog.entries M origin result) at h
      by_cases hc : U.node.fg.blocks B.root = some B
      · repeat erw [ite_eq_left hc]
        exact ⟨h.replay, h.reach, h.held, h.backed, h.sign, h.tree⟩
      · repeat erw [ite_eq_right hc]
        exact h
    · exact ShareFrame.empty rfl (fun _ hm => List.mem_cons_of_mem _ hm)

private theorem ShareFrame.release (L : Local ep p) : ShareFrame L (Family.release L) [] := by
  apply ShareFrame.empty
  · unfold Family.release
    dsimp only
    split <;> rfl
  · unfold Family.release
    dsimp only
    intro o ho
    split
    · exact ho
    · split <;> exact ho

private theorem ShareFrame.retry (k : Nat) (L : Local ep p) :
    ShareFrame L (CallLog.retryLog k L).1 (CallLog.retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact ShareFrame.empty rfl
  | succ k ih =>
    unfold CallLog.retryLog
    split
    · exact ShareFrame.empty rfl
    · rename_i e he
      let M := {L with pending := L.pending.erase e}
      let a := CallLog.ingestLog M e.1 e.2 (.retry e.1)
      have h := (ShareFrame.empty (L := L) (U := M) rfl).append
        (ShareFrame.ingest M e.1 e.2 (.retry e.1))
      have h' := (ShareFrame.release a.1).append (ih (Family.release a.1))
      simpa only [List.nil_append] using h.append h'

private theorem ShareFrame.fold {α β : Type} (state : β → Local ep p) (b : β)
    (f : β → α → β × List (LogEntry (params (state b))))
    (hf : ∀ b a, ShareFrame (state b) (state (f b a).1) (f b a).2)
    (xs : List α) :
    ShareFrame (state b) (state (CallLog.foldLog f b xs).1) (CallLog.foldLog f b xs).2 := by
  let step := fun (u : β × _) a => let v := f u.1 a; (v.1, u.2 ++ v.2)
  suffices ∀ u, ShareFrame (state b) (state u.1) u.2 →
      ShareFrame (state b) (state (xs.foldl step u).1) (xs.foldl step u).2 from
    this (b, []) (ShareFrame.empty rfl)
  induction xs with
  | nil => intro u hu; exact hu
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih (step u a) (hu.append (hf u.1 a))

private theorem ShareFrame.process (L : Local ep p) (o : Wire.Object p.n) (ds) (origin) :
    ShareFrame L (CallLog.processLog L o ds origin).1 (CallLog.processLog L o ds origin).2 := by
  unfold CallLog.processLog
  let M := Family.noteProposals L o.parts ds
  let f := fun (U : Local ep p) (x : Wire.Object p.n) =>
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    let c := CallLog.retryLog b.pending.length b
    (c.1, a.2 ++ c.2)
  have hf U x : ShareFrame U (f U x).1 (f U x).2 := by
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    simpa only [List.nil_append] using (ShareFrame.ingest U x ds origin).append
      ((ShareFrame.release a.1).append (ShareFrame.retry b.pending.length b))
  have h := ShareFrame.fold id M f hf o.parts.reverse
  exact ⟨h.replay, h.reach, h.held, h.backed, h.sign, h.tree⟩

private theorem ShareFrame.recordOwn (L : Local ep p) (o : Wire.Object p.n) (ds) (d) :
    ShareFrame L (CallLog.recordOwnLog L o ds d).1 (CallLog.recordOwnLog L o ds d).2 := by
  classical
  let M := Family.noteProposals L [o] ds
  let a := CallLog.ingestLog M o ds (.own d o true)
  let b := Family.release a.1
  let c := CallLog.retryLog (if L.atTick then 0 else b.pending.length) b
  have h : ShareFrame L c.1 (a.2 ++ c.2) := by
    have retry := ShareFrame.retry (if L.atTick then 0 else b.pending.length) b
    simpa only [List.nil_append] using ((ShareFrame.empty (L := L) (U := M) rfl).append
      (ShareFrame.ingest M o ds (.own d o true))).append ((ShareFrame.release a.1).append retry)
  unfold CallLog.recordOwnLog
  dsimp only
  split <;> try exact h
  rename_i e _
  by_cases he : e.signer = L.key ∧ authentic o (.envelope e) ∧
      (∃ B u, (B,u) ∈ c.1.node.ac.blocks ∧ e.Binds B id)
  · repeat erw [ite_eq_left he]
    let result := Node.onMessage c.1.key c.1.node c.1.time (.observation ⟨e.slot,e.root,e.payload⟩)
    let U := transition c.1 result
    have hs : ShareFrame c.1 U (CallLog.entries c.1 (.own d o false) result) :=
      ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩, id,
        by simp [result, CallLog.entries, Node.onMessage, Node.acCall],
        by
          simp [result, U, CallLog.entries, Node.onMessage, Node.acCall]
          intro B
          rfl⟩
    simpa only [List.append_assoc] using (h.append hs).append
      (ShareFrame.retry (if L.atTick then 0 else U.pending.length) U)
  · repeat erw [ite_eq_right he]
    exact h

private theorem ShareFrame.act (L : Local ep p) (d : Duty) :
    ShareFrame L (CallLog.actLog L d).1.1 (CallLog.actLog L d).2 := by
  classical
  cases d with
  | retry => exact ShareFrame.retry L.pending.length L
  | receive t =>
    unfold CallLog.actLog
    let M := {L with time := t, inbox := []}
    let f := fun (U : Local ep p) (x : Wire.Object p.n × List (Item p.n × Nat)) =>
      CallLog.processLog U x.1 x.2 (.duty (.receive t))
    have h := (ShareFrame.empty (L := L) (U := M) rfl).append
      (ShareFrame.fold id M f (fun U x => ShareFrame.process U x.1 x.2 _) L.inbox)
    refine ⟨h.replay, h.reach, h.held, h.backed, ?_, ?_⟩
    · intro hr e hm B a ha
      exact h.sign hr e (List.mem_append_right [] hm) B a ha
    · intro B
      have hB := h.tree B
      rw [List.nil_append] at hB
      exact hB
  | tick t => exact ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩, id,
      by simp [CallLog.actLog, CallLog.entries, Node.acCall],
      by
        simp [CallLog.actLog, CallLog.entries, Node.acCall]
        intro B
        rfl⟩
  | release =>
    have h := ShareFrame.release L
    exact ⟨h.replay, h.reach, h.held, h.backed, by simp [CallLog.actLog], h.tree⟩
  | offer s =>
    simp only [CallLog.actLog, Family.act]
    by_cases h : ep.bidValue L.key.val ≤ ep.collateral L.key.val
    · erw [ite_eq_left h]
      exact ShareFrame.empty rfl
    · erw [ite_eq_right h]
      exact ShareFrame.empty rfl
  | propose s =>
    unfold CallLog.actLog
    dsimp only
    split <;> exact ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩, id,
      by simp [CallLog.entries, Node.acProposal], by simp [CallLog.entries, Node.acProposal]⟩
  | attest =>
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · repeat erw [ite_eq_left hp]
      exact ShareFrame.empty rfl
    · repeat erw [ite_eq_right hp]
      dsimp only
      split
      · exact ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩, id, by simp [CallLog.entries, Node.acToFG],
          by simp [CallLog.entries, Node.acToFG]⟩
      · have hf : (Node.acToFG L.node L.time).1.fg = L.node.fg := rfl
        have hk : (Node.acToFG L.node L.time).1.record = L.node.record := rfl
        simp only [hf, hk]
        split
        · rename_i hn
          refine ⟨by simp [CallLog.entries, Node.acToFG, replayStep, hn],
            id, fun _ hX => ⟨hX, rfl⟩, id, ?_,
            by simp [CallLog.entries, Node.acToFG, hn]⟩
          simp [CallLog.entries, Node.acToFG, hn]
        · rename_i a R he
          refine ⟨by simp [CallLog.entries, Node.acToFG, replayStep, he],
            id, fun _ hX => ⟨hX, rfl⟩, id, ?_,
            by simp [CallLog.entries, Node.acToFG, he]⟩
          intro hr e hm B' a' ha
          simp [CallLog.entries, Node.acToFG, he] at hm
          rcases hm with rfl | rfl
          · cases ha
          · simp only [Cut.fg.injEq, FGLabel.attest.injEq, Option.some.injEq] at ha
            obtain ⟨_, rfl⟩ := ha
            exact ProtocolBlocks.exists_entry_of_createAtt hr he

open Model

section Engine

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem ShareFrame.releaseAll (y : W) (d) (nd : CallLog.EngineNode ep E) (cs) :
    ShareFrame nd.st (CallLog.releaseAllLog ρ y d nd cs).1.1.st
      (CallLog.releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact ShareFrame.empty rfl
  | cons c cs ih =>
    unfold CallLog.releaseAllLog
    dsimp only
    split
    · let a := CallLog.recordOwnLog nd.st c (digests (P := protoOf (epbsFamily ep) E) ρ.hash c) d
      exact (ShareFrame.recordOwn nd.st c _ d).append (ih ⟨a.1, nd.seen ++ [c]⟩)
    · exact ih nd

private theorem ShareFrame.dutyStep (y : W) (nd : CallLog.EngineNode ep E) (d : Duty) :
    ShareFrame nd.st (CallLog.dutyStepLog ρ y nd d).1.1.st
      (CallLog.dutyStepLog ρ y nd d).2 := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · let a := CallLog.actLog nd.st d
    exact (ShareFrame.act nd.st d).append
      (ShareFrame.releaseAll ρ y (some d) ⟨a.1.1, nd.seen⟩ (ρ.signedCandidate y d a.1.2))
  · exact ShareFrame.empty rfl

private theorem ShareFrame.runDuties (y : W) (nd : CallLog.EngineNode ep E) (ds : List Duty) :
    ShareFrame nd.st (CallLog.runDutiesLog ρ y nd ds).1.1.st
      (CallLog.runDutiesLog ρ y nd ds).2 := by
  unfold CallLog.runDutiesLog
  let f (u : CallLog.EngineNode ep E × List (protoOf (epbsFamily ep) E).Object) d :=
    let a := CallLog.dutyStepLog ρ y u.1 d
    ((a.1.1, u.2 ++ a.1.2), a.2)
  exact ShareFrame.fold (fun u => u.1.st) (nd, []) f (fun u d => ShareFrame.dutyStep ρ y u.1 d) ds

private theorem ShareFrame.tick (y : W) (nd : CallLog.EngineNode ep E) (t : Time) :
    ShareFrame nd.st (CallLog.tickLog ρ nd y t).1.1.st (CallLog.tickLog ρ nd y t).2 := by
  unfold CallLog.tickLog
  dsimp only
  split
  · let P := protoOf (epbsFamily ep) E
    let start : CallLog.EngineNode ep E := ⟨P.clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
    let a := CallLog.runDutiesLog ρ y start (P.duties t)
    have h := (ShareFrame.runDuties ρ y start (P.duties t)).append
      (ShareFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t))
    exact ⟨h.replay, h.reach, h.held, h.backed, h.sign, h.tree⟩
  · exact ShareFrame.empty rfl

private theorem ShareFrame.deliver (y : W) (nd : CallLog.EngineNode ep E)
    (o : (protoOf (epbsFamily ep) E).Object) (t : Time) :
    ShareFrame nd.st (CallLog.deliverLog ρ nd y o t).1.1.st (CallLog.deliverLog ρ nd y o t).2 := by
  let P := protoOf (epbsFamily ep) E
  let start : CallLog.EngineNode ep E := ⟨P.process nd.st o (digests ρ.hash o), nd.seen ++ [o]⟩
  let a := CallLog.runDutiesLog ρ y start (P.deliverDuties t)
  have h := (ShareFrame.runDuties ρ y start (P.deliverDuties t)).append
    (ShareFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t))
  exact ⟨h.replay, h.reach, h.held, h.backed, h.sign, h.tree⟩

end Engine

private theorem ShareFrame.event (y : V) (i : Nat) :
    ShareFrame (Reads.atCut r y i) (Reads.atCut r y (i+1)) (eventLog r y i) := by
  unfold Reads.atCut eventLog
  cases he : r.2.events[i]? with
  | none =>
    have h : r.2.stateBefore (i+1) y = r.2.stateBefore i y := by
      simp only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
    rw [h]
    exact ShareFrame.empty rfl
  | some e =>
    rw [r.2.stateBefore_succ he]
    by_cases hw : e.node = y
    · cases e with
      | tick w t =>
        change w = y at hw
        subst w
        simp only [Run.step, Function.update_self, ite_true]
        rw [← CallLog.tickLog_state]
        exact ShareFrame.tick r.2 y _ t
      | deliver w o t =>
        change w = y at hw
        subst w
        simp only [Run.step, Function.update_self, ite_true]
        rw [← CallLog.deliverLog_state]
        exact ShareFrame.deliver r.2 y _ o t
      | restart w t =>
        change w = y at hw
        subst w
        simp only [Run.step, Function.update_self, ite_true]
        exact ⟨rfl, id, fun _ hX => ⟨hX, rfl⟩, id,
          by simp [CallLog.restartLog, CallLog.entries, Node.restart, Node.acCall],
          by
            simp [CallLog.restartLog, CallLog.entries, Node.restart, Node.acCall]
            intro B
            rfl⟩
    · cases e <;> simp only [Event.node] at hw <;>
        simpa only [Run.step, Function.update_of_ne (Ne.symm hw), Ne.symm hw, ite_false] using
          (ShareFrame.empty (L := (r.2.stateBefore i y).st) rfl)

private theorem reachable_atCut (y : V) (i : Nat) :
    (Reads.atCut r y i).node.fg.Reachable (epbsAC (params (Reads.atCut r y i))).genesisPayload := by
  induction i with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact (ShareFrame.event (r := r) y i).reach ih

private theorem rowsBacked_atCut (y : V) (i : Nat) : RowsBacked (Reads.atCut r y i) := by
  induction i with
  | zero =>
    intro X hX a ha
    have hg : X = (params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (params (Reads.atCut r y 0))).genesisPayload := by
      change (if X.root = ep.genesisRoot then some _ else none) = some X at hX
      split at hX
      · exact (Option.some.inj hX).symm
      · cases hX
    subst X
    cases ha
  | succ i ih => exact (ShareFrame.event (r := r) y i).backed ih

private theorem fgBeforeCall_eq_replay (y : V) (i p : Nat) :
    fgBeforeCall r y i p = ((eventLog r y i).take p).foldl replayStep
      (Reads.atCut r y i).node.fg := by
  unfold fgBeforeCall
  congr 1
  funext st e
  cases h : e.cut with
  | ac ℓ => simp [replayStep, h]
  | fg l =>
    cases l with
    | block B accepted => cases accepted <;> simp [replayStep, h]
    | attest B a => simp [replayStep, h]
    | attestation a => simp [replayStep, h]

private theorem replay_reach_held {sp : Goldilocks.AC.ACParams} {genesis : (epbsAC sp).Payload}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) :
    (fg.Reachable genesis → (log.foldl replayStep fg).Reachable genesis) ∧
    fg.tree ⊆ (log.foldl replayStep fg).tree := by
  induction log generalizing fg with
  | nil => exact ⟨id, fun _ h => h⟩
  | cons e log ih =>
    obtain ⟨hr, ht⟩ := ih (replayStep fg e)
    refine ⟨fun h => hr ?_, fun B h => ht ?_⟩ <;> unfold replayStep
    · split
      · rename_i C _
        cases he : fg.onBlock C with
        | none => exact h
        | some post => exact h.tail (Or.inl ⟨C, he⟩)
      · exact h.tail (Or.inr ⟨_, rfl⟩)
      · exact h
    · split
      · rename_i C _
        cases he : fg.onBlock C with
        | none => exact h
        | some post =>
          obtain ⟨_, _, hfree, _, _, _, hb, _, _⟩ := Store.onBlock_fields he
          change post.blocks B.root = some B
          change fg.blocks B.root = some B at h
          have hn : B.root ≠ C.root := by
            intro heq
            rw [heq, hfree] at h
            cases h
          rw [hb, Function.update_of_ne hn]
          exact h
      · rename_i a _
        change (fg.onAttestation a).blocks B.root = some B
        rw [(Store.onAttestation_fields fg a).1]
        exact h
      · exact h

private theorem reachable_fgBeforeCall (y : V) (i p : Nat) :
    (fgBeforeCall r y i p).Reachable (epbsAC (params (Reads.atCut r y i))).genesisPayload := by
  rw [fgBeforeCall_eq_replay]
  exact (replay_reach_held _ _).1 (reachable_atCut y i)

private theorem fgBeforeCall_tree_bounds (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.tree ⊆ (fgBeforeCall r y i p).tree ∧
      (fgBeforeCall r y i p).tree ⊆ (Reads.atCut r y (i+1)).node.fg.tree := by
  rw [fgBeforeCall_eq_replay]
  have hr := (ShareFrame.event (r := r) y i).replay
  rw [← List.take_append_drop p (eventLog r y i), List.foldl_append] at hr
  let genesis := (epbsAC (params (Reads.atCut r y i))).genesisPayload
  exact ⟨(replay_reach_held _ _ (genesis := genesis)).2,
    hr ▸ (replay_reach_held _ _ (genesis := genesis)).2⟩

/-- A prefix of the actual call log lies between the engine event's endpoint heights. -/
theorem hmax_bounds_fgBeforeCall (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.hmax ≤ (fgBeforeCall r y i p).hmax ∧
      (fgBeforeCall r y i p).hmax ≤ (Reads.atCut r y (i+1)).node.fg.hmax := by
  let log := eventLog r y i
  let fg := (Reads.atCut r y i).node.fg
  rw [fgBeforeCall_eq_replay]
  change fg.hmax ≤ ((log.take p).foldl replayStep fg).hmax ∧
    ((log.take p).foldl replayStep fg).hmax ≤ (Reads.atCut r y (i+1)).node.fg.hmax
  refine ⟨replay_height fg _, ?_⟩
  have hr : log.foldl replayStep fg = (Reads.atCut r y (i+1)).node.fg :=
    (ShareFrame.event (r := r) y i).replay
  rw [← List.take_append_drop p log, List.foldl_append] at hr
  rw [← hr]
  exact replay_height _ _

/-- FG height is monotone across engine cuts, even with multiple calls per event. -/
theorem hmax_mono_atCut (y : V) : Monotone fun i => (Reads.atCut r y i).node.fg.hmax :=
  monotone_nat_of_le_succ (fun i => by
    simpa [fgBeforeCall] using (hmax_bounds_fgBeforeCall y i 0).2)

private theorem held_atCut_mono (y : V) {i j : Nat} (h : i ≤ j) {B}
    (hB : B ∈ (Reads.atCut r y i).node.fg.tree) : B ∈ (Reads.atCut r y j).node.fg.tree := by
  induction h with
  | refl => exact hB
  | @step k _ ih => exact ((ShareFrame.event (r := r) y k).held B ih).1

private theorem isCall_of_log_index {y i p} (hp : p < (eventLog r y i).length) : IsCall r y i := by
  refine ⟨?_, fun he => by simp [he] at hp⟩
  by_contra! hh
  have he := List.getElem?_eq_none hh
  simp [eventLog, he] at hp

private theorem accepted_mem_post {y i B} (h : AcceptAt r y i B) :
    B ∈ (Reads.atCut r y (i+1)).node.fg.tree :=
  ((ShareFrame.event (r := r) y i).tree B).mpr (Or.inr h.2)

private theorem held_atCut_source (y : V) (i : Nat) {B}
    (hB : B ∈ (Reads.atCut r y i).node.fg.tree) :
    B = (params (Reads.atCut r y i)).toParams.genesisBlock
      (epbsAC (params (Reads.atCut r y i))).genesisPayload ∨ ∃ k < i, AcceptAt r y k B := by
  induction i with
  | zero =>
    left
    change (if B.root = ep.genesisRoot then some _ else none) = some B at hB
    split at hB
    · exact (Option.some.inj hB).symm
    · cases hB
  | succ i ih =>
    rcases ((ShareFrame.event (r := r) y i).tree B).mp hB with hb | ⟨e, he, hc⟩
    · rcases ih hb with hg | ⟨k, hk, ha⟩
      · exact Or.inl hg
      · exact Or.inr ⟨k, by omega, ha⟩
    · have hi : i < r.2.events.length := by
        by_contra! h
        have hn := List.getElem?_eq_none_iff.mpr h
        simp [eventLog, hn] at he
      exact Or.inr ⟨i, Nat.lt_succ_self _, hi, e, he, hc⟩

/-- The signing event leaves the signed FG entry held, with the height it signed. -/
private theorem signAt_entry_post {y i att} (hs : SignAt r y i att) :
    let st := (Reads.atCut r y (i + 1)).node.fg
    ∃ B ∈ st.tree, B.root = att.T ∧ (st.σ B.root).h = att.h := by
  obtain ⟨B, _, e, he, hc⟩ := hs
  exact (ShareFrame.event (r := r) y i).sign (reachable_atCut (r := r) y i) e he B att hc

/-- A logged signature is bounded by the FG height after its enclosing event. -/
theorem signAt_height_le_post {y i att} (hs : SignAt r y i att) :
    att.h ≤ (Reads.atCut r y (i+1)).node.fg.hmax := by
  obtain ⟨B, hB, _, hh⟩ := signAt_entry_post hs
  rw [← hh]
  exact (Store.cache_invariants _ _ _ _ (reachable_atCut (r := r) y (i+1))).2.2.2.2.1 B hB

end Log

private theorem mem_foldLog_middle {α β γ : Type} (f : β → α → β × List γ)
    (start : β) (pre post : List α) (x : α) {e : γ}
    (he : e ∈ (f (CallLog.foldLog f start pre).1 x).2) :
    e ∈ (CallLog.foldLog f start (pre ++ x :: post)).2 := by
  let step := fun (r : β × List γ) a => let u := f r.1 a; (u.1, r.2 ++ u.2)
  change e ∈ ((pre ++ x :: post).foldl step (start, [])).2
  rw [List.foldl_append, List.foldl_cons]
  have keep (xs : List α) (r : β × List γ) (h : e ∈ r.2) :
      e ∈ (xs.foldl step r).2 := by
    induction xs generalizing r with
    | nil => exact h
    | cons a xs ih => exact ih (step r a) (List.mem_append_left _ h)
  exact keep post _ (List.mem_append_right _ he)

open Goldilocks Model Family FGProjection in
/-- The FG duty responsible for a release is logged as a signing in that very tick. -/
private theorem signAt_of_release {v j t} {o : Wire.Object (Fintype.card V)} {a}
    (hs : r.2.SendsAt v j t) (ho : o ∈ r.2.releasesAt j)
    (hm : o.msg = .data (.fg a)) : SignAt r v j a := by
  obtain ⟨he, _, hawake, hsel, pre, post, hsplit, hatt⟩ :=
    RunCuts.released_fg_attest r.2 hs ho hm
  let P := protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore j v
  let start : CallLog.EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  let mid := (CallLog.runDutiesLog r.2 v start pre).1.1
  have hmid : Calls.AttestsAt mid.st a := by
    exact (congrArg (fun x => x.1.st) (CallLog.runDutiesLog_state r.2 v start pre)).symm ▸ hatt
  obtain ⟨hp, B, Λ, hB, hsign⟩ := Calls.attestsAt_iff.mp hmid
  let e : LogEntry (params mid.st) := ⟨.duty .attest, .fg (.attest B (some a)),
    (Node.acToFG mid.st.node mid.st.time).1.ac, (Node.acToFG mid.st.node mid.st.time).1.ac⟩
  have hact : e ∈ (CallLog.actLog mid.st .attest).2 := by
    classical
    simp only [CallLog.actLog, hp, hB, hsign]
    exact List.mem_append_right _ List.mem_cons_self
  have hduty : e ∈ (CallLog.dutyStepLog r.2 v mid .attest).2 := by
    simp only [CallLog.dutyStepLog, hsel, ↓reduceIte]
    exact List.mem_append_left _ hact
  have hlog : e ∈ (CallLog.runDutiesLog r.2 v start (P.duties t)).2 := by
    change P.duties t = pre ++ .attest :: post at hsplit
    rw [hsplit]
    exact mem_foldLog_middle _ _ _ _ _ hduty
  refine ⟨B, (List.getElem?_eq_some_iff.mp he).1, e, ?_, rfl⟩
  simp only [eventLog, he, CallLog.tickLog, hawake, ↓reduceIte]
  exact List.mem_append_left _ hlog

/-- A member of the finite honest snapshot is bounded by the snapshot height. -/
theorem hmax_at_resetCut_le_resetHeight {y : V} (hy : r.2.point.HonestAt y (resetCut r g)) :
    (Reads.atCut r y (((epbsSystem ep V).trace r).endCut (resetCut r g))).node.fg.hmax ≤
      resetHeight r g := by
  unfold resetHeight
  apply le_csSup
  · let i := ((epbsSystem ep V).trace r).endCut (resetCut r g)
    refine (Set.finite_range fun v : V => (Reads.atCut r v i).node.fg.hmax).bddAbove.mono ?_
    rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  · exact ⟨y, hy, rfl⟩

open Goldilocks FGProjection.RunCuts in
private theorem held_atCut_of_served_accept {z t : Time} (hnet : NetService r g z)
    (hcatch : CatchRun r g (2 * r.1.ΔAC)) {x y k j B}
    (hx : r.2.point.HonestAt x (evtTime r k)) (ha : AcceptAt r x k B) (hkt : evtTime r k ≤ t)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hj : IsCall r y j) (hjz : evtTime r j ≤ z)
    (hcj : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j)
    (hd : deadline r y j (max t g) r.1.ΔAC ≤ evtTime r j)
    (hF : ∀ l ≤ j, Anc (HonestBlocks r) (Reads.atCut r y l).node.fg.F B) :
    B ∈ (Reads.atCut r y j).node.fg.tree := by
  by_cases hkg : evtTime r k < max g 0
  · let P (l : Nat) := l ≤ j ∧ max g 0 + 2 * r.1.ΔAC ≤ evtTime r l
    have he : ∃ l, P l := ⟨j, le_rfl, hcj⟩
    let l := Nat.find he
    obtain ⟨hl, hlt⟩ := Nat.find_spec he
    have hfirst : FirstEventFrom r l (max g 0 + 2 * r.1.ΔAC) := by
      refine ⟨hl.trans_lt hj.1, hlt, ?_⟩
      intro m hm
      exact lt_of_not_ge fun ht => (not_le_of_gt hm) (Nat.find_min' he ⟨by omega, ht⟩)
    obtain ⟨m, hm, hma⟩ := hcatch x k B hx ha hkg y l
      (fun hf => hy (r.2.faultyAt_mono hcj hf)) hfirst (hF l hl)
    exact held_atCut_mono y ((Nat.succ_le_of_lt hm).trans hl) (accepted_mem_post hma)
  · have hdl : deadline r y j (max (evtTime r k) g) r.1.ΔAC ≤ evtTime r j := by
      apply le_trans _ hd
      unfold deadline
      have he := max_le_max hkt (le_refl g)
      cases lastRestart r y j with
      | none => exact add_le_add_left he _
      | some a => exact add_le_add_left (max_le_max he (le_refl a)) _
    obtain ⟨m, hm, hma, hmt⟩ := hnet.relay r hx ha
      ((le_max_left g 0).trans (not_lt.mp hkg)) hy hj hjz hdl (hF j le_rfl)
    have hmlt := lt_of_le_of_ne hm (fun h => (h ▸ hmt).not_ge hdl)
    exact held_atCut_mono y (Nat.succ_le_of_lt hmlt) (accepted_mem_post hma)

open Goldilocks FGProjection.RunCuts in
/-- Once a call is past the snapshot's relay deadline and the catch-up threshold,
its pre-event cache is at least the honest snapshot height. The two store-safety
inputs are stated on native cuts, independently of any projected run. -/
theorem resetHeight_le_hmax_after_service (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r))
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      r.2.point.HonestAt (r.2.key a.val) r.2.horizon → ¬ FG.slashable a b)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    {z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    (hcut : 0 ≤ resetCut r g) (hcz : resetCut r g ≤ r.2.horizon)
    {y j} (hy : r.2.point.HonestAt y (evtTime r j)) (hj : IsCall r y j)
    (hjz : evtTime r j ≤ z) (hcj : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j)
    (hd : deadline r y j (max (resetCut r g) g) r.1.ΔAC ≤ evtTime r j) :
    resetHeight r g ≤ (Reads.atCut r y j).node.fg.hmax := by
  classical
  let t := resetCut r g
  let i := ((epbsSystem ep V).trace r).endCut t
  have hcut_le : i ≤ r.2.events.length := Nat.findGreatest_le _
  have htime {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
  have hmon {k l : Nat} (hkl : k ≤ l) (hl : l < r.2.events.length) :
      evtTime r k ≤ evtTime r l := by
    rw [htime (hkl.trans_lt hl), htime hl]
    exact evTime_mono r.2 hv hkl
  have htpre : ∀ k < i, evtTime r k ≤ t := by
    have ht : ((epbsSystem ep V).trace r).cutTime i ≤ t :=
      Nat.findGreatest_spec (P := fun k => ((epbsSystem ep V).trace r).cutTime k ≤ t)
        (Nat.zero_le _) hcut
    intro k hk
    exact (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (k + 1) i (by omega) hcut_le).trans ht
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hncard : Hᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hb : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hfault])
  have hH : ∃ v, r.2.point.HonestAt v t := by
    by_contra! h
    have hall : r.2.point.faultyAt r.2.horizon = Finset.univ := by
      ext v
      exact ⟨fun _ => Finset.mem_univ _, fun _ => r.2.faultyAt_mono hcz (not_not.mp (h v))⟩
    have hc : r.2.point.faultCount r.2.horizon = Fintype.card V := by
      change (r.2.point.faultyAt r.2.horizon).card = _
      rw [hall, Finset.card_univ]
    omega
  obtain ⟨x, hx, hxe⟩ : ∃ x, r.2.point.HonestAt x t ∧
      (Reads.atCut r x i).node.fg.hmax = resetHeight r g := by
    obtain ⟨v, hv⟩ := hH
    unfold resetHeight
    let M : Set Nat := {h | ∃ v, r.2.point.HonestAt v t ∧ (Reads.atCut r v i).node.fg.hmax = h}
    have hn : M.Nonempty := ⟨_, v, hv, rfl⟩
    have hm : M ⊆ Set.range (fun v : V => (Reads.atCut r v i).node.fg.hmax) := by
      rintro _ ⟨v, _, rfl⟩
      exact ⟨v, rfl⟩
    exact Nat.sSup_mem hn ((Set.finite_range _).bddAbove.mono hm)
  have hRx := reachable_atCut (r := r) x i
  obtain ⟨_, _, _, _, _, ⟨B, hB, hBh⟩, _⟩ := Store.cache_invariants _ _ _ _ hRx
  by_contra! hlow
  have hxs : (Reads.atCut r x i).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => ⟨x, i, t, hcut_le, hcut, htpre, hx, h⟩
  have hys {k : Nat} (hk : k ≤ j) :
      (Reads.atCut r y k).node.fg.tree ⊆ HonestBlocks r := by
    intro C hC
    refine ⟨y, k, evtTime r j, hk.trans hj.1.le, ?_, ?_, hy, hC⟩
    · rw [htime hj.1]
      exact evTime_nonneg r.2 hv j
    · intro l hl
      exact hmon (by omega) hj.1
  have hq : Hᶜ.ncard < 2 * (Family.params (Reads.atCut r x i)).toParams.fg.q - Fintype.card V := by
    change Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hF {k : Nat} (hk : k ≤ j) :
      Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F B := by
    have hle : (Reads.atCut r y k).node.fg.hmax ≤ ((Reads.atCut r x i).node.fg.σ B.root).h :=
      hBh.symm ▸ hxe.symm ▸ (hmax_mono_atCut (r := r) y hk).trans hlow.le
    have ha := ProtocolBlocks.F_anc_of_hmax_le_of_safe (reachable_atCut y k) hRx hcoh
      (hys hk) hxs (V := H) hq (fun a b ⟨C, hC, ha⟩ ⟨D, hD, hb⟩ hv =>
        hsafe ⟨C, hys hk hC, ha⟩ ⟨D, hxs hD, hb⟩ hv) hB hle
    exact ha.mono hxs
  have hBy : B ∈ (Reads.atCut r y j).node.fg.tree := by
    rcases held_atCut_source x i hB with hg | ⟨k, hk, ha⟩
    · rw [hg]
      exact ProtocolBlocks.genesis_mem (reachable_atCut y j)
    have hkt := htpre k hk
    have hxk := fun hf => hx (r.2.faultyAt_mono hkt hf)
    exact held_atCut_of_served_accept hnet hcatch hxk ha hkt hy hj hjz hcj hd (fun _ hl => hF hl)
  have hRy := reachable_atCut (r := r) y j
  have hσ := ProtocolBlocks.σ_eq_of_mem hRx hRy hcoh.1 hxs (hys le_rfl) hB hBy
  have hh := (Store.cache_invariants _ _ _ _ hRy).2.2.2.2.1 B hBy
  rw [← hσ, hBh, hxe] at hh
  omega

open Goldilocks FGProjection.RunCuts in
private theorem held_fgBeforeCall_of_relay (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r)) {H : Set (Fin (Fintype.card V))}
    (hq : Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      a.val ∈ H → ¬ FG.slashable a b)
    {z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    {x y i j p q} (hx : r.2.point.HonestAt x (evtTime r i)) (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hj : IsCall r y j) (hjz : evtTime r j ≤ z)
    (hcj : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j)
    (hd : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j)
    {B} (hB : B ∈ (fgBeforeCall r x i p).tree)
    (hle : (fgBeforeCall r y j q).hmax ≤ ((fgBeforeCall r x i p).σ B.root).h) :
    B ∈ (fgBeforeCall r y j q).tree := by
  have htime {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
  have hmon {k l : Nat} (hkl : k ≤ l) (hl : l < r.2.events.length) :
      evtTime r k ≤ evtTime r l := by
    rw [htime (hkl.trans_lt hl), htime hl]
    exact evTime_mono r.2 hv hkl
  have hsub {w k l} (hl : l < r.2.events.length) (hkl : k ≤ l+1)
      (hw : r.2.point.HonestAt w (evtTime r l)) :
      (Reads.atCut r w k).node.fg.tree ⊆ HonestBlocks r := by
    intro C hC
    refine ⟨w, k, evtTime r l, by omega, ?_, ?_, hw, hC⟩
    · rw [htime hl]; exact evTime_nonneg r.2 hv l
    · exact fun m hm => hmon (by omega) hl
  have hxs := (fgBeforeCall_tree_bounds (r := r) x i p).2.trans (hsub hi le_rfl hx)
  have hF {k : Nat} (hk : k ≤ j) :
      Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F B := by
    have hhk := (hmax_mono_atCut (r := r) y hk).trans
      ((hmax_bounds_fgBeforeCall y j q).1.trans hle)
    have hys := hsub hj.1 (show k ≤ j+1 by omega) hy
    have ha := ProtocolBlocks.F_anc_of_hmax_le_of_safe (reachable_atCut y k)
      (reachable_fgBeforeCall x i p) hcoh hys hxs (V := H) hq
      (fun a b ⟨C, hC, ha⟩ ⟨D, hD, hb⟩ hv => hsafe ⟨C, hys hC, ha⟩ ⟨D, hxs hD, hb⟩ hv) hB hhk
    exact ha.mono hxs
  apply (fgBeforeCall_tree_bounds y j q).1
  rcases held_atCut_source x (i+1) ((fgBeforeCall_tree_bounds x i p).2 hB) with hg | ⟨k, hk, ha⟩
  · rw [hg]
    exact ProtocolBlocks.genesis_mem (reachable_atCut y j)
  have hkt := hmon (Nat.le_of_lt_succ hk) hi
  have hxk := fun hf => hx (r.2.faultyAt_mono hkt hf)
  exact held_atCut_of_served_accept hnet hcatch hxk ha hkt hy hj hjz hcj hd (fun _ hl => hF hl)

open Goldilocks FGProjection.RunCuts in
private theorem fgBeforeCall_honestBlocks (hv : (epbsSystem ep V).Valid r)
    {y i p} (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i)) :
    (fgBeforeCall r y i p).tree ⊆ HonestBlocks r := by
  intro B hB
  have htime {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
  refine ⟨y, i+1, evtTime r i, hi, ?_, ?_, hy, (fgBeforeCall_tree_bounds y i p).2 hB⟩
  · rw [htime hi]; exact evTime_nonneg r.2 hv i
  · intro j hj
    rw [htime (by omega), htime hi]
    exact evTime_mono r.2 hv (by omega)

open Goldilocks in
/-- After one relay deadline, an honest reader's FG frame key dominates the sender's key. -/
theorem fgBeforeCall_key_le_of_service (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r)) {H : Set (Fin (Fintype.card V))}
    (hq : Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      a.val ∈ H → ¬ FG.slashable a b)
    {z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    {x y i j p q} (hx : r.2.point.HonestAt x (evtTime r i)) (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hj : IsCall r y j) (hjz : evtTime r j ≤ z)
    (hcj : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j)
    (hd : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j) :
    let X := fgBeforeCall r x i p
    let Y := fgBeforeCall r y j q
    2 * X.hmax + (if X.hmax = X.hj + 1 then 1 else 0) ≤
      2 * Y.hmax + (if Y.hmax = Y.hj + 1 then 1 else 0) := by
  have hRx := reachable_fgBeforeCall (r := r) x i p
  have hRy := reachable_fgBeforeCall (r := r) y j q
  have hxs := fgBeforeCall_honestBlocks (p := p) hv hi hx
  have hys := fgBeforeCall_honestBlocks (p := q) hv hj.1 hy
  exact ProtocolBlocks.key_le_of_relay hRx hRy hcoh hxs hys hq
    (fun a b ⟨B,hB,ha⟩ ⟨C,hC,hb⟩ h => hsafe ⟨B,hys hB,ha⟩ ⟨C,hxs hC,hb⟩ h)
    (fun _ _ h hC => ProtocolBlocks.anc_of_anc_universe hRy hcoh hys h hC)
    (fun _ hB hle =>
      held_fgBeforeCall_of_relay hv hcoh hq hsafe hnet hcatch hx hi hy hj hjz hcj hd hB hle)

open Goldilocks in
/-- A constant frame key fixes the height and top bit; the justified block is common
in top frames by quorum intersection. -/
theorem frameWindow_of_constant_key (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r)) {H : Set (Fin (Fintype.card V))}
    (hq : Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      a.val ∈ H → ¬ FG.slashable a b)
    {lo hi : Time} {K : Nat}
    (hkey : ∀ y i p, p < (eventLog r y i).length → r.2.point.HonestAt y (evtTime r i) →
      lo ≤ evtTime r i → evtTime r i ≤ hi →
      let S := fgBeforeCall r y i p
      2 * S.hmax + (if S.hmax = S.hj + 1 then 1 else 0) = K) :
    ∃ J, FrameWindow r lo hi (K / 2) (K % 2 = 1) J := by
  classical
  by_cases hex : ∃ y i p, p < (eventLog r y i).length ∧ r.2.point.HonestAt y (evtTime r i) ∧
    lo ≤ evtTime r i ∧ evtTime r i ≤ hi
  · obtain ⟨x, i, p, hp, hx, hli, hih⟩ := hex
    let X := fgBeforeCall r x i p
    refine ⟨X.J, ?_⟩
    intro y j q hq' hy hlj hjh
    let Y := fgBeforeCall r y j q
    have data {S : Goldilocks.Store (Family.params (Reads.atCut r y j)).toParams
        (epbsAC (Family.params (Reads.atCut r y j))).Payload}
        (h : 2 * S.hmax + (if S.hmax = S.hj + 1 then 1 else 0) = K) :
        S.hmax = K / 2 ∧ (S.hmax = S.hj + 1 ↔ K % 2 = 1) := by
      split_ifs at h <;> omega
    obtain ⟨hYM, hYT⟩ := data (S := Y) (hkey y j q hq' hy hlj hjh)
    obtain ⟨hXM, hXT⟩ := data (S := X) (hkey x i p hp hx hli hih)
    refine ⟨hYM, hYT, fun ht => ?_⟩
    have hXtop := hXT.mpr ht
    have hYtop := hYT.mpr ht
    have hxs := fgBeforeCall_honestBlocks (p := p) hv (isCall_of_log_index hp).1 hx
    have hys := fgBeforeCall_honestBlocks (p := q) hv (isCall_of_log_index hq').1 hy
    have hJ : Y.hj = X.hj := by omega
    exact ProtocolBlocks.J_eq_of_cache_hj_eq_of_safe (reachable_fgBeforeCall y j q)
      (reachable_fgBeforeCall x i p) hcoh hys hxs hq
      (fun a b ⟨B,hB,ha⟩ ⟨C,hC,hb⟩ h => hsafe ⟨B,hys hB,ha⟩ ⟨C,hxs hC,hb⟩ h) hJ
  · by_cases hn : 0 < Fintype.card V
    · obtain ⟨y⟩ := Fintype.card_pos_iff.mp hn
      let S := Family.params (Reads.atCut r y 0)
      exact ⟨S.toParams.genesisBlock (epbsAC S).genesisPayload,
        fun y i p hp hy hl hh => (hex ⟨y,i,p,hp,hy,hl,hh⟩).elim⟩
    · exfalso
      have hzero : Fintype.card V = 0 := by omega
      have hpos := (Nat.zero_le _).trans_lt hq
      simp [hzero] at hpos

open Goldilocks in
/-- With the four possible pre-reset keys and one relay delay between attempts, some
window has a common FG frame. Window lengths may depend on the key of the attempt. -/
theorem exists_frameWindow_of_key_range (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r)) {H : Set (Fin (Fintype.card V))}
    (hq : Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      a.val ∈ H → ¬ FG.slashable a b)
    {lo z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    (hc : max g 0 + 2 * r.1.ΔAC ≤ lo) (base : Nat) (len : Nat → Time)
    (hlen : ∀ k, 0 ≤ len k)
    (hrange : ∀ y i p, p < (eventLog r y i).length → r.2.point.HonestAt y (evtTime r i) →
      lo ≤ evtTime r i → evtTime r i < z →
      base ≤ (fgBeforeCall r y i p).hmax ∧ (fgBeforeCall r y i p).hmax ≤ base + 1)
    (hd : ∀ x y i j, IsCall r x i → IsCall r y j →
      r.2.point.HonestAt y (evtTime r j) → lo ≤ evtTime r i → evtTime r j < z →
      evtTime r i + r.1.ΔAC ≤ evtTime r j →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j)
    (hz : lo + ∑ j ∈ Finset.range 4, (len (2 * base + j) + r.1.ΔAC) < z) :
    ∃ k, 2 * base ≤ k ∧ k ≤ 2 * base + 3 ∧ ∃ a,
      lo + r.1.ΔAC ≤ a ∧
      a + len k ≤ lo + ∑ j ∈ Finset.range (k - 2 * base + 1), (len (2 * base + j) + r.1.ΔAC) ∧
      ∃ J, FrameWindow r a (a + len k) (k / 2) (k % 2 = 1) J := by
  classical
  let mem (yp : V × Nat) (i : Nat) := yp.2 < (eventLog r yp.1 i).length ∧
    r.2.point.HonestAt yp.1 (evtTime r i)
  let key (yp : V × Nat) (i : Nat) :=
    let S := fgBeforeCall r yp.1 i yp.2
    2 * S.hmax + (if S.hmax = S.hj + 1 then 1 else 0)
  have range' : ∀ yp i, mem yp i → lo ≤ evtTime r i → evtTime r i < z →
      2 * base ≤ key yp i ∧ key yp i ≤ 2 * base + 3 := by
    intro yp i hx hli hiz
    obtain ⟨hlo, hhi⟩ := hrange yp.1 i yp.2 hx.1 hx.2 hli hiz
    dsimp only [key]
    split_ifs <;> omega
  have lag : ∀ xp yp i j, mem xp i → mem yp j → lo ≤ evtTime r i → evtTime r i < z →
      evtTime r i + r.1.ΔAC ≤ evtTime r j → evtTime r j < z → key xp i ≤ key yp j := by
    intro xp yp i j hx hy hli _ hij hjz
    have hix := isCall_of_log_index hx.1
    have hjy := isCall_of_log_index hy.1
    have ht : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j := by
      linarith only [hc, hli, hij, r.1.ΔAC_pos]
    exact fgBeforeCall_key_le_of_service (p := xp.2) (q := yp.2) hv hcoh hq hsafe hnet hcatch
      hx.2 hix.1 hy.2 hjy hjz.le ht (hd xp.1 yp.1 i j hix hjy hy.2 hli hjz hij)
  obtain ⟨k, hk, hk', a, ha, hab, hkey⟩ := ProtocolBlocks.exists_const_window_seq_of_mem
    mem (evtTime r) key (2 * base) 3 len hlen r.1.ΔAC_pos.le range' lag hz
  exact ⟨k, hk, hk', a, ha, hab, frameWindow_of_constant_key hv hcoh hq hsafe
    (fun y i p hp hy hl hh => hkey (y,p) i ⟨hp,hy⟩ hl hh)⟩

/-- Shares signed no later than the snapshot by a snapshot-honest validator cannot
exceed the reset height, including signatures within the last event at the snapshot time. -/
theorem signed_height_le_at_resetCut {y i att}
    (hy : r.2.point.HonestAt y (resetCut r g)) (hs : SignAt r y i att)
    (ht : evtTime r i ≤ resetCut r g) : att.h ≤ resetHeight r g :=
  (signAt_height_le_post hs).trans
    ((hmax_mono_atCut y (sign_cut_le_endCut hs ht)).trans (hmax_at_resetCut_le_resetHeight hy))

open FGProjection.RunCuts in
private theorem signed_release_of_held_row (hv : (epbsSystem ep V).Valid r) {y i B row}
    (hB : B ∈ (Reads.atCut r y (i + 1)).node.fg.tree) (ha : row ∈ B.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key row.val) r.2.horizon) :
    ∃ j ≤ i, ∃ (t : Time) (o : Wire.Object (Fintype.card V)),
      r.2.SendsAt (r.2.key row.val) j t ∧ o ∈ r.2.releasesAt j ∧ o.msg = .data (.fg row) := by
  obtain ⟨O, hO, o, ho, hoauth, homsg⟩ := rowsBacked_atCut y (i + 1) B hB row ha
  have hparts := (FGProjection.Calls.held_iff.mp (held_stateBefore r.2 (i + 1) y)).1 O hO
  have hheld := (hparts.part ho).self
  rw [src_iff] at hheld
  have findRelease {j t O} (hji : j < i + 1)
      (hc : (r.2.SendsAt y j t ∧ O ∈ r.2.releasesAt j) ∨
        r.2.events[j]? = some (.deliver y O t)) (ho' : o ∈ O.parts) :
      ∃ k ≤ i, ∃ s o', r.2.SendsAt (r.2.key row.val) k s ∧
        o' ∈ r.2.releasesAt k ∧ o'.msg = .data (.fg row) := by
    have ht : evTime r.2 j = t := by
      rcases hc with ⟨hs, -⟩ | he
      · exact sendsAt_time r.2 hs
      · exact evTime_of he
    have hth : t ≤ r.2.horizon := ht ▸ evTime_le_horizon r.2 hv j
    obtain ⟨k, hkj, s, hsend, hrel⟩ := signed_part_released r.2 hv hc ho' hoauth
      (fun hf => hh (r.2.faultyAt_mono hth hf))
    exact ⟨k, by omega, s, o, hsend, hrel, homsg⟩
  rcases hheld with ⟨j, hj, C, t, he, ho'⟩ | ⟨j, hj, t, hsend, hrelease⟩
  · exact findRelease hj (Or.inr he) ho'
  · exact findRelease hj (Or.inl ⟨hsend, hrelease⟩) (Model.Obj.Contains.refl o)

open Goldilocks FGProjection.RunCuts in
private theorem height_one_sign_of_held (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon)
    {y i B} (hi : i < r.2.events.length)
    (hB : B ∈ (Reads.atCut r y (i + 1)).node.fg.tree)
    (hh : resetHeight r g + 1 < ((Reads.atCut r y (i + 1)).node.fg.σ B.root).h) :
    ∃ v j row, r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
      row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i := by
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hncard : Hᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hq : Hᶜ.ncard < (Family.params (Reads.atCut r y (i + 1))).toParams.fg.q := by
    have hb : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hfault])
    change Hᶜ.ncard < (2 * Fintype.card V + 2) / 3
    omega
  obtain ⟨C, hCB, row, hrow, hH, he⟩ := ProtocolBlocks.exists_honest_att_of_lt
    (reachable_atCut y (i + 1)) hq hB (resetHeight r g + 1) (by omega) hh
  have hC : C ∈ (Reads.atCut r y (i + 1)).node.fg.tree := by
    by_cases h : C = B
    · exact h.symm ▸ hB
    · exact (Anc.mem hCB h).1
  obtain ⟨j, hj, t, o, hsend, hrel, hmsg⟩ := signed_release_of_held_row hv hC hrow hH
  have hs' := signAt_of_release hsend hrel hmsg
  have time_eq {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
  have htj := time_eq (hj.trans_lt hi)
  have htime : evtTime r j ≤ evtTime r i := by rw [htj, time_eq hi]; exact evTime_mono r.2 hv hj
  have hle : evtTime r j ≤ r.2.horizon := htj.symm ▸ evTime_le_horizon r.2 hv j
  refine ⟨r.2.key row.val, j, row, ?_, hs', he, htime⟩
  exact fun hf => hH (r.2.faultyAt_mono (max_le hcut hle) hf)

/-- A signature above `H+1` proves a crossing on the signed entry's own chain. A
horizon-honest member of that crossing quorum released an `H+1` share no later than
the high signing event. No post-reset justification or drain-time rise is assumed. -/
theorem height_one_sign_of_crossing (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon)
    {y i att} (hs : SignAt r y i att) (hh : resetHeight r g + 1 < att.h) :
    ∃ v j row, r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
      row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i := by
  obtain ⟨B, hB, _, hBh⟩ := signAt_entry_post hs
  obtain ⟨_, hi, _⟩ := hs
  exact height_one_sign_of_held hv hfault hcut hi hB (hBh.symm ▸ hh)

/-- A high signature produces an exact-height reset candidate no later than its own event. -/
private theorem height_one_sign_of_high (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon)
    {y i att} (hy : r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)))
    (hs : SignAt r y i att) (hh : resetHeight r g < att.h) :
    ∃ v j row, r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
      row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i := by
  by_cases he : att.h = resetHeight r g + 1
  · exact ⟨y, i, att, hy, hs, he, le_rfl⟩
  · exact height_one_sign_of_crossing hv hfault hcut hs (by omega)

/-- Before the reset, a share by a signer honest at the snapshot and signing has height at
most the snapshot height. A strictly higher share needs no justification at its own height:
its chain already crossed `H+1`, and the crossing supplies an earlier share of that height. -/
theorem signed_height_le_before_reset {a : Time} (hr : IsReset r g a)
    (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon)
    {y i att} (hy : r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)))
    (hs : SignAt r y i att) (ht : evtTime r i < a) : att.h ≤ resetHeight r g := by
  by_contra! hh
  obtain ⟨v, j, row, hvj, hj, he, hjt⟩ := height_one_sign_of_high hv hfault hcut hy hs hh
  exact (not_le_of_gt (hjt.trans_lt ht)) (hr.2 v j row hvj hj he)

/-- Take the first event with a height-`H+1` signature, including when several signatures
share its timestamp. The valid event trace turns minimal event index into minimal time. -/
theorem exists_reset_le_of_height_one_sign (hv : (epbsSystem ep V).Valid r) {T : Time}
    (hex : ∃ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
      SignAt r y i att ∧ att.h = resetHeight r g + 1 ∧ evtTime r i ≤ T) :
    ∃ a, IsReset r g a ∧ a ≤ T := by
  classical
  let P (i : Nat) := ∃ y att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
    SignAt r y i att ∧ att.h = resetHeight r g + 1
  obtain ⟨y, i, att, hy, hs, hh, ht⟩ := hex
  have hP : P i := ⟨y, att, hy, hs, hh⟩
  have hex' : ∃ j, P j := ⟨i, hP⟩
  have time_le {j k : Nat} {v row} (hjk : j ≤ k) (h : SignAt r v k row) :
      evtTime r j ≤ evtTime r k := by
    obtain ⟨_, hk, _⟩ := h
    have hcut : k + 1 ≤ r.2.events.length := hk
    exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (j + 1) (k + 1) (Nat.succ_le_succ hjk) hcut
  obtain ⟨w, row, hw, hsign, hheight⟩ := Nat.find_spec hex'
  refine ⟨evtTime r (Nat.find hex'), ⟨⟨w, Nat.find hex', row, hw, hsign, hheight, rfl⟩, ?_⟩,
    (time_le (Nat.find_min' hex' hP) hs).trans ht⟩
  intro v j row hv hj hh
  exact time_le (Nat.find_min' hex' (show P j from ⟨v, row, hv, hj, hh⟩)) hj

/-- Before a bounded reset exists, no node's FG cache can exceed `H+1`. The entry
attaining the cache maximum carries the crossing, even if nobody signs that entry. -/
theorem hmax_le_of_no_reset (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon) {y i T} (hi : i < r.2.events.length)
    (ht : evtTime r i ≤ T) (hn : ¬ ∃ a, IsReset r g a ∧ a ≤ T) :
    (Reads.atCut r y (i+1)).node.fg.hmax ≤ resetHeight r g + 1 := by
  by_contra! hh
  obtain ⟨_, _, _, _, _, ⟨B, hB, hBh⟩, _⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ (reachable_atCut (r := r) y (i+1))
  obtain ⟨v, j, row, hvj, hs, he, hjt⟩ :=
    height_one_sign_of_held hv hfault hcut hi hB (hBh.symm ▸ hh)
  exact hn (exists_reset_le_of_height_one_sign hv ⟨v, j, row, hvj, hs, he, hjt.trans ht⟩)

open Goldilocks in
/-- After snapshot relay and before any bounded reset, the actual call height has only
two possible values. The event may execute earlier store writes before this call. -/
theorem fgBeforeCall_height_range_of_no_reset (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r))
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      r.2.point.HonestAt (r.2.key a.val) r.2.horizon → ¬ FG.slashable a b)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    {z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    (hcut : 0 ≤ resetCut r g) (hcz : resetCut r g ≤ r.2.horizon)
    (hn : ¬ ∃ a, IsReset r g a ∧ a ≤ z)
    {y j p} (hy : r.2.point.HonestAt y (evtTime r j)) (hj : IsCall r y j)
    (hjz : evtTime r j ≤ z) (hcj : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j)
    (hd : deadline r y j (max (resetCut r g) g) r.1.ΔAC ≤ evtTime r j) :
    resetHeight r g ≤ (fgBeforeCall r y j p).hmax ∧
      (fgBeforeCall r y j p).hmax ≤ resetHeight r g + 1 := by
  obtain ⟨hlo, hhi⟩ := hmax_bounds_fgBeforeCall (r := r) y j p
  exact ⟨(resetHeight_le_hmax_after_service hv hcoh hsafe hfault hnet hcatch hcut hcz
    hy hj hjz hcj hd).trans hlo, hhi.trans (hmax_le_of_no_reset hv hfault hcz hj.1 hjz hn)⟩

/-- Separate the reset search from its protocol-specific height facts: a bounded high
signature, crossing provenance, and the snapshot ceiling produce a bounded reset strictly
after the snapshot, even if its earliest event shares a timestamp with other signatures. -/
theorem exists_after_snapshot_reset_of_high (hv : (epbsSystem ep V).Valid r) {T : Time}
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon)
    (hex : ∃ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
      SignAt r y i att ∧ resetHeight r g < att.h ∧ evtTime r i ≤ T) :
    ∃ a, IsReset r g a ∧ resetCut r g < a ∧ a ≤ T := by
  obtain ⟨y, i, att, hy, hs, hh, ht⟩ := hex
  obtain ⟨v, j, row, hvj, hj, he, hjt⟩ := height_one_sign_of_high hv hfault hcut hy hs hh
  obtain ⟨a, ha, hab⟩ := exists_reset_le_of_height_one_sign hv
    ⟨v, j, row, hvj, hj, he, hjt.trans ht⟩
  refine ⟨a, ha, ?_, hab⟩
  by_contra! hle
  obtain ⟨w, k, row', hw, hk, hh', hka⟩ := ha.1
  have ht' := hka.le.trans hle
  have := signed_height_le_at_resetCut ((max_eq_left ht') ▸ hw) hk ht'
  omega

end Consensus.EpbsGoldilocks

end
