module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore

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

/-- A logged fragment preserves the height floor and, from a reachable store, bounds
every signature by the store at the end of the fragment. -/
private structure ShareFrame (L U : Local ep p) (log : List (LogEntry (params L))) : Prop where
  height : L.node.fg.hmax ≤ U.node.fg.hmax
  reach : L.node.fg.Reachable (epbsAC (params L)).genesisPayload →
    U.node.fg.Reachable (epbsAC (params L)).genesisPayload
  sign : L.node.fg.Reachable (epbsAC (params L)).genesisPayload →
    ∀ e ∈ log, ∀ B a, e.cut = .fg (.attest B (some a)) → a.h ≤ U.node.fg.hmax

private theorem ShareFrame.empty {L U : Local ep p} (h : L.node.fg = U.node.fg) :
    ShareFrame L U [] := by
  exact ⟨(congrArg Store.hmax h).le, fun hr => h ▸ hr, by simp⟩

private theorem ShareFrame.append {L U W : Local ep p} {pre : List (LogEntry (params L))}
    {post : List (LogEntry (params U))} (h : ShareFrame L U pre) (k : ShareFrame U W post) :
    ShareFrame L W (pre ++ post) := by
  refine ⟨h.height.trans k.height, fun hr => k.reach (h.reach hr), ?_⟩
  intro hr e he B a ha
  rcases List.mem_append.mp he with he | he
  · exact (h.sign hr e he B a ha).trans k.height
  · exact k.sign (h.reach hr) e he B a ha

private theorem ShareFrame.block (L M : Local ep p) (hfg : M.node.fg = L.node.fg)
    (B : Beacon p.n) (origin : Origin p.n) :
    let result := Node.onBlock M.key M.node M.time B
    ShareFrame L (transition M result) (CallLog.entries M origin result) := by
  unfold Node.onBlock
  split
  · apply ShareFrame.empty
    exact hfg.symm
  · split
    · refine ⟨?_, ?_, by simp [CallLog.entries]⟩
      · exact (congrArg Store.hmax hfg.symm).le
      · intro hr
        exact hfg.symm ▸ hr
    · rename_i st hst
      refine ⟨?_, ?_, by simp [CallLog.entries, Node.acCall]⟩
      · change L.node.fg.hmax ≤ st.hmax
        rw [← hfg]
        exact hmax_le_of_onBlock hst
      · intro hr
        change st.Reachable (epbsAC (params L)).genesisPayload
        rw [← hfg] at hr
        exact hr.tail (Or.inl ⟨B, hst⟩)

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
  split
  · exact ShareFrame.empty rfl
  dsimp only
  split
  · split
    · refine ⟨le_rfl, id, ?_⟩
      simp [CallLog.entries, Node.onMessage, Node.acCall]
    · exact ShareFrame.empty rfl
  · split
    · rename_i a _ _
      refine ⟨hmax_le_of_onAttestation L.node.fg a, fun hr => hr.tail (Or.inr ⟨a, rfl⟩), ?_⟩
      simp [CallLog.entries, Node.onAttestation]
    · exact ShareFrame.empty rfl
  · exact ShareFrame.empty rfl
  · split <;> try exact ShareFrame.empty rfl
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
      let U := publish M (some o) result
      have h := ShareFrame.block L M rfl B origin
      have h : ShareFrame L U (CallLog.entries M origin result) := ⟨h.height, h.reach, h.sign⟩
      by_cases hc : U.node.fg.blocks B.root = some B
      · repeat erw [ite_eq_left hc]
        exact ⟨h.height, h.reach, h.sign⟩
      · repeat erw [ite_eq_right hc]
        exact h
    · exact ShareFrame.empty rfl

private theorem ShareFrame.release (L : Local ep p) : ShareFrame L (Family.release L) [] := by
  apply ShareFrame.empty
  unfold Family.release
  dsimp only
  split <;> rfl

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
  exact ⟨h.height, h.reach, h.sign⟩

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
    let U := publish c.1 none result
    have hs : ShareFrame c.1 U (CallLog.entries c.1 (.own d o false) result) :=
      ⟨le_rfl, id, by simp [result, CallLog.entries, Node.onMessage, Node.acCall]⟩
    simpa only [List.append_assoc] using (h.append hs).append
      (ShareFrame.retry (if L.atTick then 0 else U.pending.length) U)
  · repeat erw [ite_eq_right he]
    exact h

private theorem ShareFrame.act (L : Local ep p) (d : Duty) :
    ShareFrame L (CallLog.actLog L d).1.1 (CallLog.actLog L d).2 := by
  classical
  cases d with
  | retry =>
    have h := ShareFrame.retry L.pending.length L
    exact ⟨h.height, h.reach, h.sign⟩
  | receive t =>
    unfold CallLog.actLog
    let M := {L with time := t, inbox := []}
    let f := fun (U : Local ep p) (x : Wire.Object p.n × List (Item p.n × Nat)) =>
      CallLog.processLog U x.1 x.2 (.duty (.receive t))
    have h := (ShareFrame.empty (L := L) (U := M) rfl).append
      (ShareFrame.fold id M f (fun U x => ShareFrame.process U x.1 x.2 _) L.inbox)
    refine ⟨h.height, h.reach, ?_⟩
    intro hr e hm B a ha
    exact h.sign hr e (List.mem_append_right [] hm) B a ha
  | tick t => exact ⟨le_rfl, id, by simp [CallLog.actLog, CallLog.entries, Node.acCall]⟩
  | release =>
    have h := ShareFrame.release L
    exact ⟨h.height, h.reach, by simp [CallLog.actLog]⟩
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
    split <;> exact ⟨le_rfl, id, by simp [CallLog.entries, Node.acProposal]⟩
  | attest =>
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · repeat erw [ite_eq_left hp]
      exact ShareFrame.empty rfl
    · repeat erw [ite_eq_right hp]
      dsimp only
      split
      · exact ⟨le_rfl, id, by simp [CallLog.entries, Node.acToFG]⟩
      · have hf : (Node.acToFG L.node L.time).1.fg = L.node.fg := rfl
        have hk : (Node.acToFG L.node L.time).1.record = L.node.record := rfl
        simp only [hf, hk]
        split
        · rename_i hn
          refine ⟨le_rfl, id, ?_⟩
          simp [CallLog.entries, Node.acToFG, hn]
        · rename_i a R he
          refine ⟨le_rfl, id, ?_⟩
          intro hr e hm B' a' ha
          simp [CallLog.entries, Node.acToFG, he] at hm
          rcases hm with rfl | rfl
          · cases ha
          · simp only [Cut.fg.injEq, FGLabel.attest.injEq, Option.some.injEq] at ha
            obtain ⟨_, rfl⟩ := ha
            exact ProtocolBlocks.createAtt_h_le hr he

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
    exact ⟨h.height, h.reach, h.sign⟩
  · exact ShareFrame.empty rfl

private theorem ShareFrame.deliver (y : W) (nd : CallLog.EngineNode ep E)
    (o : (protoOf (epbsFamily ep) E).Object) (t : Time) :
    ShareFrame nd.st (CallLog.deliverLog ρ nd y o t).1.1.st (CallLog.deliverLog ρ nd y o t).2 := by
  let P := protoOf (epbsFamily ep) E
  let start : CallLog.EngineNode ep E := ⟨P.process nd.st o (digests ρ.hash o), nd.seen ++ [o]⟩
  let a := CallLog.runDutiesLog ρ y start (P.deliverDuties t)
  have h := (ShareFrame.runDuties ρ y start (P.deliverDuties t)).append
    (ShareFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t))
  exact ⟨h.height, h.reach, h.sign⟩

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
        exact ⟨le_rfl, id, by
          simp [CallLog.restartLog, CallLog.entries, Node.restart, Node.acCall]⟩
    · cases e <;> simp only [Event.node] at hw <;>
        simpa only [Run.step, Function.update_of_ne (Ne.symm hw), Ne.symm hw, ite_false] using
          (ShareFrame.empty (L := (r.2.stateBefore i y).st) rfl)

private theorem reachable_atCut (y : V) (i : Nat) :
    (Reads.atCut r y i).node.fg.Reachable (epbsAC (params (Reads.atCut r y i))).genesisPayload := by
  induction i with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact (ShareFrame.event (r := r) y i).reach ih

/-- FG height is monotone across engine cuts, even with multiple calls per event. -/
theorem hmax_mono_atCut (y : V) : Monotone fun i => (Reads.atCut r y i).node.fg.hmax :=
  monotone_nat_of_le_succ (fun i => (ShareFrame.event (r := r) y i).height)

/-- A logged signature is bounded by the FG height after its enclosing event. -/
theorem signAt_height_le_post {y i att} (hs : SignAt r y i att) :
    att.h ≤ (Reads.atCut r y (i+1)).node.fg.hmax := by
  obtain ⟨B, _, e, he, hc⟩ := hs
  exact (ShareFrame.event (r := r) y i).sign (reachable_atCut (r := r) y i) e he B att hc

end Log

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

/-- Shares signed no later than the snapshot by a snapshot-honest validator cannot
exceed the reset height, including signatures within the last event at the snapshot time. -/
theorem signed_height_le_at_resetCut {y i att}
    (hy : r.2.point.HonestAt y (resetCut r g)) (hs : SignAt r y i att)
    (ht : evtTime r i ≤ resetCut r g) : att.h ≤ resetHeight r g :=
  (signAt_height_le_post hs).trans
    ((hmax_mono_atCut y (sign_cut_le_endCut hs ht)).trans (hmax_at_resetCut_le_resetHeight hy))

/-- A high signature produces an exact-height reset candidate no later than its own event.
The crossing hypothesis is the FG provenance obligation for a signature strictly above `H+1`. -/
theorem height_one_sign_of_high
    (hcross : ∀ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) →
      SignAt r y i att → resetHeight r g + 1 < att.h → ∃ v j row,
        r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
        row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i)
    {y i att} (hy : r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)))
    (hs : SignAt r y i att) (hh : resetHeight r g < att.h) :
    ∃ v j row, r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
      row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i := by
  by_cases he : att.h = resetHeight r g + 1
  · exact ⟨y, i, att, hy, hs, he, le_rfl⟩
  · exact hcross y i att hy hs (by omega)

/-- Before the reset, a share by a signer honest at the snapshot and signing has height at
most the snapshot height. A strictly higher share needs no justification at its own height:
its chain already crossed `H+1`, and the crossing supplies an earlier share of that height. -/
theorem signed_height_le_before_reset {a : Time} (hr : IsReset r g a)
    (hcross : ∀ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) →
      SignAt r y i att → resetHeight r g + 1 < att.h → ∃ v j row,
        r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
        row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i)
    {y i att} (hy : r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)))
    (hs : SignAt r y i att) (ht : evtTime r i < a) : att.h ≤ resetHeight r g := by
  by_contra! hh
  obtain ⟨v, j, row, hv, hj, he, hjt⟩ := height_one_sign_of_high hcross hy hs hh
  exact (not_le_of_gt (hjt.trans_lt ht)) (hr.2 v j row hv hj he)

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

/-- Separate the reset search from its protocol-specific height facts: a bounded high
signature, crossing provenance, and the snapshot ceiling produce a bounded reset strictly
after the snapshot, even if its earliest event shares a timestamp with other signatures. -/
theorem exists_after_snapshot_reset_of_high (hv : (epbsSystem ep V).Valid r) {T : Time}
    (hcross : ∀ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) →
      SignAt r y i att → resetHeight r g + 1 < att.h → ∃ v j row,
        r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
        row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i)
    (hex : ∃ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
      SignAt r y i att ∧ resetHeight r g < att.h ∧ evtTime r i ≤ T) :
    ∃ a, IsReset r g a ∧ resetCut r g < a ∧ a ≤ T := by
  obtain ⟨y, i, att, hy, hs, hh, ht⟩ := hex
  obtain ⟨v, j, row, hvj, hj, he, hjt⟩ := height_one_sign_of_high hcross hy hs hh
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
