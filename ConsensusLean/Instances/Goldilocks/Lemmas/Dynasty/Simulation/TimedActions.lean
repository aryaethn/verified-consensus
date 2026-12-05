module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCuts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLaw

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

open Classical in
/-- Public ticks contribute their actual AC tick cut before proposal selection. -/
noncomputable def tickCuts (st : AsChainShape.State sp R binding) :
    List (Cut (goldilocksNode sp)) :=
  if sp.toParams.IsPublic st.envelope.now then
    [(Node.acCall st.envelope.self st.node st.envelope.now .tick).2]
  else []

open Classical in
theorem tickCuts_eq (st : AsChainShape.State sp R binding) :
    tickCuts st = if sp.toParams.IsPublic st.envelope.now then
      [(Node.acCall st.envelope.self st.node st.envelope.now .tick).2] else [] := by rfl

theorem foldl_tickCuts (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) :
    (tickCuts st).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).node := by
  classical
  unfold tickCuts NodeAsChainShape.nodeTick
  dsimp only [AsChainShape.adapter]
  by_cases hp : sp.toParams.IsPublic st.envelope.now
  · simp only [hp, ite_true, List.foldl_cons, List.foldl_nil]
    exact Node.cutPost_acCall AsChainShape.encodeAC st.envelope.self st.node st.envelope.now .tick
  · simp only [hp, ite_false, List.foldl_nil]

/-- Proposal polling has an AC cut even when no proposal is returned. -/
noncomputable def proposalCuts (st : AsChainShape.State sp R binding) :
    List (Cut (goldilocksNode sp)) :=
  [.ac ⟨.proposal, st.fg.toStore.toFrame, []⟩]

theorem proposalCuts_eq (st : AsChainShape.State sp R binding) :
    proposalCuts st = [.ac ⟨.proposal, st.fg.toStore.toFrame, []⟩] := by rfl

theorem foldl_proposalCuts (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) (slot : Blocks.Slot) :
    (proposalCuts st).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter sign release) st slot).1.node := by
  unfold proposalCuts NodeAsChainShape.propose
  simp only [List.foldl_cons, List.foldl_nil, Node.cutPost_ac]
  dsimp only [AsChainShape.adapter]
  split <;> rfl

/-- The source update's native cut list, with own admission recorded separately. -/
noncomputable def updateCuts (st : AsChainShape.State sp R binding) :
    List (Cut (goldilocksNode sp)) :=
  let node := st.node
  let r := (goldilocksNode sp).toFG node.ac node.fg.toStore.toFrame st.envelope.now
  let next := { node with ac := r.1 }
  [.ac ⟨.toFG, node.fg.toStore.toFrame, []⟩] ++
    match r.2 with
    | none => []
    | some b => (Node.attest st.envelope.self next b).2

theorem updateCuts_eq (st : AsChainShape.State sp R binding) :
    updateCuts st =
      let node := st.node
      let r := (goldilocksNode sp).toFG node.ac node.fg.toStore.toFrame st.envelope.now
      let next := { node with ac := r.1 }
      [.ac ⟨.toFG, node.fg.toStore.toFrame, []⟩] ++
        match r.2 with
        | none => []
        | some b => (Node.attest st.envelope.self next b).2 := by rfl

/-- Immediate release adds one own-attestation admission after signing. -/
noncomputable def updateAdmissions (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : List (Cut (goldilocksNode sp)) :=
  let node := st.node
  let r := (goldilocksNode sp).toFG node.ac node.fg.toStore.toFrame st.envelope.now
  match r.2 with
  | none => []
  | some b =>
      match node.fg.toStore.attest node.record st.envelope.self b with
      | none => []
      | some (a, _) => if release st.envelope.self st.envelope.now then
          [.fg (.attestation a)] else []

theorem updateAdmissions_eq (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    updateAdmissions release st =
      let node := st.node
      let r := (goldilocksNode sp).toFG node.ac node.fg.toStore.toFrame st.envelope.now
      match r.2 with
      | none => []
      | some b =>
          match node.fg.toStore.attest node.record st.envelope.self b with
          | none => []
          | some (a, _) => if release st.envelope.self st.envelope.now then
              [.fg (.attestation a)] else [] := by rfl

theorem foldl_updateCuts (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) :
    (updateCuts st ++ updateAdmissions release st).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).node := by
  classical
  unfold updateCuts updateAdmissions NodeAsChainShape.fgUpdate
  dsimp only [AsChainShape.adapter]
  cases he : AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now with
  | mk ac target =>
    cases target with
    | none =>
      simp only [List.append_nil, List.foldl_cons, List.foldl_nil, Node.cutPost_ac,
        ACInterface.step, he]
      rfl
    | some b =>
      cases ha : st.node.fg.toStore.attest st.node.record st.envelope.self b with
      | none =>
        simp only [Node.attest, ha]
        simp only [List.append_nil, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Node.cutPost_ac, ACInterface.step, he]
        rw [Node.cutPost_attest_none]
        rfl
      | some ar =>
        rcases ar with ⟨a, record⟩
        simp only [Node.attest, ha]
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Node.cutPost_ac,
          ACInterface.step, he]
        rw [Node.cutPost_attest_some]
        dsimp only [AsChainShape.State.setNode]
        split <;> simp_all only [List.foldl_nil, List.foldl_cons,
          AsChainShape.State.node, Option.map_some, Option.getD_some, ↓reduceIte]
        · rw [Node.cutPost_attestation]
        · simp only [Bool.false_eq_true, ↓reduceIte]

noncomputable def restartCuts (st : AsChainShape.State sp R binding)
    (self : Fin sp.n) (t : Time) : List (Cut (goldilocksNode sp)) :=
  (Node.restart self st.node t).2

theorem restartCuts_eq (st : AsChainShape.State sp R binding)
    (self : Fin sp.n) (t : Time) :
    restartCuts st self t = (Node.restart self st.node t).2 := by rfl

theorem acLaws_restartCuts (st : AsChainShape.State sp R binding)
    (self : Fin sp.n) (t : Time) :
    Node.ACLaws AsChainShape.encodeAC self t st.node (restartCuts st self t) :=
  Node.acLaws_restart AsChainShape.encodeAC self t st.node

theorem blockLaws_restartCuts (st : AsChainShape.State sp R binding)
    (self : Fin sp.n) (t : Time) :
    Node.BlockLaws AsChainShape.encodeAC self t st.node (restartCuts st self t) := by
  change Node.BlockLaws _ _ _ _ [(Node.acCall self st.node t .restart).2]
  exact Node.blockLaws_ac _ _ _ _ _ (by intro b h; cases h)

theorem foldl_restartCuts (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) (self : Fin sp.n) (t : Time) :
    (restartCuts st self t).foldl (Node.cutPost AsChainShape.encodeAC self t) st.node =
      (NodeAsChainShape.restore (AsChainShape.adapter sign release) self st t).node :=
  Node.foldl_cutPost_restart AsChainShape.encodeAC self st.node t

noncomputable def admissionCuts (as : List (FG.Att sp.n)) : List (Cut (goldilocksNode sp)) :=
  as.map fun a => .fg (.attestation a)

theorem admissionCuts_nil : admissionCuts (sp := sp) [] = [] := by rfl

theorem admissionCuts_cons (a : FG.Att sp.n) (as : List (FG.Att sp.n)) :
    admissionCuts (a :: as) = .fg (.attestation a) :: admissionCuts as := by rfl

theorem foldl_admissionCuts (as : List (FG.Att sp.n))
    (st : NodeState (goldilocksNode sp) R) (self : Fin sp.n) (t : Time) :
    (admissionCuts as).foldl (Node.cutPost AsChainShape.encodeAC self t) st =
      as.foldl (fun n a => (Node.onAttestation n a).1) st := by
  induction as generalizing st with
  | nil => rfl
  | cons a as ih =>
    simp only [admissionCuts, List.map_cons, List.foldl_cons]
    rw [Node.cutPost_attestation]
    exact ih _

noncomputable def recordBlockCuts (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    List (Cut (goldilocksNode sp)) :=
  let C := wireCodec sp binding st.envelope.voteIO
  match C.decode h.info, Goldilocks.NodeAsChainShape.rootOf hs h with
  | some (atts, p), some d =>
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now
        (Goldilocks.NodeAsChainShape.blockOf (P := sp.toParams) d h k atts p)).2
  | _, _ => []

theorem recordBlockCuts_eq (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    recordBlockCuts st k h hs =
      match (wireCodec sp binding st.envelope.voteIO).decode h.info,
          Goldilocks.NodeAsChainShape.rootOf hs h with
      | some (atts, p), some d =>
          (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now
            (Goldilocks.NodeAsChainShape.blockOf (P := sp.toParams) d h k atts p)).2
      | _, _ => [] := by rfl

theorem foldl_recordBlockCuts (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    (recordBlockCuts st k h hs).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (NodeAsChainShape.recordBlock (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) st k h hs).node := by
  unfold recordBlockCuts NodeAsChainShape.recordBlock
  dsimp only
  cases he : (wireCodec sp binding st.envelope.voteIO).decode h.info with
  | none => rfl
  | some ap =>
    rcases ap with ⟨atts, p⟩
    cases hd : Goldilocks.NodeAsChainShape.rootOf hs h with
    | none => rfl
    | some d =>
      exact Node.foldl_cutPost_onBlock AsChainShape.encodeAC
        st.envelope.self st.node st.envelope.now _

/-- The node after held attestations are flushed, before the source update. -/
noncomputable def afterFlush (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : AsChainShape.State sp R binding :=
  if release st.envelope.self st.envelope.now && st.envelope.ticked then
    let node := st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node
    let next := st.setNode node
    { next with envelope := { next.envelope with held := [] } }
  else st

theorem afterFlush_eq (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    afterFlush release st =
      if release st.envelope.self st.envelope.now && st.envelope.ticked then
        let node := st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node
        let next := st.setNode node
        { next with envelope := { next.envelope with held := [] } }
      else st := by rfl

noncomputable def pollCuts (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : List (Cut (goldilocksNode sp)) :=
  (if release st.envelope.self st.envelope.now && st.envelope.ticked then
    admissionCuts st.envelope.held else []) ++
  let pre := afterFlush release st
  if pre.envelope.fgDue then updateCuts pre ++ updateAdmissions release pre else []

theorem pollCuts_eq (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    pollCuts release st =
      (if release st.envelope.self st.envelope.now && st.envelope.ticked then
        admissionCuts st.envelope.held else []) ++
      let pre := afterFlush release st
      if pre.envelope.fgDue then updateCuts pre ++ updateAdmissions release pre else [] := by rfl

theorem afterFlush_identity (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    ((afterFlush release st).envelope.self, (afterFlush release st).envelope.now) =
      (st.envelope.self, st.envelope.now) := by
  unfold afterFlush
  split <;> rfl

theorem foldl_flushCuts (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    (if release st.envelope.self st.envelope.now && st.envelope.ticked then
      admissionCuts st.envelope.held else []).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (afterFlush release st).node := by
  unfold afterFlush
  split
  · exact foldl_admissionCuts st.envelope.held st.node st.envelope.self st.envelope.now
  · rfl

theorem foldl_pollCuts (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t : Time) :
    (pollCuts release st).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (AsChainShape.pollBatch release st t).1.node := by
  unfold pollCuts
  rw [List.foldl_append, foldl_flushCuts]
  have h := afterFlush_identity release st
  have hk := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  dsimp only at hk ht
  by_cases hd : (afterFlush release st).envelope.fgDue = true
  · simp only [hd, ite_true]
    rw [← hk, ← ht, foldl_updateCuts _ (fun _ _ => true) release]
    unfold AsChainShape.pollBatch
    simp only [show (let e := st.envelope;
      if release e.self e.now && e.ticked then
        let next := st.setNode (e.held.foldl (fun n a => (Node.onAttestation n a).1) st.node)
        { next with envelope := { next.envelope with held := [] } }
      else st) = afterFlush release st from rfl, hd, ite_true]
    rfl
  · simp only [hd]
    unfold AsChainShape.pollBatch
    change (afterFlush release st).node = _
    simp only [show (let e := st.envelope;
      if release e.self e.now && e.ticked then
        let next := st.setNode (e.held.foldl (fun n a => (Node.onAttestation n a).1) st.node)
        { next with envelope := { next.envelope with held := [] } }
      else st) = afterFlush release st from rfl, hd]
    rfl

noncomputable def recordOwnCuts (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    List (Cut (goldilocksNode sp)) :=
  match o with
  | .mk (.signed k (.proposer _)) (.item h) _ => recordBlockCuts st k h hs
  | _ => []

theorem recordOwnCuts_eq (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    recordOwnCuts st o hs = match o with
      | .mk (.signed k (.proposer _)) (.item h) _ => recordBlockCuts st k h hs
      | _ => [] := by rfl

theorem foldl_recordOwnCuts (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    (recordOwnCuts st o hs).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (AsChainShape.recordOwn st o hs).node := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · exact foldl_recordBlockCuts st _ _ hs
  · unfold recordOwnCuts
    split
    · rename_i k s h cs he
      exact False.elim (he _ _ _ _ rfl)
    · rfl

theorem blockLaws_tickCuts (st : AsChainShape.State sp R binding) :
    Node.BlockLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (tickCuts st) := by
  classical
  unfold tickCuts
  split
  · exact Node.blockLaws_ac _ _ _ _ _ (by intro b h; cases h)
  · exact .nil _

theorem blockLaws_proposalCuts (st : AsChainShape.State sp R binding) :
    Node.BlockLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (proposalCuts st) :=
  Node.blockLaws_ac _ _ _ _ _ (by intro b h; cases h)

theorem blockLaws_admissionCuts (as : List (FG.Att sp.n))
    (st : NodeState (goldilocksNode sp) R) (self : Fin sp.n) (t : Time) :
    Node.BlockLaws AsChainShape.encodeAC self t st (admissionCuts as) := by
  induction as generalizing st with
  | nil => exact .nil _
  | cons a as ih =>
    rw [admissionCuts, List.map_cons]
    exact .other _ _ _ (by intros; simp) (by intros; contradiction) (ih _)

theorem blockLaws_recordBlockCuts (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    Node.BlockLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (recordBlockCuts st k h hs) := by
  unfold recordBlockCuts
  dsimp only
  cases he : (wireCodec sp binding st.envelope.voteIO).decode h.info with
  | none => exact .nil _
  | some ap =>
    rcases ap with ⟨atts, p⟩
    cases hd : Goldilocks.NodeAsChainShape.rootOf hs h with
    | none => exact .nil _
    | some d => exact Node.blockLaws_onBlock _ _ _ _ _

theorem blockLaws_recordOwnCuts (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    Node.BlockLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (recordOwnCuts st o hs) := by
  unfold recordOwnCuts
  split
  · exact blockLaws_recordBlockCuts _ _ _ _
  · exact .nil _

theorem blockLaws_updateCuts (st : AsChainShape.State sp R binding)
    (release : Fin sp.n → Time → Bool) :
    Node.BlockLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (updateCuts st ++ updateAdmissions release st) := by
  classical
  unfold updateCuts updateAdmissions
  dsimp only
  cases he : AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now with
  | mk ac target =>
    cases target with
    | none =>
      simp only [List.append_nil]
      exact Node.blockLaws_ac _ _ _ _ _ (by intro b h; cases h)
    | some b =>
      simp only [List.cons_append, List.nil_append]
      refine .other _ _ _ (by intros; simp) (by intro l h b hb; cases h; cases hb) ?_
      rw [Node.cutPost_ac]
      simp only [ACInterface.step, he]
      apply Node.blockLaws_append
      · exact Node.blockLaws_attest _ _ _ _ _
      · cases ha : st.node.fg.toStore.attest st.node.record st.envelope.self b with
        | none => exact .nil _
        | some ar =>
          rcases ar with ⟨a, record⟩
          dsimp only
          by_cases hr : release st.envelope.self st.envelope.now = true <;>
            simp only [hr, ↓reduceIte]
          · exact Node.blockLaws_attestation _ _ _ _ _
          · exact .nil _

theorem blockLaws_pollCuts (st : AsChainShape.State sp R binding)
    (release : Fin sp.n → Time → Bool) :
    Node.BlockLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (pollCuts release st) := by
  classical
  unfold pollCuts
  apply Node.blockLaws_append
  · split
    · exact blockLaws_admissionCuts _ _ _ _
    · exact .nil _
  · rw [foldl_flushCuts]
    have h := afterFlush_identity release st
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    dsimp only
    split
    · rw [← hk, ← ht]
      exact blockLaws_updateCuts _ release
    · exact .nil _

theorem acLaws_tickCuts (st : AsChainShape.State sp R binding) :
    Node.ACLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node (tickCuts st) := by
  classical
  unfold tickCuts
  split
  · exact Node.acLaws_acCall _ _ _ _ _
  · exact Node.acLaws_nil _ _ _ _

theorem acLaws_proposalCuts (st : AsChainShape.State sp R binding) :
    Node.ACLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (proposalCuts st) := by
  rw [proposalCuts, Node.acLaws_cons, Node.acLabelLaw_ac]
  exact ⟨⟨rfl, rfl⟩, Node.acLaws_nil _ _ _ _⟩

theorem acLaws_admissionCuts (as : List (FG.Att sp.n))
    (st : NodeState (goldilocksNode sp) R) (self : Fin sp.n) (t : Time) :
    Node.ACLaws AsChainShape.encodeAC self t st (admissionCuts as) := by
  induction as generalizing st with
  | nil => exact Node.acLaws_nil _ _ _ _
  | cons a as ih =>
    rw [admissionCuts, List.map_cons, Node.acLaws_cons]
    exact ⟨Node.acLabelLaw_fg _ _ _ _, ih _⟩

theorem acLaws_recordBlockCuts (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    Node.ACLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (recordBlockCuts st k h hs) := by
  unfold recordBlockCuts
  dsimp only
  cases he : (wireCodec sp binding st.envelope.voteIO).decode h.info with
  | none => exact Node.acLaws_nil _ _ _ _
  | some ap =>
    rcases ap with ⟨atts, p⟩
    cases hd : Goldilocks.NodeAsChainShape.rootOf hs h with
    | none => exact Node.acLaws_nil _ _ _ _
    | some d => exact Node.acLaws_onBlock _ _ _ _ _

theorem acLaws_recordOwnCuts (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    Node.ACLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (recordOwnCuts st o hs) := by
  unfold recordOwnCuts
  split
  · exact acLaws_recordBlockCuts _ _ _ _
  · exact Node.acLaws_nil _ _ _ _

theorem acLaws_updateCuts (st : AsChainShape.State sp R binding)
    (release : Fin sp.n → Time → Bool) :
    Node.ACLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (updateCuts st ++ updateAdmissions release st) := by
  classical
  unfold updateCuts updateAdmissions
  dsimp only
  cases he : AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now with
  | mk ac target =>
    cases target with
    | none =>
      simp only [List.append_nil, Node.acLaws_cons, Node.acLabelLaw_ac]
      exact ⟨⟨trivial, rfl⟩, Node.acLaws_nil _ _ _ _⟩
    | some b =>
      simp only [List.cons_append, List.nil_append]
      rw [Node.acLaws_cons, Node.acLabelLaw_ac]
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      rw [Node.cutPost_ac]
      simp only [ACInterface.step, he]
      apply Node.acLaws_append
      · exact Node.acLaws_attest _ _ _ _ _
      · cases ha : st.node.fg.toStore.attest st.node.record st.envelope.self b with
        | none => exact Node.acLaws_nil _ _ _ _
        | some ar =>
          rcases ar with ⟨a, record⟩
          dsimp only
          by_cases hr : release st.envelope.self st.envelope.now = true <;>
            simp only [hr, ↓reduceIte]
          · rw [Node.acLaws_cons]
            exact ⟨Node.acLabelLaw_fg _ _ _ _, Node.acLaws_nil _ _ _ _⟩
          · exact Node.acLaws_nil _ _ _ _

theorem acLaws_pollCuts (st : AsChainShape.State sp R binding)
    (release : Fin sp.n → Time → Bool) :
    Node.ACLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (pollCuts release st) := by
  classical
  unfold pollCuts
  apply Node.acLaws_append
  · split
    · exact acLaws_admissionCuts _ _ _ _
    · exact Node.acLaws_nil _ _ _ _
  · rw [foldl_flushCuts]
    have h := afterFlush_identity release st
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    dsimp only
    split
    · rw [← hk, ← ht]
      exact acLaws_updateCuts _ release
    · exact Node.acLaws_nil _ _ _ _

end Consensus.Goldilocks.Dynasty.Simulation

end
