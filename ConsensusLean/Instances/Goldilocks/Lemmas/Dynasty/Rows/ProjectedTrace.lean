module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ClientHistory

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

section Signing

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Source-update labels record precisely the successful durable-client call. -/
theorem updateCuts_signing (st : AsChainShape.State sp R binding)
    (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n)
    (hc : Cut.fg (.attest C (some a)) ∈ Simulation.updateCuts st) :
    ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 = some C ∧
      ∃ record, st.fg.toStore.attest st.envelope.node.record st.envelope.self C =
        some (a, record) := by
  rw [Simulation.updateCuts_eq] at hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | hc
  · cases hc
  · split at hc
    · cases hc
    · rename_i b hb
      simp only [Node.attest] at hc
      split at hc
      · simp at hc
      · rename_i pair hp
        simp only [List.mem_singleton, Cut.fg.injEq, FGLabel.attest.injEq,
          Option.some.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨hb, _, hp⟩

/-- Admission cuts never sign; they only add an already available attestation. -/
theorem admissionCuts_not_signing (as : List (FG.Att sp.n))
    (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ Simulation.admissionCuts as := by
  induction as with
  | nil => rw [Simulation.admissionCuts_nil]; simp
  | cons b bs ih => rw [Simulation.admissionCuts_cons]; simp [ih]

theorem updateAdmissions_not_signing (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding)
    (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ Simulation.updateAdmissions release st := by
  rw [Simulation.updateAdmissions_eq]
  dsimp only
  split
  · simp
  · split
    · simp
    · split <;> simp

/-- A poll signs only after its held-attestation flush and only when FG is due. -/
theorem pollCuts_signing (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding)
    (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n)
    (hc : Cut.fg (.attest C (some a)) ∈ Simulation.pollCuts release st) :
    let pre := Simulation.afterFlush release st
    pre.envelope.fgDue = true ∧
      ((goldilocksNode sp).toFG pre.node.ac pre.node.fg.toStore.toFrame pre.envelope.now).2 =
        some C ∧
      ∃ record, pre.fg.toStore.attest pre.envelope.node.record pre.envelope.self C =
        some (a, record) := by
  rw [Simulation.pollCuts_eq] at hc
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · exact False.elim (admissionCuts_not_signing _ C a hc)
    · cases hc
  · dsimp only at hc ⊢
    split at hc
    · rename_i hdue
      rcases List.mem_append.mp hc with hc | hc
      · exact ⟨hdue, updateCuts_signing _ C a hc⟩
      · exact False.elim (updateAdmissions_not_signing release _ C a hc)
    · cases hc

theorem onBlock_not_signing (st : NodeState (goldilocksNode sp) R)
    (self : Fin sp.n) (t : Time) (B C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ (Node.onBlock AsChainShape.encodeAC self st t B).2 := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st B with
      h | h | ⟨fg, _, _, h⟩ <;> rw [h] <;> simp [Node.acCall]

theorem recordBlockCuts_not_signing (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat))
    (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ Simulation.recordBlockCuts st k h hs := by
  rw [Simulation.recordBlockCuts_eq]
  split
  · exact onBlock_not_signing _ _ _ _ C a
  · simp

theorem recordOwnCuts_not_signing (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat))
    (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ Simulation.recordOwnCuts st o hs := by
  rw [Simulation.recordOwnCuts_eq]
  split
  · exact recordBlockCuts_not_signing st _ _ hs C a
  · simp

theorem tickCuts_not_signing (st : AsChainShape.State sp R binding)
    (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ Simulation.tickCuts st := by
  classical
  rw [Simulation.tickCuts_eq]
  split <;> simp [Node.acCall]

theorem proposalCuts_not_signing (st : AsChainShape.State sp R binding)
    (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ Simulation.proposalCuts st := by
  rw [Simulation.proposalCuts_eq]
  simp

theorem restartCuts_not_signing (st : AsChainShape.State sp R binding)
    (self : Fin sp.n) (t : Time) (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ Simulation.restartCuts st self t := by
  rw [Simulation.restartCuts_eq]
  simp [Node.restart, Node.acCall]

theorem processOneCuts_not_signing (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ Simulation.processOneCuts io hs st o := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [Simulation.processOneCuts_none io hs st o he]; simp
  | some e =>
    cases e with
    | tick x due =>
      unfold Goldilocks.NodeAsChainShape.canonEvent at he
      split at he <;> cases he
    | restart =>
      unfold Goldilocks.NodeAsChainShape.canonEvent at he
      split at he <;> cases he
    | block b =>
      rw [Simulation.processOneCuts_block io hs st o b he]
      exact onBlock_not_signing _ _ _ b C a
    | message m =>
      rw [Simulation.processOneCuts_message io hs st o m he]
      simp [Node.onMessage, Node.acCall]
    | attestation b =>
      rw [Simulation.processOneCuts_attestation io hs st o b he]
      simp [Node.onAttestation]

mutual
theorem visitCuts_not_signing (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ Simulation.visitCuts io hs st o := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [Simulation.visitCuts_mk]
    dsimp only
    split
    · exact processOneCuts_not_signing io hs st _ C a
    · simp only [List.mem_append, not_or]
      exact ⟨processOneCuts_not_signing io hs st _ C a,
        visitListCuts_not_signing io hs _ cs C a⟩

theorem visitListCuts_not_signing (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (C : (goldilocksNode sp).Blk) (a : FG.Att sp.n) :
    Cut.fg (.attest C (some a)) ∉ Simulation.visitListCuts io hs st os := by
  cases os with
  | nil => rw [Simulation.visitListCuts_nil]; simp
  | cons o os =>
    rw [Simulation.visitListCuts_cons]
    simp only [List.mem_append, not_or]
    exact ⟨visitCuts_not_signing io hs st o C a, visitListCuts_not_signing io hs _ os C a⟩
end

end Signing

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
theorem releaseCuts_not_signing (key : Model.Key (Model.pubOf E))
    (nd : Model.Node
        (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List
        (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (C : (goldilocksNode (S.params (Model.pubOf E) hn)).Blk)
    (a : FG.Att (Fintype.card V)) :
    Cut.fg (.attest C (some a)) ∉ Simulation.releaseCuts S epochOf rho hn key nd cs := by
  induction cs generalizing nd with
  | nil => rw [Simulation.releaseCuts_nil]; simp
  | cons c cs ih =>
    rw [Simulation.releaseCuts_cons]
    split
    · simpa only [List.mem_append, not_or] using
        And.intro (recordOwnCuts_not_signing (nd.st.1 hn) c _ C a) (ih _)
    · exact ih nd

omit [DecidableEq V] in
/-- A selected action can sign only in a due poll, at the actual admitted state. -/
theorem dutyCuts_signing (v : V)
    (nd : Model.Node
        (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (C : (goldilocksNode (S.params (Model.pubOf E) hn)).Blk)
    (a : FG.Att (Fintype.card V))
    (hc : Cut.fg (.attest C (some a)) ∈ Simulation.dutyCuts S epochOf rho hn v nd d) :
    ∃ k : Nat, d = .poll k ∧ rho.ownKey v ∈ rho.sel .poll ∧
      let st := Simulation.afterFlush (S.release (Model.pubOf E)) (nd.st.1 hn)
      st.envelope.fgDue = true ∧
      ((goldilocksNode (S.params (Model.pubOf E) hn)).toFG st.node.ac
        st.node.fg.toStore.toFrame st.envelope.now).2 = some C ∧
      ∃ record, st.fg.toStore.attest st.envelope.node.record st.envelope.self C =
        some (a, record) := by
  rw [Simulation.dutyCuts_eq] at hc
  split at hc
  · rename_i hsel
    dsimp only at hc
    rcases List.mem_append.mp hc with hc | hc
    · cases d with
      | act s k => rw [Simulation.actCuts_act] at hc; cases hc
      | propose s hs =>
        rw [Simulation.actCuts_propose] at hc
        exact False.elim (proposalCuts_not_signing _ C a hc)
      | pollPropose t =>
        rw [Simulation.actCuts_pollPropose] at hc
        exact False.elim (tickCuts_not_signing _ C a hc)
      | poll k =>
        rw [Simulation.actCuts_poll] at hc
        exact ⟨k, rfl, hsel, pollCuts_signing _ _ C a hc⟩
    · exact False.elim (releaseCuts_not_signing S epochOf rho hn _ _ _ C a hc)
  · cases hc

omit [DecidableEq V] in
/-- Duty-list provenance retains the exact prefix state used by that duty. -/
theorem dutiesCuts_signing (v : V)
    (nd : Model.Node
        (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List
        (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (C : (goldilocksNode (S.params (Model.pubOf E) hn)).Blk)
    (a : FG.Att (Fintype.card V))
    (hc : Cut.fg (.attest C (some a)) ∈ Simulation.dutiesCuts S epochOf rho hn v nd ds) :
    ∃ p k, ds[p]? = some (.poll k) ∧
      Cut.fg (.attest C (some a)) ∈ Simulation.dutyCuts S epochOf rho hn v
        (rho.runDuties v nd (ds.take p)).1 (.poll k) := by
  induction ds generalizing nd with
  | nil => rw [Simulation.dutiesCuts_nil] at hc; cases hc
  | cons d ds ih =>
    rw [Simulation.dutiesCuts_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨k, rfl, _⟩ := dutyCuts_signing S epochOf rho hn v nd d C a hc
      exact ⟨0, k, rfl, hc⟩
    · obtain ⟨p, k, hp, hs⟩ := ih _ hc
      refine ⟨p + 1, k, hp, ?_⟩
      simpa only [List.take_succ_cons, Model.Run.runDuties_cons] using hs

omit [DecidableEq V] in
theorem dutiesGossipCuts_signing (v : V) (t : Time)
    (nd : Model.Node
        (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List
        (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (C : (goldilocksNode (S.params (Model.pubOf E) hn)).Blk)
    (a : FG.Att (Fintype.card V))
    (hc : Cut.fg (.attest C (some a)) ∈ Simulation.dutiesGossipCuts S epochOf rho hn v t nd ds) :
    ∃ p k, ds[p]? = some (.poll k) ∧
      Cut.fg (.attest C (some a)) ∈ Simulation.dutyCuts S epochOf rho hn v
        (rho.runDuties v nd (ds.take p)).1 (.poll k) := by
  rw [Simulation.dutiesGossipCuts_eq] at hc
  dsimp only at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact dutiesCuts_signing S epochOf rho hn v nd ds C a hc
  · exact False.elim (releaseCuts_not_signing S epochOf rho hn _ _ _ C a hc)

/-- A signing micro-cut comes from the actual selected poll of this engine
event, with its exact duty-prefix state and successful client invocation. -/
theorem timedCutsAt_signing {i j : Nat}
    {e : Model.Event V
        (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (t : Time)
    (C : (goldilocksNode (S.params (Model.pubOf E) hn)).Blk)
    (a : FG.Att (Fintype.card V))
    (hc : (Simulation.timedCutsAt S epochOf rho hn e.node i)[j]? =
      some (t, .fg (.attest C (some a)))) :
    ∃ p, Guard.EngineSignsAt S epochOf rho hn e.node i p a := by
  have hm := List.mem_of_getElem? hc
  cases e with
  | restart v et =>
    simp only [Model.Event.node] at hm ⊢
    rw [Simulation.timedCutsAt_restart S epochOf rho hn v i et he] at hm
    obtain ⟨c, hc, hpair⟩ := List.mem_map.mp hm
    cases hpair
    exact False.elim (restartCuts_not_signing _ _ _ C a hc)
  | tick v et =>
    simp only [Model.Event.node] at hm ⊢
    rw [Simulation.timedCutsAt_tick S epochOf rho hn v i et he] at hm
    obtain ⟨c, hc, hpair⟩ := List.mem_map.mp hm
    cases hpair
    rw [Simulation.engineTickCuts_eq] at hc
    split at hc
    · rename_i hw
      obtain ⟨p, k, hp, hs⟩ := dutiesGossipCuts_signing S epochOf rho hn v t _ _ C a hc
      obtain ⟨_, heq, hsel, hsign⟩ := dutyCuts_signing S epochOf rho hn v _ (.poll k) C a hs
      cases heq
      refine ⟨p, ?_⟩
      rw [Guard.engineSignsAt_iff]
      refine ⟨_, Guard.EngineDutyCut.tick he hw
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1), k,
        Or.inl ⟨t, he, hw, hp⟩, hsel, ?_⟩
      obtain ⟨hdue, hC, record, ha⟩ := hsign
      simp only [Simulation.afterFlush_eq] at hdue hC ha
      simp only [Simulation.pollAdmitted_eq]
      exact ⟨hdue, C, record, hC, ha⟩
    · cases hc
  | deliver v o et =>
    simp only [Model.Event.node] at hm ⊢
    rw [Simulation.timedCutsAt_deliver S epochOf rho hn v i et o he] at hm
    obtain ⟨c, hc, hpair⟩ := List.mem_map.mp hm
    cases hpair
    rcases List.mem_append.mp hc with hc | hc
    · exact False.elim (visitCuts_not_signing _ _ _ o C a hc)
    · obtain ⟨p, k, hp, hs⟩ := dutiesGossipCuts_signing S epochOf rho hn v et _ _ C a hc
      obtain ⟨_, heq, hsel, hsign⟩ := dutyCuts_signing S epochOf rho hn v _ (.poll k) C a hs
      cases heq
      refine ⟨p, ?_⟩
      rw [Guard.engineSignsAt_iff]
      refine ⟨_, Guard.EngineDutyCut.deliver he
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1), k,
        Or.inr ⟨et, o, he, hp⟩, hsel, ?_⟩
      obtain ⟨hdue, hC, record, ha⟩ := hsign
      simp only [Simulation.afterFlush_eq] at hdue hC ha
      simp only [Simulation.pollAdmitted_eq]
      exact ⟨hdue, C, record, hC, ha⟩

/-- Forget registry bookkeeping only. Labels, event addresses, times and awake
intervals remain those of the native execution, not a replay of stock handlers. -/
noncomputable def projectedTrace : RunTrace (goldilocksNode (S.params (Model.pubOf E) hn)) where
  init y := Simulation.project ((Simulation.nativeTrace S epochOf rho hn).init y)
  node := (Simulation.nativeTrace S epochOf rho hn).node
  time := (Simulation.nativeTrace S epochOf rho hn).time
  event := (Simulation.nativeTrace S epochOf rho hn).event
  pos := (Simulation.nativeTrace S epochOf rho hn).pos
  label := (Simulation.nativeTrace S epochOf rho hn).label
  post k := Simulation.project ((Simulation.nativeTrace S epochOf rho hn).post k)
  awake := (Simulation.nativeTrace S epochOf rho hn).awake
  observationHorizon := (Simulation.nativeTrace S epochOf rho hn).observationHorizon

/-- Projecting FG preserves the native micro-cut trace, including ignored AC cuts. -/
theorem projectedTrace_projFG :
    (projectedTrace S epochOf rho hn).projFG = Simulation.nativeFGTrace S epochOf rho hn := by
  rw [Simulation.nativeFGTrace_eq]
  simp only [RunTrace.projFG, projectedTrace, Simulation.project_eq,
    Simulation.nativeTrace_observationHorizon_eq]
  congr 1
  funext k
  cases (Simulation.nativeTrace S epochOf rho hn).label k with
  | none => rfl
  | some c => cases c <;> rfl

theorem projectedTrace_node (k : Nat) :
    (projectedTrace S epochOf rho hn).node k = (Simulation.nativeTrace S epochOf rho
        hn).node k := by rfl

theorem projectedTrace_pos (k : Nat) :
    (projectedTrace S epochOf rho hn).pos k = (Simulation.nativeTrace S epochOf rho
        hn).pos k := by rfl

theorem projectedTrace_label (k : Nat) :
    (projectedTrace S epochOf rho hn).label k = (Simulation.nativeTrace S epochOf rho
        hn).label k := by rfl

theorem projectedTrace_post (k : Nat) :
    (projectedTrace S epochOf rho hn).post k =
      Simulation.project ((Simulation.nativeTrace S epochOf rho hn).post k) := by rfl

theorem projectedTrace_state (y : Fin (Fintype.card V)) (k : Nat) :
    (projectedTrace S epochOf rho hn).state y k =
      Simulation.project ((Simulation.nativeTrace S epochOf rho hn).state y k) := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Trace.state, Trace.state]
    rw [projectedTrace_node, projectedTrace_label, projectedTrace_post]
    split <;> simp_all

theorem projectedTrace_callAt (y : Fin (Fintype.card V)) (k : Nat)
    (c : Cut (goldilocksNode (S.params (Model.pubOf E) hn))) :
    (projectedTrace S epochOf rho hn).CallAt y k c ↔
      (Simulation.nativeTrace S epochOf rho hn).CallAt y k c := by rfl

theorem projectedTrace_time (k : Nat) :
    (projectedTrace S epochOf rho hn).time k = (Simulation.nativeTrace S epochOf rho
        hn).time k := by rfl

theorem projectedTrace_awake (y : Fin (Fintype.card V)) (t : Time) :
    (projectedTrace S epochOf rho hn).awake y t ↔ (Simulation.nativeTrace S epochOf rho
        hn).awake y t := by
  rfl

theorem projectedTrace_ac_state (y : Fin (Fintype.card V)) (k : Nat) :
    ((projectedTrace S epochOf rho hn).state y k).ac =
      (Simulation.nativeACTrace S epochOf rho hn).state y k := by
  rw [projectedTrace_state, Simulation.project_eq, Simulation.nativeACTrace_state]

theorem projectedTrace_state_boundary (i : Nat) (y : Fin (Fintype.card V)) :
    (projectedTrace S epochOf rho hn).state y (Simulation.nativeCutMap S epochOf rho hn i) =
      Simulation.project (Simulation.stateAt S epochOf rho hn (rho.key y) i).node := by
  rw [projectedTrace_state, Simulation.nativeTrace_state_boundary]

theorem projectedTrace_projAC_callAt (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn))) :
    (projectedTrace S epochOf rho hn).projAC.CallAt y k l ↔
      (Simulation.nativeACTrace S epochOf rho hn).CallAt y k l := by
  rw [Simulation.nativeACTrace_callAt]
  simp only [Trace.CallAt, RunTrace.projAC, projectedTrace]
  cases h : (Simulation.nativeTrace S epochOf rho hn).label k with
  | none => simp
  | some c => cases c <;> simp [RunTrace.acLabel]

/-- The stock AC projection is the actual native AC history, not a second run. -/
theorem projectedTrace_projAC :
    (projectedTrace S epochOf rho hn).projAC = Simulation.nativeACTrace S epochOf rho hn := by
  suffices h :
      (projectedTrace S epochOf rho hn).projAC.init = (Simulation.nativeACTrace S epochOf rho
          hn).init ∧
      (projectedTrace S epochOf rho hn).projAC.node = (Simulation.nativeACTrace S epochOf rho
          hn).node ∧
      (projectedTrace S epochOf rho hn).projAC.time = (Simulation.nativeACTrace S epochOf rho
          hn).time ∧
      (projectedTrace S epochOf rho hn).projAC.event = (Simulation.nativeACTrace S epochOf rho
          hn).event ∧
      (projectedTrace S epochOf rho hn).projAC.pos = (Simulation.nativeACTrace S epochOf rho
          hn).pos ∧
      (projectedTrace S epochOf rho hn).projAC.label = (Simulation.nativeACTrace S epochOf rho
          hn).label ∧
      (projectedTrace S epochOf rho hn).projAC.post = (Simulation.nativeACTrace S epochOf rho
          hn).post ∧
      (projectedTrace S epochOf rho hn).projAC.awake = (Simulation.nativeACTrace S epochOf rho
          hn).awake ∧
      (projectedTrace S epochOf rho hn).projAC.observationHorizon =
        (Simulation.nativeACTrace S epochOf rho hn).observationHorizon by
    generalize (projectedTrace S epochOf rho hn).projAC = a at h ⊢
    generalize Simulation.nativeACTrace S epochOf rho hn = b at h ⊢
    cases a
    cases b
    simp_all only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext y
    simp only [RunTrace.projAC, projectedTrace, Simulation.project_eq,
      Simulation.nativeACTrace_init_eq]
  · funext k
    exact (Simulation.nativeACTrace_node_eq S epochOf rho hn k).symm
  · funext k
    exact (Simulation.nativeACTrace_time_eq S epochOf rho hn k).symm
  · funext k
    exact (Simulation.nativeACTrace_event_eq S epochOf rho hn k).symm
  · funext k
    exact (Simulation.nativeACTrace_pos_eq S epochOf rho hn k).symm
  · funext k
    rw [Simulation.nativeACTrace_label_eq]
    simp only [RunTrace.projAC, projectedTrace]
    cases (Simulation.nativeTrace S epochOf rho hn).label k with
    | none => rfl
    | some c => cases c <;> rfl
  · funext k
    simp only [RunTrace.projAC, projectedTrace, Simulation.project_eq,
      Simulation.nativeACTrace_post_eq]
  · funext y t
    exact propext (Simulation.nativeACTrace_awake_iff S epochOf rho hn y t).symm
  · exact (Simulation.nativeTrace_observationHorizon_eq S epochOf rho hn).trans
      (Simulation.nativeACTrace_observationHorizon_eq S epochOf rho hn).symm

/-- A projected FG signing retains its exact native label and reader. -/
theorem projectedTrace_signAt_native {y : Fin (Fintype.card V)} {k : Nat}
    {a : FG.Att (Fintype.card V)}
    (hs : (projectedTrace S epochOf rho hn).projFG.SignAt y k a) :
    ∃ src, (Simulation.nativeTrace S epochOf rho hn).CallAt y k (.fg (.attest src (some a))) := by
  obtain ⟨src, hy, hl⟩ := hs
  refine ⟨src, hy, ?_⟩
  obtain ⟨c, hc, hc'⟩ := Option.bind_eq_some_iff.mp hl
  rw [projectedTrace_label] at hc
  cases c with
  | fg l => cases hc'; exact hc
  | ac l => cases hc'

/-- Every projected signature has an actual engine event and micro-position;
its whole event lies inside any later event-boundary prefix. -/
theorem projectedTrace_signAt_origin {y : Fin (Fintype.card V)} {k : Nat}
    {a : FG.Att (Fintype.card V)}
    (hs : (projectedTrace S epochOf rho hn).projFG.SignAt y k a) :
    ∃ i j e t src,
      rho.events[i]? = some e ∧ y = rho.ownKey e.node ∧
      k = Simulation.nativeCutMap S epochOf rho hn i + j ∧
      (Simulation.timedCutsAt S epochOf rho hn e.node i)[j]? =
        some (t, .fg (.attest src (some a))) ∧
      ∀ n, k < Simulation.nativeCutMap S epochOf rho hn n → i < n := by
  obtain ⟨src, hy, hl⟩ := projectedTrace_signAt_native S epochOf rho hn hs
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := Simulation.nativeTrace_origin S epochOf rho hn hl
  refine ⟨i, j, e, _, src, he, hy.symm.trans hnode, hk, hg, ?_⟩
  intro n hkn
  by_contra hi
  have h := Simulation.nativeCutMap_mono S epochOf rho hn (Nat.le_of_not_gt hi)
  omega

/-- Projected signatures are signings of the actual durable client, bounded
by the engine event prefix rather than an unrelated replay. -/
theorem projectedTrace_signAt_engine {y : Fin (Fintype.card V)} {k : Nat}
    {a : FG.Att (Fintype.card V)}
    (hs : (projectedTrace S epochOf rho hn).projFG.SignAt y k a) :
    ∃ i p, Guard.EngineSignsAt S epochOf rho hn (rho.key y) i p a ∧
      ∀ n, k < Simulation.nativeCutMap S epochOf rho hn n → i < n := by
  obtain ⟨i, j, e, t, src, he, hy, _, hc, hbound⟩ :=
    projectedTrace_signAt_origin S epochOf rho hn hs
  obtain ⟨p, hp⟩ := timedCutsAt_signing S epochOf rho hn he t src a hc
  have hv : rho.key y = e.node := by rw [hy]; exact rho.key.apply_symm_apply e.node
  exact ⟨i, p, hv.symm ▸ hp, hbound⟩

/-- Every finite flattened signing prefix is contained in one genuine
unchanged-client history. No FGLocalRun execution surrogate is assumed. -/
theorem projectedTrace_signing_history (y : Fin (Fintype.card V)) (cut : Nat) :
    ∃ inputs, FG.EntryInputs (S.params (Model.pubOf E) hn).toParams.fg inputs ∧
      ∀ k < cut, ∀ a, (projectedTrace S epochOf rho hn).projFG.SignAt y k a →
        a ∈ (FG.Record.run y FG.Record.empty inputs).2 := by
  obtain ⟨inputs, hi, _, hh⟩ :=
    Guard.engine_event_signing_history S epochOf rho hn (rho.key y) rho.events.length
  refine ⟨inputs, hi, ?_⟩
  intro k _ a hs
  obtain ⟨i, j, e, t, src, he, hy, _, hc, _⟩ :=
    projectedTrace_signAt_origin S epochOf rho hn hs
  obtain ⟨p, hp⟩ := timedCutsAt_signing S epochOf rho hn he t src a hc
  have hv : rho.key y = e.node := by rw [hy]; exact rho.key.apply_symm_apply e.node
  simpa only [Model.Run.ownKey, Equiv.symm_apply_apply] using
    hh i p a (List.getElem?_eq_some_iff.mp he).1 (hv.symm ▸ hp)

/-- Durable-client non-framing holds for any two projected signings of a key,
including signings from different dynasty views. -/
theorem projectedTrace_signings_nonFraming {y : Fin (Fintype.card V)} {i j : Nat}
    {a b : FG.Att (Fintype.card V)}
    (ha : (projectedTrace S epochOf rho hn).projFG.SignAt y i a)
    (hb : (projectedTrace S epochOf rho hn).projFG.SignAt y j b) : ¬ FG.slashable a b := by
  obtain ⟨k, p, hk, _⟩ := projectedTrace_signAt_engine S epochOf rho hn ha
  obtain ⟨l, q, hl, _⟩ := projectedTrace_signAt_engine S epochOf rho hn hb
  exact Guard.engine_signings_nonFraming S epochOf rho hn hk hl

end Consensus.Goldilocks.Dynasty
end
