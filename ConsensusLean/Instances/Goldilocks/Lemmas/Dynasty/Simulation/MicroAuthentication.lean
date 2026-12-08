module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierTraversal

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding} {acc : Bool}

/-- Source authentication is attached to the block label itself, before
any later cut or engine-boundary state is consulted. -/
theorem onBlock_called_eq (st : NodeState (goldilocksNode sp) R) self t
    (B C : Blk sp)
    (hc : .fg (.block C acc) ∈ (Node.onBlock AsChainShape.encodeAC self st t B).2) :
    C = B := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st B with
      h | h | ⟨fg, _, _, h⟩ <;> rw [h] at hc
  · cases hc
  · exact (FGLabel.block.inj (Cut.fg.inj (List.mem_singleton.mp hc))).1
  · simp only [List.mem_cons, Node.acCall, Cut.fg.injEq,
      FGLabel.block.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hc
    exact hc.1

theorem onBlock_accepted_eq (st : NodeState (goldilocksNode sp) R) self t
    (B C : Blk sp)
    (hc : .fg (.block C true) ∈ (Node.onBlock AsChainShape.encodeAC self st t B).2) :
    C = B := onBlock_called_eq st self t B C hc

theorem processOneCuts_block_call_source (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (B : Blk sp)
    (hc : .fg (.block B acc) ∈ processOneCuts io hs st o) :
    decodeBlock sp hs o = some B := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none io hs st o he] at hc; cases hc
  | some e =>
    cases e with
    | tick x due => rw [processOneCuts_tick io hs st o x due he] at hc; cases hc
    | restart => rw [processOneCuts_restart io hs st o he] at hc; cases hc
    | block b =>
      rw [processOneCuts_block io hs st o b he] at hc
      have hb := onBlock_called_eq st.node _ _ b B hc
      subst B
      exact Goldilocks.Simulation.decodeBlock_of_canonEvent he
    | message m =>
      rw [processOneCuts_message io hs st o m he] at hc
      simp [Node.onMessage, Node.acCall] at hc
    | attestation a =>
      rw [processOneCuts_attestation io hs st o a he] at hc
      simp [Node.onAttestation] at hc

theorem processOneCuts_block_source (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (B : Blk sp)
    (hc : .fg (.block B true) ∈ processOneCuts io hs st o) :
    decodeBlock sp hs o = some B := processOneCuts_block_call_source io hs st o B hc

mutual
theorem visitCuts_block_call_source (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (B : Blk sp)
    (hc : .fg (.block B acc) ∈ visitCuts io hs st o) :
    ∃ c, Model.Obj.Contains o c ∧ decodeBlock sp hs c = some B := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk] at hc
    dsimp only at hc
    split at hc
    · exact ⟨_, .refl _, processOneCuts_block_call_source io hs st _ B hc⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact ⟨_, .refl _, processOneCuts_block_call_source io hs st _ B hc⟩
      · obtain ⟨c, hmem, d, hd, hb⟩ := visitListCuts_block_call_source io hs _ cs B hc
        exact ⟨d, .step hmem hd, hb⟩

theorem visitListCuts_block_call_source (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) (B : Blk sp)
    (hc : .fg (.block B acc) ∈ visitListCuts io hs st os) :
    ∃ c ∈ os, ∃ d, Model.Obj.Contains c d ∧ decodeBlock sp hs d = some B := by
  cases os with
  | nil => rw [visitListCuts_nil] at hc; cases hc
  | cons o os =>
    rw [visitListCuts_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨d, hd, hb⟩ := visitCuts_block_call_source io hs st o B hc
      exact ⟨o, List.mem_cons_self, d, hd, hb⟩
    · obtain ⟨c, hc, d, hd, hb⟩ := visitListCuts_block_call_source io hs _ os B hc
      exact ⟨c, List.mem_cons_of_mem _ hc, d, hd, hb⟩
end

theorem visitCuts_block_source (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (B : Blk sp)
    (hc : .fg (.block B true) ∈ visitCuts io hs st o) :
    ∃ c, Model.Obj.Contains o c ∧ decodeBlock sp hs c = some B :=
  visitCuts_block_call_source io hs st o B hc

theorem visitListCuts_block_source (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) (B : Blk sp)
    (hc : .fg (.block B true) ∈ visitListCuts io hs st os) :
    ∃ c ∈ os, ∃ d, Model.Obj.Contains c d ∧ decodeBlock sp hs d = some B :=
  visitListCuts_block_call_source io hs st os B hc

theorem recordOwnCuts_block_call_source (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (B : Blk sp)
    (hs : List (Blocks.Header Info × Nat))
    (hhash : ∀ hd ∈ o.parts.filterMap Model.Obj.item?, rootOf hs hd = some (hash hd))
    (hown : CanonicalOwn o)
    (hc : .fg (.block B acc) ∈ recordOwnCuts st o hs) :
    o = blockObj sp B ∧
      B.root = taggedRoot sp.genesisRoot (hash (headerOf sp B)) ∧ B.parent ≠ none := by
  classical
  rw [recordOwnCuts_eq] at hc
  split at hc
  · rename_i k s hd cs
    rw [recordBlockCuts_eq] at hc
    split at hc
    · rename_i atts p d hdec hroot
      have he := onBlock_called_eq st.node _ _ _ B hc
      subst B
      have ho := (canonicalOwn_iff _).mp hown k s hd cs rfl atts p d hdec
      refine ⟨ho.symm, ?_, ?_⟩
      · have hm : hd ∈ (Model.Obj.mk (.signed k (.proposer s)) (.item hd) cs :
            Wire sp.n binding).parts.filterMap Model.Obj.item? :=
          List.mem_filterMap.mpr ⟨_, Model.Obj.Contains.refl _, rfl⟩
        have hh := hhash hd hm
        have hd' : d = hash hd := Option.some.inj (hroot.symm.trans hh)
        rw [hd']
        have hh' : headerOf sp (Goldilocks.NodeAsChainShape.blockOf
            (P := sp.toParams) (hash hd) hd k atts p) = hd := by
          have hx := congrArg Model.Obj.item? ho
          simpa only [blockObj_eq, blockOf_eq, headerOf_eq,
            Goldilocks.NodeAsChainShape.blockOf, Goldilocks.NodeAsChainShape.headerOf,
            Goldilocks.NodeAsChainShape.parentRef, Goldilocks.NodeAsChainShape.parentRoot,
            parentRef, parentRoot]
            using Option.some.inj hx
        rw [hh']
        rfl
      · simp only [Goldilocks.NodeAsChainShape.blockOf,
          Goldilocks.NodeAsChainShape.parentRoot]
        cases hd.parent <;> simp
    · cases hc
  · cases hc

theorem recordOwnCuts_block_source (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (B : Blk sp)
    (hs : List (Blocks.Header Info × Nat))
    (hhash : ∀ hd ∈ o.parts.filterMap Model.Obj.item?, rootOf hs hd = some (hash hd))
    (hown : CanonicalOwn o)
    (hc : .fg (.block B true) ∈ recordOwnCuts st o hs) :
    o = blockObj sp B ∧
      B.root = taggedRoot sp.genesisRoot (hash (headerOf sp B)) ∧ B.parent ≠ none :=
  recordOwnCuts_block_call_source hash st o B hs hhash hown hc

private theorem tickCuts_not_block (st : AsChainShape.State sp R binding) (B : Blk sp) :
    .fg (.block B acc) ∉ tickCuts st := by
  classical
  rw [tickCuts_eq]
  split <;> simp [Node.acCall]

private theorem pollCuts_not_block (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (B : Blk sp) :
    .fg (.block B acc) ∉ pollCuts release st := by
  have ha (as : List (FG.Att sp.n)) : .fg (.block B acc) ∉ admissionCuts as := by
    induction as with
    | nil => rw [admissionCuts_nil]; simp
    | cons a as ih => rw [admissionCuts_cons]; simp [ih]
  have hu (st : AsChainShape.State sp R binding) :
      .fg (.block B acc) ∉ updateCuts st := by
    rw [updateCuts_eq]
    dsimp only
    split
    · simp
    · unfold Node.attest
      split <;> simp
  have hi (st : AsChainShape.State sp R binding) :
      .fg (.block B acc) ∉ updateAdmissions release st := by
    rw [updateAdmissions_eq]
    dsimp only
    split
    · simp
    · split
      · simp
      · split <;> simp
  rw [pollCuts_eq]
  simp only [List.mem_append, not_or]
  constructor
  · split
    · exact ha _
    · simp
  · split
    · exact fun h => (List.mem_append.mp h).elim (hu _) (hi _)
    · simp

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem actCuts_not_block
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (B : Blk (S.params (pubOf E) hn)) :
    .fg (.block B acc) ∉ actCuts S epochOf hn st d := by
  cases d with
  | act s k => rw [actCuts_act]; simp
  | propose s hs => rw [actCuts_propose, proposalCuts_eq]; simp
  | pollPropose t => rw [actCuts_pollPropose]; exact tickCuts_not_block _ B
  | poll t => rw [actCuts_poll]; exact pollCuts_not_block _ _ B

omit [DecidableEq V] in
private theorem releaseCuts_block_source (key : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (B : Blk (S.params (pubOf E) hn))
    (hown : ∀ c ∈ cs, CanonicalOwn (sp := S.params (pubOf E) hn) c)
    (hc : .fg (.block B acc) ∈ releaseCuts S epochOf rho hn key nd cs) :
    blockObj (S.params (pubOf E) hn) B ∈
        (Model.releaseAll
            (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
          rho.hash key nd cs).2 ∧
      B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
        B.parent ≠ none := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil] at hc; cases hc
  | cons c cs ih =>
    rw [releaseCuts_cons] at hc
    rw (config := { transparency := .default }) [Model.releaseAll]
    split at hc
    · rename_i hg
      rw [ite_eq_left hg]
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨he, hr⟩ := recordOwnCuts_block_call_source rho.hash (nd.st.1 hn) c B
          (Model.digests rho.hash c)
          (fun hd hm => Goldilocks.Simulation.find?_map_pair rho.hash hd _ hm)
          (hown c List.mem_cons_self) hc
        exact ⟨he ▸ List.mem_cons_self, hr⟩
      · obtain ⟨hb, hr⟩ := ih _ (fun c h => hown c (List.mem_cons_of_mem _ h)) hc
        exact ⟨List.mem_cons_of_mem _ hb, hr⟩
    · rename_i hg
      rw [ite_eq_right hg]
      exact ih nd (fun c h => hown c (List.mem_cons_of_mem _ h)) hc

omit [DecidableEq V] in
private theorem dutyCuts_block_source (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (B : Blk (S.params (pubOf E) hn))
    (hc : .fg (.block B acc) ∈ dutyCuts S epochOf rho hn v nd d) :
    blockObj (S.params (pubOf E) hn) B ∈ (rho.dutyStep v nd d).2 ∧
      B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
        B.parent ≠ none := by
  rw [dutyCuts_eq] at hc
  unfold Model.Run.dutyStep
  split at hc
  · rename_i hg
    rw [ite_eq_left hg]
    rcases List.mem_append.mp hc with hc | hc
    · exact (actCuts_not_block S epochOf hn nd.st d B hc).elim
    · exact releaseCuts_block_source S epochOf rho hn _ _ _ B
        (candidate_canonical S epochOf rho hn v nd d) hc
  · cases hc

omit [DecidableEq V] in
private theorem dutiesCuts_block_source (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (B : Blk (S.params (pubOf E) hn))
    (hc : .fg (.block B acc) ∈ dutiesCuts S epochOf rho hn v nd ds) :
    blockObj (S.params (pubOf E) hn) B ∈ (rho.runDuties v nd ds).2 ∧
      B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
        B.parent ≠ none := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil] at hc; cases hc
  | cons d ds ih =>
    rw [dutiesCuts_cons] at hc
    rw [rho.runDuties_cons]
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨hb, hr⟩ := dutyCuts_block_source S epochOf rho hn v nd d B hc
      exact ⟨List.mem_append_left _ hb, hr⟩
    · obtain ⟨hb, hr⟩ := ih _ hc
      exact ⟨List.mem_append_right _ hb, hr⟩

omit [DecidableEq V] in
private theorem gossipCuts_not_block (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (B : Blk (S.params (pubOf E) hn)) :
    .fg (.block B acc) ∉ releaseCuts S epochOf rho hn (rho.ownKey v) nd
      (Model.gossipCandidates
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
              E) nd.st t) := by
  intro hc
  have hg (o) (ho : o ∈ Model.gossipCandidates
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) nd.st t) :
      CanonicalOwn (sp := S.params (pubOf E) hn) o := by
    obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp ho
    rw (config := { transparency := .default }) [canonicalOwn_iff]
    intro k s hd cs he
    cases he
  obtain ⟨hb, _⟩ := releaseCuts_block_source S epochOf rho hn _ nd _ B hg hc
  have hm := Model.releaseAll_subset _ _ _ _ _ hb
  obtain ⟨mc, _, he⟩ := Model.mem_gossipCandidates.mp hm
  have hh := congrArg Model.Obj.auth he
  simp only [blockObj_eq] at hh
  cases hh

omit [DecidableEq V] in
theorem dutiesGossipCuts_block_source (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (B : Blk (S.params (pubOf E) hn))
    (hc : .fg (.block B acc) ∈ dutiesGossipCuts S epochOf rho hn v t nd ds) :
    blockObj (S.params (pubOf E) hn) B ∈ (rho.runDuties v nd ds).2 ∧
      B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
        B.parent ≠ none := by
  rw [dutiesGossipCuts_eq] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact dutiesCuts_block_source S epochOf rho hn v nd ds B hc
  · exact (gossipCuts_not_block S epochOf rho hn v t _ B hc).elim

/-- Every block micro-label has its exact source in this engine event,
and authenticates the header hash before the state update is projected. -/
theorem timedCutsAt_block_call_source {i j : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) {t : Time} (B : Blk (S.params (pubOf E) hn))
    (hc : (timedCutsAt S epochOf rho hn e.node i)[j]? = some (t, .fg (.block B acc))) :
    B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      B.parent ≠ none ∧
      ((rho.SendsAt e.node i e.time ∧ blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i) ∨
        ∃ o, e = .deliver e.node o e.time ∧
          Model.Obj.Contains o (blockObj (S.params (pubOf E) hn) B)) := by
  have hm := List.mem_of_getElem? hc
  cases e with
  | tick v u =>
    simp only [Model.Event.node, Model.Event.time] at hm ⊢
    rw [timedCutsAt_tick S epochOf rho hn v i u he] at hm
    obtain ⟨c, hc, htc⟩ := List.mem_map.mp hm
    cases htc
    rw [engineTickCuts_eq] at hc
    split at hc
    · rename_i hawake
      obtain ⟨hb, hr, hp⟩ := dutiesGossipCuts_block_source S epochOf rho hn v _ _ _ B hc
      refine ⟨hr, hp, Or.inl ⟨Or.inl he, ?_⟩⟩
      simp only [Model.Run.releasesAt, he, Model.Run.tick, hawake, ↓reduceIte]
      exact List.mem_append_left _ hb
    · cases hc
  | restart v u =>
    simp only [Model.Event.node, Model.Event.time] at hm ⊢
    rw [timedCutsAt_restart S epochOf rho hn v i u he] at hm
    obtain ⟨c, hc, htc⟩ := List.mem_map.mp hm
    cases htc
    rw [restartCuts_eq] at hc
    simp [Node.restart, Node.acCall] at hc
  | deliver v o u =>
    simp only [Model.Event.node, Model.Event.time] at hm ⊢
    rw [timedCutsAt_deliver S epochOf rho hn v i u o he] at hm
    obtain ⟨c, hc, htc⟩ := List.mem_map.mp hm
    cases htc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c, hcontains, hdec⟩ := visitCuts_block_call_source _ _ _ o B hc
      have hwire := Goldilocks.Simulation.eq_blockObj_of_decodeBlock hdec
      have hd := decoded_root_auth S epochOf rho hn (hwire ▸ hcontains) (hwire ▸ hdec)
      exact ⟨hd.1, hd.2, Or.inr ⟨o, rfl, hwire ▸ hcontains⟩⟩
    · obtain ⟨hb, hr, hp⟩ := dutiesGossipCuts_block_source S epochOf rho hn v u _ _ B hc
      refine ⟨hr, hp, Or.inl ⟨Or.inr ⟨o, he⟩, ?_⟩⟩
      simp only [Model.Run.releasesAt, he, Model.Run.deliver]
      exact List.mem_append_left _ hb

theorem timedCutsAt_block_source {i j : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) {t : Time} (B : Blk (S.params (pubOf E) hn))
    (hc : (timedCutsAt S epochOf rho hn e.node i)[j]? = some (t, .fg (.block B true))) :
    B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      B.parent ≠ none ∧
      ((rho.SendsAt e.node i e.time ∧ blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i) ∨
        ∃ o, e = .deliver e.node o e.time ∧
          Model.Obj.Contains o (blockObj (S.params (pubOf E) hn) B)) :=
  timedCutsAt_block_call_source S epochOf rho hn he B hc

/-- Source authentication and observation at the block label's own time.
Only object provenance is transported to the engine observation vocabulary. -/
theorem nativeTrace_block_call_observed (hv : rho.ExecutionValid) {y : Fin (Fintype.card V)}
    {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B acc)))
    (hh : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      B.parent ≠ none ∧ blockObj (S.params (pubOf E) hn) B ∈ rho.Observed := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  have ht := nativeTrace_at S epochOf rho hn he hg
  have htime : (nativeTrace S epochOf rho hn).time k = e.time := by
    rw [hk, ht.2.1]
    exact timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)
  have hy : rho.key y = e.node := by
    rw [← hc.1, hnode]
    exact rho.key.apply_symm_apply _
  have hh' : rho.point.HonestAt e.node e.time := by
    change e.node ∉ rho.faultyAt e.time
    rwa [htime, hy] at hh
  obtain ⟨hr, hp, hs⟩ := timedCutsAt_block_call_source S epochOf rho hn he B hg
  refine ⟨hr, hp, e.node, i + 1, ?_, ?_, ?_⟩
  · exact Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp he).1
  · simpa only [Model.Run.cutTime, he] using hh'
  · apply rho.mem_viewIdx_iff.mpr
    rcases hs with hs | ⟨o, ho, hc⟩
    · exact ⟨i, _, Nat.lt_succ_self _, Or.inl ⟨e.time, hs⟩, Model.Obj.Contains.refl _⟩
    · exact ⟨i, o, Nat.lt_succ_self _, Or.inr ⟨e.time, ho ▸ he⟩, hc⟩

theorem nativeTrace_block_observed (hv : rho.ExecutionValid) {y : Fin (Fintype.card V)}
    {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hh : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      B.parent ≠ none ∧ blockObj (S.params (pubOf E) hn) B ∈ rho.Observed :=
  nativeTrace_block_call_observed S epochOf rho hn hv hc hh

/-- The native post-state at a real label is its one actual micro transition. -/
theorem nativeTrace_post_cut {k : Nat}
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeTrace S epochOf rho hn).label k = some c) :
    (nativeTrace S epochOf rho hn).post k =
      Node.cutPost AsChainShape.encodeAC ((nativeTrace S epochOf rho hn).node k)
        ((nativeTrace S epochOf rho hn).time k)
        ((nativeTrace S epochOf rho hn).state ((nativeTrace S epochOf rho hn).node k) k) c := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc
  have ht := nativeTrace_at S epochOf rho hn he hg
  rw [hnode, hk, ht.2.1, ht.2.2.2.2.2,
    nativeTrace_state_at S epochOf rho hn he (List.getElem?_eq_some_iff.mp hg).1.le]
  exact timedMicroState_succ S epochOf rho hn e.node i j hg

/-- Every flattened prefix retains a native reachable store, including silent
tails beyond the final label. -/
theorem nativeTrace_store_reachable (y : Fin (Fintype.card V)) (k : Nat) :
    Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload
      ((nativeTrace S epochOf rho hn).state y k).fg := by
  induction k with
  | zero =>
    rw [Trace.state, nativeTrace_init_eq]
    exact engine_reachable S epochOf rho hn (rho.key y) 0
  | succ k ih =>
    rw [Trace.state]
    split
    · rename_i h
      obtain ⟨hy, hl⟩ := h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hl
      rw [nativeTrace_post_cut S epochOf rho hn hc, hy]
      exact cutPost_reachable _ _ _ _ _ c ih
    · exact ih

/-- Every non-genesis held block at an honest micro-prefix has an
authenticated header and a genuinely observed, credentialed source object. -/
theorem nativeTrace_held_authenticated (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time)
    (ht : ∀ j < k, (nativeTrace S epochOf rho hn).time j ≤ t)
    (hh : rho.key y ∉ rho.faultyAt t)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ ((nativeTrace S epochOf rho hn).state y k).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      B.parent ≠ none ∧ blockObj (S.params (pubOf E) hn) B ∈ rho.Observed := by
  induction k with
  | zero =>
    rw [Trace.state, nativeTrace_init_eq] at hb
    change (if B.root = S.genesisRoot then some _ else none) = some B at hb
    have hg' : B.root ≠ S.genesisRoot := hg
    simp only [hg', ↓reduceIte, reduceCtorEq] at hb
  | succ k ih =>
    rw [Trace.state] at hb
    split at hb
    · rename_i h
      obtain ⟨hy, hl⟩ := h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hl
      rw [nativeTrace_post_cut S epochOf rho hn hc, hy] at hb
      rcases cutPost_mem_origin _ _ _ c B hb with hb | he
      · exact ih (fun j hj => ht j (Nat.lt_succ_of_lt hj)) hb
      · subst c
        exact nativeTrace_block_observed S epochOf rho hn hv ⟨hy, hc⟩
          (fun hf => hh (rho.faultyAt_mono (ht k (Nat.lt_succ_self _)) hf))
    · exact ih (fun j hj => ht j (Nat.lt_succ_of_lt hj)) hb

end Consensus.Goldilocks.Dynasty.Simulation

end
