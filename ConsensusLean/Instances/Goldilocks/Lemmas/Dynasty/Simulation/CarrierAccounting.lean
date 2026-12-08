module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierPublication
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalRelease
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Publication
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.View

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape
open Goldilocks.Simulation

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Durable entries remain accounted by prior holdings or their exact pending
envelope. This is purely a publisher invariant, independent of FG replay. -/
theorem queueAccepted_accounted (prior : Wire sp.n binding → Prop)
    (st : Goldilocks.AsChainShape.State sp binding) (B : Blk sp)
    (h : WrappersAccounted prior st) : WrappersAccounted prior (queueAccepted st B) := by
  rw [wrappersAccounted_iff] at h ⊢
  unfold queueAccepted
  split
  · exact h
  · rename_i root hr
    cases hp : (if root = sp.genesisRoot then some none else
        (st.wrappers root).map some) with
    | none => simpa only [hp] using h
    | some p =>
      intro r o ho
      change Function.update st.wrappers B.root
        (some (forwardObj sp st.self st.now p B)) r = some o at ho
      by_cases he : r = B.root
      · subst r
        rw [Function.update_self] at ho
        cases ho
        right
        simp only [pendingWrappers_eq, List.map_append, List.map_cons, List.map_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr rfl
      · rw [Function.update_of_ne he] at ho
        rcases h r o ho with ho | ho
        · exact Or.inl ho
        · right
          simp only [pendingWrappers_eq, List.map_append]
          rw [pendingWrappers_eq] at ho
          exact List.mem_append_left _ ho

theorem apply_accounted (prior : Wire sp.n binding → Prop)
    (st : AsChainShape.State sp R binding) origin r
    (h : WrappersAccounted prior st.envelope) :
    WrappersAccounted prior (AsChainShape.apply st origin r).envelope := by
  let step := fun (s : Goldilocks.AsChainShape.State sp binding)
      (c : Cut (goldilocksNode sp)) => match c with
    | .fg (.block B true) => queueAccepted s B
    | _ => s
  have hstep (s : Goldilocks.AsChainShape.State sp binding) (c : Cut (goldilocksNode sp))
      (hs : WrappersAccounted prior s) :
      WrappersAccounted prior (step s c) ∧ (step s c).self = s.self := by
    cases c with
    | ac l => exact ⟨hs, rfl⟩
    | fg l =>
      cases l with
      | attest C a => exact ⟨hs, rfl⟩
      | attestation a => exact ⟨hs, rfl⟩
      | block B accepted =>
        cases accepted with
        | false => exact ⟨hs, rfl⟩
        | true =>
          refine ⟨queueAccepted_accounted prior s B hs, ?_⟩
          change (queueAccepted s B).self = s.self
          unfold queueAccepted
          cases B.parent with
          | none => rfl
          | some root =>
            dsimp only
            cases (if root = sp.genesisRoot then some none else
              (s.wrappers root).map some) <;> rfl
  have hfold (cs : List (Cut (goldilocksNode sp))) :
      ∀ s : Goldilocks.AsChainShape.State sp binding,
      WrappersAccounted prior s →
      WrappersAccounted prior (cs.foldl step s) ∧ (cs.foldl step s).self = s.self := by
    induction cs with
    | nil => intro s hs; exact ⟨hs, rfl⟩
    | cons c cs ih =>
      intro s hs
      have hc := hstep s c hs
      have ht := ih (step s c) hc.1
      exact ⟨ht.1, ht.2.trans hc.2⟩
  obtain ⟨hi, he⟩ := hfold r.2 st.envelope h
  rw [wrappersAccounted_iff] at hi ⊢
  intro root o ho
  rcases hi root o ho with hp | hp
  · exact Or.inl hp
  · right
    rw [pendingWrappers_eq] at hp ⊢
    rw [he] at hp
    exact hp

theorem processOne_accounted (prior : Wire sp.n binding → Prop)
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding) o
    (h : WrappersAccounted prior st.envelope) :
    WrappersAccounted prior
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      WrappersAccounted prior (relayIf e c o) ↔ WrappersAccounted prior e := by
    unfold relayIf
    split <;> simp only [wrappersAccounted_iff, pendingWrappers_eq]
  unfold NodeAsChainShape.processOne
  split
  · rename_i b he
    have hh := apply_accounted prior st none
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now b) h
    dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact hh
  · exact apply_accounted prior st (some o)
      (Node.onMessage st.envelope.self st.node st.envelope.now _) h
  · rename_i a he
    have hh := apply_accounted prior st none (Node.onAttestation st.node a) h
    dsimp only [AsChainShape.adapter]
    rw [relay]
    exact hh
  · exact h

mutual
theorem visit_accounted (prior : Wire sp.n binding → Prop)
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (h : WrappersAccounted prior st.envelope) :
    WrappersAccounted prior
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_accounted prior io hs st _ h
    · exact visitList_accounted prior io hs _ cs (processOne_accounted prior io hs st _ h)

theorem visitList_accounted (prior : Wire sp.n binding → Prop)
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (h : WrappersAccounted prior st.envelope) :
    WrappersAccounted prior
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visitList_accounted prior io hs _ os (visit_accounted prior io hs st o h)
end

theorem process_accounted (prior : Wire sp.n binding → Prop)
    (st : AsChainShape.State sp R binding) o hs
    (h : WrappersAccounted prior st.envelope) :
    WrappersAccounted prior (AsChainShape.process st o hs).envelope :=
  visit_accounted prior st.envelope.voteIO hs st o h

private theorem ready_append (seen cs : List (Wire sp.n binding)) (o : Wire sp.n binding)
    (h : PendingReady seen cs)
    (ho : ∀ c ∈ o.carried, c ∈ (seen ++ cs).flatMap Model.Obj.parts) :
    PendingReady seen (cs ++ [o]) := by
  rw [pendingReady_iff] at h ⊢
  intro i q hi c hc
  by_cases hil : i < cs.length
  · rw [List.getElem?_append_left hil] at hi
    simpa only [List.take_append_of_le_length (Nat.le_of_lt hil)] using h i q hi c hc
  · have hle : cs.length ≤ i := Nat.le_of_not_gt hil
    rw [List.getElem?_append_right hle] at hi
    have he : i = cs.length := by
      have hb := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_singleton] at hb
      omega
    subst i
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst q
    simpa only [List.take_left] using ho c hc

theorem queueAccepted_ready (seen : List (Wire sp.n binding))
    (st : Goldilocks.AsChainShape.State sp binding) (B : Blk sp)
    (ha : WrappersAccounted (fun o => o ∈ seen.flatMap Model.Obj.parts) st)
    (hr : PendingReady seen (pendingWrappers st))
    (hb : blockObj sp B ∈ seen.flatMap Model.Obj.parts) :
    PendingReady seen (pendingWrappers (queueAccepted st B)) := by
  unfold queueAccepted
  cases hpar : B.parent with
  | none => exact hr
  | some root =>
    dsimp only
    cases hp : (if root = sp.genesisRoot then some none else
        (st.wrappers root).map some) with
    | none => exact hr
    | some p =>
      rw [pendingWrappers_eq]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [← pendingWrappers_eq]
      apply ready_append _ _ _ hr
      intro c hc
      rw [List.flatMap_append, List.mem_append]
      change c ∈ p.toList ++ [blockObj sp B] at hc
      rcases List.mem_append.mp hc with hc | hc
      · cases p with
        | none => simp at hc
        | some parent =>
          have he : c = parent := by simpa only [Option.toList_some, List.mem_singleton] using hc
          subst c
          have hparent : parent ∈ seen.flatMap Model.Obj.parts ∨
              parent ∈ pendingWrappers st := by
            by_cases hg : root = sp.genesisRoot
            · simp only [hg, ↓reduceIte, Option.some.injEq] at hp
              cases hp
            · simp only [hg, ↓reduceIte, Option.map_eq_some_iff] at hp
              obtain ⟨q, hq, he⟩ := hp
              cases he
              exact (wrappersAccounted_iff _ st).mp ha root parent hq
          rcases hparent with hh | hh
          · exact Or.inl hh
          · exact Or.inr (List.mem_flatMap.mpr ⟨parent, hh, Model.Obj.Contains.refl _⟩)
      · exact Or.inl (List.mem_singleton.mp hc ▸ hb)

/-- Native admission uses the shared publisher fold, so ready child holdings
suffice even though the FG transition is registry-indexed. -/
theorem onBlock_pendingReady (seen : List (Wire sp.n binding))
    (st : AsChainShape.State sp R binding) (B : Blk sp)
    (ha : WrappersAccounted (fun o => o ∈ seen.flatMap Model.Obj.parts) st.envelope)
    (hr : PendingReady seen (pendingWrappers st.envelope))
    (hb : blockObj sp B ∈ seen.flatMap Model.Obj.parts) :
    PendingReady seen (pendingWrappers (AsChainShape.apply st none
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now B)
        ).envelope) := by
  classical
  unfold Node.onBlock
  split
  · simpa only [pendingWrappers_eq, AsChainShape.apply, Goldilocks.AsChainShape.apply,
      List.foldl_nil] using hr
  · split
    · simpa only [pendingWrappers_eq, AsChainShape.apply, Goldilocks.AsChainShape.apply,
        List.foldl_cons, List.foldl_nil] using hr
    · have hq := queueAccepted_ready seen st.envelope B ha hr hb
      rw [pendingWrappers_eq] at hq ⊢
      have hs : (queueAccepted st.envelope B).self = st.envelope.self := by
        unfold queueAccepted
        cases B.parent with
        | none => rfl
        | some root =>
          dsimp only
          cases (if root = sp.genesisRoot then some none else
            (st.envelope.wrappers root).map some) <;> rfl
      rw [hs] at hq
      exact hq

/-- The engine holds a canonical receipt before its native handler is called. -/
theorem processOne_pendingReady (seen : List (Wire sp.n binding))
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding) o
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts) st.envelope)
    (hr : PendingReady seen (pendingWrappers st.envelope))
    (ho : o ∈ seen.flatMap Model.Obj.parts) :
    PendingReady seen (pendingWrappers
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope) := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      pendingWrappers (relayIf e c o) = pendingWrappers e := by
    unfold relayIf
    split <;> simp only [pendingWrappers_eq]
  unfold NodeAsChainShape.processOne
  split
  · rename_i B hB
    have he : o = blockObj sp B := by
      exact eq_blockObj_of_decodeBlock (decodeBlock_of_canonEvent hB)
    dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact onBlock_pendingReady seen st B ha hr (he ▸ ho)
  · simpa only [pendingWrappers_eq, AsChainShape.adapter, Node.onMessage, Node.acCall,
      AsChainShape.apply, Goldilocks.AsChainShape.apply, List.foldl_cons, List.foldl_nil]
      using hr
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    simpa only [pendingWrappers_eq, Node.onAttestation, AsChainShape.apply,
      Goldilocks.AsChainShape.apply, List.foldl_cons, List.foldl_nil] using hr
  · exact hr

mutual
/-- Recursive native processing retains ordered readiness using the complete
already-held receipt closure, not acceptance as a publication witness. -/
theorem visit_pendingReady (seen : List (Wire sp.n binding))
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding)
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts) st.envelope)
    (hr : PendingReady seen (pendingWrappers st.envelope))
    (ho : ∀ c ∈ o.parts, c ∈ seen.flatMap Model.Obj.parts) :
    PendingReady seen (pendingWrappers
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope) := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_pendingReady seen io hs st _ ha hr
        (ho _ (Model.Obj.Contains.refl _))
    · apply visitList_pendingReady seen io hs _ cs
        (processOne_accounted _ io hs st _ ha)
        (processOne_pendingReady seen io hs st _ ha hr (ho _ (Model.Obj.Contains.refl _)))
      intro c hc d hd
      exact ho d (Model.Obj.Contains.step hc hd)

theorem visitList_pendingReady (seen : List (Wire sp.n binding))
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding))
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts) st.envelope)
    (hr : PendingReady seen (pendingWrappers st.envelope))
    (ho : ∀ c ∈ os, ∀ d ∈ c.parts, d ∈ seen.flatMap Model.Obj.parts) :
    PendingReady seen (pendingWrappers
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope) := by
  cases os with
  | nil => exact hr
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visitList_pendingReady seen io hs _ os (visit_accounted _ io hs st o ha)
      (visit_pendingReady seen io hs st o ha hr (ho o List.mem_cons_self))
      (fun c hc => ho c (List.mem_cons_of_mem _ hc))
end

/-- Full receipt traversal supplies both publisher invariants together. -/
theorem process_forwardInventory (seen : List (Wire sp.n binding))
    (st : AsChainShape.State sp R binding) hs (o : Wire sp.n binding)
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts) st.envelope)
    (hr : PendingReady seen (pendingWrappers st.envelope))
    (ho : ∀ c ∈ o.parts, c ∈ seen.flatMap Model.Obj.parts) :
    WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts)
        (AsChainShape.process st o hs).envelope ∧
      PendingReady seen (pendingWrappers (AsChainShape.process st o hs).envelope) :=
  ⟨process_accounted _ st o hs ha, visit_pendingReady seen _ hs st o ha hr ho⟩

/-- Canonical own recording uses the object just published as its child
holding, independently of whether native admission succeeds. -/
theorem recordOwn_forwardInventory (seen : List (Wire sp.n binding))
    (st : AsChainShape.State sp R binding) hs (o : Wire sp.n binding)
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts) st.envelope)
    (hr : PendingReady seen (pendingWrappers st.envelope))
    (ho : o ∈ seen.flatMap Model.Obj.parts) (hc : CanonicalOwn o) :
    WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts)
        (AsChainShape.recordOwn st o hs).envelope ∧
      PendingReady seen (pendingWrappers (AsChainShape.recordOwn st o hs).envelope) := by
  classical
  unfold AsChainShape.recordOwn
  split
  · simpa only [wrappersAccounted_iff, pendingWrappers_eq] using And.intro ha hr
  · rename_i k hd
    unfold NodeAsChainShape.recordBlock
    split
    · rename_i atts p d hdec hroot
      have he := (canonicalOwn_iff _).mp hc _ _ _ _ rfl atts p d hdec
      exact ⟨apply_accounted _ st none _ ha,
        onBlock_pendingReady seen st _ ha hr (he ▸ ho)⟩
    · exact ⟨ha, hr⟩
  · exact ⟨ha, hr⟩

theorem propose_forwardInventory (seen : List (Wire sp.n binding))
    (st : AsChainShape.State sp R binding) sign release s
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts) st.envelope)
    (hr : PendingReady seen (pendingWrappers st.envelope)) :
    let next := (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1
    WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts) next.envelope ∧
      PendingReady seen (pendingWrappers next.envelope) := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> simpa only [wrappersAccounted_iff, pendingWrappers_eq,
    AsChainShape.adapter, AsChainShape.State.setNode] using And.intro ha hr

theorem nodeTick_forwardInventory (seen : List (Wire sp.n binding))
    (st : AsChainShape.State sp R binding) sign release
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts) st.envelope)
    (hr : PendingReady seen (pendingWrappers st.envelope)) :
    let next := NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st
    WrappersAccounted (fun c => c ∈ seen.flatMap Model.Obj.parts) next.envelope ∧
      PendingReady seen (pendingWrappers next.envelope) := by
  classical
  unfold NodeAsChainShape.nodeTick
  split
  · simpa only [wrappersAccounted_iff, pendingWrappers_eq, Node.acCall, AsChainShape.apply,
      AsChainShape.adapter, AsChainShape.State.node,
      Goldilocks.AsChainShape.apply, List.foldl_cons, List.foldl_nil] using And.intro ha hr
  · exact ⟨ha, hr⟩

private theorem fgUpdate_wrappers (st : AsChainShape.State sp R binding) sign release :
    (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).envelope.wrappers =
      st.envelope.wrappers := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · rfl
  · split
    · rfl
    · dsimp only [AsChainShape.adapter]
      split <;> rfl

/-- Native polling preserves durable carriers and clears only the pending queue.
Attestation draining and signing cannot change the block publication map. -/
theorem pollBatch_wrappers (st : AsChainShape.State sp R binding) release t :
    (AsChainShape.pollBatch release st t).1.envelope.wrappers = st.envelope.wrappers ∧
      (AsChainShape.pollBatch release st t).1.envelope.forwards = [] := by
  unfold AsChainShape.pollBatch
  dsimp only
  split <;> split
  · exact ⟨fgUpdate_wrappers _ _ _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨fgUpdate_wrappers _ _ _, rfl⟩
  · exact ⟨rfl, rfl⟩

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The real release fold grows holdings before recording each canonical
object, preserving both map accounting and ordered forwarding readiness. -/
theorem release_forwardInventory (x : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        cs
    (ha : WrappersAccounted (sp := S.params (pubOf E) hn)
      (fun c => c ∈ nd.seen.flatMap Model.Obj.parts)
      (nd.st.1 hn).envelope)
    (hr : PendingReady nd.seen (pendingWrappers (nd.st.1 hn).envelope))
    (hc : ∀ o ∈ cs, CanonicalOwn (sp := S.params (pubOf E) hn) o) :
    let next := (Model.releaseAll _ rho.hash x nd cs).1
    WrappersAccounted (sp := S.params (pubOf E) hn)
        (fun c => c ∈ next.seen.flatMap Model.Obj.parts)
        (next.st.1 hn).envelope ∧
      PendingReady next.seen (pendingWrappers (next.st.1 hn).envelope) := by
  apply Model.releaseAll_pres_node rho.hash x
    (fun n => WrappersAccounted (sp := S.params (pubOf E) hn)
        (fun c => c ∈ n.seen.flatMap Model.Obj.parts)
        (n.st.1 hn).envelope ∧
      PendingReady n.seen (pendingWrappers (n.st.1 hn).envelope)) nd cs ?_ ⟨ha, hr⟩
  intro n o ho hi
  have hm : ∀ c ∈ n.seen.flatMap Model.Obj.parts,
      c ∈ (n.seen ++ [o]).flatMap Model.Obj.parts := by
    intro c hc
    rw [List.flatMap_append]
    exact List.mem_append_left _ hc
  apply recordOwn_forwardInventory (n.seen ++ [o]) (n.st.1 hn) _ o
  · rw [wrappersAccounted_iff] at hi ⊢
    intro root c hw
    exact (hi.1 root c hw).imp (hm c) id
  · exact pendingReady_mono hm hi.2
  · exact List.mem_flatMap.mpr
      ⟨o, List.mem_append_right _ (List.mem_singleton_self _), Model.Obj.Contains.refl _⟩
  · exact hc o ho

/-- A fixed final release log also covers each intermediate native admission. -/
theorem release_forwardInventory_finalSeen (x : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        cs
    (hi : let seen := (Model.releaseAll _ rho.hash x nd cs).1.seen
      WrappersAccounted (sp := S.params (pubOf E) hn)
          (fun c => c ∈ seen.flatMap Model.Obj.parts) (nd.st.1 hn).envelope ∧
        PendingReady seen (pendingWrappers (nd.st.1 hn).envelope))
    (hc : ∀ o ∈ cs, CanonicalOwn (sp := S.params (pubOf E) hn) o) :
    let next := (Model.releaseAll _ rho.hash x nd cs).1
    WrappersAccounted (sp := S.params (pubOf E) hn)
        (fun c => c ∈ next.seen.flatMap Model.Obj.parts) (next.st.1 hn).envelope ∧
      PendingReady next.seen (pendingWrappers (next.st.1 hn).envelope) := by
  let seen := (Model.releaseAll _ rho.hash x nd cs).1.seen
  apply Model.releaseAll_invariant
    (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
      WrappersAccounted (sp := S.params (pubOf E) hn)
          (fun c => c ∈ seen.flatMap Model.Obj.parts) (st.1 hn).envelope ∧
        PendingReady seen (pendingWrappers (st.1 hn).envelope))
    rho.hash x nd cs ?_ hi
  intro st o hs ho h
  apply recordOwn_forwardInventory (sp := S.params (pubOf E) hn)
    seen (st.1 hn) hs o h.1 h.2
  · apply List.mem_flatMap.mpr
    refine ⟨o, ?_, Model.Obj.Contains.refl _⟩
    dsimp only [seen]
    rw [Model.releaseAll_seen]
    exact List.mem_append_right _ ho
  · exact hc o (Model.releaseAll_subset _ _ _ _ o ho)

/-- A selected poll turns every previously pending durable carrier into an
actual holding. Native own admissions during release preserve that inventory. -/
theorem dutyStep_poll_forwardInventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (ha : WrappersAccounted (sp := S.params (pubOf E) hn)
      (fun c => c ∈ nd.seen.flatMap Model.Obj.parts) (nd.st.1 hn).envelope)
    (hr : PendingReady nd.seen (pendingWrappers (nd.st.1 hn).envelope))
    (hc : ∀ o ∈ pendingWrappers (nd.st.1 hn).envelope, ∃ τ p B,
      o = forwardObj (S.params (pubOf E) hn) (rho.ownKey v) τ p B) :
    let next := (rho.dutyStep v nd (.poll t)).1
    WrappersAccounted (sp := S.params (pubOf E) hn)
        (fun c => c ∈ next.seen.flatMap Model.Obj.parts) (next.st.1 hn).envelope ∧
      PendingReady next.seen (pendingWrappers (next.st.1 hn).envelope) := by
  have hdrain := wrappersAccounted_drained (sp := S.params (pubOf E) hn)
    nd.seen (rho.dutyStep v nd (.poll t)).2 (nd.st.1 hn).envelope ha
    (dutyStep_poll_pending S epochOf rho hn v nd t hsel hk hr hc)
  have he : (rho.dutyStep v nd (.poll t)).1.seen =
      @HAppend.hAppend _
          (List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
              E).Object)
        _ _ nd.seen (rho.dutyStep v nd (.poll t)).2 := by
    unfold Model.Run.dutyStep
    rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
          (.poll t)) from
          hsel)]
    exact Model.releaseAll_seen _ _ _ _
  have hact : (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
      nd.st
      (.poll t)).1.1 hn) =
      (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (t : Time)).1 := by
    dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    rfl
  unfold Model.Run.dutyStep
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  apply release_forwardInventory_finalSeen S epochOf rho hn
  · change WrappersAccounted _
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.poll t)).1.1 hn).envelope ∧ PendingReady _ _
    rw [hact]
    rw [wrappersAccounted_iff, pendingWrappers_eq, (pollBatch_wrappers _ _ _).1,
      (pollBatch_wrappers _ _ _).2, List.map_nil]
    constructor
    · intro root o hw
      left
      have hh := hdrain root o hw
      rw (config := { transparency := .default }) [← he] at hh
      unfold Model.Run.dutyStep at hh
      rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
            (.poll t))
            from hsel)] at hh
      exact hh
    · apply (pendingReady_iff _ []).mpr
      intro i o hi
      simp only [List.getElem?_nil] at hi
      cases hi
  · exact candidate_canonical S epochOf rho hn v nd (.poll t)

end Consensus.Goldilocks.Dynasty.Simulation

end
