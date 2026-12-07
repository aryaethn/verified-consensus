module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedActions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDelivery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEngine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineState

public section

/-! # Signing sources in the native dynasty cut history

Each signing cut immediately follows the AC source update that supplied its
target. The two cuts share a clock and an FG prestate, including through
delivery traversal, duty folds and restarts. No stock block replay is used.
-/

namespace Consensus.Goldilocks.Dynasty.Node

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- Source updates and signing cuts remain adjacent in a native cut list. -/
inductive SignLaws (encode : A.Payload → Nat) (self : Fin P.n) (t : Time) :
    NodeState A R → List (Cut A) → Prop
  | nil (st) : SignLaws encode self t st []
  | other (st) (c : Cut A) (cs)
      (not_sign : ∀ C signed, c ≠ .fg (.attest C signed))
      (tail : SignLaws encode self t (cutPost encode self t st c) cs) :
      SignLaws encode self t st (c :: cs)
  | source (st) (l : ACLabel A) (C : A.Blk) (signed : Option (FG.Att P.n)) (cs)
      (call : l.call = .toFG)
      (target : (A.toFG st.ac l.frame t).2 = some C)
      (tail : SignLaws encode self t
        (cutPost encode self t (cutPost encode self t st (.ac l))
          (.fg (.attest C signed))) cs) :
      SignLaws encode self t st (.ac l :: .fg (.attest C signed) :: cs)

theorem signLaws_append (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs ds : List (Cut A))
    (hc : SignLaws encode self t st cs)
    (hd : SignLaws encode self t (cs.foldl (cutPost encode self t) st) ds) :
    SignLaws encode self t st (cs ++ ds) := by
  induction hc with
  | nil => exact hd
  | other st c cs hn _ ih => exact .other _ _ _ hn (ih hd)
  | source st l C signed cs hcall htarget _ ih =>
    exact .source _ _ _ _ _ hcall htarget (ih hd)

theorem signLaws_of_noSign (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs : List (Cut A))
    (h : ∀ C signed, .fg (.attest C signed) ∉ cs) : SignLaws encode self t st cs := by
  induction cs generalizing st with
  | nil => exact .nil _
  | cons c cs ih =>
    refine .other _ _ _ ?_ (ih _ ?_)
    · intro C signed he
      exact h C signed (by simp [he])
    · intro C signed hm
      exact h C signed (List.mem_cons_of_mem _ hm)

theorem signLaws_source_prev (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs : List (Cut A)) (h : SignLaws encode self t st cs)
    (k : Nat) (C : A.Blk) (signed : Option (FG.Att P.n))
    (hk : cs[k]? = some (.fg (.attest C signed))) :
    ∃ j, k = j + 1 ∧ ∃ l : ACLabel A, cs[j]? = some (.ac l) ∧ l.call = .toFG ∧
      (A.toFG ((cs.take j).foldl (cutPost encode self t) st).ac l.frame t).2 = some C ∧
      ((cs.take k).foldl (cutPost encode self t) st).fg =
        ((cs.take j).foldl (cutPost encode self t) st).fg := by
  induction h generalizing k with
  | nil => simp at hk
  | other st c cs hn tail ih =>
    cases k with
    | zero =>
      have he := Option.some.inj hk
      exact (hn C signed he).elim
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      obtain ⟨j, hj, l, hl, hcall, ht, hfg⟩ := ih k hk
      refine ⟨j + 1, by omega, l, hl, hcall, ?_, ?_⟩
      · simpa only [List.take_succ_cons, List.foldl_cons] using ht
      · simpa only [List.take_succ_cons, List.foldl_cons, Nat.succ_eq_add_one] using hfg
  | source st l C' signed' cs hcall htarget tail ih =>
    cases k with
    | zero => cases hk
    | succ k =>
      cases k with
      | zero =>
        have he : C' = C ∧ signed' = signed := by
          simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Cut.fg.injEq, FGLabel.attest.injEq] using hk
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨0, rfl, l, rfl, hcall, htarget, ?_⟩
        simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          cutPost_ac]
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        obtain ⟨j, hj, l', hl, hc, ht, hf⟩ := ih k hk
        refine ⟨j + 2, by omega, l', hl, hc, ?_, ?_⟩
        · simpa only [List.take_succ_cons, List.foldl_cons, Nat.succ_eq_add_one,
            Nat.add_assoc] using ht
        · simpa only [List.take_succ_cons, List.foldl_cons, Nat.succ_eq_add_one,
            Nat.add_assoc] using hf

end Consensus.Goldilocks.Dynasty.Node

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private def NoSign (cs : List (Cut (goldilocksNode sp))) : Prop :=
  ∀ C signed, .fg (.attest C signed) ∉ cs

private theorem noSign_append {cs ds : List (Cut (goldilocksNode sp))}
    (hc : NoSign cs) (hd : NoSign ds) : NoSign (cs ++ ds) := by
  intro C signed
  simpa only [List.mem_append, not_or] using And.intro (hc C signed) (hd C signed)

private theorem noSign_onBlock (st : NodeState (goldilocksNode sp) R)
    (self : Fin sp.n) (t : Time) (b : (goldilocksNode sp).Blk) :
    NoSign (Node.onBlock AsChainShape.encodeAC self st t b).2 := by
  intro C signed
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st b with
    h | h | ⟨fg, _, _, h⟩ <;> rw [h] <;> simp [Node.acCall]

private theorem noSign_recordBlockCuts (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    NoSign (recordBlockCuts st k h hs) := by
  rw [recordBlockCuts_eq]
  split
  · exact noSign_onBlock _ _ _ _
  · intro C signed; simp

private theorem noSign_recordOwnCuts (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    NoSign (recordOwnCuts st o hs) := by
  rw [recordOwnCuts_eq]
  split
  · exact noSign_recordBlockCuts _ _ _ _
  · intro C signed; simp

private theorem noSign_processOneCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : NoSign (processOneCuts io hs st o) := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none _ _ _ _ he]; intro C signed; simp
  | some e =>
    cases e with
    | block b => rw [processOneCuts_block _ _ _ _ _ he]; exact noSign_onBlock _ _ _ _
    | message m =>
      rw [processOneCuts_message _ _ _ _ _ he]
      intro C signed
      simp [Node.onMessage, Node.acCall]
    | attestation a =>
      rw [processOneCuts_attestation _ _ _ _ _ he]
      intro C signed
      simp [Node.onAttestation]
    | tick x due => rw [processOneCuts_tick _ _ _ _ _ _ he]; intro C signed; simp
    | restart => rw [processOneCuts_restart _ _ _ _ he]; intro C signed; simp

mutual
private theorem noSign_visitCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : NoSign (visitCuts io hs st o) := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [visitCuts_mk]
    dsimp only
    split
    · exact noSign_processOneCuts _ _ _ _
    · exact noSign_append (noSign_processOneCuts _ _ _ _)
        (noSign_visitListCuts _ _ _ cs)

private theorem noSign_visitListCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) : NoSign (visitListCuts io hs st os) := by
  cases os with
  | nil => rw [visitListCuts_nil]; intro C signed; simp
  | cons o os =>
    rw [visitListCuts_cons]
    exact noSign_append (noSign_visitCuts _ _ _ o) (noSign_visitListCuts _ _ _ os)
end

theorem signLaws_admissionCuts (as : List (FG.Att sp.n))
    (st : NodeState (goldilocksNode sp) R) (self : Fin sp.n) (t : Time) :
    Node.SignLaws AsChainShape.encodeAC self t st (admissionCuts as) := by
  induction as generalizing st with
  | nil => rw [admissionCuts_nil]; exact .nil _
  | cons a as ih =>
    rw [admissionCuts_cons]
    exact .other _ _ _ (by intros; simp) (ih _)

theorem signLaws_updateCuts (st : AsChainShape.State sp R binding) :
    Node.SignLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (updateCuts st) := by
  classical
  rw [updateCuts_eq]
  dsimp only
  cases he : AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now with
  | mk ac target =>
    cases target with
    | none =>
      simp only [List.append_nil]
      exact .other _ _ _ (by intros; simp) (.nil _)
    | some C =>
      simp only [List.cons_append, List.nil_append]
      unfold Node.attest
      split
      · refine .source st.node ⟨.toFG, st.node.fg.toStore.toFrame, []⟩ C none [] rfl ?_ (.nil _)
        exact congrArg Prod.snd he
      · refine .source st.node ⟨.toFG, st.node.fg.toStore.toFrame, []⟩ C _ [] rfl ?_ (.nil _)
        exact congrArg Prod.snd he

theorem signLaws_updateAdmissions (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    Node.SignLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (updateAdmissions release st) := by
  classical
  rw [updateAdmissions_eq]
  dsimp only
  split
  · exact .nil _
  · split
    · exact .nil _
    · split
      · exact .other _ _ _ (by intros; simp) (.nil _)
      · exact .nil _

theorem signLaws_pollCuts (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    Node.SignLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (pollCuts release st) := by
  classical
  rw [pollCuts_eq]
  apply Node.signLaws_append
  · split
    · exact signLaws_admissionCuts _ _ _ _
    · exact .nil _
  · rw [foldl_flushCuts]
    have hid := afterFlush_identity release st
    have hk := congrArg Prod.fst hid
    have ht := congrArg Prod.snd hid
    dsimp only at hk ht
    dsimp only
    split
    · rw [← hk, ← ht]
      apply Node.signLaws_append
      · exact signLaws_updateCuts _
      · apply Node.signLaws_of_noSign
        intro C signed
        rw [updateAdmissions_eq]
        dsimp only
        split
        · simp
        · split
          · simp
          · split <;> simp
    · exact .nil _

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem noSign_releaseCuts (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (cs : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object) :
    NoSign (releaseCuts S P rho hn k nd cs) := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil]; intro C signed; simp
  | cons c cs ih =>
    rw [releaseCuts_cons]
    split
    · exact noSign_append (noSign_recordOwnCuts _ _ _) (ih _)
    · exact ih _

omit [DecidableEq V] in
theorem signLaws_actCuts
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    Node.SignLaws AsChainShape.encodeAC (st.1 hn).envelope.self (st.1 hn).envelope.now
      (st.1 hn).node (actCuts S P hn st d) := by
  classical
  cases d with
  | act s k => rw [actCuts_act]; exact .nil _
  | propose s hs =>
    rw [actCuts_propose, proposalCuts_eq]
    exact .other _ _ _ (by intros; simp) (.nil _)
  | pollPropose t =>
    rw [actCuts_pollPropose, tickCuts_eq]
    split
    · exact .other _ _ _ (by intros; simp [Node.acCall]) (.nil _)
    · exact .nil _
  | poll t => rw [actCuts_poll]; exact signLaws_pollCuts _ _

omit [DecidableEq V] in
theorem signLaws_dutyCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    Node.SignLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutyCuts S P rho hn v nd d) := by
  classical
  rw [dutyCuts_eq]
  split
  · apply Node.signLaws_append
    · exact signLaws_actCuts S P hn nd.st d
    · apply Node.signLaws_of_noSign
      exact noSign_releaseCuts S P rho hn _ _ _
  · exact .nil _

omit [DecidableEq V] in
private theorem action_identity
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    let post :=
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act st d).1.1 hn
    (post.envelope.self, post.envelope.now) =
      ((st.1 hn).envelope.self, (st.1 hn).envelope.now) := by
  cases d with
  | act s k => rfl
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_identity _ _ _ s
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact nodeTick_identity _ _ _
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_identity _ _ (t : Time)

omit [DecidableEq V] in
private theorem dutyStep_identity (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    let post := (rho.dutyStep v nd d).1.st.1 hn
    (post.envelope.self, post.envelope.now) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now) := by
  classical
  unfold Model.Run.dutyStep
  split
  · apply Model.releaseAll_invariant
      (P := protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
      (fun st => ((st.1 hn).envelope.self, (st.1 hn).envelope.now) =
        ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now))
      rho.hash (rho.ownKey v)
    · intro st o hs _ h
      exact (recordOwn_identity (st.1 hn) o hs).trans h
    · exact action_identity S P hn nd.st d
  · rfl

omit [DecidableEq V] in
theorem signLaws_dutiesCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    Node.SignLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutiesCuts S P rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil]; exact .nil _
  | cons d ds ih =>
    rw [dutiesCuts_cons]
    apply Node.signLaws_append
    · exact signLaws_dutyCuts S P rho hn _ _ _
    · rw [foldl_dutyCuts]
      have h := dutyStep_identity S P rho hn v nd d
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using ih (rho.dutyStep v nd d).1

omit [DecidableEq V] in
theorem signLaws_dutiesGossipCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    Node.SignLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutiesGossipCuts S P rho hn v t nd ds) := by
  rw [dutiesGossipCuts_eq]
  apply Node.signLaws_append
  · exact signLaws_dutiesCuts S P rho hn _ _ _
  · exact Node.signLaws_of_noSign _ _ _ _ _ (noSign_releaseCuts S P rho hn _ _ _)

omit [DecidableEq V] in
theorem signLaws_engineTickCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) :
    Node.SignLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self t
      (nd.st.1 hn).node (engineTickCuts S P rho hn v t nd) := by
  rw [engineTickCuts_eq]
  split
  · exact signLaws_dutiesGossipCuts S P rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock nd.st t
        (Model.mempool rho.inbox v t), nd.seen⟩ _
  · exact .nil _

omit [DecidableEq V] in
theorem signLaws_engineDeliveryCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object) :
    Node.SignLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (engineDeliveryCuts S P rho hn v t nd o) := by
  rw [engineDeliveryCuts_eq]
  apply Node.signLaws_append
  · exact Node.signLaws_of_noSign _ _ _ _ _ (noSign_visitCuts _ _ _ _)
  · rw [foldl_processCuts (nd.st.1 hn) o (Model.digests rho.hash o)]
    have h := process_identity (nd.st.1 hn) o (Model.digests rho.hash o)
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    have hr :
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process nd.st o
        (Model.digests rho.hash o)).1 hn) =
        AsChainShape.process (nd.st.1 hn) o (Model.digests rho.hash o) := by rfl
    simpa only [hr, hk, ht] using signLaws_dutiesGossipCuts S P rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process nd.st o
        (Model.digests rho.hash o), nd.seen ++ [o]⟩ _

theorem signLaws_engineEventCuts (v : V)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v) :
    Node.SignLaws AsChainShape.encodeAC (rho.ownKey v)
      (engineEventClock S P hn v w e) ((w v).st.1 hn).node
      (engineEventCuts S P rho hn v w e) := by
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_tick, engineEventClock_tick, ite_true]
      rw [← hkey]
      exact signLaws_engineTickCuts S P rho hn v t (w v)
    · simp only [engineEventCuts_tick, he, ite_false]; exact .nil _
  | deliver u o t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_deliver, engineEventClock_deliver, ite_true]
      rw [← hkey]
      exact signLaws_engineDeliveryCuts S P rho hn v t (w v) o
    · simp only [engineEventCuts_deliver, he, ite_false]; exact .nil _
  | restart u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_restart, engineEventClock_restart, ite_true, restartCuts_eq]
      apply Node.signLaws_of_noSign
      intro C signed
      simp [Node.restart, Node.acCall]
    · simp only [engineEventCuts_restart, he, ite_false]; exact .nil _

theorem timedMicroState_sign_source (v : V) (i k : Nat) (t : Time)
    (C : (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (signed : Option (FG.Att (Fintype.card V)))
    (hc : (timedCutsAt S P rho hn v i)[k]? = some (t, .fg (.attest C signed))) :
    ∃ j, k = j + 1 ∧ ∃ l : ACLabel (goldilocksNode (S.params (pubOf E) hn)),
      (timedCutsAt S P rho hn v i)[j]? = some (t, .ac l) ∧ l.call = .toFG ∧
      ((goldilocksNode (S.params (pubOf E) hn)).toFG
        (timedMicroState S P rho hn v i j).ac l.frame t).2 = some C ∧
      (timedMicroState S P rho hn v i k).fg =
        (timedMicroState S P rho hn v i j).fg := by
  cases he : rho.events[i]? with
  | none => rw [timedCutsAt_none S P rho hn v he] at hc; contradiction
  | some e =>
    rw [timedCutsAt_eq S P rho hn v he, List.getElem?_map] at hc
    cases hg : (engineEventCuts S P rho hn v (rho.stateBefore i) e)[k]? with
    | none => simp only [hg, Option.map_none] at hc; contradiction
    | some c =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨ht, rfl⟩ := hc
      subst t
      obtain ⟨j, hj, l, hl, hcall, htarget, hfg⟩ := Node.signLaws_source_prev
        AsChainShape.encodeAC (rho.ownKey v)
        (engineEventClock S P hn v (rho.stateBefore i) e)
        ((rho.stateBefore i v).st.1 hn).node _
        (signLaws_engineEventCuts S P rho hn v (rho.stateBefore i) e
          (self_eq_ownKey S P rho hn v i)) k C signed hg
      refine ⟨j, hj, l, ?_, hcall, ?_, ?_⟩
      · simp only [timedCutsAt_eq S P rho hn v he, List.getElem?_map, hl, Option.map_some]
      · simpa only [timedMicroState_eq, timedCutsAt_eq S P rho hn v he,
          ← List.map_take, List.foldl_map, timedNativeState_eq, stateAt] using htarget
      · simpa only [timedMicroState_eq, timedCutsAt_eq S P rho hn v he,
          ← List.map_take, List.foldl_map, timedNativeState_eq, stateAt] using hfg

theorem nativeTrace_sign_source (y : Fin (Fintype.card V)) (k : Nat)
    (C : (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (signed : Option (FG.Att (Fintype.card V)))
    (hc : (nativeTrace S P rho hn).CallAt y k (.fg (.attest C signed))) :
    ∃ j, k = j + 1 ∧ ∃ l : ACLabel (goldilocksNode (S.params (pubOf E) hn)),
      (nativeTrace S P rho hn).CallAt y j (.ac l) ∧ l.call = .toFG ∧
      (nativeTrace S P rho hn).time j = (nativeTrace S P rho hn).time k ∧
      ((goldilocksNode (S.params (pubOf E) hn)).toFG
        ((nativeTrace S P rho hn).state y j).ac l.frame
        ((nativeTrace S P rho hn).time j)).2 = some C ∧
      ((nativeTrace S P rho hn).state y k).fg =
        ((nativeTrace S P rho hn).state y j).fg := by
  obtain ⟨i, q, e, he, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hc.2
  have ht := nativeTrace_at S P rho hn he hg
  obtain ⟨j, hj, l, hl, hcall, htarget, hfg⟩ :=
    timedMicroState_sign_source S P rho hn e.node i q _ C signed hg
  have hp := nativeTrace_at S P rho hn he hl
  have hy : y = rho.ownKey e.node := hc.1.symm.trans hnode
  have hq := (List.getElem?_eq_some_iff.mp hg).1
  have hlt := (List.getElem?_eq_some_iff.mp hl).1
  refine ⟨nativeCutMap S P rho hn i + j, by omega, l, ⟨hp.1.trans hy.symm,
    hp.2.2.2.2.1⟩, hcall, ?_, ?_, ?_⟩
  · rw [hp.2.1, hk, ht.2.1]
  · rw [hy, nativeTrace_state_at S P rho hn he hlt.le, hp.2.1]
    exact htarget
  · rw [hy, hk, nativeTrace_state_at S P rho hn he hq.le,
      nativeTrace_state_at S P rho hn he hlt.le]
    exact hfg

/-- Forgetting dynasty bookkeeping preserves the actual signing source. -/
theorem nativeTrace_attestSources
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (ht : ∀ k, tr.time k = (nativeTrace S P rho hn).time k)
    (hc : ∀ y k c, tr.CallAt y k c ↔ (nativeTrace S P rho hn).CallAt y k c)
    (hs : ∀ y k, tr.state y k = project ((nativeTrace S P rho hn).state y k))
    (H : Set (Fin (Fintype.card V))) : Compose.AttestSources H tr := by
  rw [Compose.attestSources_iff]
  intro y _ k C a hcall
  obtain ⟨j, hj, l, hl, hcall, htime, htarget, hfg⟩ :=
    nativeTrace_sign_source S P rho hn y k C (some a) ((hc y k _).mp hcall)
  refine ⟨j, hj, l, (hc y j _).mpr hl, hcall, ?_, ?_, ?_⟩
  · rw [ht, ht]; exact htime
  · rw [hs, project_eq, ht]; exact htarget
  · rw [hs, hs, project_eq, project_eq]
    exact congrArg (fun fg => fg.toStore) hfg

omit [DecidableEq V] in
/-- A successful signature in an actual duty can only come from its poll
action, never from recording one of the duty's released candidates. -/
theorem dutyCuts_signed_poll_origin (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty)
    {B : Blk (S.params (pubOf E) hn)} {a : FG.Att (Fintype.card V)}
    (hc : .fg (.attest B (some a)) ∈ dutyCuts S P rho hn v nd d) :
    ∃ n, d = .poll n ∧ rho.ownKey v ∈ rho.sel .poll ∧
      .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E)) (nd.st.1 hn) := by
  rw [dutyCuts_eq] at hc
  split at hc
  · rename_i hsel
    rcases List.mem_append.mp hc with hc | hc
    · cases d with
      | poll n => rw [actCuts_poll] at hc; exact ⟨n, rfl, hsel, hc⟩
      | act s k => rw [actCuts_act] at hc; cases hc
      | propose s hs => rw [actCuts_propose, proposalCuts_eq] at hc; simp at hc
      | pollPropose t =>
        rw [actCuts_pollPropose, tickCuts_eq] at hc
        split at hc <;> simp [Node.acCall] at hc
    · exact (noSign_releaseCuts S P rho hn _ _ _ B (some a) hc).elim
  · cases hc

omit [DecidableEq V] in
/-- Duty-fold provenance retains the exact prefix state that performed the
successful signing poll; an arbitrary position in the fold is covered. -/
theorem dutiesCuts_signed_poll_origin (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty)
    {B : Blk (S.params (pubOf E) hn)} {a : FG.Att (Fintype.card V)}
    (hc : .fg (.attest B (some a)) ∈ dutiesCuts S P rho hn v nd ds) :
    ∃ pre post n, ds = pre ++ .poll n :: post ∧
      rho.ownKey v ∈ rho.sel .poll ∧
      .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E))
        ((rho.runDuties v nd pre).1.st.1 hn) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil] at hc; cases hc
  | cons d ds ih =>
    rw [dutiesCuts_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨n, rfl, hsel, hpoll⟩ := dutyCuts_signed_poll_origin S P rho hn v nd d hc
      exact ⟨[], ds, n, rfl, hsel, hpoll⟩
    · obtain ⟨pre, post, n, he, hsel, hpoll⟩ := ih _ hc
      refine ⟨d :: pre, post, n, by rw [he]; rfl, hsel, ?_⟩
      simpa only [rho.runDuties_cons] using hpoll

omit [DecidableEq V] in
/-- Final gossip cannot create a signature, so the exact signing prefix
also survives the complete duty-and-gossip fold. -/
theorem dutiesGossipCuts_signed_poll_origin (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty)
    {B : Blk (S.params (pubOf E) hn)} {a : FG.Att (Fintype.card V)}
    (hc : .fg (.attest B (some a)) ∈ dutiesGossipCuts S P rho hn v t nd ds) :
    ∃ pre post n, ds = pre ++ .poll n :: post ∧
      rho.ownKey v ∈ rho.sel .poll ∧
      .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E))
        ((rho.runDuties v nd pre).1.st.1 hn) := by
  rw [dutiesGossipCuts_eq] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact dutiesCuts_signed_poll_origin S P rho hn v nd ds hc
  · exact (noSign_releaseCuts S P rho hn _ _ _ B (some a) hc).elim

/-- Any signing cut of an actual tick identifies its scheduled polling
duty and the exact clocked engine state at that duty's prefix. -/
theorem tick_signed_poll_origin {v : V} {i : Nat} {t τ : Time}
    (he : rho.events[i]? = some (.tick v t))
    {B : Blk (S.params (pubOf E) hn)} {a : FG.Att (Fintype.card V)}
    (hc : (τ, .fg (.attest B (some a))) ∈ timedCutsAt S P rho hn v i) :
    ∃ pre post n,
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).duties t =
        pre ++ .poll n :: post ∧
      rho.ownKey v ∈ rho.sel .poll ∧
      .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E))
        ((rho.runDuties v
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
            (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
            (rho.stateBefore i v).seen⟩ pre).1.st.1 hn) := by
  rw [timedCutsAt_tick S P rho hn v i t he] at hc
  obtain ⟨c, hc, heq⟩ := List.mem_map.mp hc
  cases (Prod.mk.inj heq).2
  rw [engineTickCuts_eq] at hc
  split at hc
  · exact dutiesGossipCuts_signed_poll_origin S P rho hn v t _ _ hc
  · cases hc

/-- Delivery traversal never signs. Any signing cut in a delivery event
comes from the scheduled poll after the exact recursive receipt state. -/
theorem delivery_signed_poll_origin (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t τ : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    {B : Blk (S.params (pubOf E) hn)} {a : FG.Att (Fintype.card V)}
    (hc : (τ, .fg (.attest B (some a))) ∈ timedCutsAt S P rho hn v i) :
    rho.ownKey v ∈ rho.sel .poll ∧
      .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E))
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process
          (rho.stateBefore i v).st o (Model.digests rho.hash o)).1 hn) := by
  rw [timedCutsAt_deliver S P rho hn v i t o he] at hc
  obtain ⟨c, hc, heq⟩ := List.mem_map.mp hc
  cases (Prod.mk.inj heq).2
  rcases List.mem_append.mp hc with hc | hc
  · exact (noSign_visitCuts _ _ _ _ B (some a) hc).elim
  · obtain ⟨pre, post, n, hds, hsel, hpoll⟩ :=
      dutiesGossipCuts_signed_poll_origin S P rho hn v t _ _ hc
    rw
        [show (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).deliverDuties
        t =
      [.poll t.toNat] from Goldilocks.Simulation.deliverDuties_eq S t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1] at hds
    cases pre with
    | nil => exact ⟨hsel, hpoll⟩
    | cons d pre =>
      have hlen := congrArg List.length hds
      change 1 = (d :: pre ++ .poll n :: post).length at hlen
      have hlong : 2 ≤ (d :: pre ++ .poll n :: post).length := by
        rw (config := { transparency := .default })
          [List.length_append, List.length_cons, List.length_cons]
        omega
      omega

end Consensus.Goldilocks.Dynasty.Simulation

end
