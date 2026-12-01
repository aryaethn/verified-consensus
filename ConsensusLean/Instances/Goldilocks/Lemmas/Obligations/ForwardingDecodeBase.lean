module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ForwardingInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.HandlerCuts

public section

/-! # Forwarding decoder correspondence: state invariants

The held-block correspondence of decoded durable wrappers (`WrappersHeld`) and its preservation,
together with `WrappersDecoded`, by every engine state transition. Their consequences along a run
(every engine state of a node satisfies both, and every acceptance has a decoded forwarding
publication) are in `Obligations/ForwardingChain`, with the fault-model facts as premises.
-/

namespace Consensus.Goldilocks.Obligations
open AsChainShape Simulation

open Shape Blocks
open Consensus.Model

variable {binding : VoteBinding}

/-- Every successfully decoded durable wrapper names the block actually held at its map key.
Existence of a decoding is supplied separately by `WrappersDecoded`. -/
structure WrappersHeld {sp : AC.ACParams}
    (tables : Wire sp.n binding → List (Header Info × Nat)) (st : State sp binding) : Prop where
  held : ∀ root o t p B, st.wrappers root = some o →
    decodeForward sp (tables o) o = some (st.self, t, p, B) →
      st.node.fg.blocks root = some B

/-- Empty wrapper maps have no correspondence obligations. -/
theorem wrappersHeld_empty {sp : AC.ACParams}
    (tables : Wire sp.n binding → List (Header Info × Nat)) (st : State sp binding)
    (hm : ∀ root, st.wrappers root = none) : WrappersHeld tables st := by
  constructor
  intro root o t p B ho _
  rw [hm root] at ho
  cases ho

/-- State transitions which leave both maps unchanged preserve their correspondence. -/
theorem WrappersHeld.preserve {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} {st st' : State sp binding}
    (h : WrappersHeld tables st) (hs : st'.self = st.self)
    (hw : st'.wrappers = st.wrappers) (hb : st'.node.fg.blocks = st.node.fg.blocks) :
    WrappersHeld tables st' := by
  constructor
  intro root o t p B ho hd
  rw [hw] at ho
  rw [hs] at hd
  rw [hb]
  exact h.held root o t p B ho hd

/-- Synchronized insertion of an accepted block and its decoded wrapper preserves
correspondence, including all other roots. No hash-injectivity assumption is needed. -/
theorem WrappersHeld.insert {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} {st st' : State sp binding}
    (h : WrappersHeld tables st) (B : Blk sp) (o : Wire sp.n binding) (t : Time)
    (p : Option (Wire sp.n binding)) (hs : st'.self = st.self)
    (hw : st'.wrappers = Function.update st.wrappers B.root (some o))
    (hb : st'.node.fg.blocks = Function.update st.node.fg.blocks B.root (some B))
    (hd : decodeForward sp (tables o) o = some (st.self, t, p, B)) :
    WrappersHeld tables st' := by
  constructor
  intro root q u parent A hq hdec
  rw [hw] at hq
  rw [hs] at hdec
  rw [hb]
  by_cases hr : root = B.root
  · subst root
    simp only [Function.update_self, Option.some.injEq] at hq
    subst q
    have he := Option.some.inj (hd.symm.trans hdec)
    have hBA : B = A := congrArg (fun z => z.2.2.2) he
    simp only [Function.update_self, hBA]
  · rw [Function.update_of_ne hr] at hq ⊢
    exact h.held root q u parent A hq hdec

/-- The selected decoded parent is strictly earlier in slot than an accepted child.
The actual held-block correspondence, not equality of roots alone, supplies this fact. -/
private theorem WrappersHeld.parent_slot_lt {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} {st : State sp binding}
    (h : WrappersHeld tables st)
    (hreach : st.node.fg.Reachable (goldilocksNode sp).genesisPayload)
    (B : Blk sp) (fg' : Store sp.toParams (AC.Payload sp.n))
    (haccept : st.node.fg.onBlock B = some fg')
    (root : Nat) (hr : B.parent = some root)
    (parent : Wire sp.n binding) (pt : Time) (pp : Option (Wire sp.n binding)) (A : Blk sp)
    (hp : st.wrappers root = some parent)
    (hd : decodeForward sp (tables parent) parent = some (st.self, pt, pp, A)) :
    A.slot < B.slot := by
  have hheld := h.held root parent pt pp A hp hd
  have hroot := hreach.blocks_root hheld
  have hA : A ∈ st.node.fg.tree := by
    change st.node.fg.blocks A.root = some A
    rwa [hroot]
  have hreach' := hreach.tail (Or.inl ⟨B, haccept⟩)
  have htree := (Store.tree_grows sp.toParams _ _ _ hreach).1 B fg' haccept
  have hA' : A ∈ fg'.tree := by rw [htree]; exact Set.mem_insert_of_mem _ hA
  have hB' : B ∈ fg'.tree := by rw [htree]; exact Set.mem_insert _ _
  exact (Store.accepted_tree sp.toParams _ _ _ hreach').2.1.2 A hA' B hB'
    (hr.trans (congrArg some hroot.symm))

/-- The actual accepting handler updates held blocks and durable wrappers together.
The selected wrapper's decoding is supplied by the decoder preservation proof. -/
theorem WrappersHeld.accept {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} {st : State sp binding}
    (h : WrappersHeld tables st) (B : Blk sp) (root : Nat) (p : Option (Wire sp.n binding))
    (hr : B.parent = some root)
    (hp : (if root = sp.genesisRoot then some none else
      (st.wrappers root).map some) = some p)
    (ha : .fg (.block B true) ∈ (Node.onBlock st.self st.node st.now B).2)
    (hd : decodeForward sp (tables (forwardObj sp st.self st.now p B))
      (forwardObj sp st.self st.now p B) = some (st.self, st.now, p, B)) :
    WrappersHeld tables (apply st none (Node.onBlock st.self st.node st.now B)) := by
  unfold Node.onBlock at ha ⊢
  split at ha
  · simp at ha
  · rename_i ht
    simp only [ht, ↓reduceIte]
    split at ha
    · simp at ha
    · rename_i fg' hfg
      rw [hfg]
      have hb : fg'.blocks = Function.update st.node.fg.blocks B.root (some B) := by
        obtain ⟨r, σ, _, _, _, _, _, hstore⟩ := Store.onBlock_eq_some hfg
        rw [hstore]
        obtain ⟨atts, he⟩ := Store.addAtts_eq _ B.fgPayload
        rw [he]
        exact (Store.updateFinality_spec _ σ).1
      apply h.insert B (forwardObj sp st.self st.now p B) st.now p
      · exact apply_self _ _ _
      · exact (queueAccepted_of_parent st B root p hr hp).1
      · exact hb
      · exact hd

/-- Accepted children cannot be stamped before their slot starts. -/
theorem accepted_slotTime_le {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp)
    (ht : 0 ≤ st.now)
    (ha : .fg (.block B true) ∈ (Node.onBlock st.self st.node st.now B).2) :
    sp.toParams.slotTime B.slot ≤ st.now := by
  have hs : B.slot ≤ sp.toParams.slotOf st.now := by
    exact (Node.mem_onBlock_accepted st.self st.node st.now B ha).1
  exact (sp.toParams.slotTime_strictMono.monotone hs).trans
    (Nat.findGreatest_spec (P := fun s => sp.toParams.slotTime s ≤ st.now)
      (Nat.zero_le _) (by rw [sp.toParams.slotTime_zero]; exact ht))

/-- An accepting block handler queues a decoded wrapper from the actual held parent.
Only child wire validity and time bounds remain local inputs; parent slot order follows
from the reachable FG store and durable-map correspondence. -/
private theorem decoded_acceptance_enqueue {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hdec : WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hheld : WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hcover : WrappersCover st)
    (hreach : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (B : Blk (S.params (pubOf E) hn))
    (ha : .fg (.block B true) ∈ (Node.onBlock st.self st.node st.now B).2)
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B)
    (ht : 0 ≤ st.now) :
    WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash)
      (queueAccepted st B) := by
  obtain ⟨root, p, hr, hp, _, _⟩ := onBlock_queues_acceptance_parent st B hcover ha
  have hfg : ∃ fg', st.node.fg.onBlock B = some fg' := by
    obtain ⟨_, fg', hf, _⟩ := Node.mem_onBlock_accepted st.self st.node st.now B ha
    exact ⟨fg', hf⟩
  obtain ⟨fg', hfg⟩ := hfg
  exact hdec.engine_enqueue S rho hn st B root p hr hp hb ht
    (accepted_slotTime_le st B ht ha)
    (fun parent pt pp A hp hd => hheld.parent_slot_lt hreach B fg' hfg root hr
      parent pt pp A hp hd)

/-- Transfer the queue decoder invariant to the full accepting handler state. -/
theorem _root_.Consensus.Goldilocks.Simulation.WrappersDecoded.accept {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding) (B : Blk sp)
    (h : WrappersDecoded tables (queueAccepted st B))
    (hcover : WrappersCover st)
    (ha : .fg (.block B true) ∈ (Node.onBlock st.self st.node st.now B).2) :
    WrappersDecoded tables (apply st none (Node.onBlock st.self st.node st.now B)) := by
  obtain ⟨root, p, hr, hp, hm, hq⟩ := onBlock_queues_acceptance_parent st B hcover ha
  have hs : (queueAccepted st B).self = st.self := by simp [queueAccepted, hr, hp]
  exact h.mono ((apply_self _ _ _).trans hs.symm)
    (hm.trans (queueAccepted_of_parent st B root p hr hp).1.symm)
    (hq.trans (queueAccepted_of_parent st B root p hr hp).2.symm)
    (by rw [apply_now, queueAccepted_now])

/-- A canonical child decoded during a receipt also decodes under its own digest table.
This discharges child wire validity for delivery acceptances without any payload premise. -/
private theorem received_child_decodes {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (receipt o : Wire (Fintype.card V) S.vote) (B : Blk (S.params (pubOf E) hn))
    (hc : Obj.Contains receipt o)
    (hd : decodeBlock (S.params (pubOf E) hn) (digests rho.hash receipt) o = some B) :
    decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B := by
  obtain rfl := eq_blockObj_of_decodeBlock hd
  apply decodeBlock_transport hd
  exact (rootOf_digests_blockObj S rho hn B).trans
    (rootOf_digests_of_mem S rho _ _ (List.mem_filterMap.mpr ⟨_, hc, rfl⟩)).symm

/-- Own proposals obtain wire validity from reachable node execution, rather than from
a receipt guard (which own-block recording does not run). From an AC start `s₀` up to the vote
permission. -/
theorem own_proposal_decodes {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (proposer : Nat → Fin (Fintype.card V)) (self : Fin (Fintype.card V))
    (cfg cfg' : Node.Config (goldilocksNode (S.params (pubOf E) hn)))
    (t : Time) (x : Nat)
    (hg : ((S.params (pubOf E) hn).toParams.genesisBlock
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload).RootOk (digestOf S rho))
    {s₀ : (goldilocksNode (S.params (pubOf E) hn)).State}
    (hr : Node.Reachable proposer (digestOf S rho) self cfg s₀)
    (h₀ : AC.VoteStart (S.params (pubOf E) hn).genesisRoot s₀)
    {fgDue : Bool}
    (hs : Node.Step proposer (digestOf S rho) self cfg (.tick x fgDue) t cfg')
    (hp : Node.Proposes (P := (S.params (pubOf E) hn).toParams) proposer self t) :
    let r := Node.acProposal
      (Node.tickStep proposer (digestOf S rho) self cfg.st t x .acTick).1 t
    ∀ d p, r.2.2 = some (d, p) →
      let B := Node.mkBlock (digestOf S rho) self r.1.fg t x d.head p
      decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
        (blockObj _ B) = some B := by
  dsimp only
  intro d p hdp
  have h := Compose.honest_block_accepted_from
    (A := goldilocksNode (S.params (pubOf E) hn)) proposer (digestOf S rho) self (s₀ := s₀)
    (Compose.requirements_from _ h₀) hg cfg cfg' t x fgDue hr hs hp d p hdp
  exact canonical_block_decodes S rho hn _ (by simp only [Node.mkBlock, ne_eq,
      reduceCtorEq, not_false_eq_true]) h.2.2.2.2.2.1
    (fun a ha => (h.2.2.2.1 a ha).1) h.2.2.2.2.1

/-- Acceptance preserves both decoder inventory and held-block correspondence together. -/
private theorem decoded_held_accept {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hh : WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hc : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (B : Blk (S.params (pubOf E) hn))
    (ha : .fg (.block B true) ∈ (Node.onBlock st.self st.node st.now B).2)
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B) (ht : 0 ≤ st.now) :
    let st' := apply st none (Node.onBlock st.self st.node st.now B)
    WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' ∧
    WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' := by
  have hq := decoded_acceptance_enqueue S rho hn st hd hh hc hr B ha hb ht
  refine ⟨hq.accept st B hc ha, ?_⟩
  obtain ⟨root, p, hpar, hp, _, _⟩ := onBlock_queues_acceptance_parent st B hc ha
  have hm := (queueAccepted_of_parent st B root p hpar hp).1
  obtain ⟨u, q, C, hdec, _, _⟩ := hq.stored B.root
    (forwardObj _ st.self st.now p B) (by rw [hm]; simp)
  have hs : (queueAccepted st B).self = st.self := by simp [queueAccepted, hpar, hp]
  rw [hs] at hdec
  have contains : Obj.Contains (forwardObj (S.params (pubOf E) hn) st.self st.now p B)
      (blockObj _ B) :=
    Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _)) (Obj.Contains.refl _)
  have hb' := decodeBlock_transport hb (show
      rootOf (digests rho.hash (forwardObj (S.params (pubOf E) hn) st.self st.now p B))
        (headerOf _ B) = rootOf (digests rho.hash (blockObj _ B)) (headerOf _ B) by
    exact (rootOf_digests_of_mem S rho _ _ (List.mem_filterMap.mpr ⟨_, contains, rfl⟩)).trans
      (rootOf_digests_blockObj S rho hn B).symm)
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (decoded_forward_fields _ _ _ _ _ hb' hdec)
  exact hh.accept B root p hpar hp ha hdec

/-- Block handling preserves the joint invariant even when the block is refused.
Only the accepting branch needs a valid child wire. -/
private theorem decoded_held_onBlock {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hh : WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hc : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (B : Blk (S.params (pubOf E) hn))
    (hb : .fg (.block B true) ∈ (Node.onBlock st.self st.node st.now B).2 →
      decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
        (blockObj _ B) = some B) (ht : 0 ≤ st.now) :
    let st' := apply st none (Node.onBlock st.self st.node st.now B)
    WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' ∧
    WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' := by
  by_cases ha : .fg (.block B true) ∈ (Node.onBlock st.self st.node st.now B).2
  · exact decoded_held_accept S rho hn st hd hh hc hr B ha (hb ha) ht
  · unfold Node.onBlock at ha ⊢
    split
    · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩
    · split
      · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩
      · simp_all [Node.acCall]

/-- Processing a child carried by a receipt preserves decoding and held correspondence.
The decoder guard supplies the child's wire validity in the block branch. -/
private theorem decoded_held_processOne {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (io : VoteAuth (S.params (pubOf E) hn).n S.vote)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hh : WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hc : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (receipt o : Wire (Fintype.card V) S.vote) (ho : Obj.Contains receipt o) (ht : 0 ≤ st.now) :
    let st' := processOne io (digests rho.hash receipt) st o
    WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' ∧
    WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' := by
  rw [AsChainShape.processOne_eq io (digests rho.hash receipt) st o]
  split
  · rename_i B he
    have h := decoded_held_onBlock S rho hn st hd hh hc hr B
      (fun _ => received_child_decodes S rho hn receipt o B ho (decodeBlock_of_canonEvent he)) ht
    unfold relayIf
    dsimp only
    split
    · exact ⟨h.1.mono rfl rfl rfl le_rfl, h.2.preserve rfl rfl rfl⟩
    · exact h
  · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩
  · rename_i a _
    obtain ⟨atts, he⟩ := Store.onAttestation_eq st.node.fg a
    unfold relayIf
    split
    · refine ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl ?_⟩
      simpa only [apply, Node.onAttestation] using congrArg Store.blocks he
    · refine ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl ?_⟩
      simpa only [apply, Node.onAttestation] using congrArg Store.blocks he
  · exact ⟨hd, hh⟩

/-- A complete parent-first receipt traversal preserves both wrapper invariants. -/
theorem decoded_held_process {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hh : WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hc : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (receipt : Wire (Fintype.card V) S.vote) (ht : 0 ≤ st.now) :
    let st' := process st receipt (digests rho.hash receipt)
    WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' ∧
    WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' := by
  let tables := digests (P := protoOf (compiled (goldilocks S)) E) rho.hash
  refine Eq.mpr (congrArg (fun s => WrappersDecoded tables s ∧ WrappersHeld tables s)
    (AsChainShape.process_eq st receipt (tables receipt))) ?_
  let io := st.voteIO
  have fold : ∀ (os : List (Wire (Fintype.card V) S.vote)),
      (∀ o ∈ os, Obj.Contains receipt o) → ∀ st,
      WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st →
      WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st →
      WrappersCover st → st.node.fg.Reachable
        (goldilocksNode (S.params (pubOf E) hn)).genesisPayload → 0 ≤ st.now →
      WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash)
        (os.foldl (processOne io (digests rho.hash receipt)) st) ∧
      WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash)
        (os.foldl (processOne io (digests rho.hash receipt)) st) := by
    intro os
    induction os with
    | nil => exact fun _ _ hd hh _ _ _ => ⟨hd, hh⟩
    | cons o os ih =>
      intro ho st hd hh hc hr ht
      have h := decoded_held_processOne S rho hn io st hd hh hc hr receipt o
        (ho o (List.mem_cons_self)) ht
      exact ih (fun q hq => ho q (List.mem_cons_of_mem _ hq)) _ h.1 h.2
        (wrappersCover_processOne io _ _ _ hc) (processOne_reachable io _ _ _ hr)
        ((processOne_now io (digests rho.hash receipt) st o).symm ▸ ht)
  exact fold _ (fun _ ho => mem_delivered io _ ho) st hd hh hc hr ht

/-- FG attestation work changes neither decoded wrapper inventory nor held blocks. -/
private theorem decoded_held_fgUpdate {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding)
    (hd : WrappersDecoded tables st) (hh : WrappersHeld tables st)
    (release : Fin sp.n → Time → Bool := fun _ _ => true) :
    WrappersDecoded tables (fgUpdate st release) ∧ WrappersHeld tables (fgUpdate st release) := by
  rw [fgUpdate_eq st release]
  dsimp only
  split
  · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩
  · split
    · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩
    · rename_i a record _
      obtain ⟨atts, he⟩ := Store.onAttestation_eq st.node.fg a
      have hb : (Node.onAttestation { (Node.acToFG st.node st.now).1 with record := record }
          a).1.fg.blocks = st.node.fg.blocks := by
        simpa only [Node.acToFG, Node.onAttestation] using congrArg Store.blocks he
      split
      · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl hb⟩
      · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩

/-- Polling drains pending wrappers without losing durable decoding or held correspondence. -/
private theorem decoded_held_poll {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding) (t : Time)
    (hd : WrappersDecoded tables st) (hh : WrappersHeld tables st)
    (release : Fin sp.n → Time → Bool := fun _ _ => true) :
    WrappersDecoded tables (poll st t release).1 ∧ WrappersHeld tables (poll st t release).1 := by
  have clear (s : State sp binding) (h : WrappersDecoded tables s) (g : WrappersHeld tables s)
      (outbox : List Body) :
      WrappersDecoded tables { s with outbox := outbox, forwards := [], voteForwards := [] } ∧
      WrappersHeld tables { s with outbox := outbox, forwards := [], voteForwards := [] } :=
    ⟨h.drain rfl rfl (by simp [pendingWrappers_eq]) le_rfl, g.preserve rfl rfl rfl⟩
  unfold poll
  split <;> dsimp only <;> split
  all_goals first
    | exact clear _ hd hh _
    | exact clear _ (decoded_held_fgUpdate st hd hh release).1
        (decoded_held_fgUpdate st hd hh release).2 _

/-- The batch poll preserves both wrapper invariants (emptying `held` touches neither). -/
theorem decoded_held_pollBatch {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding) (t : Time)
    (hd : WrappersDecoded tables st) (hh : WrappersHeld tables st)
    (release : Fin sp.n → Time → Bool) :
    WrappersDecoded tables (pollBatch st t release).1 ∧
      WrappersHeld tables (pollBatch st t release).1 :=
  pollBatch_pres (Q := fun s => WrappersDecoded tables s ∧ WrappersHeld tables s)
    (fun s h => decoded_held_poll s t h.1 h.2 release)
    (fun x h => by
      obtain ⟨_, hx⟩ := heldDrain_eq x
      rw [hx]
      exact ⟨h.1.mono rfl rfl rfl le_rfl, h.2.preserve rfl rfl rfl⟩) ⟨hd, hh⟩

/-- AC tick preparation preserves both wrapper invariants. -/
private theorem decoded_held_nodeTick {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding)
    (hd : WrappersDecoded tables st) (hh : WrappersHeld tables st)
    (sign : Fin sp.n → Time → Bool := fun _ _ => true) :
    WrappersDecoded tables (nodeTick st sign) ∧ WrappersHeld tables (nodeTick st sign) := by
  rw [nodeTick_eq st sign]
  split
  · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩
  · exact ⟨hd, hh⟩

/-- Proposal preparation changes AC state, not wrapper or held-block correspondence. -/
theorem decoded_held_propose {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding) (s : Slot)
    (hd : WrappersDecoded tables st) (hh : WrappersHeld tables st) :
    WrappersDecoded tables (propose st s).1 ∧ WrappersHeld tables (propose st s).1 := by
  rw [propose_eq]
  dsimp only
  split <;> exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩

/-- Restart at a later clock preserves wrappers for the same node identity. -/
theorem decoded_held_restore {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding) (t : Time)
    (hd : WrappersDecoded tables st) (hh : WrappersHeld tables st) (ht : st.now ≤ t) :
    WrappersDecoded tables (restore st.self st t) ∧
    WrappersHeld tables (restore st.self st t) := by
  exact ⟨hd.mono rfl rfl rfl ht, hh.preserve rfl rfl rfl⟩

/-- The entire engine delivery, including its poll drain and gossip, preserves the joint
wrapper invariant. This does not assume that a refused candidate was published. -/
theorem decoded_held_deliver {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E))
    (hd : WrappersDecoded (digests rho.hash) (shapeOf S hn nd))
    (hh : WrappersHeld (digests rho.hash) (shapeOf S hn nd))
    (hc : WrappersCover (shapeOf S hn nd))
    (hr : (shapeOf S hn nd).node.fg.Reachable
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (o : Wire (Fintype.card V) S.vote) (t : Time) (ht : 0 ≤ (shapeOf S hn nd).now) :
    let st' := shapeOf S hn (rho.deliver nd v o t).1
    WrappersDecoded (digests rho.hash) st' ∧ WrappersHeld (digests rho.hash) st' := by
  apply deliver_pres S rho hn
    (fun st => WrappersDecoded (digests rho.hash) st ∧ WrappersHeld (digests rho.hash) st)
  · exact fun st t h => decoded_held_pollBatch st t h.1 h.2 _
  · intro st m cs hs h
    rw [AsChainShape.recordOwn_eq]
    split
    · exact ⟨h.1.mono rfl rfl rfl le_rfl, h.2.preserve rfl rfl rfl⟩
    · rename_i k s header carried heq
      cases heq
    · exact h
  · exact decoded_held_process S rho hn (shapeOf S hn nd) hd hh hc hr o ht

/-- The actual tick prefix up to proposal preserves the joint wrapper invariant. -/
theorem decoded_held_atProposal {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E)) (t : Time)
    (hd : WrappersDecoded (digests rho.hash) (shapeOf S hn nd))
    (hh : WrappersHeld (digests rho.hash) (shapeOf S hn nd))
    (ht : (shapeOf S hn nd).now ≤ t) (hsel : rho.ownKey v ∈ rho.sel .poll) :
    let st' := shapeOf S hn (atProposal S rho v nd t)
    WrappersDecoded (digests rho.hash) st' ∧ WrappersHeld (digests rho.hash) st' := by
  dsimp only
  rw [atProposal_shape S rho hn v nd t hsel]
  have hc : WrappersDecoded (digests rho.hash) { shapeOf S hn nd with now := t, ticked := false } ∧
      WrappersHeld (digests rho.hash) { shapeOf S hn nd with now := t, ticked := false } :=
    ⟨hd.mono rfl rfl rfl ht, hh.preserve rfl rfl rfl⟩
  have h1 := decoded_held_pollBatch _ t.toNat hc.1 hc.2 (S.release (pubOf E))
  have h2 := decoded_held_pollBatch _ t.toNat h1.1 h1.2 (S.release (pubOf E))
  have h3 := decoded_held_nodeTick _ h2.1 h2.2 (S.sign (pubOf E))
  exact ⟨h3.1.mono rfl rfl rfl le_rfl, h3.2.preserve rfl rfl rfl⟩

/-- Recording a valid canonical own block preserves the joint wrapper invariant. -/
private theorem decoded_held_recordOwn_block {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hh : WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hc : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (B : Blk (S.params (pubOf E) hn)) (hpar : B.parent ≠ none)
    (hroot : B.RootOk (digestOf S rho))
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B) (ht : 0 ≤ st.now) :
    let st' := recordOwn st (blockObj (S.params (pubOf E) hn) B)
      (digests rho.hash (blockObj _ B))
    WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' ∧
    WrappersHeld (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' := by
  dsimp only
  rw [recordOwn_canonical_block S rho hn st B hpar hroot]
  exact decoded_held_onBlock S rho hn st hd hh hc hr B (fun _ => hb) ht

/-- A selected proposal with a canonical singleton candidate preserves both invariants,
whether the engine releases it or rejects it. -/
theorem decoded_held_proposal_candidate {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E)) (s : Slot) (hs : 0 < s)
    (hd : WrappersDecoded (digests rho.hash) (shapeOf S hn nd))
    (hh : WrappersHeld (digests rho.hash) (shapeOf S hn nd))
    (hc : WrappersCover (propose (shapeOf S hn nd) s).1)
    (hr : (propose (shapeOf S hn nd) s).1.node.fg.Reachable
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (B : Blk (S.params (pubOf E) hn)) (hpar : B.parent ≠ none)
    (hroot : B.RootOk (digestOf S rho))
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B) (ht : 0 ≤ (shapeOf S hn nd).now)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hcs : rho.signedCandidate v (.propose s hs)
      ((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).2 = [blockObj _ B]) :
    let st' := shapeOf S hn (rho.dutyStep v nd (.propose s hs)).1
    WrappersDecoded (digests rho.hash) st' ∧ WrappersHeld (digests rho.hash) st' := by
  have hp := decoded_held_propose (shapeOf S hn nd) s hd hh
  dsimp only
  simp only [Model.Run.dutyStep,
    show (protoOf (compiled (goldilocks S)) E).role (.propose s hs) = .proposer s from rfl,
    hsel, ↓reduceIte, hcs]
  erw [Model.releaseAll]
  split
  · change WrappersDecoded (digests rho.hash) (recordOwn
        (((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).1.1 hn)
        (blockObj _ B) (digests rho.hash (blockObj _ B))) ∧
      WrappersHeld (digests rho.hash) (recordOwn
        (((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).1.1 hn)
        (blockObj _ B) (digests rho.hash (blockObj _ B)))
    rw [shapeOf_act_propose S hn]
    exact decoded_held_recordOwn_block S rho hn _ hp.1 hp.2 hc hr B hpar hroot hb
      ((propose_now (shapeOf S hn nd) s).symm ▸ ht)
  · change WrappersDecoded (digests rho.hash)
      (((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).1.1 hn) ∧
      WrappersHeld (digests rho.hash)
      (((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).1.1 hn)
    rw [shapeOf_act_propose S hn]
    exact hp

/-- The engine's selected proposal candidate is the node's canonical constructed block. -/
theorem proposal_candidate_block {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E)) (s : Slot) (hs : 0 < s)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hslot : (S.params (pubOf E) hn).toParams.slotOf (shapeOf S hn nd).now = s) :
    let r := Node.acProposal (shapeOf S hn nd).node (shapeOf S hn nd).now
    ∀ d p, r.2.2 = some (d, p) →
      rho.signedCandidate v (.propose s hs)
        ((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).2 =
      [blockObj (S.params (pubOf E) hn) (Node.mkBlock (digestOf S rho) (rho.ownKey v)
        r.1.fg (shapeOf S hn nd).now (encodeTxs nd.st.2) d.head p)] := by
  dsimp only
  intro d p hp
  rw [act_propose_snd S hn nd s hs]
  simp only [propose_eq, hp, Option.map_some, Option.toList_some]
  erw [signedCandidate_of_default_mem S rho v (.propose s hs) _ (fun mc hmc => by
    rw [List.mem_singleton.mp hmc]
    exact propose_candidateRole_item S s hs _)]
  simp only [show (protoOf (compiled (goldilocks S)) E).role (.propose s hs) = .proposer s
    from rfl, hsel, ↓reduceIte]
  simp only [blockObj_eq, Node.mkBlock, headerOf_eq, hslot]
  rfl

/-- The engine clock is nonnegative and never exceeds the next event's time. -/
theorem stateAt_clock_bounds {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    0 ≤ (stateAt S rho hn v i).now ∧
      ∀ j e, i ≤ j → rho.events[j]? = some e → (stateAt S rho hn v i).now ≤ e.time := by
  rw [now_eq_lastClock S rho hn hv]
  induction i with
  | zero =>
    rw [lastClock_zero]
    exact ⟨le_rfl, fun _ e _ he => (hv.in_horizon e (List.mem_of_getElem? he)).1⟩
  | succ i ih =>
    have old : 0 ≤ lastClock S rho v i ∧
        ∀ j e, i + 1 ≤ j → rho.events[j]? = some e → lastClock S rho v i ≤ e.time :=
      ⟨ih.1, fun j e hij he => ih.2 j e (by omega) he⟩
    cases he : rho.events[i]? with
    | none => rw [lastClock_succ_none S rho v he]; exact old
    | some e =>
      have current : 0 ≤ e.time ∧
          ∀ j f, i + 1 ≤ j → rho.events[j]? = some f → e.time ≤ f.time := by
        refine ⟨(hv.in_horizon e (List.mem_of_getElem? he)).1, ?_⟩
        intro j f hij hf
        rcases keyLe_of_lt S rho hv he hf (by omega) with h | h
        · exact h.le
        · exact h.1.le
      cases e with
      | tick w t =>
        by_cases hw : w = v
        · subst w; rw [lastClock_succ_tick S rho v he]; exact current
        · rw [lastClock_succ_other S rho v he hw]; exact old
      | restart w t =>
        by_cases hw : w = v
        · subst w; rw [lastClock_succ_restart S rho v he]; exact current
        · rw [lastClock_succ_other S rho v he hw]; exact old
      | deliver w o t =>
        by_cases hw : w = v
        · subst w; rw [lastClock_succ_deliver S rho v he]; exact old
        · rw [lastClock_succ_other S rho v he hw]; exact old

/-- A queued canonical wrapper decodes to its exact child, parent and acceptance stamp.
The child decoder fixes identity without any root-injectivity assumption. -/
theorem pending_forward_decodes {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (t : Time) (p : Option (Wire (Fintype.card V) S.vote)) (B : Blk (S.params (pubOf E) hn))
    (hp : forwardObj _ st.self t p B ∈ pendingWrappers st)
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B) :
    decodeForward (S.params (pubOf E) hn)
      (digests rho.hash (forwardObj _ st.self t p B)) (forwardObj _ st.self t p B) =
        some (st.self, t, p, B) := by
  obtain ⟨u, q, C, hc, _⟩ := hd.pending _ hp
  have hcontains : Obj.Contains (forwardObj (S.params (pubOf E) hn) st.self t p B)
      (blockObj _ B) :=
    Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _)) (Obj.Contains.refl _)
  have hb' := decodeBlock_transport hb (show
      rootOf (digests rho.hash (forwardObj (S.params (pubOf E) hn) st.self t p B))
        (headerOf _ B) = rootOf (digests rho.hash (blockObj _ B)) (headerOf _ B) by
    exact (rootOf_digests_of_mem S rho _ _ (List.mem_filterMap.mpr ⟨_, hcontains, rfl⟩)).trans
      (rootOf_digests_blockObj S rho hn B).symm)
  have he := decoded_forward_fields _ st.self t p B hb' hc
  cases he
  exact hc

end Consensus.Goldilocks.Obligations

end
