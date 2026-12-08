module
public import ConsensusLean.Instances.Goldilocks.AsChainShape
public import ConsensusLean.Dynamic.Spec.Shape
public import ConsensusLean.Instances.Goldilocks.Dynasty.NodeAsChainShape

@[expose] public section

namespace Consensus.Goldilocks.Dynasty.AsChainShape

open Blocks Shape Model
open AC (ACParams Payload Vote)
open Goldilocks.AsChainShape

variable (sp : ACParams) (R : Registry sp.n) (binding : VoteBinding)

/-- A consumed test retains its exact authenticated counting candidate and pre-state.
The checkpoint is supplied only by the selected finality or justification arm. -/
structure Receipt where
  candidate : List (Dynasty.FGBlock sp.n)
  preState : Dynasty.ChainState sp.n R.App
  test : QuorumTest sp.n
  checkpoint : Option Nat

/-- The stock publication envelope with the registry-indexed FG state. The envelope's
stock FG projection is synchronized on every node write; it owns no second replay. -/
structure State where
  envelope : Goldilocks.AsChainShape.State sp binding
  fg : Dynasty.Store sp.toParams (Payload sp.n) R
  consumed : List (Receipt sp R) := []

variable {sp R binding}

def State.node (st : State sp R binding) : Dynasty.NodeState (goldilocksNode sp) R :=
  ⟨st.fg, st.envelope.node.ac, st.envelope.node.record⟩

def State.setNode (st : State sp R binding) (node : Dynasty.NodeState (goldilocksNode sp) R) :
    State sp R binding :=
  ⟨{ st.envelope with node := ⟨node.fg.toStore, node.ac, node.record⟩ }, node.fg, st.consumed⟩

/-- Reuse stock acceptance wrappers, vote evidence and publication queues verbatim. -/
def apply (st : State sp R binding) (origin : Option (Wire sp.n binding))
    (r : Dynasty.NodeState (goldilocksNode sp) R × List (Cut (goldilocksNode sp))) :
    State sp R binding :=
  ⟨Goldilocks.AsChainShape.apply st.envelope origin
    (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2), r.1.fg, st.consumed⟩

/-- Canonical encoding of the AC payload; no transaction decoder is hidden here. -/
def encodeAC (p : Payload sp.n) : Nat :=
  Encodable.encode (p.1.map (WireVote.equiv ∘ encodeVote),
    p.2.map (WireVote.equiv ∘ encodeVote))

/-- Retain failed tests as well as successful certificates. A passing progress test
alone authenticates no checkpoint; loose-BJ-barred target tests do not either. -/
noncomputable def receipts (st : State sp R binding) (B : Blk sp) : List (Receipt sp R) :=
  let pre := st.fg.chainState (B.parent.getD sp.genesisRoot)
  let b := Dynasty.Store.blockView encodeAC B
  let mid := countingState pre b
  let post := finalizedCountingState pre.cfg mid
  let selected := bestFinal pre.cfg mid
  let candidate := (st.fg.chains (B.parent.getD sp.genesisRoot)).map
    (Dynasty.Store.blockView encodeAC) ++ [b]
  (Dynasty.Node.blockTests encodeAC st.node st.envelope.now B).zipIdx.map fun (test, i) =>
    let checkpoint := if i < mid.pending.length then
        selected.bind fun p => if mid.pending[i]? = some p then some p.2 else none
      else if i = mid.pending.length ∧ JustificationGuard pre.cfg post then
        some post.Th
      else none
    ⟨candidate, pre, test, checkpoint⟩

/-- Root-chain prefix, with genesis implicit. A missing root is not silently mapped
to the entire candidate: it has no authenticated prefix. -/
def prefixThrough {n : Nat} (genesis root : Nat) (chain : List (Dynasty.FGBlock n)) :
    List (Dynasty.FGBlock n) :=
  if root = genesis then []
  else match chain.findIdx? (fun b => b.root = root) with
    | none => []
    | some i => chain.take (i + 1)

/-- Committed inputs are read from the same deterministic replay as the snapshots.
No policy request or marker is reconstructed from the deduplicated output ledger. -/
noncomputable def committedLog (base : FG.FGParams) (epochOf : Nat → Nat)
    (chain : List (Dynasty.FGBlock base.n)) : Valset.CommittedLog :=
  ((replay { base with registry := canonicalRegistry base.n epochOf } chain).map
    (fun s => s.cfg.app.log)).getD []

/-- The applied occurrences of the latest capture, from the same replay. -/
noncomputable def committedApplied (base : FG.FGParams) (epochOf : Nat → Nat)
    (chain : List (Dynasty.FGBlock base.n)) : Finset Nat :=
  ((replay { base with registry := canonicalRegistry base.n epochOf } chain).map
    (fun s => s.cfg.app.applied)).getD ∅

/-- Both roles authenticate their own capture prefix on the counting candidate.
P0 and the genesis-pre-captured P1 share the empty prefix, but not their indices. -/
noncomputable def source (base : FG.FGParams) (epochOf : Nat → Nat)
    (chain : List (Dynasty.FGBlock base.n)) (p : Snapshot (Fin base.n)) :
    Valset.Source (Fin base.n) :=
  let pre := prefixThrough base.genesis p.captureRoot chain
  ⟨p, chain.map (·.root), pre.map (·.root), committedLog base epochOf pre,
    committedApplied base epochOf pre⟩

/-- Concrete key-indexed event, before the run's PKI reindexing. All authenticated
tests are retained; the pass bit is not used to filter failed candidates. -/
noncomputable def testEvent (sp : ACParams) (epochOf : Nat → Nat)
    (r : Receipt sp (canonicalRegistry sp.n epochOf)) : Valset.TestEvent (Fin sp.n) where
  candidate := r.candidate.map (·.root)
  preState := r.preState.cfg.app.log
  previous := source sp.toParams.fg epochOf r.candidate r.test.previous
  current := source sp.toParams.fg epochOf r.candidate r.test.current
  signers := r.test.signers
  passed := r.test.passed

/-- Transport sources with the run's actual PKI, preserving root/log identity. -/
def reindexSource {n : Nat} {V : Type} (key : Fin n ≃ V)
    (s : Valset.Source (Fin n)) : Valset.Source V :=
  ⟨s.snapshot.reindex key.symm, s.chain, s.ledger, s.log, s.applied⟩

/-- Signer sets and weight functions use inverse directions of the same bijection. -/
def reindexEvent {n : Nat} {V : Type} [DecidableEq V] (key : Fin n ≃ V)
    (e : Valset.TestEvent (Fin n)) : Valset.TestEvent V :=
  ⟨e.candidate, e.preState, reindexSource key e.previous, reindexSource key e.current,
    e.signers.map key.toEmbedding, e.passed⟩

/-- Exact per-transition extraction, including failed tests and repeated tests of
different candidates. No observation is manufactured at a no-op transition. -/
noncomputable def events {V : Type} [DecidableEq V] (epochOf : Nat → Nat)
    (key : Fin sp.n ≃ V) (pre st : State sp (canonicalRegistry sp.n epochOf) binding) :
    Set (Valset.TestEvent V) :=
  {e | ∃ r ∈ st.consumed.drop pre.consumed.length,
    e = reindexEvent key (testEvent sp epochOf r)}

/-- Acceptance is the exact checkpoint selected by this transition, never an
arbitrary prefix of a passing candidate. Failed tests cannot supply acceptance. -/
noncomputable def accepted {V : Type} [DecidableEq V] (epochOf : Nat → Nat)
    (key : Fin sp.n ≃ V) (pre st : State sp (canonicalRegistry sp.n epochOf) binding)
    (e : Valset.TestEvent V) : Option Ledger := by
  classical
  exact ((st.consumed.drop pre.consumed.length).findSome? fun r =>
    if e = reindexEvent key (testEvent sp epochOf r) ∧ r.test.passed = true then
      r.checkpoint.map fun root =>
        (prefixThrough sp.genesisRoot root r.candidate).map (·.root)
    else none)

/-- The shared codec is attached to dynasty node operations, not to the stock transition. -/
noncomputable def adapter (sign release : Fin sp.n → Time → Bool) :
    Dynasty.NodeAsChainShape.Adapter (goldilocksNode sp) R binding.Kind Info Body
      (State sp R binding) where
  self st := st.envelope.self
  node := State.node
  now st := st.envelope.now
  setNode := State.setNode
  setDue st due := { st with envelope := { st.envelope with fgDue := due } }
  wake st self now := { st with envelope := { st.envelope with self, now } }
  applyCuts := apply
  relayIf st c _ o := { st with envelope := Goldilocks.AsChainShape.relayIf st.envelope c o }
  attest st node a :=
    if release st.envelope.self st.envelope.now then
      let next := st.setNode (Dynasty.Node.onAttestation node a).1
      { next with envelope := { next.envelope with
          outbox := next.envelope.outbox ++ [.att (encodeAtt a)] } }
    else
      let next := st.setNode node
      { next with envelope := { next.envelope with held := next.envelope.held ++ [a] } }
  encodeAC := encodeAC
  sign := sign
  noteBlock st b :=
    { st with consumed := st.consumed ++ receipts st b }

noncomputable def process (st : State sp R binding) (o : Wire sp.n binding)
    (hs : List (Header Info × Nat)) : State sp R binding :=
  Dynasty.NodeAsChainShape.process (wireCodec sp binding st.envelope.voteIO)
    (adapter (fun _ _ => true) (fun _ _ => true)) st o hs

noncomputable def recordOwn (st : State sp R binding) (o : Wire sp.n binding)
    (hs : List (Header Info × Nat)) : State sp R binding :=
  match o with
  | .mk .none (.data .relay) _ =>
      { st with envelope := { st.envelope with relayBuf := [] } }
  | .mk (.signed k (.proposer _)) (.item h) _ =>
      Dynasty.NodeAsChainShape.recordBlock (wireCodec sp binding st.envelope.voteIO)
        (adapter (fun _ _ => true) (fun _ _ => true)) st k h hs
  | _ => st

noncomputable def pollBatch (release : Fin sp.n → Time → Bool) (st : State sp R binding)
    (_ : Time) : State sp R binding × List (Body × List (Wire sp.n binding)) :=
  let e := st.envelope
  let flush := release e.self e.now && e.ticked
  let admitted := if flush then
      let node := e.held.foldl (fun n a => (Dynasty.Node.onAttestation n a).1) st.node
      let next := st.setNode node
      { next with envelope := { next.envelope with held := [] } }
    else st
  let updated := if admitted.envelope.fgDue then
      Dynasty.NodeAsChainShape.fgUpdate (adapter (fun _ _ => true) release) admitted
    else admitted
  let ordinary := updated.envelope.outbox.head?.map (fun b => (b, []))
  let next := { updated with envelope := { updated.envelope with
    outbox := updated.envelope.outbox.drop 1, forwards := [], voteForwards := [] } }
  (next, ordinary.toList ++ (e.forwards.map fun p => (.forward p.1, p.2)) ++
    (e.voteForwards.map fun p => (.voteForward p.1 (encodeVote p.2.1), [p.2.2])) ++
    (if flush then e.held.map fun a => (.att (encodeAtt a), []) else []))

variable (sp R binding) in
/-- Concrete dynasty operations preserve the stock wire and publication semantics. -/
noncomputable def nodeOps (sign release : Fin sp.n → Time → Bool) :
    Goldilocks.NodeAsChainShape.Ops sp.n binding.Kind Info Body Out
      (State sp R binding) Nat WireVote where
  init k p io :=
    let envelope := (Goldilocks.AsChainShape.nodeOps sp binding sign release).init k p io
    ⟨envelope, Dynasty.Store.init (goldilocksNode sp).genesisPayload, []⟩
  clock st t := { st with envelope := { st.envelope with now := t, ticked := false } }
  propose st s := Dynasty.NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
    (adapter sign release) st s
  pollPropose st _ :=
    let next := Dynasty.NodeAsChainShape.nodeTick (adapter sign release) st
    ({ next with envelope := { next.envelope with ticked := true } }, none)
  poll st t :=
    let r := pollBatch release st t
    (r.1, r.2.head?)
  pollBatch := pollBatch release
  gossip st _ := match st.envelope.relayBuf with
    | [] => []
    | cs => [(.data .relay, cs)]
  process := process
  recordOwn := recordOwn
  restore := Dynasty.NodeAsChainShape.restore (adapter sign release)
  out g st := Goldilocks.AsChainShape.outOf
    ⟨st.fg.toStore, st.envelope.node.ac, st.envelope.node.record⟩ st.envelope.now g

/-- Certificate provenance on the actual returned chain, not the adopted tip or all caches.
The seed is retained even on an empty read. -/
def readSnapshots (st : State sp R binding) (g : Out) : Set (Snapshot (Fin sp.n)) :=
  let stock : Goldilocks.NodeState (goldilocksNode sp) :=
    ⟨st.fg.toStore, st.envelope.node.ac, st.envelope.node.record⟩
  let tip := match g with
    | .finalized => st.fg.F
    | .confirmed => (goldilocksNode sp).confirmed stock.ac stock.fg.toFrame st.envelope.now
  let gp : FGParams := { sp.toParams.fg with registry := R }
  let chain := (st.fg.chains tip.root).map (Dynasty.Store.blockView encodeAC)
  {p | p = (initial gp).cfg.previous ∨ ∃ j c votes candidate,
    CountedAt gp chain j c votes candidate ∧ Uses c p}

/-- Observations consume only receipts appended between these two states; repeated/no-op
cuts and cut zero have empty consumption. Failed tests remain in the appended suffix. -/
def observe (i : Nat) (pre st : State sp R binding) : Observations (Fin sp.n) Out where
  readSnapshots := readSnapshots st
  uses := if i = 0 then ∅ else
    {pq | ∃ r ∈ st.consumed.drop pre.consumed.length,
      pq = (r.test.previous, r.test.current)}

/-- The canonical registry at every population. No arbitrary shape argument can replace
the canonical FG while retaining this family's name. -/
noncomputable def goldilocks (S : Setup) (epochOf : Nat → Nat) :
    WChainShapeFamily schema Info := fun pub =>
  { toChainShape :=
      Goldilocks.NodeAsChainShape.shape (skeleton pub S.vote)
        (Goldilocks.NodeAsChainShape.familyOps fun hn =>
          nodeOps (S.params pub hn) (canonicalRegistry pub.n epochOf) S.vote
            (S.sign pub) (S.release pub))
        (voteClaim (binding := S.vote) pub.n) voteBody (presented (binding := S.vote))
        (S.vote.candidateRole pub.n) (dependencies pub.n (binding := S.vote))
        (conflicts (binding := S.vote)) (isFGAtt (binding := S.vote))
    weights.observe i pre st := if hn : 1 ≤ pub.n then observe i (pre hn) (st hn)
      else { readSnapshots := fun _ => ∅, uses := ∅ } }

/-- Governing sources come from the adopted head's installed pair, never staged
next or the certificate archive. Both roles retain their exact capture identities and
applied sets, read from this participant's own state. -/
noncomputable def governingAt (S : Setup) (epochOf : Nat → Nat) {V : Type} [Fintype V]
    (E : Env V) (key : Fin (Fintype.card V) ≃ V)
    (st : (Model.protoOf (Shape.compiled (Shape.unweighted (goldilocks S epochOf))) E).State) :
    Set (Valset.Source V) :=
  if hn : 1 ≤ Fintype.card V then
    let node := st.1 hn
    let sp := S.params (pubOf E) hn
    let head := (goldilocksNode sp).head node.envelope.node.ac node.fg.toStore.toFrame
      node.envelope.now
    let chain := (node.fg.chains head.root).map (Dynasty.Store.blockView encodeAC)
    let cfg := node.fg.cfg head.root
    {s | ∃ p, Uses cfg p ∧ s = reindexSource key (source sp.toParams.fg epochOf chain p)}
  else ∅

/-- Fixed engine readers use precisely the run's PKI and the participant's
consecutive states. Zero populations have neither tests nor an adopted chain. -/
noncomputable def engineReadouts (S : Setup) (epochOf : Nat → Nat)
    (V : Type) [Fintype V] [DecidableEq V] :
    Valset.EngineReadouts (goldilocks S epochOf) V where
  events _E key _ pre st :=
    if hn : 1 ≤ Fintype.card V then
      events epochOf key (pre.1 hn) (st.1 hn)
    else ∅
  accepted _E key _ pre st e :=
    if hn : 1 ≤ Fintype.card V then
      accepted epochOf key (pre.1 hn) (st.1 hn) e
    else none
  adopted E _ st :=
    if hn : 1 ≤ Fintype.card V then
      let node := st.1 hn
      let head := (goldilocksNode (S.params (pubOf E) hn)).head
        node.envelope.node.ac node.fg.toStore.toFrame node.envelope.now
      (node.fg.chains head.root).map (·.root)
    else []
  governing E key _ st := governingAt S epochOf E key st

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The epoch clock and the global, slot-native transaction verifier, fixed before
execution and not selected by a run or proof. Membership itself is canonical. -/
structure AdapterConfig (V : Type) [Fintype V] where
  epochOf : Nat → Nat
  signed : Tx → Option (Fin (Fintype.card V)) → Prop

/-- Root-chain read from precisely the state used for the protocol's output.
It excludes genesis, as do the node's stored parent-linked histories. -/
noncomputable def readChain (S : Setup) (epochOf : Nat → Nat)
    (r : (Shape.WSys (goldilocks S epochOf) V).Run) (g : Out) (v : V) (i : Nat) : Ledger :=
  if hn : 1 ≤ Fintype.card V then
    let node := (r.2.stateBefore i v).st.1 hn
    let stock := node.envelope.node
    let tip := match g with
      | .finalized => node.fg.F
      | .confirmed => (goldilocksNode (S.params (pubOf r.1) hn)).confirmed
          stock.ac node.fg.toStore.toFrame node.envelope.now
    (node.fg.chains tip.root).map (·.root)
  else []

/-- Honest holders are scanned by cut index, then by the run's fixed key slot.
The first witness remains the first witness on every event prefix containing it. -/
noncomputable def firstHolder (S : Setup) (epochOf : Nat → Nat)
    (r : (Shape.WSys (goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (root : Nat) : Option (Nat × Fin (Fintype.card V)) := by
  classical
  exact ((List.range (r.2.events.length + 1)).flatMap fun i =>
    (List.finRange (Fintype.card V)).map (i, ·)).find? fun ik =>
      decide (r.2.point.HonestAt (r.2.key ik.2) (r.2.cutTime ik.1)) &&
        (((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.blocks root).isSome

/-- Root lookup uses the earliest honest holder, with key-slot tie breaking. -/
noncomputable def heldBlock (S : Setup) (epochOf : Nat → Nat)
    (r : (Shape.WSys (goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (root : Nat) : Option (Blk (S.params (pubOf r.1) hn)) :=
  (firstHolder S epochOf r hn root).bind fun ik =>
    ((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.blocks root

open Classical in
/-- Root-indexed block metadata, extracted from accepted blocks. Replaying the
candidate decides whether its last block actually appended a handoff marker. -/
noncomputable def decoder (S : Setup) (epochOf : Nat → Nat)
    (r : (Shape.WSys (goldilocks S epochOf) V).Run) : Valset.Decoder where
  input root := if hn : 1 ≤ Fintype.card V then
    ((heldBlock S _ r hn root).map (·.input)).getD 0 else 0
  parent root := if hn : 1 ≤ Fintype.card V then
    ((heldBlock S _ r hn root).bind (·.parent)).getD S.genesisRoot else S.genesisRoot
  slot root := if hn : 1 ≤ Fintype.card V then
    ((heldBlock S _ r hn root).map (·.slot)).getD 0 else 0
  epochOf := epochOf
  marker root := if hn : 1 ≤ Fintype.card V then
    let sp := S.params (pubOf r.1) hn
    (firstHolder S epochOf r hn root).bind fun ik =>
        let st := ((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg
        let chain := (st.chains root).map (Dynasty.Store.blockView encodeAC)
        let gp : FGParams := { sp.toParams.fg with registry := canonicalRegistry _ epochOf }
        match replay gp chain.dropLast, replay gp chain with
        | some pre, some post =>
            if pre.cfg.dynasty < post.cfg.dynasty then
              some (post.cfg.app.epoch, post.cfg.app.finalizedEpoch)
            else none
        | _, _ => none
    else none
  decode := Blocks.decodeTxs
  approved := fun _ => rfl

/-- Resolve a root chain without dropping missing roots. The caller must establish
actual-block authentication before using the successful replay as evidence. -/
noncomputable def resolveChain (S : Setup) (epochOf : Nat → Nat)
    (r : (Shape.WSys (goldilocks S epochOf) V).Run) (hn : 1 ≤ Fintype.card V)
    (roots : Ledger) : Option (List (Dynasty.FGBlock (Fintype.card V))) :=
  roots.mapM fun root => (heldBlock S epochOf r hn root).map (Dynasty.Store.blockView encodeAC)

/-- The finality prefix is the finalized root of the candidate's actual replay,
not the node's possibly newer finality cache. -/
noncomputable def finalizedPrefix (S : Setup) (epochOf : Nat → Nat)
    (r : (Shape.WSys (goldilocks S epochOf) V).Run) (root : Nat) : Ledger := by
  classical
  exact if hn : 1 ≤ Fintype.card V then
    match firstHolder S epochOf r hn root with
    | some ik =>
      let st := ((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg
      let chain := (st.chains root).map (Dynasty.Store.blockView encodeAC)
      ((replay { (S.params (pubOf r.1) hn).toParams.fg with
          registry := canonicalRegistry _ epochOf } chain).map fun state =>
        (prefixThrough S.genesisRoot state.F chain).map (·.root)).getD []
    | none => []
  else []

/-- The installed tables of a root chain, from that chain's own replay: its configuration's
previous and current roles, with their exact capture identities and applied sets. A chain
that does not resolve or replay installs nothing. -/
noncomputable def governingOf (S : Setup) (epochOf : Nat → Nat)
    (r : (Shape.WSys (goldilocks S epochOf) V).Run) (roots : Ledger) : Set (Valset.Source V) :=
  if hn : 1 ≤ Fintype.card V then
    let sp := S.params (pubOf r.1) hn
    let gp : FGParams := { sp.toParams.fg with registry := canonicalRegistry _ epochOf }
    match resolveChain S epochOf r hn roots with
    | some chain => match replay gp chain with
      | some st =>
          {s | ∃ p, Uses st.cfg p ∧
            s = reindexSource r.2.key (source sp.toParams.fg epochOf chain p)}
      | none => ∅
    | none => ∅
  else ∅

/-- Block inclusion time is its public slot time; root lookup is run-fixed. -/
noncomputable def blockTime (S : Setup) (epochOf : Nat → Nat)
    (r : (Shape.WSys (goldilocks S epochOf) V).Run) (root : Nat) : Time :=
  if hn : 1 ≤ Fintype.card V then
    (S.params (pubOf r.1) hn).toParams.slotTime ((decoder S epochOf r).slot root)
  else 0

/-- Entry ownership preserves occurrences, including multiple requests and a
handoff marker in the same block. It is not the deduplicated output ledger. -/
def entryRoot (D : Valset.Decoder) (roots : Ledger) (j : Nat) (genesis : Nat) : Nat :=
  (roots.flatMap fun root => List.replicate (D.entries root).length root).getD j genesis

/-- Exact read-path provenance. A later candidate certifying this read is retained
only in events/acceptance; it does not enlarge this history. -/
noncomputable def onReadPath (S : Setup) (epochOf : Nat → Nat)
    (r : (Shape.WSys (goldilocks S epochOf) V).Run) (g : Out) (v : V) (i : Nat)
    (s : Valset.Source V) : Prop :=
  if hn : 1 ≤ Fintype.card V then
    let sp := S.params (pubOf r.1) hn
    let node := (r.2.stateBefore i v).st.1 hn
    let tip := match g with
      | .finalized => node.fg.F
      | .confirmed => (goldilocksNode sp).confirmed
          node.envelope.node.ac node.fg.toStore.toFrame node.envelope.now
    let chain := (node.fg.chains tip.root).map (Dynasty.Store.blockView encodeAC)
    ∃ p, s = reindexSource r.2.key (source sp.toParams.fg epochOf chain p) ∧
      (p = (initial { sp.toParams.fg with registry := canonicalRegistry _ epochOf }).cfg.previous ∨
        ∃ j c votes candidate,
          CountedAt { sp.toParams.fg with registry := canonicalRegistry _ epochOf }
            chain j c votes candidate ∧ Uses c p)
  else False

/-- Source authenticity checks a node's own stored chain or exact receipt candidate,
not a global root lookup. Colliding roots cannot replace its concrete blocks.
The candidate must replay and contain the actual seed/capture. -/
noncomputable def authentic (S : Setup) (epochOf : Nat → Nat)
    (r : (Shape.WSys (goldilocks S epochOf) V).Run) (s : Valset.Source V) : Prop :=
  if hn : 1 ≤ Fintype.card V then
    let sp := S.params (pubOf r.1) hn
    let gp : FGParams := { sp.toParams.fg with registry := canonicalRegistry _ epochOf }
    ∃ chain, (∃ v i, i ≤ r.2.events.length ∧
      r.2.point.HonestAt v (r.2.cutTime i) ∧
      let node := (r.2.stateBefore i v).st.1 hn
      ((∃ root, chain = (node.fg.chains root).map (Dynasty.Store.blockView encodeAC)) ∨
        ∃ receipt ∈ node.consumed, chain = receipt.candidate)) ∧
      ParentLinked S.genesisRoot chain ∧ (replay gp chain).isSome ∧
      ∃ p, Captured gp chain p ∧ s = reindexSource r.2.key (source sp.toParams.fg epochOf chain p)
  else False

/-- Concrete policy interface. The actual engine readers fix tests and adopted state;
block metadata fixes extraction and all entry clocks independently of a proof. -/
noncomputable def interface (S : Setup) (epochOf : Nat → Nat) :
    Valset.Interface (Shape.WSys (goldilocks S epochOf) V) where
  governing r v i := governingAt S epochOf r.1 r.2.key (r.2.stateBefore i v).st
  governingOf := governingOf S epochOf
  tests r v i := (fun e => (e.previous, e.current)) ''
    (engineReadouts S epochOf V).consumed r v i
  events := (engineReadouts S epochOf V).consumed
  adoptedChain r v i := (engineReadouts S epochOf V).adopted
    r.1 v (r.2.stateBefore i v).st
  authentic := authentic S epochOf
  genesisRoot := S.genesisRoot
  commitLog r roots := roots.flatMap (decoder S epochOf r).entries
  finalLog r g v i := (readChain S _ r g v i).flatMap (decoder S epochOf r).entries
  readChain := readChain S epochOf
  transactions r roots := roots.flatMap fun root =>
    (decoder S epochOf r).decode ((decoder S epochOf r).input root)
  entryTime r roots j :=
    blockTime S epochOf r (entryRoot (decoder S epochOf r) roots j S.genesisRoot)
  entryFinalizedEpoch r roots j :=
    let D := decoder S epochOf r
    let root := entryRoot D roots j S.genesisRoot
    D.epochOf (D.slot ((finalizedPrefix S _ r root).getLastD S.genesisRoot))
  entryFinalizedTime r roots j := blockTime S epochOf r
    ((finalizedPrefix S _ r (entryRoot (decoder S epochOf r) roots j S.genesisRoot)).getLastD
      S.genesisRoot)
  onReadPath := onReadPath S epochOf
  runKey r := r.2.key

/-- Fixed operational execution metadata, including a global slot-signature reader.
The signature reader is not a proof of transaction authentication or submission. -/
noncomputable def execution (S : Setup) (cfg : AdapterConfig V) :
    Valset.ExecutionData (Shape.WSys (goldilocks S cfg.epochOf) V) where
  decoder := decoder S cfg.epochOf
  actualBlock r root := ∃ hn : 1 ≤ Fintype.card V,
    (heldBlock S _ r hn root).isSome ∧ root ≠ S.genesisRoot
  blockTime := blockTime S cfg.epochOf
  finalizedPrefix := finalizedPrefix S cfg.epochOf
  finalizedSlot r root := (decoder S cfg.epochOf r).slot
    ((finalizedPrefix S _ r root).getLastD S.genesisRoot)
  eligibleTest r v i e := e ∈ (engineReadouts S cfg.epochOf V).consumed r v i
  acceptedCheckpoint := (engineReadouts S cfg.epochOf V).acceptance
  signed := cfg.signed

/-- Every field is the canonical concrete implementation, not a free family or
an interface supplied independently of the actual transition. -/
noncomputable def dynamicAdapter (S : Setup) (cfg : AdapterConfig V) :
    Valset.DynamicShapeAdapter schema Info V where
  shape := goldilocks S cfg.epochOf
  engine := engineReadouts S cfg.epochOf V
  interface := interface S cfg.epochOf
  execution := execution S cfg

/-- This pin proves reader identity only. ExecutionBinding, including both-source
Bound, remains a separate proof obligation. The unchanged ConsentedSubmitted run
premise supplies the mapped-owner submission convention; RequestIntegrity retains
the fixed slot verifier. No signerBinding field or extra run conjunct is added,
and neither convention is derived from protocol Unforgeable. -/
theorem engine_pinned (S : Setup) (cfg : AdapterConfig V) :
    (engineReadouts S cfg.epochOf V).Pinned (interface S cfg.epochOf) (execution S cfg) := by
  exact ⟨fun _ => rfl, (fun _ _ _ => ⟨rfl, rfl, by rfl⟩),
    (fun _ _ _ _ => Iff.rfl), fun _ _ _ _ => rfl⟩

end Consensus.Goldilocks.Dynasty.AsChainShape

end
