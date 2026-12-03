module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
public import ConsensusLean.Spec.Model.System
public import ConsensusLean.Spec.Blocks.Payload
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Logic.Equiv.List

@[expose] public section

namespace Consensus.EpbsGoldilocks

inductive Role where
  | c1 (s : Nat) | ptc (s : Nat) | proposer (s : Nat)
  | builder | fg | localDuty
  deriving DecidableEq

inductive Duty where
  | tick (t : Time) | receive (t : Time) | propose (s : Nat) | offer (s : Nat) | release | attest
  | retry

inductive Output where
  | confirmed | finalized

def epbsSchema : OutputSchema :=
  ⟨Output, fun c => some (if c = .final then .finalized else .confirmed)⟩

def selection (ep : EpbsParams) (n : Nat) : Role → Model.SelSpec n
  | .c1 _ => .sized ep.headSeats
  | .ptc _ => .sized ep.ptcSeats
  | .proposer _ => .sized 1
  | _ => .fixed Finset.univ

def clock (ep : EpbsParams) (p : Model.Public) (hn : 0 < p.n) : Goldilocks.AC.ACParams where
  toParams := {
    n := p.n, hn := hn, Δ := p.ΔAC, hΔ := p.ΔAC_pos, δt := ep.timeout, genesisRoot := ep.genesisRoot
    slotTime := fun s => 4 * p.ΔAC * s
    slotTime_zero := by simp
    slotTime_strictMono := fun _ _ h => Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr h)
      (Int.mul_pos (by decide) p.ΔAC_pos)
    slotTime_public := fun s => ⟨4*s, by simp only [← mul_assoc, mul_comm p.ΔAC 4]⟩ }
  slotTime_eq := fun _ => rfl
  k := ep.k
  two_le_k := ep.two_le_k
  c := ep.fgSlots
  two_le_c := ep.two_le_fgSlots
  committeeSize := min p.n ep.headSeats

namespace Wire

deriving instance Countable for Status, Node, Sample, Ballot, Declaration, Bid
deriving instance Countable for PaymentEvidence, Header
deriving instance Countable for Goldilocks.FG.Att

/-- Reserve the genesis root; all other roots injectively encode raw engine digests. -/
def taggedRoot (g h : Nat) := if h < g then h else h + 1

def rawRoot (g r : Nat) := if r < g then r else r - 1

def parentRef (g r : Nat) : Option Nat := if r = g then none else some (rawRoot g r)

def parentRoot (g : Nat) (ref : Option Nat) := ref.elim g (taggedRoot g)

/-- Rootless signed content. The engine supplies the digest; a sender cannot assert a root. -/
structure Item (n : Nat) where
  parent : Option Nat
  slot : Nat
  input : Nat
  atts : List (Goldilocks.FG.Att n)
  header : Header n
  deriving Countable

inductive Body (n : Nat) where
  | ac (m : Message n) | fg (a : Goldilocks.FG.Att n) | forwarded

abbrev Object (n : Nat) := Model.Obj n Role (Item n) (Body n)

def msgRole {n : Nat} : Message n → Role
  | .head v => .c1 v.slot
  | .ptc v => .ptc v.slot
  | .bid _ | .envelope _ => .builder
  | .observation _ => .localDuty

def authentic {n : Nat} (o : Object n) (msg : Message n) : Prop := match msg with
  | .head v => o.auth = .signed v.signer (.c1 v.slot)
  | .ptc v => o.auth = .signed v.signer (.ptc v.slot)
  | .bid b => o.auth = .signed b.builder .builder
  | .envelope p => o.auth = .signed p.signer .builder
  | .observation _ => True

def backed {n : Nat} (objects : List (Object n)) (v : Message n) : Prop :=
  ∃ o ∈ objects, o.msg = .data (.ac v) ∧ authentic o v

/-- ROOT identity depends only on signed item content, not the carrier's proof bundle. -/
def Item.beacon {n : Nat} (i : Item n) (g digest : Nat) (signer : Fin n) : Beacon n :=
  ⟨taggedRoot g digest,some (parentRoot g i.parent),i.slot,signer,i.input,i.atts,
    {i.header with paymentEvidence := []}⟩

end Wire

namespace Family

open Wire

abbrev Candidate (n : Nat) := Model.Msg (Item n) (Body n) × List (Object n)

/-- Durable release observation. The exact count is `signers.card`. -/
structure ReleaseCheck (n : Nat) where
  root : Nat
  slot : Nat
  time : Time
  signers : Finset (Fin n)
  fired : Bool

/-- Empty rosters have no key and no initial node. The same role and wire types are
used even then. A key, when present, witnesses the positive size the FG node needs. -/
structure Local (ep : EpbsParams) (p : Model.Public) where
  key : Fin p.n
  node : Goldilocks.NodeState (epbsAC (clock ep p (Nat.zero_lt_of_lt key.isLt)))
  time : Time := 0
  /-- Items deferred for a missing dependency, with the digests of their delivery. Only `retry`
  takes them, alone: their carried objects were processed once, on delivery. -/
  pending : List (Object p.n × List (Item p.n × Nat)) := []
  /-- Delivered objects not yet processed; the next `.receive` processes each once, with its
  carried parts. -/
  inbox : List (Object p.n × List (Item p.n × Nat)) := []
  seen : List (Object p.n) := []
  outbox : List (Candidate p.n) := []
  reservations : List (Bid p.n × Nat) := []
  releaseChecks : List (ReleaseCheck p.n) := []
  released : List (Bid p.n) := []
  offered : List (Bid p.n × Nat) := []
  relay : List (Object p.n) := []
  certificates : List (Nat × PaymentEvidence p.n) := []
  /-- Tick releases defer orphan processing until the duty after attestation. Delivery
  releases have no such duty and retry immediately. -/
  atTick : Bool := false

variable {ep : EpbsParams} {p : Model.Public}

abbrev params (L : Local ep p) := clock ep p (Nat.zero_lt_of_lt L.key.isLt)

noncomputable def init (ep : EpbsParams) (p : Model.Public) (key : Fin p.n)
    (own : Role → Bool) : Local ep p :=
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt key.isLt))
  { key, node := Goldilocks.Node.initWith a {a.initial with
      proposerKey := key, mayHead := fun s => own (.c1 s), mayPtc := fun s => own (.ptc s)} }

open Classical in
noncomputable def transition (L : Local ep p) (r : Goldilocks.NodeState (epbsAC (params L)) ×
    List (Goldilocks.Cut (epbsAC (params L)))) : Local ep p :=
  { L with node := r.1, outbox := L.outbox ++ r.2.flatMap fun c => match c with
      | .fg _ => []
      | .ac l => l.emits.map fun e => (.data (.ac e.msg),L.seen.filter fun o => o.auth ≠ .none) }

abbrev backed {n : Nat} := @Wire.backed n

/-- A mismatched digest is invalid, not a dependency that later delivery can satisfy. -/
def missingDependency (L : Local ep p) (o : Object p.n) : Prop :=
  ∃ i, o.msg = .item i ∧ match L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
    | none => True
    | some P => i.header.parentPayload = some P.acPayload.bid.digest ∧
        ¬ ReadyPayload P L.node.ac.holds L.node.ac.sampled id

/-- An object of a slot after the node's current slot: a HEAD or PTC ballot, or a block item.
It is ignored on receipt, before it is marked seen, relayed or queued, so a later in-window copy
is processed normally. Lean clocks are exact, so the clock-disparity window is zero: no next-slot
ballot is admitted early. -/
def futureSlot (L : Local ep p) (o : Object p.n) : Prop :=
  (∃ v, o.msg = .data (.ac (.head v)) ∧ (params L).slot L.time < v.slot) ∨
  (∃ v, o.msg = .data (.ac (.ptc v)) ∧ (params L).slot L.time < v.slot) ∨
  (∃ i, o.msg = .item i ∧ (params L).slot L.time < i.slot)

open Classical in
noncomputable def ingest (L : Local ep p) (o : Object p.n)
    (digests : List (Item p.n × Nat)) : Local ep p :=
  if o ∈ L.seen then L else
  if futureSlot L o then L else
  if missingDependency L o then
    {L with pending := if (o,digests) ∈ L.pending then L.pending else L.pending ++ [(o,digests)]}
  else
  let L := {L with seen := o :: L.seen, relay := if o.auth = .none then L.relay else o :: L.relay}
  match o.msg with
  | .data (.ac m) => if authentic o m then
      transition L (Goldilocks.Node.onMessage L.key L.node L.time m) else L
  | .data (.fg a) => if o.auth = .signed a.val .fg ∧ a.WellFormed then
      transition L (Goldilocks.Node.onAttestation L.node a) else L
  | .data .forwarded => L
  | .item i => match o.auth, digests.lookup i with
    | .signed k (.proposer s), some digest =>
      let B := i.beacon ep.genesisRoot digest k
      let root := B.root
      if (L.node.fg.blocks root).isNone ∧ i.slot = s ∧ i.header.bid.slot = s ∧
          (∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
            (i.header.parentPayload = none ∨
              i.header.parentPayload = some P.acPayload.bid.digest)) ∧
          (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
            x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
          (i.header.bid.builder = k ∨ backed o.parts (.bid i.header.bid)) then
        let held := i.header.heads.held.filter fun v => v.slot+1 = s
        let decl : Declaration p.n Node := ⟨held,i.header.heads.support ∩ held⟩
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations root decl}
        let L := {L with node := {L.node with ac := A}}
        let U := transition L (Goldilocks.Node.onBlock L.key L.node L.time B)
        if U.node.fg.blocks root = some B then
          let certs := i.header.paymentEvidence.filterMap fun e => some (root,
            {e with votes := e.votes.filter fun w => backed o.parts (.head w)})
          {U with certificates := certs ++ U.certificates, reservations :=
            if ep.eager L.key.val ∧ i.header.bid.builder = L.key ∧
                (U.reservations.lookup i.header.bid).isNone then
              U.reservations ++ [(i.header.bid,root)] else U.reservations}
        else U
      else L
    | _,_ => L

open Classical in
/-- Queue the first qualifying root immediately after each object; its envelope is signed
by the engine in the next emission duty. The slot guard survives subsequent objects. -/
noncomputable def release (L : Local ep p) : Local ep p :=
  let s := (params L).slot L.time
  let U := L.node.ac
  let Φ := Goldilocks.Node.frame L.node
  let V := U.headView Φ s ⊤
  let candidates := (U.blocks.map Prod.fst).filter fun B =>
    B.acPayload.bid.builder == L.key && B.slot == s && B.parent.isSome
  let keys := fun root => (V.support.filter (fun v => v.target.root = root)).image Ballot.signer
  -- The admitted block log is newest first. Its first own build for this slot reserves
  -- the signed root and the proposer's recorded input together, even across a restart.
  let own := candidates.reverse.find? fun B => B.proposer == L.key
  let eligible (B : Beacon p.n) := if B.proposer = L.key then own = some B else
      (L.offered.lookup B.acPayload.bid).isSome ∧
      (if ep.eager L.key.val then L.reservations.lookup B.acPayload.bid = some B.root else
        L.time ≤ (params L).ts s + p.ΔAC + min p.ΔAC (ep.builderDelay : Time) ∧
        releaseCount (params L).committeeSize ≤ (keys B.root).card)
  let chosen := if L.released.any (·.slot == s) then none else candidates.find? fun B =>
    decide (eligible B)
  let checks := candidates.map fun B => (⟨B.root,s,L.time,keys B.root,
    chosen.any (·.root == B.root)⟩ : ReleaseCheck p.n)
  let L := {L with releaseChecks := checks.reverse ++ L.releaseChecks}
  match chosen with
  | none => L
  | some B =>
    let b := B.acPayload.bid
    let data := if B.proposer = L.key then B.input else (L.offered.lookup b).getD B.input
    let m : Candidate p.n := (.data (.ac (.envelope ⟨L.key,s,B.root,data⟩)),
      L.seen.filter fun o => o.auth ≠ .none)
    {L with released := b :: L.released, outbox := L.outbox ++ [m]}

open Classical in
/-- Retry unblocked items in queue order. Each retry removes one deferred item;
its admission may in turn enable an earlier grandchild. Parts were already processed. -/
noncomputable def retry : Nat → Local ep p → Local ep p
  | 0, L => L
  | k+1, L => match L.pending.find? (fun (o,_) => decide (¬ missingDependency L o)) with
    | none => L
    | some e => retry k (release (ingest {L with pending := L.pending.erase e} e.1 e.2))

open Classical in
/-- Note the authenticated item content before processing any part can trigger a vote.
The engine supplies the item's digest and checks eligibility for the signed role. -/
noncomputable def noteProposals (L : Local ep p) (objects : List (Object p.n))
    (ds : List (Item p.n × Nat)) : Local ep p :=
  let receipts := objects.foldl (fun acc o => match o.auth, o.msg with
    | .signed _ (.proposer s), .item i =>
      match ds.lookup i with
      | some d => if i.slot = s then acc.insert (s,taggedRoot ep.genesisRoot d) else acc
      | none => acc
    | _,_ => acc) L.node.ac.proposalReceipts
  {L with node := {L.node with ac := {L.node.ac with proposalReceipts := receipts}}}

noncomputable def process (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Local ep p :=
  o.parts.reverse.foldl (fun u x =>
    let v := release (ingest u x ds)
    retry v.pending.length v) (noteProposals L o.parts ds)

open Classical in
/-- Only the sender observes its own data at actual authenticated release. This is a local
observation, not a second broadcast or a completion at a remote reader. The sender records only
the released object itself: its carried parts authenticate and back it, but are not processed
again (incoming objects go through `process`). -/
noncomputable def recordOwn (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :=
  let U := let v := release (ingest (noteProposals L [o] ds) o ds)
           retry (if L.atTick then 0 else v.pending.length) v
  match o.msg with
  | .data (.ac (.envelope e)) =>
    if e.signer = L.key ∧ authentic o (.envelope e) ∧
        (∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id) then
      let V := transition U (Goldilocks.Node.onMessage U.key U.node U.time
        (.observation ⟨e.slot,e.root,e.payload⟩))
      retry (if L.atTick then 0 else V.pending.length) V else U
  | _ => U

open Classical in
noncomputable def act (L : Local ep p) (d : Duty) : Local ep p × List (Candidate p.n) :=
  match d with
  | .retry =>
    let U := retry L.pending.length L
    ({U with outbox := []},U.outbox)
  | .receive t =>
    let U := L.inbox.foldl (fun u (o,ds) => process u o ds) {L with time := t, inbox := []}
    ({U with outbox := []},U.outbox)
  | .tick t =>
    let r := Goldilocks.Node.acCall L.key L.node t .tick
    let U := transition L (r.1,[r.2])
    ({U with outbox := []},U.outbox)
  | .propose s =>
    let r := Goldilocks.Node.acProposal L.node L.time
    match r.2.2 with
    | none => ({L with node := r.1},[])
    | some (d,h) =>
      let evidence := AC.proposalEvidence (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time
      let i : Item p.n := ⟨parentRef ep.genesisRoot d.head.root,s,L.node.ac.input,
        L.node.fg.proposalAttestations d.head,{h with paymentEvidence := evidence}⟩
      ({L with node := r.1},[(.item i,L.seen.filter fun o => o.auth ≠ .none)])
  | .offer s =>
    let b : Bid p.n := ⟨s,L.key,L.node.ac.input,ep.bidValue L.key.val⟩
    if b.value ≤ ep.collateral L.key.val then
      ({L with offered := (b,L.node.ac.input) :: L.offered},[(.data (.ac (.bid b)),[])])
    else (L,[])
  | .release =>
    let U := release L
    ({U with outbox := []},U.outbox)
  | .attest =>
    -- The FG update of composition.tex: only at a public time with `sign(y, t)`, which for
    -- ePBS is the stock default calendar (every public time may sign); otherwise the whole
    -- update, including the AC source read, is skipped.
    if ¬ (params L).toParams.IsPublic L.time then (L,[]) else
    let r := Goldilocks.Node.acToFG L.node L.time
    match r.2.2 with
    | none => ({L with node := r.1},[])
    | some B => match r.1.fg.attest r.1.record L.key B with
      | none => ({L with node := r.1},[])
      | some (a,record) => ({L with node := {r.1 with record}},[(.data (.fg a),[])])

noncomputable def chain (L : Local ep p) : Output → List (Beacon p.n × Status)
  | o =>
    let tip := match o with
      | .confirmed => AC.refinedTip (params L) L.node.ac (Goldilocks.Node.frame L.node) L.time
      | .finalized => ⟨L.node.fg.F.root,.pending⟩
    refinedPath (L.node.ac.blocks.map Prod.fst) tip

open Classical in
noncomputable def out (L : Local ep p) (o : Output) : Consensus.Ledger :=
  ((chain L o).flatMap fun (B,s) => if B.slot = 0 then [] else Blocks.decodeTxs B.input ++
    (if s = .full then (L.node.ac.envelopes.find? (fun e => decide (e.1.Binds B id))).toList.flatMap
      (fun e => Blocks.decodeTxs e.1.payload) else [])).eraseDups

end Family

open Classical in
/-- Direct L1 family. A delivery is buffered only until its first, time-carrying delivery
duty, so signature validation and first receipt stamps use the arrival time. -/
noncomputable def epbsFamily (ep : EpbsParams) : Model.ProtocolFamily epbsSchema := fun p =>
  let slot := fun t : Time => (t / (4*p.ΔAC)).toNat
  { State := Family.Local ep p, Durable := Family.Local ep p
    Role := Role, Duty := Duty, Item := Wire.Item p.n, Body := Wire.Body p.n
    decRole := inferInstance, decItem := Classical.decEq _, decBody := Classical.decEq _
    cntItem := inferInstance
    tokensCover := ⟨⟨fun d => d.val.elim, fun x => x.val.elim⟩⟩
    selSpec := selection ep p.n
    role := fun d => match d with
      | .propose s => .proposer s | .offer _ | .release => .builder
      | .attest => .fg | _ => .localDuty
    candidateRole := fun _ m => match m with
      | .item i => .proposer i.slot | .data (.ac m) => Wire.msgRole m
      | .data (.fg _) => .fg | _ => .localDuty
    participationRole := fun t => if t % (4*p.ΔAC) = p.ΔAC then some (.c1 (slot t)) else none
    duties := fun t => [.tick t] ++
      (if t > 0 ∧ t % (4*p.ΔAC) = 0 then [.propose (slot t)] else []) ++
      (if t % (4*p.ΔAC) = 2*p.ΔAC then [.offer (slot t+1)] else []) ++
      [.receive t,.release,.attest,.retry]
    deliverDuties := fun t => [.receive t,.release]
    init := fun k own _ => Family.init ep p k own
    clock := fun L t tx => {L with
      time := t, relay := [], atTick := true
      node := {L.node with ac := {L.node.ac with input := Blocks.encodeTxs tx}}}
    act := Family.act
    process := fun L o ds => {L with atTick := false, relay := [], inbox := L.inbox ++ [(o,ds)]}
    recordOwn := Family.recordOwn
    gossip := fun L _ => if L.relay.isEmpty then [] else [(.data .forwarded,L.relay)]
    durable := id
    restore := fun k L t => {L with
      time := t, pending := [], inbox := [], outbox := [], atTick := false
      node := (Goldilocks.Node.restart k L.node t).1}
    out := fun o L => Family.out L o
    conflicts := fun o u => match o.msg,u.msg with
      | .data (.fg a),.data (.fg b) => decide (Goldilocks.FG.slashable a b)
      | _,_ => false
    isFGAtt := fun o => ∃ a, o.msg = .data (.fg a) ∧ o.auth = .signed a.val .fg }

noncomputable abbrev epbsSystem (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] :=
  Model.sysOf epbsSchema (epbsFamily ep) V

end Consensus.EpbsGoldilocks

end
