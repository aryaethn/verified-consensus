module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Views
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State

@[expose] public section

/-! # Refined targets and role-separated ballot views

Signature checks are supplied by the authenticated message layer. A ballot is the signed
content, not a byte-string signature: two encodings of the same ballot are not equivocation.
See `specs/epbs-goldilocks/tex/spec.tex` §Votes and views. -/

namespace Consensus.EpbsGoldilocks

inductive Status where
  | pending | full | empty
  deriving DecidableEq

structure Node where
  root : Nat
  status : Status
  deriving DecidableEq

/-- Positive and negative payload-receipt votes both name the reassessed head and digest. -/
structure Sample where
  root : Nat
  digest : Nat
  yes : Bool
  deriving DecidableEq

structure Ballot (n : Nat) (Target : Type) where
  signer : Fin n
  slot : Nat
  target : Target
  deriving DecidableEq

abbrev HeadVote (n : Nat) := Ballot n Node
abbrev PtcVote (n : Nat) := Ballot n Sample

/-- The two roles instantiate the same held/resolved pool at different target types. -/
abbrev Pool (n : Nat) (α : Type) := List (Ballot n α × Time)

variable {n : Nat} {α : Type}

open Classical in
noncomputable def Pool.receive (pool : Pool n α) (sp : Goldilocks.AC.ACParams) (t : Time)
    (verifiedAssigned : Ballot n α → Prop) (v : Ballot n α) : Pool n α :=
  let prior := (pool.map Prod.fst).filter fun w => w.slot = v.slot ∧ w.signer = v.signer
  if verifiedAssigned v ∧ v.slot ≤ sp.slot t ∧ sp.slot t ≤ v.slot + 1 ∧
      v ∉ prior ∧ prior.length < 2 then (v, t) :: pool else pool

/-- A declared name counts with its authenticated original or a pair proving equivocation
in the same role, slot and seat. The witnesses do not thereby enter the frozen view. -/
def Pool.counts (pool : Pool n α) (v : Ballot n α) : Prop :=
  let held := pool.map Prod.fst
  v ∈ held ∨ ∃ a ∈ held, ∃ b ∈ held, a ≠ b ∧ a.slot = v.slot ∧ b.slot = v.slot ∧
    a.signer = v.signer ∧ b.signer = v.signer

/-- A held view and its resolved support. In a header the HEAD entries are unsigned names. -/
structure Declaration (n : Nat) (α : Type) where
  held : Finset (Ballot n α)
  support : Finset (Ballot n α)

abbrev PtcPool (n : Nat) := Pool n Sample

/-- Root-relative local count, never carried by a proposal. -/
structure PtcCount (n : Nat) where
  target : Sample
  participants : Finset (Fin n)
  yes : Nat

open Classical in
noncomputable def PtcCount.score (p : PtcCount n) (positive : Sample → Prop) : Nat :=
  if positive p.target then p.yes else 0

/-- A seat contributes to at most one side of this exact split. `none` is abstention.
The proposer uses its whole batch; a voter discounts late ballots only on the side
opposite the unique proposal's binding (or late YES by default). -/
def ptcSeat (pool : PtcPool n) (slot : Nat) (yes : Sample) (k : Fin n) (cut : Time)
    (proposer fullBound : Bool) : Option Bool :=
  let own := pool.filter fun e => e.1.slot == slot && e.1.signer == k
  let liveYes := own.any fun e => e.1.target == yes
  let liveNo := own.any fun e => e.1.target != yes
  let pair := (own.map Prod.fst).eraseDups.length > 1
  if proposer then
    if own.isEmpty then none else some (liveYes && !liveNo)
  else if fullBound then
    if liveYes ∨ pair then some true else if own.any (·.2 < cut) then some false else none
  else if liveNo ∨ pair then some false else if own.any (·.2 < cut) then some true else none

def ptcCount (pool : PtcPool n) (slot : Nat) (target : Sample) (cut : Time)
    (proposer fullBound : Bool) : PtcCount n :=
  let seat := fun k => ptcSeat pool slot target k cut proposer fullBound
  ⟨target, Finset.univ.filter (fun k => (seat k).isSome),
    (Finset.univ.filter fun k => seat k = some true).card⟩

open Classical in
noncomputable def Pool.read (pool : Pool n α) (slot : Nat) (cut : Goldilocks.AC.ETime)
    (resolved : Ballot n α → Goldilocks.AC.ETime) : Declaration n α :=
  let held := ((pool.filter fun (v, t) => v.slot = slot ∧ Goldilocks.AC.ETime.of t < cut).map
    Prod.fst).toFinset
  ⟨held, held.filter fun v => resolved v < cut⟩

open Classical in
/-- Frozen entries survive; late local ballots are not an input. An invalid entry is ignored,
and a signed but unresolved entry counts only toward participation/conflict. -/
noncomputable def Declaration.merge (base : Declaration n α) (slot : Nat)
    (decls : List (Declaration n α)) (verifiedAssigned resolved : Ballot n α → Prop) :
    Declaration n α :=
  decls.foldl (fun acc d =>
    let backed := d.held.filter fun v => v.slot = slot ∧ verifiedAssigned v
    ⟨acc.held ∪ backed, acc.support ∪ ((backed ∩ d.support).filter resolved)⟩) base

open Classical in
noncomputable def Declaration.participants (d : Declaration n α) := d.held.image Ballot.signer

open Classical in
/-- A direct positive needs resolved support and no conflicting held signature. Only fork
choice on an older split gives wildcard credit to a conflicting signer. -/
noncomputable def Declaration.score (d : Declaration n α) (positive : α → Prop)
    (wildcard : Bool := false) : Nat :=
  ((d.participants).filter fun i =>
    let own := d.held.filter fun v => v.signer = i
    if 1 < own.card then wildcard = true
    else ∃ v ∈ own, v ∈ d.support ∧ positive v.target).card

structure Bid (n : Nat) where
  slot : Nat
  builder : Fin n
  digest : Nat
  value : Nat
  deriving DecidableEq

/-- Payload identity (slot, root, digest) bound by an envelope and stamped on receipt. -/
structure PayloadId where
  slot : Nat
  root : Nat
  digest : Nat
  deriving DecidableEq

/-- A payload receipt stamp, recorded on envelope receipt, never an ambient availability query. -/
abbrev SampleObs := PayloadId

/-- One exact-root C1 certificate carried independently of consensus declarations. -/
structure PaymentEvidence (n : Nat) where
  root : Nat
  votes : Finset (HeadVote n)

/-- A child commits its parent's status and, for FULL, its digest. `none` is EMPTY. -/
structure Header (n : Nat) where
  parentPayload : Option Nat
  bid : Bid n
  heads : Declaration n Node
  paymentEvidence : List (PaymentEvidence n) := []

abbrev Beacon (n : Nat) := Goldilocks.Block n (List (Goldilocks.FG.Att n)) (Header n)
abbrev Frame (n : Nat) := Goldilocks.Frame n (List (Goldilocks.FG.Att n)) (Header n)

/-- Identity bound by the exact envelope for a beacon. -/
def payloadId (B : Beacon n) : PayloadId := ⟨B.slot, B.root, B.acPayload.bid.digest⟩

structure Envelope (n : Nat) where
  signer : Fin n
  slot : Nat
  root : Nat
  payload : Nat
  deriving DecidableEq

def Envelope.Binds (P : Envelope n) (B : Beacon n) (digest : Nat → Nat) : Prop :=
  P.signer = B.acPayload.bid.builder ∧ P.slot = B.slot ∧ P.root = B.root ∧
    digest P.payload = B.acPayload.bid.digest

/-- A held binding envelope whose payload the node has received (`sampled`, a receipt stamp).
Receipt is local, not a proof of availability elsewhere and not an optimistic confirmation. -/
def ReadyPayload (B : Beacon n) (signed sampled : Envelope n → Prop) (digest : Nat → Nat) :=
  ∃ P, signed P ∧ P.Binds B digest ∧ sampled P


open Classical in
noncomputable def payloadBallot (i : Fin n) (slot : Nat) (head : Beacon n)
    (signed sampled : Envelope n → Prop) (digest : Nat → Nat) : PtcVote n :=
  ⟨i, slot, ⟨head.root, head.acPayload.bid.digest,
    decide (ReadyPayload head signed sampled digest)⟩⟩

/-- Both roles use the same strict freeze on the existing four-delay clock. -/
noncomputable def mergedRead (sp : Goldilocks.AC.ACParams) (origin : Nat) (pool : Pool n α)
    (decls : List (Declaration n α)) (stamp : Ballot n α → Goldilocks.AC.ETime)
    (verifiedAssigned resolved : Ballot n α → Prop) : Declaration n α :=
  let cut := Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (origin + 1))
  (Pool.read pool origin cut stamp).merge origin decls verifiedAssigned resolved

end Consensus.EpbsGoldilocks

end
