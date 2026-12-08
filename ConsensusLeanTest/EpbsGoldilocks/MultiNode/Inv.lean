module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Frames
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Offers
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Avail
public import ConsensusLean.Lemmas.Model.Objects

@[expose] public section

/-! # The two-node run: the node invariant

`Inv b it k ph T R L`: node state `L` of key `k` in phase `ph` (`false` before it admits the slot-1
block, `true` after), at time `T`, for the bid `b` of key `k1` and the item `it` that key `k0`
proposes, with beacon `blk it`. Its AC state is `Clean` with the frame predicate `FOK`; its FG store
is the initial one or holds exactly genesis and `blk it`; its AC blocks are genesis at `0` and
`blk it` from `4`; no lock exists before the block; nothing is pending; the proposer fields are its
own.
Every observation is of `blk it`'s payload and every held envelope binds `blk it`, both after the
block and stamped from `4` and by the current time; held envelopes stamped before `R.envT` are
recorded in `R.envs`. Every held offer is `b` and every own offer is `b` with its digest. Every
object it has seen, relays or queues is `ObjGood`: clean AC messages, bids only `b`, envelopes only
binding `blk it` after the block, samples only of its payload after the block, FG attestations only
after it, and no item but `it`, signed by `k0` for slot `1`. The requirements `R` record what the
state must still contain. -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit

noncomputable abbrev Loc := Family.Local ep2 pub2

section Good

variable (b : Bid pub2.n) (it : Wire.Item pub2.n)

/-- A message a node may see in phase `ph`. -/
def MsgGood (ph : Bool) : Model.Msg (Wire.Item pub2.n) (Wire.Body pub2.n) → Prop
  | .data (.ac m) => GoodMsg 0 m ∧ (∀ P, m = .envelope P → ph = true ∧ P.Binds (blk it) id) ∧
      (ph = false → ∀ v, m = .head v → v.slot = 0) ∧ (∀ x, m = .bid x → x = b) ∧
      ∀ p, m = .observation p → ph = true ∧ p = payloadId (blk it)
  | .data (.fg _) => ph = true
  | .data .forwarded | .data (.forward _) | .data (.messageForward _ _) => True
  | .item i => ph = true ∧ i = it

/-- A part: a good message, and an item only as signed by `k0` for slot `1`. -/
def PartGood (ph : Bool) (x : Wire.Object pub2.n) : Prop :=
  MsgGood b it ph x.msg ∧ ∀ i, x.msg = .item i → x.auth = .signed k0 (.proposer 1)

def ObjGood (ph : Bool) (o : Wire.Object pub2.n) : Prop := ∀ x ∈ o.parts, PartGood b it ph x

/-- What the run's proposed item satisfies (`itemOf_ok` proves it for the actual item). -/
structure ItemOK : Prop where
  parent : it.parent = none
  slot : it.slot = 1
  atts : it.atts = []
  pp : it.header.parentPayload = none
  heads : ∀ v ∈ it.header.heads.held, GoodHead 0 v
  bid : it.header.bid = b
  ext : b.builder ≠ k0

end Good

/-- What a node state must still contain (blocks, observations, held envelopes, held and own
offers and seen objects recorded so far), and the objects its seen log, relay and queue may
reference (at the engine: the closure of its log). -/
structure Req where
  blocks : List (Blk × Time) := []
  obs : List (SampleObs × Time) := []
  offers : List (Bid pub2.n) := []
  offered : List (Bid pub2.n × Nat) := []
  seen : List (Wire.Object pub2.n) := []
  envT : Time := 0
  envs : List (Envelope pub2.n × Time) := []
  envReq : List (Envelope pub2.n × Time) := []
  objs : Set (Wire.Object pub2.n) := Set.univ

section Inv

variable (b : Bid pub2.n) (it : Wire.Item pub2.n)

/-- The node invariant. -/
structure Inv (k : Fin pub2.n) (ph : Bool) (T : Time) (R : Req) (L : Loc) : Prop where
  key : L.key = k
  now : L.time = T
  item : ph = true → ItemOK b it
  clean : Clean 0 (FOK (blk it)) L.node.ac
  fg0 : ph = false → L.node.fg = st0
  fg1 : ph = true → Store0 L.node.fg ∨ Store1 (blk it) L.node.fg
  blocks : ∀ e ∈ L.node.ac.blocks, e = (Gen, 0) ∨ (ph = true ∧ e.1 = blk it ∧ 4 ≤ e.2)
  locks : ph = false → L.node.ac.locks = []
  votes0 : ph = false → ∀ e ∈ L.node.ac.heads, e.1.slot = 0
  time : ph = true → 4 ≤ L.time ∧ L.time ≤ 5
  pending : L.pending = []
  inbox : L.inbox = []
  seen : ∀ o ∈ L.seen, ObjGood b it ph o
  relay : ∀ o ∈ L.relay, ObjGood b it ph o
  outbox : ∀ c ∈ L.outbox, MsgGood b it ph c.1 ∧ ∀ o ∈ c.2, ObjGood b it ph o
  rt : L.node.ac.restartTime = ⊥
  obsT : ∀ e ∈ L.node.ac.observations, e.2 ≤ L.time
  obs : ∀ e ∈ L.node.ac.observations, ph = true ∧ e.1 = payloadId (blk it) ∧ 4 ≤ e.2
  env : ∀ e ∈ L.node.ac.envelopes, ph = true ∧ e.1.Binds (blk it) id ∧ 4 ≤ e.2
  envSnap : ∀ e ∈ L.node.ac.envelopes, e.2 < R.envT → e ∈ R.envs
  envT : R.envT ≤ L.time
  envLe : ∀ e ∈ L.node.ac.envelopes, e.2 ≤ L.time
  stamped : ∀ e ∈ L.node.ac.envelopes,
    ∃ u, ((⟨e.1.slot, e.1.root, e.1.payload⟩ : SampleObs), u) ∈ L.node.ac.observations
  released0 : ph = false → L.released = []
  res0 : ph = false → L.reservations = []
  pk : L.node.ac.proposerKey = k
  offers : ∀ x ∈ L.node.ac.offers, x = b
  offered : ∀ x ∈ L.offered, x = (b, b.digest)
  reqFix : ∀ e ∈ R.blocks, eraseBlock e.1 = e.1
  reqB : ∀ e ∈ R.blocks, e ∈ L.node.ac.blocks
  reqO : ∀ e ∈ R.obs, e ∈ L.node.ac.observations
  reqE : ∀ e ∈ R.envReq, e ∈ L.node.ac.envelopes
  reqOffers : ∀ x ∈ R.offers, x ∈ L.node.ac.offers
  reqOffered : ∀ x ∈ R.offered, x ∈ L.offered
  reqSeen : ∀ o ∈ R.seen, o ∈ L.seen
  syncS : ∀ o ∈ L.seen, o ∈ R.objs
  syncR : ∀ o ∈ L.relay, o ∈ R.objs
  syncO : ∀ c ∈ L.outbox, ∀ o ∈ c.2, o ∈ R.objs
  wrappers : ∀ w ∈ L.wrappers, ObjGood b it ph w.2
  forwards : ∀ f ∈ L.forwards, ∀ x ∈ f.2.2, ObjGood b it ph x

end Inv

end Consensus.EpbsGoldilocks.MultiNode
