module
public import Mathlib.Order.WithBot
public import Mathlib.Data.Set.Defs
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Schedule

@[expose] public section

/-! # Goldilocks AC: votes, payload, state

goldilocks-spec.tex §"State" and §"Votes and views".

* The wire message is the head vote `(val_index, s, H)`, which names its head by root.
  Signatures are not modelled (as for the FG's attestations): the signer of a vote is its
  validator, and unforgeability is a run premise (claims §"Runs"). The own committee test is the
  vote permission `mayVote` of the state, installed by the execution at init; at the
  population-wide binding it permits every slot (the spec's committee `V`).
* The payload of a block is `(declared_head_votes, support_bits)`: the declared head votes as
  `Vote` triples (the slot is the implicit `B.slot − 1`; a declaration is not a signed vote and
  is never admitted), and the support list, the entries the bits mark.
* The state `𝒜 = (head_votes[·], timestamp[·], saved_confirmation[·], locks, latest_confirmed,
  voted_slot, restart_time)`, with the vote permission `mayVote`. The AC holds
  blocks only by name (root). Stamps are on the extended time line `ETime` (`⊥ = −∞`,
  `⊤ = +∞`): `timestamp[genesis] = −∞`, and a vote or block the AC never accepted reads `+∞` (no
  rule reads such a stamp at a reachable state). `restart_time` is `−∞` before any restart.
  Saved confirmations are kept for every integer slot, negative ones included (`⊥` initially). -/

namespace Consensus.Goldilocks.AC

/-- A head vote `(val_index, s, H)`: validator `val`, slot `slot`, head named by root. -/
structure Vote (n : Nat) where
  /-- The validator (the signer). -/
  val : Fin n
  /-- The slot of the vote. -/
  slot : Nat
  /-- The root of the head. -/
  head : Nat
  deriving DecidableEq

/-- The AC payload of a block: its declared head votes and its support list (the entries the
support bits mark). -/
abbrev Payload (n : Nat) := List (Vote n) × List (Vote n)

/-- A lock `(B, j, f, e)`: a block (by root), the slot of the confirmation that wrote it, the
fast bit, and its expiry. -/
structure Lock where
  /-- The root of the locked block. -/
  block : Nat
  /-- The slot of the confirmation that wrote the lock. -/
  slot : Nat
  /-- The fast bit. -/
  fast : Bool
  /-- The last slot of its life (inclusive), fixed at its write (for every lock the AC writes,
  `slot + 2 ≤ expiry ≤ slot + k`). -/
  expiry : Nat
  deriving DecidableEq

/-- The extended time line: `⊥ = −∞`, `⊤ = +∞`. -/
abbrev ETime := WithBot (WithTop Time)

/-- A finite time on the extended line. -/
def ETime.of (t : Time) : ETime := ((t : WithTop Time) : WithBot (WithTop Time))

/-- The Goldilocks AC state. -/
structure ACState (n : Nat) where
  /-- The slot's votes and their first acceptance times, in admission order. -/
  entries : Nat → List (Vote n × Time)
  /-- `timestamp[x]` of a block, by root (`−∞` for genesis, `+∞`: never). -/
  blockStamp : Nat → ETime
  /-- `saved_confirmation[s]`: the result of the slot-`s` update (a root), or `⊥`. -/
  saved : Int → Option Nat
  /-- `locks`: the set of locks. -/
  locks : Set Lock
  /-- `latest_confirmed`: the stored confirmed block (a root). -/
  latestConfirmed : Nat
  /-- `voted_slot`: the latest slot whose voting transition passed the joining, timing and
  readiness guards, including an attempt the permission `mayVote` denies (which emits no vote);
  `−1` initially. -/
  votedSlot : Int
  /-- `restart_time`: the time of the latest restart (`−∞` initially). -/
  restartTime : WithBot Time
  /-- Own historical vote permission, installed by the execution at init and kept across
  restarts by `ac_restart` (`acRestart`). The population-wide stock binding permits every slot. -/
  mayVote : Nat → Bool := fun _ => true

namespace ACState

variable {n : Nat}

/-- Vote identities in admission order. -/
def pool (A : ACState n) (s : Nat) := (A.entries s).map Prod.fst

/-- First acceptance time, or `+∞` for an absent vote. -/
def voteStamp (A : ACState n) (v : Vote n) : ETime :=
  ((A.entries v.slot).lookup v).elim ⊤ ETime.of

/-- Append a newly admitted vote to its slot. -/
def append (A : ACState n) (v : Vote n) (t : Time) :=
  { A with entries := Function.update A.entries v.slot (A.entries v.slot ++ [(v, t)]) }

/-- `initial_ac()`: empty pools and locks, `⊥` saved everywhere, `timestamp = {genesis ↦ −∞}`,
genesis as the confirmed block, `voted_slot = −1`, `restart_time = −∞`. -/
def initial (g : Nat) : ACState n where
  entries := fun _ => []
  blockStamp := fun r => if r = g then ⊥ else ⊤
  saved := fun _ => none
  locks := ∅
  latestConfirmed := g
  votedSlot := -1
  restartTime := ⊥

/-- The slot-`s` pool for an integer slot: empty for a negative slot. -/
def poolAt (A : ACState n) (s : Int) : List (Vote n) := if s < 0 then [] else A.pool s.toNat

end ACState

/-- `joined(𝒜, t)`: `restart_time ≤ t_{slot(t)-1}`, awake with no restart since the start of the
previous slot. -/
def joined (sp : ACParams) (A : ACState sp.n) (t : Time) : Prop :=
  A.restartTime ≤ ((sp.ts ((sp.slot t : Int) - 1) : Time) : WithBot Time)

end Consensus.Goldilocks.AC

end
