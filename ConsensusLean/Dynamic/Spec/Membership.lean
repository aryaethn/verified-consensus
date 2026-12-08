module
public import ConsensusLean.Spec.Problem.CorrectProtocol
public import ConsensusLean.Dynamic.Spec.Weights
public import Mathlib.Data.Nat.Pairing

/-! # Canonical membership and the public change-latency contract

The problem fixes one membership outcome. Requests in a committed log determine the validator
set by one canonical function, `members`: deposits add their amount to their owner, and exits
zero their owner. Protocols differ only in how and when they apply requests (the mechanism).
Scope: membership changes only through these requests. Stake changes that come from no
request (rewards, inactivity leak, ejection, slashing) are outside the dynamic claim. -/

@[expose] public section
namespace Consensus.Valset
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Protocol key slots, fixed before a run chooses its key-to-person map. -/
abbrev Slot (V : Type) [Fintype V] := Fin (Fintype.card V)

/-- Read a slot vector over persons through the run's fixed key map. -/
def pull (e : Slot V ≃ V) (w : Weight (Slot V)) : Weight V :=
  fun v => w (e.symm v)

/-- Public timing of a dynamic mechanism, fixed before execution. `changeLatency` is the
advertised change latency in ΔAC units, measured from a request's finalized inclusion; it is
a public number per mechanism and contract index, like the stock latencies. The problem
places no bound on it here; a bound, if adopted, constrains this one field. -/
structure Service (Idx : Type) where
  epochDuration : Nat
  epochDuration_pos : 0 < epochDuration
  changeLatency : Idx → Nat

/-- Committed log entries: request transactions with their inclusion epoch, and the
mechanism's handoff markers. `members` reads only the requests. -/
inductive Entry where
  | request (tx : Tx) (epoch : Nat)
  | handoff (epoch finalizedEpoch : Nat)
  deriving DecidableEq

abbrev CommittedLog := List Entry

def Entry.epoch : Entry → Nat
  | .request _ t => t
  | .handoff t _ => t

def EpochsThrough (L : CommittedLog) (t : Nat) : Prop := ∀ e ∈ L, e.epoch ≤ t

def LogOrdered (L : CommittedLog) : Prop := L.Pairwise (fun a b => a.epoch ≤ b.epoch)

def requestTx : Entry → Option Tx
  | .request x _ => some x
  | .handoff _ _ => none

/-- The two request kinds. A deposit carries its amount; an exit carries none. -/
inductive RequestKind where
  | deposit (amount : Nat)
  | exit
  deriving DecidableEq

/-- A decoded request: the owner's key slot, its kind and the owner's nonce. -/
structure Request (n : Nat) where
  owner : Fin n
  kind : RequestKind
  nonce : Nat
  deriving DecidableEq

/-- The problem-fixed transaction format. `x` unpairs to `(o, rest)`: `o = 0` is ownerless,
otherwise the owner is slot `o - 1`, which must exist. `rest` unpairs to `(k, nonce)`: `k = 0`
is an exit and `k = a + 1` a deposit of amount `a`. Ownerless and malformed transactions are
not requests.

Requests are not authenticated: Tx is opaque and there is no signature check, so every
well-formatted fresh request applies, including an unfunded deposit or a forged exit. The
non-vacuity witnesses satisfy `OwnerSubmitted`: a finalized request whose owner is honest was
submitted by that owner. That run condition stands in for signature unforgeability. -/
def Request.decode (n : Nat) (x : Tx) : Option (Request n) :=
  let (o, rest) := Nat.unpair x
  let (k, nonce) := Nat.unpair rest
  if h : 0 < o ∧ o - 1 < n then
    some ⟨⟨o - 1, h.2⟩, if k = 0 then .exit else .deposit (k - 1), nonce⟩
  else none

/-- Genesis membership: one unit per key slot. A setup-dependent seed would change only
this definition. -/
def genesis (n : Nat) : Weight (Fin n) := fun _ => 1

/-- Canonical membership state: the weights and the replay keys already used. -/
abbrev MemberState (n : Nat) := Weight (Fin n) × List (Fin n × Nat)

/-- One request. A replayed `(owner, nonce)` is ignored; a deposit adds its amount to the
owner, and an exit zeroes the owner and always applies. -/
def applyRequest {n : Nat} (s : MemberState n) (q : Request n) : MemberState n :=
  if (q.owner, q.nonce) ∈ s.2 then s else
    (Function.update s.1 q.owner (match q.kind with
      | .deposit a => s.1 q.owner + a
      | .exit => 0), s.2 ++ [(q.owner, q.nonce)])

/-- One entry: markers and non-requests change nothing. -/
def memberStep {n : Nat} (s : MemberState n) : Entry → MemberState n
  | .request x _ => match Request.decode n x with
    | some q => applyRequest s q
    | none => s
  | .handoff _ _ => s

/-- Canonical membership of the occurrences of `L` indexed by `A`, in log order. -/
def membersOn {n : Nat} (L : CommittedLog) (A : Finset Nat) : Weight (Fin n) :=
  (L.zipIdx.foldl (fun s (e, i) => if i ∈ A then memberStep s e else s)
    (genesis n, [])).1

/-- Canonical membership of a whole committed log. -/
def members {n : Nat} (L : CommittedLog) : Weight (Fin n) :=
  membersOn L (Finset.range L.length)

/-- The owner of the request at index `j` of `L`, if it is a request. -/
def ownerAt (n : Nat) (L : CommittedLog) (j : Nat) : Option (Fin n) :=
  match L[j]? with
  | some (.request x _) => (Request.decode n x).map (·.owner)
  | _ => none

/-- Index `j` of `L` is a request. -/
def IsRequestAt (n : Nat) (L : CommittedLog) (j : Nat) : Prop :=
  (ownerAt n L j).isSome

/-- An applied set of indexed occurrences of `L`: within the log and downward closed per
owner, so each owner's requests apply in log order. It need not be a global prefix. -/
structure AppliedSet (n : Nat) (L : CommittedLog) (A : Finset Nat) : Prop where
  inLog : ∀ i ∈ A, i < L.length
  perOwner : ∀ i ∈ A, ∀ j < i, ownerAt n L j ≠ none → ownerAt n L j = ownerAt n L i → j ∈ A

/-- Timing is fixed by the problem, not selected by the implementation or a proof. There is
no policy class: membership is canonical, and only the mechanism's service is public data. -/
structure CapabilityContract (Prog : Type) where
  base : Contract Prog
  service : Service base.Idx

end
end Consensus.Valset
end
