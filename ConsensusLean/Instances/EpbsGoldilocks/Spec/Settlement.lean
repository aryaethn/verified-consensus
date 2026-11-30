module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

@[expose] public section

/-! # Waiting release and best-effort settlement

Fold an exact confirmed prefix, oldest first, from its opening ledger. A reorganization
replaces the input prefix; no spent flag from a losing branch survives. Evidence is a side
input keyed by carrier root, not an AC validity condition. -/

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- Reconstruct the canonical prefix from retained headers, including strict ancestors
pruned from the FG frame. Only a matching parent binding contributes its status. -/
noncomputable def refinedPath (blocks : List (Beacon n)) (tip : Node) : List (Beacon n × Status) :=
  let rec collect : Nat → Node → List (Beacon n × Status)
    | 0, _ => []
    | k + 1, x => match blocks.find? (fun B => B.root == x.root) with
      | none => []
      | some B =>
        let parent := B.parent.bind fun p => blocks.find? (fun C => C.root == p && C.slot < B.slot)
        let before := match parent with
          | none => []
          | some C => collect k ⟨C.root,
              if B.acPayload.parentPayload = some C.acPayload.bid.digest then .full else .empty⟩
        before ++ [(B, x.status)]
  collect blocks.length tip

def releaseCount (N : Nat) := (3 * N + 4) / 5
def paymentCount (N : Nat) := (4 * N + 4) / 5

open Classical in
/-- Count exact signatures, not fork-choice scores. A conflicting signature neither counts
for this root nor cancels another signature actually cast on it. -/
noncomputable def exactSigners (B : Beacon n) (assigned : Finset (Fin n))
    (verified : HeadVote n → Prop) (votes : Finset (HeadVote n)) :=
  assigned.filter fun i => ∃ v ∈ votes, verified v ∧ v.signer = i ∧ v.slot = B.slot ∧
    v.target.root = B.root

def releaseSignal (B : Beacon n) (assigned : Finset (Fin n)) (verified : HeadVote n → Prop)
    (resolvedByCut : Finset (HeadVote n)) : Prop :=
  assigned.Nonempty ∧
    releaseCount assigned.card ≤ (exactSigners B assigned verified resolvedByCut).card

structure Ledger (n : Nat) where
  balance : Fin n → Int
  spent : Finset (Bid n)
  /-- Reservations on the EMPTY prefix already traversed, eligible for later carriage. -/
  emptyBids : List (Beacon n)

/-- Root commits the entire reservation. Builder collateral is reserved before the fold,
and independent of voting weight. Both settlement paths share the same spent key. -/
def Ledger.pay (L : Ledger n) (B : Beacon n) : Ledger n :=
  let b := B.acPayload.bid
  if b ∈ L.spent ∨ b.builder = B.proposer then L else
    {L with spent := insert b L.spent, balance := fun i =>
      L.balance i - (if i = b.builder then (b.value : Int) else 0) +
        (if i = B.proposer then (b.value : Int) else 0)}

open Classical in
noncomputable def ledgerFold (opening : Fin n → Int) (signed : Envelope n → Prop)
    (digest : Nat → Nat) (committee : Nat → Finset (Fin n)) (verified : HeadVote n → Prop)
    (evidence : Nat → List (PaymentEvidence n)) (chain : List (Beacon n × Status)) : Ledger n :=
  chain.foldl (fun L (C, status) =>
    let L' := L.emptyBids.foldl (fun acc B =>
      let seats := committee B.slot
      if B.slot < C.slot ∧ C.slot ≤ B.slot + 2 ∧ seats.Nonempty ∧
          ∃ e ∈ evidence C.root, e.root = B.root ∧
            paymentCount seats.card ≤ (exactSigners B seats verified e.votes).card
      then acc.pay B else acc) L
    match status with
    | .pending => L'
    | .empty => {L' with emptyBids := C :: L'.emptyBids}
    | .full => if FullHeld signed digest C then L'.pay C else L') ⟨opening, ∅, []⟩

end Consensus.EpbsGoldilocks

end
