module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Ballots

@[expose] public section

/-! # The status step of the refined head walk

The FG frame supplies beacon roots. Status siblings do not become FG roots.
See `specs/epbs-goldilocks/tex/spec.tex` §Fork choice. -/

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

def ChildBinds (B C : Beacon n) (status : Status) : Prop :=
  C.parent = some B.root ∧ B.slot < C.slot ∧ match status with
  | .pending => False
  | .full => C.acPayload.parentPayload = some B.acPayload.bid.digest
  | .empty => C.acPayload.parentPayload = none

/-- Path geometry before domain/viability filtering. A beacon child always binds a status. -/
def RefinedEdge (Φ : Frame n) (a b : Node) : Prop :=
  ∃ B ∈ Φ.tree, B.root = a.root ∧
    ((a.status = .pending ∧ b.root = B.root ∧ b.status ≠ .pending) ∨
     (b.status = .pending ∧ ∃ C ∈ Φ.tree, C.root = b.root ∧ ChildBinds B C a.status))

abbrev Extends (Φ : Frame n) (ancestor tip : Node) :=
  Relation.ReflTransGen (RefinedEdge Φ) ancestor tip

def FullHeld (signed : Envelope n → Prop) (digest : Nat → Nat) (B : Beacon n) :=
  ∃ P, signed P ∧ P.Binds B digest

open Classical in
noncomputable def directMajority (B : Beacon n)
    (ptc : PtcDeclaration n) : Prop :=
  ptc.participants.card < 2 * ptc.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩)

namespace ForkChoice

/-- At the next slot, neither an origin sample nor a wildcard supplies direct support. -/
def directSplit (B : Beacon n) (ptc : PtcDeclaration n)
    (viable : Node → Prop) (signed : Envelope n → Prop) (digest : Nat → Nat) : Prop :=
  viable ⟨B.root, .full⟩ ∧ FullHeld signed digest B ∧ directMajority B ptc

/-- The waiver looks up the beacon's parent root, not the beacon carrying the payload. -/
def parentViable (Φ : Frame n) (B : Beacon n) : Prop :=
  ∃ P ∈ Φ.viableHeads, B.parent = some P.root

open Classical in
/-- A fresh older split guarantees a viable EMPTY child; FULL is eligible only when B's parent
is not viable or FULL has a strict majority, and wins a contest with EMPTY when `e ≤ f`.
The raw head stays PENDING only when EMPTY is not viable and FULL is not eligible. -/
noncomputable def olderStatus (Φ : Frame n) (V : Declaration n Node) (B : Beacon n)
    (viable : Node → Prop) : Status :=
  let F : Node := ⟨B.root, .full⟩
  let E : Node := ⟨B.root, .empty⟩
  let f := V.score (Extends Φ F) true
  let e := V.score (Extends Φ E) true
  let fullEligible := viable F ∧ (¬parentViable Φ B ∨ V.participants.card < 2 * f)
  if fullEligible ∧ (¬viable E ∨ e ≤ f) then .full
  else if viable E then .empty else .pending

end ForkChoice

open Classical in
/-- An origin has no status choice yet. Later splits never reread the origin's votes. -/
noncomputable def chooseStatus (Φ : Frame n) (_anchor : Node) (slot : Nat) (B : Beacon n)
    (heads : Declaration n Node) (ptc : PtcDeclaration n) (viable : Node → Prop)
    (signed : Envelope n → Prop) (digest : Nat → Nat)
    (votes : Declaration n Node := heads) : Status :=
  if slot ≤ B.slot then .pending
  else if slot = B.slot + 1 then
    let F : Node := ⟨B.root, .full⟩
    let E : Node := ⟨B.root, .empty⟩
    let f := votes.score (Extends Φ F) true
    let e := votes.score (Extends Φ E) true
    if viable F ∧ FullHeld signed digest B then
      if ¬viable E ∨ e < f ∨ (e = f ∧ directMajority B ptc) then .full else .empty
    else if viable E then .empty else .pending
  else ForkChoice.olderStatus Φ votes B viable

open Classical in
/-- Start at the justified refined anchor, splitting each previous beacon before considering
binding children. `domain` contains the viable refined nodes in the selected walk domain.
Fuel counts beacon descents, not synthetic status edges. -/
noncomputable def headWalk (Φ : Frame n) (anchor : Node) (slot : Nat) (heads : Declaration n Node)
    (ptc : PtcDeclaration n) (beaconVotes : Declaration n Node)
    (domain : Node → Prop) (signed : Envelope n → Prop)
    (digest : Nat → Nat) : Nat → Beacon n → Status → Node
  | fuel, B, initial =>
    let status := if initial = .pending then
      chooseStatus Φ anchor slot B heads ptc domain signed digest beaconVotes
      else initial
    let here : Node := ⟨B.root, status⟩
    match fuel with
    | 0 => here
    | k + 1 =>
      let score (C : Beacon n) := beaconVotes.score (Extends Φ ⟨C.root, .pending⟩) true
      let eligible (C : Beacon n) := C ∈ Φ.tree ∧ domain ⟨C.root, .pending⟩ ∧
        ChildBinds B C status ∧ (B ∉ Φ.viableHeads ∨ C.slot = slot ∨
          beaconVotes.participants.card < 2 * score C)
      if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ anchor slot heads ptc beaconVotes domain signed digest k h.choose .pending
      else here

end Consensus.EpbsGoldilocks

end
