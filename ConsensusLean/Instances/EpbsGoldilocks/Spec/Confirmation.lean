module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

@[expose] public section

namespace Consensus.EpbsGoldilocks.Confirmation

variable {n : Nat}

/-- Candidates in the frame. C3 excludes origin status children but not their beacon. -/
def Candidate (Φ : Frame n) (s : Nat) (x : Node) : Prop :=
  ∃ B ∈ Φ.tree, Φ.Anc Φ.F B ∧ B.root = x.root ∧ (x.status = .pending ∨ B.slot < s)

/-- The frame's beacon depth, then the status step. Ties use root, then EMPTY before FULL. -/
noncomputable def rank (Φ : Frame n) (x : Node) : Nat :=
  2 * {B ∈ Φ.tree | Extends Φ ⟨B.root, .pending⟩ x}.ncard + if x.status = .pending then 0 else 1

open Classical in
/-- The deepest refined candidate, deterministically ordered for unrelated ties. -/
noncomputable def deepest (Φ : Frame n) (p : Node → Prop) : Option Node :=
  if h : ∃ x, p x ∧ ∀ y, p y → rank Φ y < rank Φ x ∨
      (rank Φ y = rank Φ x ∧ (x.root < y.root ∨
        (x.root = y.root ∧ (x.status = y.status ∨ x.status = .empty)))) then some h.choose else none

/-- Regular support has its early resolution cut; the denominator is the whole batch. -/
noncomputable def getConfirmation (Φ : Frame n) (s : Nat) (V : Declaration n Node) : Option Node :=
  deepest Φ fun x => Candidate Φ s x ∧ V.participants.card < 2 * V.score (Extends Φ x)

open Classical in
/-- Actual extending signatures, not wildcard scores. A signer counts at most once. -/
noncomputable def actual (Φ : Frame n) (V : Declaration n Node) (x : Node) :=
  (V.held.filter fun v => Extends Φ x v.target ∧ ∃ B ∈ Φ.tree, B.root = v.target.root).image
    Ballot.signer

open Classical in
/-- Stock optimism for every permitted candidate, including newly binding headers. -/
noncomputable def optimisticSelect (sp : Goldilocks.AC.ACParams) (Φ : Frame sp.n) (t : Time)
    (joined : Prop) (veto : Node → Prop) (V : Declaration sp.n Node) : Option Node :=
  let s := sp.slot t
  if joined ∧ 0 < s ∧ t < sp.ts s + 2 * sp.Δ then
    deepest Φ fun x => Candidate Φ s x ∧ ¬veto x ∧
      3 * sp.committeeSize ≤ 4 * (actual Φ { V with held := V.support } x).card
  else none

end Consensus.EpbsGoldilocks.Confirmation

end
